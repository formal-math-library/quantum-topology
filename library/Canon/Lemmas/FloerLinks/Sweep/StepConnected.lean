/-
The coloured resolutions of a diagram of strands of colour one are joined by steps.
-/
import Canon.Lemmas.FloerLinks.Sweep.PlaneParity
import Canon.Lemmas.FloerLinks.Sweep.ScalarAgree
import Canon.Lemmas.FloerLinks.Sweep.LoopScalar
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsResolution

/-!
# Steps join the resolutions

The circles of the oriented resolution have parities, and the two circles at a crossing have
different ones, as a strip between their sides there is free.  Two pigments given by the parities
colour the oriented resolution so that at every crossing the left strand changes its pigment, and
steps carry this colouring to every state.  So the coloured resolutions are joined by steps.

## Main results

* `FloerLinks.Sweep.exists_bool_colouring`: the two circles at a crossing differ.
* `FloerLinks.Sweep.exists_forall_slideWeight_ne_zero`: a colouring at every state.
* `FloerLinks.Sweep.isStepConnected`: **every diagram is joined by steps**.
-/

open GlFoam GlFoam.DrawnDiagram Set

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D : DrawnDiagram}

/-- The coordinates in which a tilted height is the second. -/
def tilt (ε : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).prod (LinearMap.snd ℝ ℝ ℝ - ε • LinearMap.fst ℝ ℝ ℝ)

/-- The values of the coordinates. -/
theorem tilt_apply (ε : ℝ) (p : ℝ × ℝ) : tilt ε p = (p.1, PlaneWeb.level ε p) := rfl

/-- The coordinates tell points apart. -/
theorem tilt_injective (ε : ℝ) : Function.Injective (tilt ε) := fun p q h => by
  simp only [tilt_apply, Prod.mk.injEq, PlaneWeb.level] at h
  exact Prod.ext h.1 (by linarith [show ε * p.1 = ε * q.1 by rw [h.1]])

/-- A determinant is affine in its second point. -/
theorem det2_combination {u o p q : ℝ × ℝ} {x y : ℝ} (h : x + y = 1) :
    det2 u (x • p + y • q - o) = x * det2 u (p - o) + y * det2 u (q - o) := by
  obtain rfl : x = 1 - y := by linarith
  simp only [det2, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

/-- The midpoint of the left side of a ladder. -/
def leftMid (P : Fin 8 → ℝ × ℝ) : ℝ × ℝ := (2⁻¹ : ℝ) • P 4 + (2⁻¹ : ℝ) • P 7

/-- The midpoint of the right side of a ladder. -/
def rightMid (P : Fin 8 → ℝ × ℝ) : ℝ × ℝ := (2⁻¹ : ℝ) • P 5 + (2⁻¹ : ℝ) • P 6

/-- **The strip between the sides of a ladder**: the sides run in one sense along it, the lower
ends lie below its line and the upper ones above. -/
theorem ladder_strip {BL BR TR TL A B : ℝ × ℝ} {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (eBR : BR = BL + s • A - t • B) (eTR : TR = BL + A)
    (eTL : TL = BL + s • A - t • B + B) (hd : 0 < det2 A B) {P : Fin 8 → ℝ × ℝ}
    (hP : P = ladderNode BL BR TR TL) :
    (det2 (P 7 - P 4) (rightMid P - leftMid P) < 0 ∧
      0 < det2 (P 6 - P 5) (leftMid P - rightMid P)) ∧
    (∀ k ∈ ({0, 4, 1, 5} : Finset (Fin 8)),
      det2 (rightMid P - leftMid P) (P k - leftMid P) < 0) ∧
    ∀ k ∈ ({2, 6, 3, 7} : Finset (Fin 8)),
      0 < det2 (rightMid P - leftMid P) (P k - leftMid P) := by
  obtain ⟨s₀, s₁⟩ := hs
  obtain ⟨t₀, t₁⟩ := ht
  have e : det2 (P 7 - P 4) (rightMid P - leftMid P) = -((s + (1 - t)) / 8) * det2 A B ∧
      det2 (P 6 - P 5) (leftMid P - rightMid P) = ((1 - s + t) / 8) * det2 A B ∧
      det2 (rightMid P - leftMid P) (P 0 - leftMid P) = -((1 + s - t) / 8) * det2 A B ∧
      det2 (rightMid P - leftMid P) (P 4 - leftMid P) = -((1 + s - t) / 16) * det2 A B ∧
      det2 (rightMid P - leftMid P) (P 1 - leftMid P) = -((1 - s + t) / 8) * det2 A B ∧
      det2 (rightMid P - leftMid P) (P 5 - leftMid P) = -((1 - s + t) / 16) * det2 A B ∧
      det2 (rightMid P - leftMid P) (P 2 - leftMid P) = (1 - s + t) / 8 * det2 A B ∧
      det2 (rightMid P - leftMid P) (P 6 - leftMid P) = (1 - s + t) / 16 * det2 A B ∧
      det2 (rightMid P - leftMid P) (P 3 - leftMid P) = (1 + s - t) / 8 * det2 A B ∧
      det2 (rightMid P - leftMid P) (P 7 - leftMid P) = (1 + s - t) / 16 * det2 A B := by
    simp only [leftMid, rightMid, hP, ladderNode, eBR, eTR, eTL, det2, halfway, ladderCentre,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Matrix.cons_val]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨a₁, a₂, b₀, b₄, b₁, b₅, b₂, b₆, b₃, b₇⟩ := e
  refine ⟨⟨?_, ?_⟩, fun k hk => ?_, fun k hk => ?_⟩
  · rw [a₁]; nlinarith
  · rw [a₂]; nlinarith
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> first
      | (rw [b₀]; nlinarith) | (rw [b₄]; nlinarith) | (rw [b₁]; nlinarith) | (rw [b₅]; nlinarith)
      | (rw [b₂]; nlinarith) | (rw [b₆]; nlinarith) | (rw [b₃]; nlinarith) | (rw [b₇]; nlinarith)

/-- **The strip misses the corners and the pieces of its smoothed crossing.** -/
theorem strip_avoids {P : Fin 8 → ℝ × ℝ} {z : ℝ × ℝ}
    (h : det2 (P 7 - P 4) (rightMid P - leftMid P) < 0 ∧
      0 < det2 (P 6 - P 5) (leftMid P - rightMid P))
    (hlow : ∀ k ∈ ({0, 4, 1, 5} : Finset (Fin 8)),
      det2 (rightMid P - leftMid P) (P k - leftMid P) < 0)
    (hhigh : ∀ k ∈ ({2, 6, 3, 7} : Finset (Fin 8)),
      0 < det2 (rightMid P - leftMid P) (P k - leftMid P))
    (hz : z ∈ openSegment ℝ (leftMid P) (rightMid P)) :
    (∀ k : Fin 8, k < 4 → z ≠ P k) ∧
      ∀ k : Fin 8, k ≠ 4 → k ≠ 5 → z ∉ segment ℝ (P (ladderSource k)) (P (ladderTarget k)) := by
  obtain ⟨x, y, hx, hy, hxy, rfl⟩ := hz
  have h0 : det2 (rightMid P - leftMid P) (x • leftMid P + y • rightMid P - leftMid P) = 0 := by
    rw [det2_combination hxy]
    simp [det2, mul_comm]
  refine ⟨fun k hk e => ?_, fun k h4 h5 hk => ?_⟩
  · rw [e] at h0
    fin_cases k <;> simp at hk <;> first
      | exact (hlow _ (by decide)).ne h0 | exact (hhigh _ (by decide)).ne' h0
  obtain ⟨u, v, hu, hv, huv, e⟩ := hk
  have zero : ∀ {i j : Fin 8}, u • P i + v • P j = x • leftMid P + y • rightMid P →
      ¬ (det2 (rightMid P - leftMid P) (P i - leftMid P) < 0 ∧
          det2 (rightMid P - leftMid P) (P j - leftMid P) < 0) ∧
        ¬ (0 < det2 (rightMid P - leftMid P) (P i - leftMid P) ∧
          0 < det2 (rightMid P - leftMid P) (P j - leftMid P)) := fun e => by
    rw [← e, det2_combination huv] at h0
    have huv' : u = 1 - v := by linarith
    constructor <;> rintro ⟨h₁, h₂⟩ <;> rcases hv.eq_or_lt with hv' | hv'
    · rw [huv', ← hv'] at h0; linarith
    · nlinarith [mul_nonneg hu (neg_nonneg.2 h₁.le), mul_pos hv' (neg_pos.2 h₂)]
    · rw [huv', ← hv'] at h0; linarith
    · nlinarith [mul_nonneg hu h₁.le, mul_pos hv' h₂]
  fin_cases k <;> simp [ladderSource, ladderTarget] at h4 h5 e
  · exact (zero e).1 ⟨hlow 0 (by decide), hlow 4 (by decide)⟩
  · exact (zero e).1 ⟨hlow 1 (by decide), hlow 5 (by decide)⟩
  · have k₁ : det2 (P 7 - P 4) (x • leftMid P + y • rightMid P - leftMid P) =
        y * det2 (P 7 - P 4) (rightMid P - leftMid P) := by
      rw [det2_combination hxy]; simp [det2]
    rw [← e, det2_combination huv] at k₁
    have : det2 (P 7 - P 4) (P 4 - leftMid P) = 0 ∧ det2 (P 7 - P 4) (P 7 - leftMid P) = 0 := by
      simp only [leftMid, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      constructor <;> ring
    rw [this.1, this.2] at k₁
    nlinarith [h.1]
  · have k₁ : det2 (P 6 - P 5) (x • leftMid P + y • rightMid P - rightMid P) =
        x * det2 (P 6 - P 5) (leftMid P - rightMid P) := by
      rw [det2_combination hxy]; simp [det2]
    rw [← e, det2_combination huv] at k₁
    have : det2 (P 6 - P 5) (P 5 - rightMid P) = 0 ∧ det2 (P 6 - P 5) (P 6 - rightMid P) = 0 := by
      simp only [rightMid, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      constructor <;> ring
    rw [this.1, this.2] at k₁
    nlinarith [h.2]
  · exact (zero e).2 ⟨hhigh 6 (by decide), hhigh 2 (by decide)⟩
  · exact (zero e).2 ⟨hhigh 7 (by decide), hhigh 3 (by decide)⟩

/-- The oriented resolution is made of circles in general position for some height. -/
theorem exists_isLevelCycles (hD : D.IsUncoloured) :
    ∃ ε, IsLevelCycles (fun e => tilt ε ((D.resolution (RootValue.orientedState D)).tail e))
      fun e => tilt ε ((D.resolution (RootValue.orientedState D)).head e) := by
  classical
  set Γ := D.resolution (RootValue.orientedState D)
  obtain ⟨ε, -, hinj⟩ := Γ.exists_injOn_level
  have hone := RootValue.thickness_orientedState hD
  have hin : ∀ p, (Finset.univ.filter fun e => Γ.head e = p).card =
      (Finset.univ.filter fun e => Γ.tail e = p).card := fun p => by
    simpa [Γ, hone] using Γ.flow p
  have hle : ∀ p, (Finset.univ.filter fun e => Γ.tail e = p).card ≤ 1 := fun p => by
    by_cases hp : p ∈ Set.range Γ.tail ∪ Set.range Γ.head
    · have h := Γ.degree p hp
      rw [Finset.filter_or, Finset.card_union_of_disjoint] at h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h
        have := hin p
        omega
      · exact Finset.disjoint_filter.2 fun e _ h₁ h₂ => Γ.tail_ne_head e (h₁.trans h₂.symm)
    · rw [Finset.filter_false_of_mem fun e _ h => hp (Or.inl ⟨e, h⟩)]
      simp
  have tinj : Function.Injective Γ.tail := fun e f h =>
    Finset.card_le_one.1 (hle (Γ.tail f)) e (by simp [h]) f (by simp)
  have hinj' : Function.Injective Γ.head := fun e f h =>
    Finset.card_le_one.1 ((hin (Γ.head f)).trans_le (hle _)) e (by simp [h]) f (by simp)
  have hrange : Set.range Γ.head = Set.range Γ.tail := Set.ext fun p => by
    have := hin p
    constructor <;> rintro ⟨e, he⟩ <;>
      [obtain ⟨f, hf⟩ := Finset.card_pos.1 (this ▸ Finset.card_pos.2 ⟨e, by simp [he]⟩);
        obtain ⟨f, hf⟩ := Finset.card_pos.1 (this.symm ▸ Finset.card_pos.2 ⟨e, by simp [he]⟩)] <;>
      exact ⟨f, (Finset.mem_filter.1 hf).2⟩
  refine ⟨ε, ⟨fun e h => ?_, ?_, (tilt_injective ε).comp tinj, (tilt_injective ε).comp hinj', ?_,
    fun e f hef => ?_⟩⟩
  · exact Γ.tail_ne_head e (hinj (PlaneWeb.tail_mem_points e) (PlaneWeb.head_mem_points e) h)
  · rintro _ ⟨e, rfl⟩ _ ⟨f, rfl⟩ h
    exact congrArg (tilt ε) (hinj (PlaneWeb.tail_mem_points e) (PlaneWeb.tail_mem_points f) h)
  · exact (Set.range_comp (tilt ε) Γ.head).trans
      ((congrArg _ hrange).trans (Set.range_comp (tilt ε) Γ.tail).symm)
  · have him : ∀ p q, segment ℝ (tilt ε p) (tilt ε q) = tilt ε '' segment ℝ p q :=
      fun p q => (image_segment ℝ (tilt ε).toAffineMap p q).symm
    rw [him, him]
    rintro _ ⟨⟨z, hz, rfl⟩, z', hz', h⟩
    obtain rfl := tilt_injective ε h
    obtain ⟨h₁, h₂⟩ := Γ.meet e f hef ⟨hz, hz'⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂ ⊢
    exact ⟨h₁.imp (congrArg (tilt ε)) (congrArg (tilt ε)),
      h₂.imp (congrArg (tilt ε)) (congrArg (tilt ε))⟩

/-- **The sides of a smoothed crossing bound a strip free of segments**, along which they run in
one sense. -/
theorem exists_free_strip (hD : D.IsUncoloured) (c : Fin D.numCrossings) :
    ∃ e f : Fin (D.resolution (RootValue.orientedState D)).numEdges,
      D.pieceAt _ e = .inr (c, 2) ∧ D.pieceAt _ f = .inr (c, 3) ∧
      ∃ m ∈ openSegment ℝ ((D.resolution (RootValue.orientedState D)).tail e)
          ((D.resolution (RootValue.orientedState D)).head e),
      ∃ n ∈ openSegment ℝ ((D.resolution (RootValue.orientedState D)).tail f)
          ((D.resolution (RootValue.orientedState D)).head f),
        det2 ((D.resolution (RootValue.orientedState D)).head e -
            (D.resolution (RootValue.orientedState D)).tail e) (n - m) < 0 ∧
        0 < det2 ((D.resolution (RootValue.orientedState D)).head f -
            (D.resolution (RootValue.orientedState D)).tail f) (m - n) ∧
        ∀ g, Disjoint (openSegment ℝ m n)
          (segment ℝ ((D.resolution (RootValue.orientedState D)).tail g)
            ((D.resolution (RootValue.orientedState D)).head g)) := by
  classical
  set r := RootValue.orientedState D
  have hsm : ∀ (c : Fin D.numCrossings) i, D.pieceThickness r (.inr (c, i)) =
      ![1, 1, 1, 1, 0, 0, 1, 1] i := fun c i => pieceThickness_smooth hD rfl i
  obtain ⟨e, he⟩ := D.exists_pieceAt (r := r) (x := .inr (c, 2)) (by simp [hsm])
  obtain ⟨f, hf⟩ := D.exists_pieceAt (r := r) (x := .inr (c, 3)) (by simp [hsm])
  have te : ∀ g k, D.pieceAt r g = .inr (c, k) →
      (D.resolution r).tail g = D.node c (ladderSource k) ∧
        (D.resolution r).head g = D.node c (ladderTarget k) := fun g k h => by
    constructor <;> simp [DrawnDiagram.resolution, DrawnDiagram.pieceTail,
      DrawnDiagram.pieceHead, h]
  obtain ⟨e₁, e₂⟩ := te e 2 he
  obtain ⟨f₁, f₂⟩ := te f 3 hf
  refine ⟨e, f, he, hf, ?_⟩
  rw [e₁, e₂, f₁, f₂]
  -- coordinates along the two strands
  obtain ⟨-, z, hzA, hzB⟩ := D.strands_cross c
  set BL := D.tail (D.leftStrand c) with hBL
  set TR := D.head (D.leftStrand c) with hTR
  set BR := D.tail (D.rightStrand c) with hBR
  set TL := D.head (D.rightStrand c) with hTL
  obtain ⟨s, ⟨s₀, s₁⟩, hs⟩ := (openSegment_eq_image' ℝ BL TR).subset hzA
  obtain ⟨t, ⟨t₀, t₁⟩, ht⟩ := (openSegment_eq_image' ℝ BR TL).subset hzB
  set A := TR - BL with hA
  set B := TL - BR with hB
  have eBR : BR = BL + s • A - t • B := eq_sub_of_add_eq (ht.trans hs.symm)
  have eTR : TR = BL + A := (add_sub_cancel BL TR).symm
  have eTL : TL = BL + s • A - t • B + B := by rw [← eBR]; exact (add_sub_cancel BR TL).symm
  have hpos : 0 < det2 A B := by
    obtain ⟨h₀, -⟩ := D.crosses c
    rcases D.strands c with ⟨hp, hl, hr⟩ | ⟨hp, hl, hr⟩ <;>
      simp only [DrawnDiagram.IsPositive] at hp <;>
      rw [hA, hB, hBL, hTR, hBR, hTL, hl, hr]
    · exact hp
    · have : det2 (D.head (D.overEdge c) - D.tail (D.overEdge c))
          (D.head (D.underEdge c) - D.tail (D.underEdge c)) < 0 :=
        lt_of_le_of_ne (not_lt.1 hp) h₀
      simp only [det2] at this ⊢
      linarith
  obtain ⟨hsense, hlow, hhigh⟩ :=
    ladder_strip ⟨s₀, s₁⟩ ⟨t₀, t₁⟩ eBR eTR eTL hpos (P := D.node c) rfl
  have hm : leftMid (D.node c) ∈ openSegment ℝ (D.node c 4) (D.node c 7) :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  have hn : rightMid (D.node c) ∈ openSegment ℝ (D.node c 5) (D.node c 6) :=
    ⟨2⁻¹, 2⁻¹, by norm_num, by norm_num, by norm_num, rfl⟩
  refine ⟨_, hm, _, hn, hsense.1, hsense.2, fun g => Set.disjoint_left.2 fun z hz hzg => ?_⟩
  obtain ⟨hcorner, havoid⟩ := strip_avoids hsense hlow hhigh hz
  have hhull : z ∈ convexHull ℝ ({D.tail (D.overEdge c), D.head (D.overEdge c),
      D.tail (D.underEdge c), D.head (D.underEdge c)} : Set (ℝ × ℝ)) :=
    (convex_convexHull ℝ _).openSegment_subset
      ((convex_convexHull ℝ _).openSegment_subset (D.node_mem_hull c 4) (D.node_mem_hull c 7) hm)
      ((convex_convexHull ℝ _).openSegment_subset (D.node_mem_hull c 5) (D.node_mem_hull c 6) hn)
      hz
  have houtside : z ∉ ({D.tail (D.overEdge c), D.head (D.overEdge c),
      D.tail (D.underEdge c), D.head (D.underEdge c)} : Set (ℝ × ℝ)) := fun h => by
    obtain ⟨k, hk, hkw⟩ := D.exists_corner c h
    exact hcorner k hk hkw.symm
  have hpres := D.pieceThickness_pieceAt r g
  have hzg' : z ∈ segment ℝ (D.pieceTail (D.pieceAt r g)) (D.pieceHead (D.pieceAt r g)) := hzg
  rcases hx : D.pieceAt r g with i | ⟨c', k⟩ <;> rw [hx] at hpres hzg'
  · have hi := D.isPlain_of_present r hpres
    exact houtside (D.quad_edge c i (Ne.symm (hi c).1) (Ne.symm (hi c).2) ⟨hhull, hzg'⟩).1
  rcases eq_or_ne c' c with rfl | hc
  · rw [hsm] at hpres
    exact havoid k (fun h => by simp [h] at hpres) (fun h => by simp [h] at hpres) hzg'
  · exact houtside (D.quad_quad c c' hc.symm ⟨hhull, (convex_convexHull ℝ _).segment_subset
      (D.node_mem_hull c' _) (D.node_mem_hull c' _) hzg'⟩).1

/-- **The two circles at a crossing differ**: following segments of the oriented resolution have
one parity, the two sides of each smoothed crossing different ones. -/
theorem exists_bool_colouring (hD : D.IsUncoloured) :
    ∃ σ : Fin (D.resolution (RootValue.orientedState D)).numEdges → Bool,
      (∀ e f, (D.resolution (RootValue.orientedState D)).head e =
        (D.resolution (RootValue.orientedState D)).tail f → σ e = σ f) ∧
      ∀ c, ∃ e f, D.pieceAt _ e = .inr (c, 2) ∧ D.pieceAt _ f = .inr (c, 3) ∧ σ e ≠ σ f := by
  classical
  obtain ⟨ε, h⟩ := exists_isLevelCycles hD
  refine ⟨fun i => decide (sideParity
      (fun j => tilt ε ((D.resolution (RootValue.orientedState D)).tail j))
      (fun j => tilt ε ((D.resolution (RootValue.orientedState D)).head j)) i = 0),
    fun e f hef => ?_, fun c => ?_⟩
  · show decide _ = decide _
    rw [h.sideParity_next (e := e) (f := f) (congrArg (tilt ε) hef)]
  obtain ⟨e, f, he, hf, m, hm, n, hn, k₁, k₂, hfree⟩ := exists_free_strip hD c
  refine ⟨e, f, he, hf, ?_⟩
  have key := h.sideParity_ne (e := e) (f := f) (m := tilt ε m) (n := tilt ε n)
    ((image_openSegment ℝ (tilt ε).toAffineMap _ _).subset ⟨m, hm, rfl⟩)
    ((image_openSegment ℝ (tilt ε).toAffineMap _ _).subset ⟨n, hn, rfl⟩) (fun g => ?_) ?_ ?_
  · simp only [ne_eq, decide_eq_decide]
    exact fun hh => key (by revert hh; generalize sideParity _ _ e = x, sideParity _ _ f = y;
                            revert x y; decide)
  · refine ((hfree g).image (tilt_injective ε).injOn (subset_univ _) (subset_univ _)).mono ?_ ?_
    · exact (image_openSegment ℝ (tilt ε).toAffineMap m n).superset
    · exact (image_segment ℝ (tilt ε).toAffineMap _ _).superset
  · simp only [det2, Prod.fst_sub, Prod.snd_sub] at k₁
    simp only [tilt_apply, PlaneWeb.level]
    linarith
  · simp only [det2, Prod.fst_sub, Prod.snd_sub] at k₂
    simp only [tilt_apply, PlaneWeb.level]
    linarith

/-- **Every state has a colouring in which the left strand changes its pigment at every
crossing.** -/
theorem exists_forall_slideWeight_ne_zero (hD : D.IsUncoloured) (hN : 2 ≤ N) (r : D.State) :
    ∃ x : Coloured N D, x.1 = r ∧ ∀ c, slideWeight c x ≠ 0 := by
  classical
  induction h : ∑ c, (r c : ℕ) using Nat.strong_induction_on generalizing r with
  | _ k ih =>
    subst h
    by_cases h0 : ∀ c, (r c : ℕ) = 0
    · obtain rfl : r = RootValue.orientedState D := funext fun c => Fin.ext (h0 c)
      obtain ⟨σ, hnext, hσ⟩ := exists_bool_colouring hD
      let γ : Fin (D.resolution (RootValue.orientedState D)).numEdges → Finset (Fin N) :=
        fun e => {if σ e then ⟨0, by omega⟩ else ⟨1, by omega⟩}
      have hγ : (D.resolution (RootValue.orientedState D)).IsColouring γ := by
        obtain ⟨ε, h⟩ := exists_isLevelCycles hD
        refine ⟨fun e => by simp [γ, RootValue.thickness_orientedState hD e],
          fun e e' hne he => (hne (h.head_injective (congrArg (tilt ε) he))).elim,
          fun e e' hne he => (hne (h.tail_injective (congrArg (tilt ε) he))).elim,
          fun p i => ⟨fun ⟨e, he, hi⟩ => ?_, fun ⟨f, hf, hi⟩ => ?_⟩⟩
        · obtain ⟨f, hf⟩ := h.range_eq.subset ⟨e, rfl⟩
          have hf' := tilt_injective ε hf
          refine ⟨f, hf'.trans he, ?_⟩
          simpa [γ, hnext e f hf'.symm] using hi
        · obtain ⟨e, he⟩ := h.range_eq.superset ⟨f, rfl⟩
          have he' := tilt_injective ε he
          refine ⟨e, he'.trans hf, ?_⟩
          simpa [γ, hnext e f he'] using hi
      refine ⟨⟨_, γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩, rfl, fun c => ?_⟩
      set x : Coloured N D := ⟨_, γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩ with hx
      rw [ne_eq, slideWeight_eq_zero_iff hD]
      obtain ⟨h16, h07, h20, h31⟩ := (isPieceColouring_pigments x).straight (c := c)
        (by simp [hx, pieceThickness_smooth hD (show (RootValue.orientedState D c : ℕ) = 0 from rfl)])
        (by simp [hx, pieceThickness_smooth hD (show (RootValue.orientedState D c : ℕ) = 0 from rfl)])
      obtain ⟨e, f, he, hf, hne⟩ := hσ c
      have pe : ∀ g, pigments x (D.pieceAt (RootValue.orientedState D) g) = γ g := fun g =>
        D.pieceColour_pieceAt (r := RootValue.orientedState D) γ g
      have h16' : pigments x (.inr (c, 1)) = pigments x (.inr (c, 6)) := h16
      rw [← h20, ← h16', ← h31, ← he, ← hf, pe, pe]
      intro heq
      refine hne ?_
      simp only [γ, Finset.singleton_inj] at heq
      revert heq
      cases σ e <;> cases σ f <;> simp
    push Not at h0
    obtain ⟨c, hc⟩ := h0
    obtain ⟨r', hne, hsum⟩ := exists_other_choice hD r c
    have := choice_le_one hD r c
    obtain ⟨x, hx, hw⟩ := ih _ (Finset.sum_lt_sum (f := fun e => (r' e : ℕ))
      (g := fun e => (r e : ℕ)) (fun e _ => by
        rcases eq_or_ne e c with rfl | he
        · omega
        · rw [hne e he]) ⟨c, Finset.mem_univ c, by omega⟩) r' rfl
    subst hx
    obtain ⟨γ, a, ha⟩ := exists_change hD (hw c) (r := r) (fun e he => (hne e he).symm) (by omega)
    refine ⟨⟨r, γ⟩, rfl, fun e => ?_⟩
    rw [ne_eq, slideWeight_eq_zero_iff hD,
      ha.eq_of_eq ((thickness_end hD _ e (by decide)).trans (thickness_end hD _ e (by decide)).symm),
      ha.eq_of_eq ((thickness_end hD _ e (by decide)).trans (thickness_end hD _ e (by decide)).symm),
      ← slideWeight_eq_zero_iff hD]
    exact hw e

/-- **The coloured resolutions of every diagram of strands of colour one are joined by steps.** -/
theorem isStepConnected (hD : D.IsUncoloured) : IsStepConnected N D := fun x => by
  rcases le_or_gt 2 N with hN | hN
  · have h := eq_orientedState_of_steps hD
      (z := fun r => Relation.ReflTransGen (IsJoined N D) (RootValue.orientedState D) r)
      (fun c u v hne => propext ⟨fun h => h.tail ⟨c, u, v, hne, .inl ⟨rfl, rfl⟩⟩,
        fun h => h.tail ⟨c, u, v, hne, .inr ⟨rfl, rfl⟩⟩⟩)
      (fun r c => (exists_forall_slideWeight_ne_zero hD hN r).imp fun y hy => ⟨hy.1, hy.2 c⟩) x.1
    exact h ▸ Relation.ReflTransGen.refl
  · obtain ⟨r, γ⟩ := x
    suffices r = RootValue.orientedState D from this ▸ Relation.ReflTransGen.refl
    refine funext fun c => Fin.ext ?_
    by_contra hc
    have hle := choice_le_one hD r c
    have h0 : (r c : ℕ) ≠ 0 := hc
    set x : Coloured N D := ⟨r, γ⟩
    have hd := ((isPieceColouring_pigments x).disjoint (c := c)
      (by simp [x, pieceThickness_crossing hD (show (r c : ℕ) = 1 by omega)])).1
    obtain ⟨p, hp⟩ := exists_pigment_end hD x c (k := 0) (by decide)
    obtain ⟨q, hq⟩ := exists_pigment_end hD x c (k := 1) (by decide)
    rw [hp, hq, Finset.disjoint_singleton] at hd
    exact hd (Fin.ext (by omega))

end FloerLinks.Sweep
