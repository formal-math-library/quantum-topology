/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConstantColouring
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConstantPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.PageBox
import Canon.Lemmas.FurtherTheory.GraphHQFT.TurnedLoop
import Canon.Lemmas.Supplements.GraphHQFT.DiagramPicture.Strands

/-!
# The drawing of a loop that turns

A loop through one coupon, both of whose ends are on the upper edge of the coupon.  In the sphere,
with the constant map, it is drawn on two strands with a turn beside the coupon.

## Main definitions

* `FurtherTheory.GraphHQFT.turnedPresentation`: the surgery presentation.
* `FurtherTheory.GraphHQFT.turnedDrawing`: its drawing.
-/

open DefectTQFT Supplements Set FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

/-! ### The graph -/

theorem turnedArc_apply_two (q : ℝ × ℝ × ℝ) : turnedArc q 2 = q.2.2 / 8 := by
  simp [turnedArc, spacePoint_apply_two]

theorem turnedCoupon_apply_two (q : ℝ × ℝ × ℝ) : turnedCoupon q 2 = q.2.2 / 8 := by
  simp [turnedCoupon, spacePoint_apply_two]

/-- The drawn strata. -/
def turnedThick : turnedLoop.Stratum → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun _ => turnedArc) fun _ => turnedCoupon

theorem turnedThick_apply_two (e) (q : ℝ × ℝ × ℝ) : turnedThick e q 2 = q.2.2 / 8 := by
  cases e
  exacts [turnedArc_apply_two q, turnedCoupon_apply_two q]

theorem thick_turnedLoop (e) (q : ℝ × ℝ × ℝ) :
    turnedLoop.thick e q = spaceSphere (turnedThick e q) := by
  cases e <;> rfl

theorem turnedLoop_low (e) (q) (hq : q ∈ box) : ∃ p : EuclideanSpace ℝ (Fin 3), p 2 < 1 ∧
    turnedLoop.thick e q = spaceSphere p :=
  ⟨_, by rw [turnedThick_apply_two]; linarith [hq.2.2.2], thick_turnedLoop e q⟩

/-- A point of the graph is on an arc or a coupon. -/
theorem exists_of_mem_turnedLoop {w} (h : w ∈ turnedLoop.support) :
    ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, (e.isLeft → s = 1 / 2) ∧
      w = spaceSphere (turnedThick e (s, t, 0)) := by
  rcases h with h | h
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, h⟩ := mem_iUnion.1 h
    exact ⟨.inr c, s, hs, t, ht, by simp, h.symm⟩
  · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩ := mem_iUnion.1 h
    exact ⟨.inl r, 1 / 2, by norm_num, t, ht, fun _ => rfl, h.symm⟩

/-- The points above the graph are off it. -/
theorem turnedLoop_above {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < p 2) :
    spaceSphere p ∈ turnedLoop.supportᶜ := fun h => by
  obtain ⟨e, s, -, t, -, -, h⟩ := exists_of_mem_turnedLoop h
  rw [spaceSphere_injective h, turnedThick_apply_two] at hp
  simp at hp

/-- The viewer stands above the coupon. -/
def turnedViewer : EuclideanSpace ℝ (Fin 3) :=
  turnedCoupon (1 / 2, 1 / 2, 8)

theorem turnedViewer_apply_two : turnedViewer 2 = 1 := by
  norm_num [turnedViewer, turnedCoupon_apply_two]

/-- The straight track of a stratum. -/
def turnedTrack (e : turnedLoop.Stratum) :
    Path (⟨spaceSphere turnedViewer, turnedLoop_above (turnedViewer_apply_two ▸ one_pos)⟩ :
      ↥turnedLoop.supportᶜ) (turnedLoop.copy e) where
  toFun s := ⟨spaceSphere (AffineMap.lineMap turnedViewer (turnedThick e (1 / 2, 1 / 2, 1)) s.1),
    turnedLoop_above (by
      have := turnedThick_apply_two e (1 / 2, 1 / 2, 1)
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, this, turnedViewer_apply_two, smul_eq_mul]
      linarith [s.2.2])⟩
  continuous_toFun := .subtype_mk (contMDiff_spaceSphere.continuous.comp (by fun_prop)) _
  source' := by simp
  target' := by
    have h : AffineMap.lineMap turnedViewer (turnedThick e (1 / 2, 1 / 2, 1))
      ((1 : unitInterval) : ℝ) = turnedThick e (1 / 2, 1 / 2, 1) := by simp
    exact Subtype.ext ((congrArg spaceSphere h).trans (thick_turnedLoop e (1 / 2, 1 / 2, 1)).symm)

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- The sphere with this graph and the constant map. -/
def turnedGraph : GGraph X x :=
  constantGraph (Γ := turnedLoop) turnedLoop_low turnedViewer_apply_two.ge x
    ⟨_, .inl (mem_iUnion.2 ⟨(0 : Fin 1), mem_image_of_mem _ (x := (0, 0, 0)) (by simp)⟩)⟩

/-- **It is presented by the empty link.** -/
def turnedPresentation : SurgeryPresentation (turnedGraph x) :=
  constantPresentation ..

/-! ### The drawing -/

/-- The coupon. -/
def turnedC : Fin (turnedGraph x).graph.coupons :=
  (0 : Fin 1)

/-- The arc. -/
def turnedR : Fin (turnedGraph x).graph.arcs :=
  (0 : Fin 1)

/-- The turn of the arc. -/
def turnedA : (turnedGraph x).graph.Turn :=
  ⟨(turnedR x, true), fun e => ⟨turnedC x, by
    cases e
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_singleton_self _)]⟩⟩

theorem eq_turnedC (c : Fin (turnedGraph x).graph.coupons) : c = turnedC x :=
  Subsingleton.elim (α := Fin 1) _ _

theorem eq_turnedR (r : Fin (turnedGraph x).graph.arcs) : r = turnedR x :=
  Subsingleton.elim (α := Fin 1) _ _

theorem eq_turnedA (a : (turnedGraph x).graph.Turn) : a = turnedA x := by
  refine Subtype.ext (Prod.ext (eq_turnedR x _) ?_)
  obtain ⟨c, hc⟩ := a.2 true
  change _ = true
  by_contra h
  rw [Bool.eq_false_of_not_eq_true h] at hc
  exact List.not_mem_nil hc

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)
  (t : (turnedGraph x).TrackSystem) {l : ℕ}

/-- The labels of the two strands: one runs down and one up. -/
def turnedRow : List (G × (Fin (turnedGraph x).graph.arcs ⊕ Fin l) × Bool) :=
  [(1, .inl (turnedR x), true), (1, .inl (turnedR x), false)]

theorem labels_turnedC (turn) (top : Bool) (c) : GGraph.labels φ t turn (l := l) top
    (.inl (.inl c)) = bif top then turnedRow x else [] := by
  cases top
  · rfl
  · have h : ∀ p q (β : (turnedGraph x).Detour p q), GGraph.elem φ β = 1 := fun p q β =>
      elem_constantGraph (Γ := turnedLoop) _ _ x _ φ β
    simp only [GGraph.labels, h]
    rfl

theorem labels_turnedA (top : Bool) (a) : GGraph.labels φ t (fun _ => (1, true)) (l := l) top
    (.inl (.inr a)) = bif top then [] else turnedRow x := by
  rw [eq_turnedA x a]
  cases top <;> rfl

/-- The page: the coupon, and the turn beside it. -/
def turnedPage : List ((turnedGraph x).Box l ⊕
    (G × (Fin (turnedGraph x).graph.arcs ⊕ Fin l) × Bool)) :=
  [.inl (.inl (.inl (turnedC x))), .inl (.inl (.inr (turnedA x)))]

theorem pageBox_turnedC (q : ℝ × ℝ × ℝ) : pageBox (turnedPage x) (.inl (.inl (turnedC x))) 2
    (GGraph.labels φ t (fun _ => (1, true)) (l := l)) q = turnedCoupon q := by
  have h : ∀ top s, labelEdge (GGraph.labels φ t (fun _ => (1, true)) (l := l) top) (turnedPage x)
      (.inl (.inl (turnedC x))) s = bif top then 7 / 4 * s - 3 / 8 else s / 16 - 5 / 8 := by
    intro top s
    have hl : leftOf (turnedPage x (l := l) (G := G)) (.inl (.inl (turnedC x))) = [] := by
      simp [leftOf, turnedPage]
    rw [labelEdge, firstSlot, hl, labels_turnedC]
    cases top
    · simp [turnedPage, pageLabels]
      ring
    · simp [turnedRow, pageLabels]
      ring
  rw [pageBox, h, h, turnedCoupon]
  rfl

theorem pageBox_turnedA (q : ℝ × ℝ × ℝ) (hq : q.2.1 ≤ 1 / 3) :
    pageBox (turnedPage x) (.inl (.inr (turnedA x))) 2
      (GGraph.labels φ t (fun _ => (1, true)) (l := l)) q =
        spacePoint 2 ((7 / 4 * q.1 - 3 / 8 : ℝ) - (q.2.2 / 8 : ℝ) * Complex.I)
          (Real.pi / 4 * (1 - 2 * q.2.1)) := by
  have h : ∀ s, labelEdge (GGraph.labels φ t (fun _ => (1, true)) (l := l) false) (turnedPage x)
      (.inl (.inr (turnedA x))) s = 7 / 4 * s - 3 / 8 := by
    intro s
    have hl : leftOf (turnedPage x (l := l) (G := G)) (.inl (.inr (turnedA x))) =
        [.inl (.inl (.inl (turnedC x)))] := by
      simp [leftOf, turnedPage]
    rw [labelEdge, firstSlot, hl, labels_turnedA]
    simp [turnedRow, pageLabels, labels_turnedC]
    ring
  rw [pageBox, h, Real.smoothTransition.zero_of_nonpos (by linarith), AffineMap.lineMap_apply_zero]

/-- A strand without crossings stands still. -/
theorem drawnPoint_nil {n : ℕ} (i : Fin n) (θ : ℝ) : drawnPoint [] i θ = i := by
  simp [drawnPoint, Braid.strand, Braid.strandPerm]

theorem turnPlace_half (t : ℝ) : turnPlace (1 / 2) t = Real.smoothTransition (3 * t - 1) := by
  rw [turnPlace, turnSide]
  ring

/-- The core of the arc is on a strand or at its turn. -/
theorem turnPlace_eq_or (t : ℝ) : (∃ i : Fin 2, turnPlace (1 / 2) t = i) ∨
    turnTime (1 / 2) t ∈ Icc 1 (1 + 1 / 9) := by
  rcases le_total t (1 / 3) with h₀ | h₀
  · exact .inl ⟨0, by rw [turnPlace_half, Real.smoothTransition.zero_of_nonpos (by linarith)]; simp⟩
  rcases le_total (2 / 3) t with h₁ | h₁
  · exact .inl ⟨1, by rw [turnPlace_half, Real.smoothTransition.one_of_one_le (by linarith)]; simp⟩
  have h₂ := Real.smoothTransition.nonneg (3 * t - 1)
  have h₃ := Real.smoothTransition.le_one (3 * t - 1)
  have h₄ : 1 / 3 ≤ turnRise t := by
    rw [turnRise]
    rcases le_total t (1 / 2) with h | h <;> nlinarith
  have h₅ : turnRise t ≤ 2 / 3 := by
    rw [turnRise]
    rcases le_total t (1 / 2) with h | h <;> nlinarith
  right
  rw [turnTime, Real.smoothTransition.one_of_one_le (by linarith)]
  constructor <;> linarith

/-- A loop around a slot stays a quarter away from it at the height of the strands. -/
theorem abs_slotLoop_sub {a : ℕ} {s : ℝ} (h : (slotLoop a s).im = 0) :
    |(slotLoop a s).re - a| = 1 / 4 := by
  rw [slotLoop] at h ⊢
  split_ifs at h ⊢ with h₁ h₂
  · simp at h
    linarith
  · set α : ℝ := 2 * Real.pi * (3 * s - 1)
    have hr : (Complex.exp (-(α * Complex.I))).re = Real.cos α := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hi : (Complex.exp (-(α * Complex.I))).im = -Real.sin α := by
      rw [← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    have hc : Real.cos α = 0 := by
      simpa [hr, hi] using h
    have hs : |Real.sin α| = 1 := by
      simp [Real.abs_sin_eq_sqrt_one_sub_cos_sq, hc]
    have : ((a : ℂ) - 1 / 4 * Complex.I * Complex.exp (-(α * Complex.I))).re - a =
        - (1 / 4 * Real.sin α) := by
      simp [hr, hi]
    rw [this, abs_neg, abs_mul, hs]
    norm_num
  · simp at h
    linarith

/-- The arc turns from the time `t₀` to the time `1 - t₀`. -/
theorem exists_turn : ∃ t₀ ∈ Icc (0 : ℝ) (1 / 3), turnTime (1 / 2) t₀ = 1 ∧
    ∀ t ∈ Icc t₀ (1 - t₀), 1 ≤ turnTime (1 / 2) t := by
  have hs : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have hc : Continuous (turnTime (1 / 2)) := by
    unfold turnTime turnRise
    fun_prop
  have h₀ : turnTime (1 / 2) 0 ≤ 1 := by
    simp [turnTime, turnRise, Real.smoothTransition.zero_of_nonpos]
  have h₁ : 1 ≤ turnTime (1 / 2) (1 / 3) := by
    have h : turnRise (1 / 3) = 1 / 3 := by
      simp [turnRise, Real.smoothTransition.zero_of_nonpos]
    rw [turnTime, h, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  obtain ⟨t₀, ht₀, h⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) hc.continuousOn
    ⟨h₀, h₁⟩
  have key : ∀ t ∈ Icc t₀ (1 / 2), 1 ≤ turnTime (1 / 2) t := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | hlt
    · exact h.ge
    · exact (h ▸ turnTime_lt le_rfl (by norm_num) (turnRise_lt hlt ht.2)
        ((turnRise_le t).trans (by norm_num))).le
  refine ⟨t₀, ht₀, h, fun t ht => ?_⟩
  rcases le_total t (1 / 2) with h' | h'
  · exact key t ⟨ht.1, h'⟩
  · rw [← turnTime_one_sub]
    exact key _ ⟨by linarith [ht.2], by linarith⟩

/-- Below the page both strands belong to the arc. -/
theorem exists_turnTime (i : Fin 2) :
    ∃ t ∈ Icc (0 : ℝ) 1, turnPlace (1 / 2) t = i ∧ turnTime (1 / 2) t = 5 / 6 := by
  have hs : Continuous Real.smoothTransition := Real.smoothTransition.continuous
  have hc : Continuous (turnTime (1 / 2)) := by
    unfold turnTime turnRise
    fun_prop
  have h₀ : turnTime (1 / 2) 0 = 0 := by
    simp [turnTime, turnRise, Real.smoothTransition.zero_of_nonpos]
  have h₁ : turnTime (1 / 2) 1 = 0 := by
    have h : turnRise 1 = 0 := by
      rw [turnRise, Real.smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    rw [turnTime, h, Real.smoothTransition.zero_of_nonpos (by norm_num)]
    simp
  match i with
  | 0 =>
    have h : 5 / 6 ≤ turnTime (1 / 2) (1 / 3) := by
      have h : turnRise (1 / 3) = 1 / 3 := by
        simp [turnRise, Real.smoothTransition.zero_of_nonpos]
      rw [turnTime, h, Real.smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) hc.continuousOn
      ⟨h₀.trans_le (by norm_num), h⟩
    refine ⟨t, ⟨ht.1, by linarith [ht.2]⟩, ?_, h⟩
    rw [turnPlace_half, Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])]
    simp
  | 1 =>
    have h : 5 / 6 ≤ turnTime (1 / 2) (2 / 3) := by
      have h : turnRise (2 / 3) = 1 / 3 := by
        rw [turnRise, Real.smoothTransition.one_of_one_le (by norm_num)]
        norm_num
      rw [turnTime, h, Real.smoothTransition.one_of_one_le (by norm_num)]
      norm_num
    obtain ⟨t, ht, h⟩ := intermediate_value_Icc' (by norm_num : (2 / 3 : ℝ) ≤ 1) hc.continuousOn
      ⟨h₁.trans_le (by norm_num), h⟩
    refine ⟨t, ⟨by linarith [ht.1], ht.2⟩, ?_, h⟩
    rw [turnPlace_half, Real.smoothTransition.one_of_one_le (by linarith [ht.1])]
    simp

/-- The loops around the strands stay off the graph. -/
theorem slotLoop_notMem_turnedLoop {a : ℕ} (ha : a < 2) (s : ℝ) :
    spaceSphere (spacePoint 2 (slotLoop a s) (Real.pi / 2)) ∈ turnedLoop.supportᶜ := fun h => by
  have hπ := Real.pi_pos
  obtain ⟨e, s', hs', t, ht, he, h⟩ := exists_of_mem_turnedLoop h
  have h := spaceSphere_injective h
  have h₂ := congrArg (· 2) h
  simp only [spacePoint_apply_two, turnedThick_apply_two, zero_div, neg_eq_zero] at h₂
  have h₁ := abs_slotLoop_sub h₂
  have ha' : (a : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 ha
  have hr : (slotLoop a s).re < 2 := by
    linarith [(abs_le.1 h₁.le).2]
  have key : ∀ {p θ : ℝ}, spacePoint 2 (slotLoop a s) (Real.pi / 2) =
      spacePoint 2 (p - ((0 : ℝ) / 8 : ℝ) * Complex.I) θ → p < 2 →
        θ ∉ Icc (-(Real.pi / 4)) (Real.pi / 4) := by
    rintro p θ h hp ⟨h₀, h₁⟩
    obtain ⟨-, j, hj⟩ := eq_of_spacePoint_eq (by exact_mod_cast hr.le) (by simpa using hp) h
    have hj₀ : (-1 : ℝ) < j := by nlinarith
    have hj₁ : (j : ℝ) < 1 := by nlinarith
    obtain rfl : j = 0 := by
      have : -1 < j := by exact_mod_cast hj₀
      have : j < 1 := by exact_mod_cast hj₁
      omega
    simp at hj
    linarith
  rcases e with r | c
  · obtain rfl := he rfl
    rcases turnPlace_eq_or t with ⟨i, hi⟩ | hT
    · obtain ⟨e, -⟩ := eq_of_spacePoint_eq (by exact_mod_cast hr.le) (by
        rw [hi]
        simpa using (by exact_mod_cast i.2 : (i : ℝ) < 2)) h
      have h₁ : |((i : ℤ) - (a : ℤ) : ℤ)| * (4 : ℝ) = 1 := by
        rw [e, hi] at h₁
        push_cast
        simp at h₁
        linarith
      have : |(i : ℤ) - a| * 4 = 1 := by exact_mod_cast h₁
      omega
    · refine key h ?_ ⟨?_, ?_⟩
      · rw [turnPlace_half]
        linarith [Real.smoothTransition.le_one (3 * t - 1)]
      · nlinarith [hT.2]
      · nlinarith [hT.1]
  · refine key h ?_ ⟨?_, ?_⟩
    · have h₀ := Real.smoothTransition.nonneg (3 * t - 1)
      have h₁ := Real.smoothTransition.le_one (3 * t - 1)
      rw [AffineMap.lineMap_apply_ring']
      nlinarith [hs'.1, hs'.2]
    · nlinarith [ht.1, ht.2]
    · nlinarith [ht.1, ht.2]

/-- The straight tracks. -/
def turnedTracks : (turnedGraph x).TrackSystem := fun e =>
  ⟨⟨⟨_, turnedLoop_above (turnedViewer_apply_two ▸ one_pos)⟩, .inr rfl⟩, .mk (turnedTrack e)⟩

/-- The boxes on the page. -/
theorem drawnBox_turned (c : (turnedGraph x).Box (turnedPresentation x).components) (n : ℕ)
    (q : ℝ × ℝ × ℝ) : drawnBox ((turnedPage x (G := G)).map Sum.getLeft?) c n
      (boxWidth (turnedGraph x)) q = pageBox (turnedPage x) c n
        (GGraph.labels φ (turnedTracks x) fun _ => (1, true)) q :=
  drawnBox_labels _ _ _ c n q

omit [Group G] in
/-- The coupon and the turn are once on the page. -/
theorem existsUnique_turnedBox (c : (turnedGraph x).Box (turnedPresentation x).components) :
    ∃! i : ℕ, ((turnedPage x (G := G)).map Sum.getLeft?)[i]? = some (some c) :=
  existsUnique_iff.2 ⟨by simp [turnedPage], by
    rintro ((c | a) | i)
    · rw [eq_turnedC x c]
      exact List.mem_cons_self
    · rw [eq_turnedA x a]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · exact i.elim0⟩ c

omit [Group G] in
/-- The ends of the arc stand in the slots of the coupon. -/
theorem eq_of_standsIn_turned {i : Bool → Fin 2} (h : ∀ e, StandsIn (turnedPresentation x)
    ((turnedPage x (G := G)).map Sum.getLeft?) (.inl (turnedA x).1.1) e (turnedA x).1.2 (i e)) :
    i = (bif · then 1 else 0) := by
  funext e
  obtain ⟨c, k, hk, h⟩ := DiagramPicture.exists_leg_of_standsIn (h e)
  replace hk : ([(0, false), (0, true)] : List (Fin 1 × Bool))[k]? = some (0, e) := hk
  have hs : slotsBefore (boxWidth (turnedGraph x) (l := (turnedPresentation x).components)
      (turnedA x).1.2) ((turnedPage x (G := G)).map Sum.getLeft?) (.inl (.inl c)) = 0 := by
    rw [eq_turnedC x c]
    simp [slotsBefore, leftBoxes, turnedPage]
  rw [hs, zero_add] at h
  obtain hk' : k < 2 := (List.getElem?_eq_some_iff.1 hk).1
  refine Fin.ext (h.trans ?_)
  interval_cases k <;> cases e <;> simp_all

/-- **The drawing**: the arc leaves the coupon downwards, turns under the page and comes back. -/
def turnedDrawing : (turnedPresentation x).Drawing φ where
  slots := 2
  word := []
  tracks := turnedTracks x
  linkTrack i := i.elim0
  turn _ := (1, true)
  page := turnedPage x
  boxes := (turnedPage x (G := G)).map Sum.getLeft?
  page_eq := rfl
  existsUnique_boxes := existsUnique_turnedBox x
  sum_width top := by cases top <;> rfl
  coupon_eq := by
    rintro (c | i) q -
    · rw [eq_turnedC x c, Sum.map_inl, drawnBox_turned x φ, pageBox_turnedC]
      rfl
    · exact i.elim0
  exists_standsIn := DiagramPicture.exists_standsIn (existsUnique_turnedBox x)
    fun top => by cases top <;> rfl
  arc_eq := by
    rintro (r | i) _ _ h -
    · obtain ⟨c, k, hc, -⟩ := DiagramPicture.exists_leg_of_standsIn h
      exact (List.not_mem_nil (List.mem_of_getElem? hc)).elim
    · exact i.elim0
  arc_eq_up := by
    rintro (r | i) _ _ h -
    · obtain ⟨c, k, hc, -⟩ := DiagramPicture.exists_leg_of_standsIn h
      exact (List.not_mem_nil (List.mem_of_getElem? hc)).elim
    · exact i.elim0
  turn_eq a i hi := by
    obtain ⟨t₀, ht₀, h, h'⟩ := exists_turn
    obtain rfl := eq_turnedA x a
    obtain rfl := eq_of_standsIn_turned x hi
    have hI : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1, by linarith [ht₀.2]⟩
    refine ⟨(bif · then unitInterval.symm ⟨t₀, hI⟩ else ⟨t₀, hI⟩),
      Subtype.coe_lt_coe.1 (by simp; linarith [ht₀.2]), fun t _ =>
      ⟨fun z => turnedArc (1 / 2, t, z), fun z _ => rfl, fun e he =>
        ⟨7 * Real.pi / 4 - 3 * Real.pi / 2 * turnTime (1 / 2) t, funext fun z => ?_⟩, fun ht =>
        ⟨4 / 7 * (turnPlace (1 / 2) t + 3 / 8), ?_, 3 * (turnTime (1 / 2) t - 1), ?_, ?_,
          funext fun z => ?_⟩⟩⟩
    · rw [turnedArc, drawnPoint_nil, turnPlace_half]
      cases e
      · rw [Real.smoothTransition.zero_of_nonpos]
        · simp
        · have := (uIcc_of_le ht₀.1 ▸ he : t ∈ Icc 0 t₀).2
          linarith [ht₀.2]
      · rw [Real.smoothTransition.one_of_one_le]
        · simp
        · have := (uIcc_of_ge (show 1 - t₀ ≤ 1 by linarith [ht₀.1]) ▸ he : t ∈ Icc (1 - t₀) 1).1
          linarith [ht₀.2]
    · have h₀ := Real.smoothTransition.nonneg (3 * t - 1)
      have h₁ := Real.smoothTransition.le_one (3 * t - 1)
      rw [turnPlace_half]
      constructor <;> linarith
    · have := turnTime_lt_of_lt (s := 1 / 2) (by norm_num) t
      exact ⟨by linarith [h' t ht], by linarith⟩
    · rintro (_ | _) rfl
      · change 3 * (turnTime (1 / 2) t - 1) = 0
        rw [h, sub_self, mul_zero]
      · change 3 * (turnTime (1 / 2) (1 - t₀) - 1) = 0
        rw [turnTime_one_sub, h, sub_self, mul_zero]
    · have := turnTime_lt_of_lt (s := 1 / 2) (by norm_num) t
      rw [drawnBox_turned x φ, pageBox_turnedA x φ _ _ (by linarith), turnedArc]
      congr 1
      · congr 2
        ring
      · ring
  strand_mem i := by
    obtain ⟨t, ht, hi, h⟩ := exists_turnTime i
    refine .inr (mem_iUnion.2 ⟨(0 : Fin 1), (1 / 2, t, 0), ⟨rfl, ht, rfl⟩,
      congrArg spaceSphere ?_⟩)
    rw [turnedArc, hi, h]
    congr 1
    · simp
    · ring
  link_eq c := c.elim0
  label := ![(1, .inl (turnedR x), true), (1, .inl (turnedR x), false)]
  row_eq := by
    simp [turnedPage, pageLabels, labels_turnedC, labels_turnedA, turnedRow]
  wordRow_eq := by
    simp [turnedPage, pageLabels, labels_turnedC, labels_turnedA, turnedRow, wordRow]
  meridian i := by
    refine ⟨.refl x, fun s => ⟨slotLoop_notMem_turnedLoop i.2 s, rfl⟩, ?_⟩
    have hd : ∀ γ r, (turnedPresentation x).degree φ (turnedTracks x) γ (.inl r) = 1 :=
      fun _ r => elem_constantGraph (Γ := turnedLoop) _ _ x _ φ _
    rw [mk_refl_eq_one]
    fin_cases i <;> simp [strandDegree, signedDegree, hd]
  linkTrack_eq i := i.elim0
  track_eq c := by
    rw [eq_turnedC x c]
    simp only [drawnBox_turned x φ, pageBox_turnedC]
    refine ⟨(.refl x : Path x x), fun s => ⟨turnedLoop_above ?_, rfl⟩,
      congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))⟩
    · rw [turnedCoupon_apply_two]
      linarith [s.2.2]
    · refine Eq.trans ?_ (Path.trans_apply _ _ s).symm
      split_ifs <;> rfl

end FurtherTheory.GraphHQFT

end
