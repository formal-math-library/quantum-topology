/-
Chains of segments in a disc as systems of arcs.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Chains
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Radial
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiCycle

/-!
# Chains in a disc

Chains of segments without common segments that run across a disc from rim to rim are a system
of arcs whose multiple points are the crossings between their segments.

## Main definitions and results

* `FloerLinks.MovePlacement.IsChainSystem`: such chains.
* `FloerLinks.MovePlacement.IsChainSystem.crossingTimes`: the times of their crossings.
* `FloerLinks.MovePlacement.IsChainSystem.isArcs`: they are a system of arcs.
* `FloerLinks.MovePlacement.IsChainSystem.isLeftTurn_iff`: left turns are positive crossings.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

/-- A point inside a segment between two different points of a closed disc is inside the disc. -/
theorem norm_lt_of_lineMap {c p q : ℝ × ℝ} {r s : ℝ} (hp : ‖planeVector c p‖ ≤ r)
    (hq : ‖planeVector c q‖ ≤ r) (hpq : p ≠ q) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ‖planeVector c (AffineMap.lineMap p q s)‖ < r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hp
  refine (sq_lt_sq₀ (norm_nonneg _) hr).1 ?_
  have hp' := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hq' := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have e : ‖planeVector c (AffineMap.lineMap p q s)‖ ^ 2 = (1 - s) * ‖planeVector c p‖ ^ 2 +
      s * ‖planeVector c q‖ ^ 2 - s * (1 - s) * dot2 (q - p) (q - p) := by
    rw [← dot2_self, ← dot2_self, ← dot2_self]
    simp [dot2, AffineMap.lineMap_apply_module]
    ring
  rw [e]
  linarith [mul_le_mul_of_nonneg_left hp' (sub_nonneg.2 hs.2.le),
    mul_le_mul_of_nonneg_left hq' hs.1.le,
    mul_pos (mul_pos hs.1 (sub_pos.2 hs.2)) (dot2_pos hpq)]

/-- Two segments that cross have one common point, at one pair of parameters. -/
theorem param_eq_of_det {a b p q : ℝ × ℝ} (h : det2 (b - a) (q - p) ≠ 0) {s t s' t' : ℝ}
    (he : AffineMap.lineMap a b s = AffineMap.lineMap p q t)
    (he' : AffineMap.lineMap a b s' = AffineMap.lineMap p q t') : s = s' ∧ t = t' := by
  simp [AffineMap.lineMap_apply_module', Prod.ext_iff] at he he'
  simp only [det2, Prod.fst_sub, Prod.snd_sub] at h
  obtain ⟨e₁, e₂⟩ := he
  obtain ⟨f₁, f₂⟩ := he'
  constructor
  · refine mul_right_cancel₀ h ?_
    linear_combination (q.2 - p.2) * (e₁ - f₁) - (q.1 - p.1) * (e₂ - f₂)
  · refine mul_right_cancel₀ h ?_
    linear_combination (b.2 - a.2) * (e₁ - f₁) - (b.1 - a.1) * (e₂ - f₂)

variable {D : DrawnDiagram}

/-- The parameters at which the two segments of a crossing meet are inside both. -/
theorem param_mem_Ioo (x : Fin D.numCrossings) {s t : ℝ}
    (he : AffineMap.lineMap (D.tail (D.overEdge x)) (D.head (D.overEdge x)) s =
      AffineMap.lineMap (D.tail (D.underEdge x)) (D.head (D.underEdge x)) t) :
    s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hd, p, hp, hp'⟩ := D.crosses x
  rw [openSegment_eq_image_lineMap] at hp hp'
  obtain ⟨s', hs', rfl⟩ := hp
  obtain ⟨t', ht', e⟩ := hp'
  obtain ⟨rfl, rfl⟩ := param_eq_of_det hd he e.symm
  exact ⟨hs', ht'⟩

/-- The point of parameter `τ` on a segment of a diagram. -/
def edgePoint (D : DrawnDiagram) (e : Fin D.numEdges) (τ : ℝ) : ℝ × ℝ :=
  AffineMap.lineMap (D.tail e) (D.head e) τ

/-- Chains without common segments that run from rim to rim of the disc of radius `r` about `c`,
their other vertices and their crossings inside. -/
structure IsChainSystem (D : DrawnDiagram) (c : ℝ × ℝ) (r : ℝ) {a : ℕ}
    (C : Fin a → EdgeChain D) : Prop where
  pos : 0 < r
  edge_inj : ∀ i j, ∀ k < (C i).length, ∀ l < (C j).length,
    (C i).edge k = (C j).edge l → i = j
  norm_ends : ∀ i, ‖planeVector c ((C i).vertex 0)‖ = r ∧
    ‖planeVector c ((C i).vertex (C i).length)‖ = r
  norm_inner : ∀ i, ∀ k, 0 < k → k < (C i).length → ‖planeVector c ((C i).vertex k)‖ < r
  ends_ne : ∀ i j, (C i).vertex (C i).length ≠ (C j).vertex 0
  norm_crossing : ∀ x : Fin D.numCrossings, ∀ i k s, k < (C i).length →
    s ∈ Icc ((C i).lo k) ((C i).hi k) → (C i).edge k = D.overEdge x →
    ∀ j l t, l < (C j).length → t ∈ Icc ((C j).lo l) ((C j).hi l) →
      (C j).edge l = D.underEdge x →
      edgePoint D (D.overEdge x) s = edgePoint D (D.underEdge x) t →
      ‖planeVector c (edgePoint D (D.overEdge x) s)‖ < r

namespace IsChainSystem

/-- The segment `(C p.1).edge p.2` is run through at a parameter. -/
def Runs {a : ℕ} (C : Fin a → EdgeChain D) (i : Fin a) (k : ℕ) (τ : ℝ) : Prop :=
  k < (C i).length ∧ τ ∈ Icc ((C i).lo k) ((C i).hi k)

/-- The times of the crossings between segments of the chains, over first. -/
def crossingTimes {a : ℕ} (C : Fin a → EdgeChain D) : Set ((Fin a × ℝ) × Fin a × ℝ) :=
  {p | ∃ (x : Fin D.numCrossings) (i : Fin a) (k : ℕ) (s : ℝ) (j : Fin a) (l : ℕ) (t : ℝ),
    Runs C i k s ∧ Runs C j l t ∧ (C i).edge k = D.overEdge x ∧
      (C j).edge l = D.underEdge x ∧ edgePoint D (D.overEdge x) s = edgePoint D (D.underEdge x) t ∧
      p = ((i, (C i).time k s), j, (C j).time l t)}

variable {c : ℝ × ℝ} {r : ℝ} {a : ℕ} {C : Fin a → EdgeChain D}

theorem path_runs {i : Fin a} {k : ℕ} {τ : ℝ} (h : Runs C i k τ) :
    (C i).path ((C i).time k τ) = edgePoint D ((C i).edge k) τ :=
  (C i).path_time h.1 h.2

variable (h : IsChainSystem D c r C)
include h

theorem vertex_norm_le (i : Fin a) {k : ℕ} (hk : k ≤ (C i).length) :
    ‖planeVector c ((C i).vertex k)‖ ≤ r := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact (h.norm_ends i).1.le
  · rcases eq_or_lt_of_le hk with rfl | hlt
    · exact (h.norm_ends i).2.le
    · exact (h.norm_inner i k h0 hlt).le

theorem norm_lt_of_runs {i : Fin a} {k : ℕ} {τ : ℝ} (hr : Runs C i k τ)
    (h₀ : k = 0 → (C i).lo k < τ) (h₁ : k + 1 = (C i).length → τ < (C i).hi k) :
    ‖planeVector c (edgePoint D ((C i).edge k) τ)‖ < r := by
  obtain ⟨hk, hτ⟩ := hr
  obtain ⟨-, hlt, -⟩ := (C i).lo_lt_hi hk
  have hv : (C i).vertex k = edgePoint D ((C i).edge k) ((C i).lo k) := if_pos hk
  rcases eq_or_lt_of_le hτ.1 with e | e
  · rw [← e, ← hv]
    refine h.norm_inner i k (Nat.pos_of_ne_zero fun h' => ?_) hk
    exact (h₀ h').ne e
  rcases eq_or_lt_of_le hτ.2 with e' | e'
  · rw [e', edgePoint, ← (C i).vertex_succ hk]
    refine h.norm_inner i (k + 1) (Nat.succ_pos k) (lt_of_le_of_ne hk fun h' => ?_)
    exact (h₁ h').ne e'
  have hd := (sub_pos.2 hlt).ne'
  have heq : edgePoint D ((C i).edge k) τ = AffineMap.lineMap ((C i).vertex k)
      ((C i).vertex (k + 1)) ((τ - (C i).lo k) / ((C i).hi k - (C i).lo k)) := by
    rw [hv, (C i).vertex_succ hk]
    simp only [edgePoint, AffineMap.lineMap_apply_module']
    match_scalars <;> field_simp <;> ring
  rw [heq]
  refine norm_lt_of_lineMap (h.vertex_norm_le i hk.le) (h.vertex_norm_le i hk) ?_
    ⟨div_pos (sub_pos.2 e) (sub_pos.2 hlt), (div_lt_one (sub_pos.2 hlt)).2 (sub_lt_sub_right e' _)⟩
  rw [hv, (C i).vertex_succ hk]
  intro h'
  have := (AffineMap.lineMap_injective ℝ (D.tail_ne_head _)) h'
  exact hlt.ne this

/-- A time strictly inside is a point strictly inside, and the ends are on the rim. -/
theorem time_mem_Ioo_iff {i : Fin a} {k : ℕ} {τ : ℝ} (hr : Runs C i k τ)
    (hτ : ‖planeVector c (edgePoint D ((C i).edge k) τ)‖ < r) :
    (C i).time k τ ∈ Ioo (0 : ℝ) 1 ∧ (C i).lo k ≤ τ ∧ (k = 0 → (C i).lo k < τ) ∧
      (k + 1 = (C i).length → τ < (C i).hi k) := by
  obtain ⟨hk, hm⟩ := hr
  have h₀ : k = 0 → (C i).lo k < τ := by
    rintro rfl
    refine lt_of_le_of_ne hm.1 fun e => ?_
    rw [← e] at hτ
    exact hτ.ne (by simpa [EdgeChain.vertex, hk, edgePoint] using (h.norm_ends i).1)
  have h₁ : k + 1 = (C i).length → τ < (C i).hi k := fun e => by
    refine lt_of_le_of_ne hm.2 fun e' => ?_
    rw [e', edgePoint, ← (C i).vertex_succ hk, e] at hτ
    exact hτ.ne (h.norm_ends i).2
  exact ⟨(C i).time_mem_Ioo hk hm h₀ h₁, hm.1, h₀, h₁⟩

/-- Where a segment of the chains ends and one starts, the second follows the first on one
chain. -/
theorem time_eq_of_head_eq_tail {i j : Fin a} {k l : ℕ} (hk : Runs C i k 1) (hl : Runs C j l 0)
    (e : D.head ((C i).edge k) = D.tail ((C j).edge l)) :
    i = j ∧ (C i).time k 1 = (C j).time l 0 := by
  by_cases hlast : k + 1 < (C i).length
  · have he : (C i).edge (k + 1) = (C j).edge l :=
      D.tail_injective (((C i).next k hlast).trans e)
    obtain rfl := h.edge_inj i j _ hlast _ hl.1 he
    obtain rfl := (C i).edge_inj _ hlast _ hl.1 he
    exact ⟨rfl, ((C i).time_next hlast).1⟩
  exfalso
  have hk1 : k + 1 = (C i).length := le_antisymm hk.1 (not_lt.1 hlast)
  have hhi : (C i).hi k = 1 := le_antisymm ((C i).lo_lt_hi hk.1).2.2 hk.2.2
  have hlo : (C j).lo l = 0 := le_antisymm hl.2.1 ((C j).lo_lt_hi hl.1).1
  have hve : (C i).vertex (C i).length = D.head ((C i).edge k) := by
    rw [← hk1, (C i).vertex_succ hk.1, hhi, AffineMap.lineMap_apply_one]
  have hvl : (C j).vertex l = D.tail ((C j).edge l) := by
    rw [EdgeChain.vertex, if_pos hl.1, hlo, AffineMap.lineMap_apply_zero]
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · exact h.ends_ne i j (hve.trans (e.trans hvl.symm))
  · have := h.norm_inner j l hl0 hl.1
    rw [hvl, ← e, ← hve, (h.norm_ends i).2] at this
    exact lt_irrefl r this

/-- Near a crossing both chains are straight. -/
theorem isStraightAt {x : Fin D.numCrossings} {i j : Fin a} {k l : ℕ} {s t : ℝ}
    (hs : Runs C i k s) (ht : Runs C j l t) (hx : (C i).edge k = D.overEdge x)
    (hx' : (C j).edge l = D.underEdge x)
    (he : edgePoint D (D.overEdge x) s = edgePoint D (D.underEdge x) t) :
    IsStraightAt (fun i => (C i).path) ((i, (C i).time k s), j, (C j).time l t)
      ((((C i).hi k - (C i).lo k) * (C i).length) •
        (D.head (D.overEdge x) - D.tail (D.overEdge x)))
      ((((C j).hi l - (C j).lo l) * (C j).length) •
        (D.head (D.underEdge x) - D.tail (D.underEdge x))) := by
  have hn := h.norm_crossing x i k s hs.1 hs.2 hx j l t ht.1 ht.2 hx' he
  obtain ⟨hs01, ht01⟩ := param_mem_Ioo x he
  have room : ∀ {i : Fin a} {k : ℕ} {τ : ℝ}, Runs C i k τ → τ ∈ Ioo (0 : ℝ) 1 →
      ‖planeVector c (edgePoint D ((C i).edge k) τ)‖ < r →
      τ ∈ Ioo ((C i).lo k) ((C i).hi k) := by
    intro i k τ hr hτ hn
    obtain ⟨-, -, h₀, h₁⟩ := h.time_mem_Ioo_iff hr hn
    refine ⟨?_, ?_⟩
    · by_cases hk : k = 0
      · exact h₀ hk
      · rw [EdgeChain.lo, if_neg hk]; exact hτ.1
    · by_cases hk : k + 1 = (C i).length
      · exact h₁ hk
      · rw [EdgeChain.hi, if_neg hk]; exact hτ.2
  have hsr := room hs hs01 (by rwa [hx])
  have htr := room ht ht01 (by rwa [hx', ← he])
  set α := ((C i).hi k - (C i).lo k) * (C i).length with hα
  set β := ((C j).hi l - (C j).lo l) * (C j).length with hβ
  have hα0 : 0 < α := mul_pos (sub_pos.2 ((C i).lo_lt_hi hs.1).2.1)
    (Nat.cast_pos.2 (C i).length_pos)
  have hβ0 : 0 < β := mul_pos (sub_pos.2 ((C j).lo_lt_hi ht.1).2.1)
    (Nat.cast_pos.2 (C j).length_pos)
  refine ⟨min (min ((s - (C i).lo k) / α) (((C i).hi k - s) / α))
    (min ((t - (C j).lo l) / β) (((C j).hi l - t) / β)), ?_, fun u hu => ?_⟩
  · exact lt_min (lt_min (div_pos (sub_pos.2 hsr.1) hα0) (div_pos (sub_pos.2 hsr.2) hα0))
      (lt_min (div_pos (sub_pos.2 htr.1) hβ0) (div_pos (sub_pos.2 htr.2) hβ0))
  simp only [le_min_iff, le_div_iff₀ hα0, le_div_iff₀ hβ0] at hu
  obtain ⟨⟨hu₁, hu₂⟩, hu₃, hu₄⟩ := hu
  have key : ∀ {i : Fin a} {k : ℕ} {τ γ : ℝ}, Runs C i k τ →
      γ = ((C i).hi k - (C i).lo k) * (C i).length → 0 < γ →
      |u| * γ ≤ τ - (C i).lo k → |u| * γ ≤ (C i).hi k - τ →
      (C i).path ((C i).time k τ + u) = (C i).path ((C i).time k τ) +
        u • (γ • (D.head ((C i).edge k) - D.tail ((C i).edge k))) := by
    intro i k τ γ hr hγ hγ0 h₁ h₂
    have hu' : |u * γ| = |u| * γ := by rw [abs_mul, abs_of_pos hγ0]
    have hle := abs_le.1 hu'.le
    have hmem : Runs C i k (τ + u * γ) := ⟨hr.1, by constructor <;> linarith [hle.1, hle.2]⟩
    have htime : (C i).time k (τ + u * γ) = (C i).time k τ + u := by
      have hd := (sub_pos.2 ((C i).lo_lt_hi hr.1).2.1).ne'
      have hL : ((C i).length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (C i).length_pos.ne'
      rw [EdgeChain.time, EdgeChain.time, hγ]
      field_simp
      ring
    rw [← htime, path_runs hmem, path_runs hr]
    simp only [edgePoint, AffineMap.lineMap_apply_module']
    module
  exact ⟨(key hs hα hα0 hu₁ hu₂).trans (by rw [hx]),
    (key ht hβ hβ0 hu₃ hu₄).trans (by rw [hx'])⟩

/-- **Chains in a disc are a system of arcs.** -/
theorem isArcs : IsArcs c r (fun i => (C i).path) (crossingTimes C) where
  pos := h.pos
  continuousOn i := (continuous_polygonPath _ _).continuousOn
  norm_ends i := by simpa only [(C i).path_ends] using h.norm_ends i
  norm_lt i u hu := by
    obtain ⟨k, hk, τ, hτ, rfl⟩ := (C i).exists_time (Ioo_subset_Icc_self hu)
    rw [path_runs (C := C) ⟨hk, hτ⟩]
    refine h.norm_lt_of_runs ⟨hk, hτ⟩ (fun h0 => lt_of_le_of_ne hτ.1 fun e => ?_)
      fun h1 => lt_of_le_of_ne hτ.2 fun e => ?_
    · exact hu.1.ne' (by rw [← e, EdgeChain.time, sub_self, zero_div, h0]; simp)
    · exact hu.2.ne (by
        rw [e, EdgeChain.time, div_self (sub_pos.2 ((C i).lo_lt_hi hk).2.1).ne',
          div_eq_one_iff_eq (Nat.cast_ne_zero.2 (C i).length_pos.ne')]
        exact_mod_cast h1)
  meet i j u hu v hv he hne := by
    obtain ⟨k, hk, s, hs, rfl⟩ := (C i).exists_time hu
    obtain ⟨l, hl, t, ht, rfl⟩ := (C j).exists_time hv
    rw [path_runs (C := C) ⟨hk, hs⟩, path_runs (C := C) ⟨hl, ht⟩] at he
    by_cases hsame : (C i).edge k = (C j).edge l
    · obtain rfl := h.edge_inj i j _ hk _ hl hsame
      obtain rfl := (C i).edge_inj _ hk _ hl hsame
      obtain rfl := (AffineMap.lineMap_injective ℝ (D.tail_ne_head _)) he
      exact absurd rfl hne
    by_cases hc : ∃ x, (D.overEdge x = (C i).edge k ∧ D.underEdge x = (C j).edge l) ∨
        (D.overEdge x = (C j).edge l ∧ D.underEdge x = (C i).edge k)
    · obtain ⟨x, ⟨hx, hx'⟩ | ⟨hx, hx'⟩⟩ := hc
      · exact .inl ⟨x, i, k, s, j, l, t, ⟨hk, hs⟩, ⟨hl, ht⟩, hx.symm, hx'.symm,
          by rw [hx, hx']; exact he, rfl⟩
      · exact .inr ⟨x, j, l, t, i, k, s, ⟨hl, ht⟩, ⟨hk, hs⟩, hx.symm, hx'.symm,
          by rw [hx, hx']; exact he.symm, rfl⟩
    push Not at hc
    exfalso
    obtain ⟨_, _, hsmax⟩ := (C i).lo_lt_hi hk
    obtain ⟨_, _, htmax⟩ := (C j).lo_lt_hi hl
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨((C i).lo_lt_hi hk).1.trans hs.1, hs.2.trans hsmax⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨((C j).lo_lt_hi hl).1.trans ht.1, ht.2.trans htmax⟩
    have hmem := D.meet _ _ hsame
      (fun x => ⟨fun q => (hc x).1 q.1 q.2, fun q => (hc x).2 q.1 q.2⟩)
      (a := edgePoint D ((C i).edge k) s)
      ⟨segment_eq_image_lineMap ℝ (D.tail _) (D.head _) ▸ mem_image_of_mem _ hs01,
        he ▸ segment_eq_image_lineMap ℝ (D.tail _) (D.head _) ▸ mem_image_of_mem _ ht01⟩
    have hinj := AffineMap.lineMap_injective ℝ (D.tail_ne_head ((C i).edge k))
    have hinj' := AffineMap.lineMap_injective ℝ (D.tail_ne_head ((C j).edge l))
    obtain ⟨hmem₁, hmem₂⟩ := hmem
    rw [he] at hmem₂
    rcases hmem₁ with e₁ | e₁ <;> rcases hmem₂ with e₂ | e₂
    · exact hsame (D.tail_injective (by rw [← e₁, he, ← e₂]))
    · obtain rfl : s = 0 := hinj (e₁.trans (AffineMap.lineMap_apply_zero _ _).symm)
      obtain rfl : t = 1 := hinj' (e₂.trans (AffineMap.lineMap_apply_one _ _).symm)
      obtain ⟨rfl, htime⟩ := h.time_eq_of_head_eq_tail ⟨hl, ht⟩ ⟨hk, hs⟩
        (by rw [← e₁, he]; exact e₂.symm)
      exact hne (by rw [htime])
    · obtain rfl : s = 1 := hinj (e₁.trans (AffineMap.lineMap_apply_one _ _).symm)
      obtain rfl : t = 0 := hinj' (e₂.trans (AffineMap.lineMap_apply_zero _ _).symm)
      obtain ⟨rfl, htime⟩ := h.time_eq_of_head_eq_tail ⟨hk, hs⟩ ⟨hl, ht⟩
        (by rw [← show _ = D.tail ((C j).edge l) from e₂, ← he]; exact e₁.symm)
      exact hne (by rw [htime])
    · exact hsame (D.head_injective (by
        rw [← show _ = D.head ((C i).edge k) from e₁, he]; exact e₂))
  mem := by
    rintro p ⟨x, i, k, s, j, l, t, hs, ht, hx, hx', he, rfl⟩
    have hn := h.norm_crossing x i k s hs.1 hs.2 hx j l t ht.1 ht.2 hx' he
    have hn₁ : ‖planeVector c (edgePoint D ((C i).edge k) s)‖ < r := by rwa [hx]
    have hn₂ : ‖planeVector c (edgePoint D ((C j).edge l) t)‖ < r := by rwa [hx', ← he]
    refine ⟨(h.time_mem_Ioo_iff hs hn₁).1, (h.time_mem_Ioo_iff ht hn₂).1, fun e => ?_, ?_⟩
    · obtain ⟨rfl, hT⟩ := Prod.mk.inj e
      have he2 : edgePoint D ((C i).edge k) s = edgePoint D ((C i).edge l) t := by
        rw [hx, hx']; exact he
      obtain ⟨hs01, ht01⟩ := param_mem_Ioo x he
      have hkl : k ≠ l := fun q => by
        subst q
        exact absurd (D.crossing_injective (a₁ := .inl x) (a₂ := .inr x) (hx.symm.trans hx'))
          Sum.inl_ne_inr
      -- one time lies on two segments only at their common end
      have key : ∀ {k l : ℕ} {s t : ℝ}, Runs C i k s → Runs C i l t → k < l →
          (C i).time k s = (C i).time l t → s ∈ Ioo (0 : ℝ) 1 → False := by
        intro k l s t hk hl hlt hT hs01
        obtain ⟨hn, hhi, -⟩ := (C i).time_next (j := k) (by have := hl.1; omega)
        have h1 : (C i).time k s < (C i).time k 1 := (C i).time_lt hk.1 hs01.2
        have h2 : (C i).time k 1 ≤ (C i).time l t := by
          rw [hn]
          have hL : (0 : ℝ) < (C i).length := Nat.cast_pos.2 (C i).length_pos
          have hd := sub_pos.2 ((C i).lo_lt_hi hl.1).2.1
          have : ((k + 1 : ℕ) : ℝ) ≤ l := Nat.cast_le.2 hlt
          unfold EdgeChain.time
          refine div_le_div_of_nonneg_right ?_ hL.le
          rw [show (C i).lo (k + 1) = 0 from if_neg (Nat.succ_ne_zero k), sub_zero, zero_div]
          exact add_le_add this (div_nonneg (sub_nonneg.2 hl.2.1) hd.le)
        exact h1.not_ge (h2.trans_eq hT.symm)
      rcases lt_or_gt_of_ne hkl with hlt | hlt
      · exact key hs ht hlt hT hs01
      · exact key ht hs hlt hT.symm ht01
    · rw [path_runs hs, path_runs ht, hx, hx']
      exact he
  cross := by
    rintro p ⟨x, i, k, s, j, l, t, hs, ht, hx, hx', he, rfl⟩
    refine ⟨_, _, h.isStraightAt hs ht hx hx' he, ?_⟩
    have := (D.crosses x).1
    simp only [det2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    simp only [det2] at this
    intro h0
    have hsi := (mul_pos (sub_pos.2 ((C i).lo_lt_hi hs.1).2.1) (Nat.cast_pos (α := ℝ).2
      (C i).length_pos)).ne'
    have hti := (mul_pos (sub_pos.2 ((C j).lo_lt_hi ht.1).2.1) (Nat.cast_pos (α := ℝ).2
      (C j).length_pos)).ne'
    refine this (mul_left_cancel₀ (mul_ne_zero hsi hti) ?_)
    linear_combination h0

/-- A crossing of two segments of the chains is a left turn exactly if it is positive. -/
theorem isLeftTurn_iff {x : Fin D.numCrossings} {i j : Fin a} {k l : ℕ} {s t : ℝ}
    (hs : Runs C i k s) (ht : Runs C j l t) (hx : (C i).edge k = D.overEdge x)
    (hx' : (C j).edge l = D.underEdge x)
    (he : edgePoint D (D.overEdge x) s = edgePoint D (D.underEdge x) t) :
    IsLeftTurn (fun i => (C i).path) ((i, (C i).time k s), j, (C j).time l t) ↔
      D.IsPositive x := by
  have hst := h.isStraightAt hs ht hx hx' he
  set α := ((C i).hi k - (C i).lo k) * (C i).length with hα
  set β := ((C j).hi l - (C j).lo l) * (C j).length with hβ
  have hα0 : 0 < α := mul_pos (sub_pos.2 ((C i).lo_lt_hi hs.1).2.1)
    (Nat.cast_pos.2 (C i).length_pos)
  have hβ0 : 0 < β := mul_pos (sub_pos.2 ((C j).lo_lt_hi ht.1).2.1)
    (Nat.cast_pos.2 (C j).length_pos)
  have hdet : ∀ v w : ℝ × ℝ, det2 (α • v) (β • w) = α * β * det2 v w := fun v w => by
    simp [det2]; ring
  refine ⟨?_, fun hp => ⟨_, _, hst, ?_⟩⟩
  · rintro ⟨v, w, hvw, hpos⟩
    obtain ⟨δ, hδ, hu⟩ := hst
    obtain ⟨δ', hδ', hu'⟩ := hvw
    have hm : 0 < min δ δ' := lt_min hδ hδ'
    obtain ⟨e₁, e₂⟩ := hu (min δ δ') (by rw [abs_of_pos hm]; exact min_le_left _ _)
    obtain ⟨f₁, f₂⟩ := hu' (min δ δ') (by rw [abs_of_pos hm]; exact min_le_right _ _)
    rw [← smul_right_injective _ hm.ne' (add_left_cancel (e₁.symm.trans f₁)),
      ← smul_right_injective _ hm.ne' (add_left_cancel (e₂.symm.trans f₂)), hdet] at hpos
    exact (mul_pos_iff_of_pos_left (mul_pos hα0 hβ0)).1 hpos
  · rw [hdet]
    exact mul_pos (mul_pos hα0 hβ0) hp

end IsChainSystem

end FloerLinks.MovePlacement

end
