/-
The forms of two corresponding cells of bent surfaces are comparable.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Feet
import Canon.Lemmas.Kleinian.Gluing.Pairing.Distortion
import Canon.Lemmas.Hyperbolic.Reflection.PlaneGrowth

/-!
# Comparable cells

The two Lorentz forms pulled back to the weights of a cell are comparable on the nonnegative
weights when the vertices are independent future vectors and at most one is null, the same on both
surfaces and with product minus one with the others.

## Main definitions and results

* `Kleinian.Gluing.Pairing.weights`: weights on a cell as weights on all vertices.
* `Kleinian.Gluing.Pairing.cellForm`: minus the Lorentz form in weights.
* `Kleinian.Gluing.Pairing.exists_comparable_cell`: cells are comparable.
-/

open Set Filter Topology
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι V : Type*}

/-- A comparison passes back along a linear map carrying one cone into the other. -/
theorem Comparable.comp {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E']
    [Module ℝ E'] {L : ℝ} {B B' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E} (h : Comparable L B B' K)
    (g : E' →ₗ[ℝ] E) {K' : Set E'} (hg : MapsTo g K' K) :
    Comparable L (B.compl₁₂ g g) (B'.compl₁₂ g g) K' where
  one_le := h.one_le
  nonneg _ hx _ hy := h.nonneg _ (hg hx) _ (hg hy)
  nonneg' _ hx _ hy := h.nonneg' _ (hg hx) _ (hg hy)
  gram_nonneg _ hx _ hy := h.gram_nonneg _ (hg hx) _ (hg hy)
  gram_nonneg' _ hx _ hy := h.gram_nonneg' _ (hg hx) _ (hg hy)
  le _ hx _ hy := h.le _ (hg hx) _ (hg hy)
  ge _ hx _ hy := h.ge _ (hg hx) _ (hg hy)
  gram_le _ hx _ hy := h.gram_le _ (hg hx) _ (hg hy)
  gram_ge _ hx _ hy := h.gram_ge _ (hg hx) _ (hg hy)

/-- A comparison only sees the values of the forms on the cone. -/
theorem Comparable.congr {E : Type*} [AddCommGroup E] [Module ℝ E] {L : ℝ}
    {B B' C C' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E} (h : Comparable L B B' K)
    (hB : ∀ x ∈ K, ∀ y ∈ K, C x y = B x y) (hB' : ∀ x ∈ K, ∀ y ∈ K, C' x y = B' x y) :
    Comparable L C C' K where
  one_le := h.one_le
  nonneg x hx y hy := by rw [hB x hx y hy]; exact h.nonneg x hx y hy
  nonneg' x hx y hy := by rw [hB' x hx y hy]; exact h.nonneg' x hx y hy
  gram_nonneg x hx y hy := by
    rw [gram, hB x hx y hy, hB x hx x hx, hB y hy y hy]; exact h.gram_nonneg x hx y hy
  gram_nonneg' x hx y hy := by
    rw [gram, hB' x hx y hy, hB' x hx x hx, hB' y hy y hy]; exact h.gram_nonneg' x hx y hy
  le x hx y hy := by rw [hB x hx y hy, hB' x hx y hy]; exact h.le x hx y hy
  ge x hx y hy := by rw [hB x hx y hy, hB' x hx y hy]; exact h.ge x hx y hy
  gram_le x hx y hy := by
    simp only [gram, hB x hx y hy, hB x hx x hx, hB y hy y hy, hB' x hx y hy, hB' x hx x hx,
      hB' y hy y hy]
    exact h.gram_le x hx y hy
  gram_ge x hx y hy := by
    simp only [gram, hB x hx y hy, hB x hx x hx, hB y hy y hy, hB' x hx y hy, hB' x hx x hx,
      hB' y hy y hy]
    exact h.gram_ge x hx y hy

/-- A larger factor also compares. -/
theorem Comparable.mono {E : Type*} [AddCommGroup E] [Module ℝ E] {L L' : ℝ}
    {B B' : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {K : Set E} (h : Comparable L B B' K) (hL : L ≤ L') :
    Comparable L' B B' K where
  one_le := h.one_le.trans hL
  nonneg := h.nonneg
  nonneg' := h.nonneg'
  gram_nonneg := h.gram_nonneg
  gram_nonneg' := h.gram_nonneg'
  le x hx y hy := (h.le x hx y hy).trans (mul_le_mul_of_nonneg_right hL (h.nonneg x hx y hy))
  ge x hx y hy := (h.ge x hx y hy).trans (mul_le_mul_of_nonneg_right hL (h.nonneg' x hx y hy))
  gram_le x hx y hy :=
    (h.gram_le x hx y hy).trans (mul_le_mul_of_nonneg_right hL (h.gram_nonneg x hx y hy))
  gram_ge x hx y hy :=
    (h.gram_ge x hx y hy).trans (mul_le_mul_of_nonneg_right hL (h.gram_nonneg' x hx y hy))

/-- Future causal vectors, one of them timelike, have negative product. -/
theorem lorentz_neg_of_future {x y : Fin 4 → ℝ} (hx : lorentz x x < 0) (hx0 : 0 < x 0)
    (hy : lorentz y y ≤ 0) (hy0 : 0 < y 0) : lorentz x y < 0 := by
  refine (lorentz_nonpos_of_future hx.le hx0.le hy hy0.le).lt_of_ne fun h => ?_
  have e := eq_smul_of_lorentz_eq_zero hx.le hx0 hy h
  rw [e, map_smul, smul_eq_mul, mul_eq_zero] at h
  exact h.elim (div_pos hy0 hx0).ne' hx.ne

/-- The Gram determinant of a timelike vector and one off its line is positive. -/
theorem lorentz_mul_self_lt_sq {x z : Fin 4 → ℝ} (hx : lorentz x x < 0) (hx0 : 0 < x 0)
    (hz : ∀ t : ℝ, z ≠ t • x) : lorentz x x * lorentz z z < lorentz x z ^ 2 := by
  set r := lorentz x z / lorentz x x with hr
  have hrx : r * lorentz x x = lorentz x z := div_mul_cancel₀ _ hx.ne
  set w := z - r • x with hw
  have hxw : lorentz x w = 0 := by
    rw [hw, map_sub, map_smul, smul_eq_mul, hrx, sub_self]
  have hww : 0 < lorentz w w := by
    by_contra hle
    have e := eq_smul_of_lorentz_eq_zero hx.le hx0 (not_lt.1 hle) hxw
    exact hz (w 0 / x 0 + r) (by rw [add_smul, ← e, hw, sub_add_cancel])
  have e : lorentz w w = lorentz z z - r * lorentz x z := by
    simp only [hw, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      lorentz_comm z x]
    linear_combination r * hrx
  rw [e] at hww
  have h2 : lorentz x x * (r * lorentz x z) = lorentz x z ^ 2 := by
    linear_combination lorentz x z * hrx
  have h3 := mul_neg_of_neg_of_pos hx hww
  linarith

/-- Weights on a cell as weights on all vertices. -/
def weights (s : Finset V) : (s → ℝ) →ₗ[ℝ] (V →₀ ℝ) :=
  Fintype.linearCombination ℝ fun v : s => Finsupp.single (v : V) 1

/-- Minus the Lorentz form in the weights of a complex. -/
def cellForm (pos : V → Fin 4 → ℝ) : (V →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ) →ₗ[ℝ] ℝ :=
  (-lorentz).compl₁₂ (point pos) (point pos)

/-- The form in the vectors. -/
theorem cellForm_apply (pos : V → Fin 4 → ℝ) (c d : V →₀ ℝ) :
    cellForm pos c d = -lorentz (point pos c) (point pos d) := rfl

/-- A weight of a cell at one of its vertices. -/
theorem weights_apply_coe (s : Finset V) (k : s → ℝ) (v : s) : weights s k v = k v := by
  classical
  simp only [weights, Fintype.linearCombination_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single v (fun w _ hw => by
    rw [Finsupp.single_eq_of_ne' (Subtype.coe_ne_coe.2 hw), mul_zero]) fun h =>
      (h (Finset.mem_univ v)).elim, Finsupp.single_eq_same, mul_one]

/-- The weights of a cell live on it. -/
theorem support_weights (s : Finset V) (k : s → ℝ) : (weights s k).support ⊆ s := by
  classical
  intro x hx
  by_contra hxs
  rw [Finsupp.mem_support_iff] at hx
  refine hx ?_
  simp only [weights, Fintype.linearCombination_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  exact Finset.sum_eq_zero fun w _ => by
    rw [Finsupp.single_eq_of_ne' fun e : (w : V) = x => hxs (e ▸ w.2), mul_zero]

/-- Weights supported on a cell come from it. -/
theorem weights_coe {s : Finset V} {c : V →₀ ℝ} (hc : c.support ⊆ s) :
    weights s (fun v => c v) = c := by
  ext x
  by_cases hx : x ∈ s
  · exact weights_apply_coe s _ ⟨x, hx⟩
  · rw [Finsupp.notMem_support_iff.1 fun h => hx (support_weights s _ h),
      Finsupp.notMem_support_iff.1 fun h => hx (hc h)]

/-- The vector of weights of a cell. -/
theorem point_weights (pos : V → Fin 4 → ℝ) (s : Finset V) (k : s → ℝ) :
    point pos (weights s k) = ∑ v : s, k v • pos v := by
  simp [weights, point, Fintype.linearCombination_apply, map_sum]

/-- Nonnegative weights of a cell are coordinates on it. -/
theorem weights_mem_coords {s c : Finset V} (hsc : s ⊆ c) {k : s → ℝ} (hk : ∀ v, 0 ≤ k v) :
    weights s k ∈ coords {c} := by
  refine ⟨fun x => ?_, c, rfl, (support_weights s k).trans hsc⟩
  by_cases hx : x ∈ s
  · exact (weights_apply_coe s k ⟨x, hx⟩).symm ▸ hk _
  · rw [Finsupp.notMem_support_iff.1 fun h => hx (support_weights s k h)]

/-- The weights of a cell of a complex are unique. -/
theorem IsComplex.eq_zero_of_point_weights {P : RightAngledWalls ι} {A : Set ι}
    {S : Set (Finset V)} {pos : V → Fin 4 → ℝ} (h : IsComplex P A S pos) {s c : Finset V}
    (hc : c ∈ S) (hsc : s ⊆ c) {k : s → ℝ} (hk : point pos (weights s k) = 0) : k = 0 := by
  have hsub : coords {c} ⊆ coords S := fun x ⟨hx, t, ht, hxt⟩ =>
    ⟨hx, c, hc, (mem_singleton_iff.1 ht) ▸ hxt⟩
  have hsplit : k = (fun v => max (k v) 0) - fun v => max (-k v) 0 := funext fun x => by
    simp [max_zero_sub_max_neg_zero_eq_self]
  rw [hsplit, map_sub, map_sub, sub_eq_zero] at hk
  have := h.injOn (hsub (weights_mem_coords hsc fun v => le_max_right _ _))
    (hsub (weights_mem_coords hsc fun v => le_max_right _ _)) hk
  funext v
  rw [hsplit, Pi.sub_apply, sub_eq_zero.2, Pi.zero_apply]
  simpa [weights_apply_coe] using DFunLike.congr_fun this (v : V)

/-- Nonnegative combinations of future causal vectors are causal, timelike if one of the vectors
with a positive weight is. -/
theorem lorentz_sum_smul_self {σ : Type*} [Fintype σ] {pos : σ → Fin 4 → ℝ}
    (hpos : ∀ v, 0 < pos v 0 ∧ lorentz (pos v) (pos v) ≤ 0) {k : σ → ℝ} (hk : ∀ v, 0 ≤ k v) :
    lorentz (∑ v, k v • pos v) (∑ v, k v • pos v) ≤ 0 ∧
      ((∃ v, 0 < k v ∧ lorentz (pos v) (pos v) < 0) →
        lorentz (∑ v, k v • pos v) (∑ v, k v • pos v) < 0 ∧ 0 < (∑ v, k v • pos v) 0) := by
  have hterm : ∀ v w, k v * (k w * lorentz (pos v) (pos w)) ≤ 0 := fun v w =>
    mul_nonpos_of_nonneg_of_nonpos (hk v) (mul_nonpos_of_nonneg_of_nonpos (hk w)
      (lorentz_nonpos_of_future (hpos v).2 (hpos v).1.le (hpos w).2 (hpos w).1.le))
  have e : lorentz (∑ v, k v • pos v) (∑ v, k v • pos v) =
      ∑ v, ∑ w, k v * (k w * lorentz (pos v) (pos w)) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
  refine ⟨e ▸ Finset.sum_nonpos fun v _ => Finset.sum_nonpos fun w _ => hterm v w, ?_⟩
  rintro ⟨v, hkv, hv⟩
  refine ⟨e ▸ Finset.sum_neg' (fun a _ => Finset.sum_nonpos fun b _ => hterm a b)
    ⟨v, Finset.mem_univ v, Finset.sum_neg' (fun b _ => hterm v b)
      ⟨v, Finset.mem_univ v, mul_neg_of_pos_of_neg hkv (mul_neg_of_pos_of_neg hkv hv)⟩⟩, ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_pos' (fun w _ => mul_nonneg (hk w) (hpos w).1.le)
    ⟨v, Finset.mem_univ v, mul_pos hkv (hpos v).1⟩

/-- **The forms of a cell with independent future vertices are comparable** if at most one vertex
is null, on both surfaces, with product minus one with the others. -/
theorem exists_comparable_cell {P P' : RightAngledWalls ι} {A : Set ι} {S : Set (Finset V)}
    {pos pos' : V → Fin 4 → ℝ} (h : IsMatched P P' A S pos pos') {c : Finset V} (hc : c ∈ S)
    (hpos : ∀ v ∈ c, 0 < pos v 0 ∧ lorentz (pos v) (pos v) ≤ 0)
    (hpos' : ∀ v ∈ c, 0 < pos' v 0 ∧ lorentz (pos' v) (pos' v) ≤ 0)
    (hnull : ∀ v ∈ c, lorentz (pos v) (pos v) = 0 ↔ lorentz (pos' v) (pos' v) = 0)
    (hone : ∀ v ∈ c, lorentz (pos v) (pos v) = 0 → ∀ w ∈ c, w ≠ v →
      lorentz (pos w) (pos w) ≠ 0 ∧ lorentz (pos v) (pos w) = -1 ∧
        lorentz (pos' v) (pos' w) = -1)
    (hne : ∃ v ∈ c, lorentz (pos v) (pos v) < 0) :
    ∃ L, Comparable L (cellForm pos) (cellForm pos') (coords {c}) := by
  classical
  set B := (cellForm pos).compl₁₂ (weights c) (weights c) with hB_def
  set B' := (cellForm pos').compl₁₂ (weights c) (weights c) with hB'_def
  suffices hsuff : ∃ L, Comparable L B B' {k | ∀ v, 0 ≤ k v} by
    obtain ⟨L, hL⟩ := hsuff
    let g : (V →₀ ℝ) →ₗ[ℝ] (c → ℝ) := LinearMap.pi fun v => Finsupp.lapply (v : V)
    have hg : ∀ x ∈ coords {c}, weights c (g x) = x := fun x ⟨_, t, ht, hxt⟩ =>
      weights_coe ((mem_singleton_iff.1 ht) ▸ hxt)
    exact ⟨L, (hL.comp g fun x hx v => hx.1 v).congr
      (fun x hx y hy => by simp [hB_def, hg x hx, hg y hy])
      fun x hx y hy => by simp [hB'_def, hg x hx, hg y hy]⟩
  have hBe : ∀ x y, B x y = -lorentz (∑ v : c, x v • pos v) (∑ v : c, y v • pos v) ∧
      B' x y = -lorentz (∑ v : c, x v • pos' v) (∑ v : c, y v • pos' v) := fun x y => by
    simp [hB_def, hB'_def, cellForm_apply, point_weights]
  have hsymm : ∀ x y, B x y = B y x := fun x y => by
    rw [(hBe x y).1, (hBe y x).1, lorentz_comm]
  have hsymm' : ∀ x y, B' x y = B' y x := fun x y => by
    rw [(hBe x y).2, (hBe y x).2, lorentz_comm]
  have hker : ∀ {Q : RightAngledWalls ι} {q : V → Fin 4 → ℝ}, IsComplex Q A S q →
      ∀ k : c → ℝ, ∑ v : c, k v • q v = 0 → k = 0 := fun hQ k hk =>
    hQ.eq_zero_of_point_weights hc Subset.rfl (by rw [point_weights]; exact hk)
  set N : Finset c := Finset.univ.filter fun v : c => lorentz (pos v) (pos v) = 0 with hN
  set T : Set (c → ℝ) := stdSimplex ℝ c ∩ {k | ∀ v ∈ N, k v = 0} with hT
  have hTc : IsCompact T := (isCompact_stdSimplex ℝ c).inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply v) continuous_const)
  have htl : ∀ a ∈ T, (lorentz (∑ v : c, a v • pos v) (∑ v : c, a v • pos v) < 0 ∧
      0 < (∑ v : c, a v • pos v) 0) ∧
      (lorentz (∑ v : c, a v • pos' v) (∑ v : c, a v • pos' v) < 0 ∧
        0 < (∑ v : c, a v • pos' v) 0) := fun a ha => by
    obtain ⟨v, hv⟩ : ∃ v, 0 < a v := by
      by_contra! hle
      have := Finset.sum_nonpos fun v (_ : v ∈ Finset.univ) => hle v
      rw [ha.1.2] at this
      linarith
    have hvn : lorentz (pos v) (pos v) ≠ 0 := fun hv0 => by
      rw [ha.2 v (by simp [hN, hv0])] at hv
      exact lt_irrefl _ hv
    exact ⟨(lorentz_sum_smul_self (fun w : c => hpos w w.2) ha.1.1).2
        ⟨v, hv, (hpos v v.2).2.lt_of_ne hvn⟩,
      (lorentz_sum_smul_self (fun w : c => hpos' w w.2) ha.1.1).2
        ⟨v, hv, (hpos' v v.2).2.lt_of_ne fun h0 => hvn ((hnull v v.2).2 h0)⟩⟩
  have hpp : ∀ a ∈ T, ∀ b ∈ T, 0 < B a b ∧ 0 < B' a b := fun a ha b hb => by
    rw [(hBe a b).1, (hBe a b).2, neg_pos, neg_pos]
    exact ⟨lorentz_neg_of_future (htl a ha).1.1 (htl a ha).1.2 (htl b hb).1.1.le (htl b hb).1.2,
      lorentz_neg_of_future (htl a ha).2.1 (htl a ha).2.2 (htl b hb).2.1.le (htl b hb).2.2⟩
  set W : Submodule ℝ (c → ℝ) := LinearMap.ker (∑ v : c, LinearMap.proj v) with hW_def
  have hW : ∀ a ∈ T, ∀ b ∈ T, b - a ∈ W := fun a ha b hb => by
    simp [hW_def, LinearMap.sum_apply, -Finset.univ_eq_attach, ha.1.2, hb.1.2]
  by_cases hN0 : ∀ v : c, lorentz (pos v) (pos v) ≠ 0
  · have hgram : ∀ a ∈ T, ∀ d ∈ W, d ≠ 0 → 0 < gram B a d ∧ 0 < gram B' a d := by
      intro a ha d hd hd0
      have hdW : ∑ v : c, d v = 0 := by
        simpa [hW_def, LinearMap.sum_apply, -Finset.univ_eq_attach] using hd
      have key : ∀ {Q : RightAngledWalls ι} {q : V → Fin 4 → ℝ}, IsComplex Q A S q →
          ∀ t : ℝ, ∑ v : c, d v • q v ≠ t • ∑ v : c, a v • q v := fun hQ t he => by
        have h0 := hker hQ (d - t • a) (by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
            Finset.sum_sub_distrib, ← Finset.smul_sum, he, sub_self])
        have hs : ∑ v : c, (d - t • a) v = 0 :=
          Finset.sum_eq_zero fun v _ => congrFun h0 v
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
          ← Finset.mul_sum, hdW, ha.1.2, zero_sub, neg_eq_zero, mul_one] at hs
        exact hd0 (by simpa [hs] using h0)
      simp only [gram, (hBe _ _).1, (hBe _ _).2, neg_sq, neg_mul_neg, sub_pos]
      exact ⟨lorentz_mul_self_lt_sq (htl a ha).1.1 (htl a ha).1.2 (key h.left),
        lorentz_mul_self_lt_sq (htl a ha).2.1 (htl a ha).2.2 (key h.right)⟩
    obtain ⟨L, hL⟩ := comparable_of_isCompact B B' hTc hW hpp hgram hsymm hsymm'
    refine ⟨L, (hL.comp LinearMap.id fun k (hk : ∀ v, 0 ≤ k v) => ?_).congr
      (fun x _ y _ => rfl) fun x _ y _ => rfl⟩
    by_cases hs : ∑ v : c, k v = 0
    · obtain ⟨v₀, hv₀c, -⟩ := hne
      refine ⟨0, le_rfl, Pi.single ⟨v₀, hv₀c⟩ 1, ⟨single_mem_stdSimplex ℝ _, fun v hv => ?_⟩,
        funext fun v => ?_⟩
      · exact absurd (Finset.mem_filter.1 hv).2 (hN0 v)
      · simpa using (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hk w).1 hs v (Finset.mem_univ v)
    · refine ⟨∑ v : c, k v, Finset.sum_nonneg fun w _ => hk w, (∑ v : c, k v)⁻¹ • k,
        ⟨⟨fun v => mul_nonneg (inv_nonneg.2 (Finset.sum_nonneg fun w _ => hk w)) (hk v), ?_⟩,
          fun v hv => absurd (Finset.mem_filter.1 hv).2 (hN0 v)⟩, ?_⟩
      · simp [← Finset.mul_sum, inv_mul_cancel₀ hs, -Finset.univ_eq_attach]
      · simp [smul_smul, mul_inv_cancel₀ hs, -Finset.univ_eq_attach]
  · push Not at hN0
    obtain ⟨v₀, hv₀⟩ := hN0
    have hN1 : ∀ v : c, v ∈ N ↔ v = v₀ := fun v => by
      refine ⟨fun hv => by_contra fun hvv => ?_, fun e => by simp [hN, e, hv₀]⟩
      exact (hone v₀ v₀.2 hv₀ v v.2 fun e => hvv (Subtype.ext e)).1 (Finset.mem_filter.1 hv).2
    have hsum₀ : ∀ (k : c → ℝ) (q : V → Fin 4 → ℝ),
        (∀ w ∈ c, w ≠ v₀ → lorentz (q v₀) (q w) = -1) → k v₀ = 0 →
        lorentz (q v₀) (∑ v : c, k v • q v) = -∑ v : c, k v := fun k q hq hk => by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [map_smul, smul_eq_mul]
      rcases eq_or_ne v v₀ with rfl | hv
      · rw [hk, zero_mul, neg_zero]
      · rw [hq v v.2 fun e => hv (Subtype.ext e), mul_neg_one]
    set e₀ : c → ℝ := Pi.single v₀ 1 with he₀
    have hsingle : ∀ q : V → Fin 4 → ℝ, ∑ v : c, e₀ v • q v = q v₀ := fun q => by
      rw [Finset.sum_eq_single v₀ (fun v _ hv => by simp [he₀, Pi.single_eq_of_ne hv])
        fun hh => (hh (Finset.mem_univ _)).elim, he₀, Pi.single_eq_same, one_smul]
    have hone₁ : ∀ w ∈ c, w ≠ v₀ → lorentz (pos v₀) (pos w) = -1 :=
      fun w hw hwv => (hone v₀ v₀.2 hv₀ w hw hwv).2.1
    have hone₂ : ∀ w ∈ c, w ≠ v₀ → lorentz (pos' v₀) (pos' w) = -1 :=
      fun w hw hwv => (hone v₀ v₀.2 hv₀ w hw hwv).2.2
    have hdef : ∀ d ∈ W, d v₀ = 0 → d ≠ 0 → 0 < -B d d ∧ 0 < -B' d d := by
      intro d hd hdv hd0
      have hdW : ∑ v : c, d v = 0 := by
        simpa [hW_def, LinearMap.sum_apply, -Finset.univ_eq_attach] using hd
      have key : ∀ {Q : RightAngledWalls ι} {q : V → Fin 4 → ℝ}, IsComplex Q A S q →
          (∀ w ∈ c, w ≠ v₀ → lorentz (q v₀) (q w) = -1) → 0 < q v₀ 0 →
          lorentz (q v₀) (q v₀) ≤ 0 →
          0 < lorentz (∑ v : c, d v • q v) (∑ v : c, d v • q v) := fun {Q q} hQ hq hq0 hqq => by
        by_contra hle
        have e := eq_smul_of_lorentz_eq_zero hqq hq0 (not_lt.1 hle)
          (by rw [hsum₀ d q hq hdv, hdW, neg_zero])
        set t := (∑ v : c, d v • q v) 0 / q v₀ 0
        have h0 := hker hQ (d - t • e₀) (by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, mul_smul,
            Finset.sum_sub_distrib, ← Finset.smul_sum, hsingle, e, sub_self])
        have ht : t = 0 := by simpa [he₀, hdv] using congrFun h0 v₀
        exact hd0 (by simpa [ht] using h0)
      simp only [(hBe _ _).1, (hBe _ _).2, neg_neg]
      exact ⟨key h.left hone₁ (hpos v₀ v₀.2).1 (hpos v₀ v₀.2).2,
        key h.right hone₂ (hpos' v₀ v₀.2).1 (hpos' v₀ v₀.2).2⟩
    set U : Set (c → ℝ) := ((W : Set (c → ℝ)) ∩ {d | d v₀ = 0}) ∩ Metric.sphere 0 1 with hU
    have hUc : IsCompact U := (isCompact_sphere 0 1).inter_left
      (W.closed_of_finiteDimensional.inter (isClosed_eq (continuous_apply v₀) continuous_const))
    obtain ⟨ε, hε, hεle⟩ := hUc.exists_forall_le'
      (f := fun d => min (-B d d) (-B' d d))
      (((continuous_form B).comp (continuous_id.prodMk continuous_id)).neg.min
        ((continuous_form B').comp (continuous_id.prodMk continuous_id)).neg).continuousOn
      (a := 0) fun d hd => lt_min_iff.2 (hdef d hd.1.1 hd.1.2 fun e => by
        simpa [e] using hd.2)
    have hneg : ∀ a ∈ T, ∀ b ∈ T, B (b - a) (b - a) ≤ -(ε * ‖b - a‖ ^ 2) ∧
        B' (b - a) (b - a) ≤ -(ε * ‖b - a‖ ^ 2) := by
      intro a ha b hb
      rcases eq_or_ne (b - a) 0 with h0 | h0
      · simp [h0]
      have hn : ‖b - a‖ ≠ 0 := norm_ne_zero_iff.2 h0
      obtain ⟨h₁, h₂⟩ := le_min_iff.1 (hεle (‖b - a‖⁻¹ • (b - a))
        ⟨⟨W.smul_mem _ (hW a ha b hb), by
          simp [ha.2 v₀ ((hN1 v₀).2 rfl), hb.2 v₀ ((hN1 v₀).2 rfl)]⟩,
          by simp [norm_smul, hn]⟩)
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_neg, ← sq] at h₁ h₂
      have hsq : 0 < ‖b - a‖ ^ 2 := by positivity
      constructor
      · have := mul_le_mul_of_nonneg_left h₁ hsq.le
        rw [← mul_assoc, inv_pow, mul_inv_cancel₀ hsq.ne', one_mul] at this
        linarith
      · have := mul_le_mul_of_nonneg_left h₂ hsq.le
        rw [← mul_assoc, inv_pow, mul_inv_cancel₀ hsq.ne', one_mul] at this
        linarith
    have hA : B e₀ e₀ = 0 ∧ B' e₀ e₀ = 0 := by
      simp only [(hBe _ _).1, (hBe _ _).2, hsingle, neg_eq_zero]
      exact ⟨hv₀, (hnull v₀ v₀.2).1 hv₀⟩
    have hAS : ∀ a ∈ T, B e₀ a = 1 ∧ B' e₀ a = 1 := fun a ha => by
      simp only [(hBe _ _).1, (hBe _ _).2, hsingle]
      rw [hsum₀ a pos hone₁ (ha.2 v₀ ((hN1 v₀).2 rfl)),
        hsum₀ a pos' hone₂ (ha.2 v₀ ((hN1 v₀).2 rfl)), ha.1.2]
      simp
    obtain ⟨L, hL⟩ := comparable_of_nullEdge B B' hTc hA hAS hpp hε hneg hsymm hsymm'
    refine ⟨L, (hL.comp LinearMap.id fun k (hk : ∀ v, 0 ≤ k v) => ?_).congr
      (fun x _ y _ => rfl) fun x _ y _ => rfl⟩
    set r := ∑ v : c, k v - k v₀ with hr
    have hrest : r = ∑ v ∈ Finset.univ.erase v₀, k v :=
      (sub_eq_iff_eq_add.2 (Finset.sum_erase_add _ _ (Finset.mem_univ v₀)).symm)
    have hr0 : 0 ≤ r := hrest ▸ Finset.sum_nonneg fun w _ => hk w
    rcases hr0.eq_or_lt with hr' | hr'
    · obtain ⟨w, hwc, hw⟩ := hne
      have hwv : (⟨w, hwc⟩ : c) ≠ v₀ := fun e => by
        rw [show w = v₀ from congrArg Subtype.val e, hv₀] at hw
        exact lt_irrefl _ hw
      refine ⟨k v₀, 0, hk v₀, le_rfl, Pi.single ⟨w, hwc⟩ 1,
        ⟨single_mem_stdSimplex ℝ _, fun v hv => ?_⟩, funext fun v => ?_⟩
      · rw [(hN1 v).1 hv, Pi.single_eq_of_ne hwv.symm]
      · rcases eq_or_ne v v₀ with rfl | hv
        · simp [he₀]
        · simpa [he₀, hv] using (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hk w).1
            (hrest ▸ hr'.symm) v (Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩)
    · refine ⟨k v₀, r, hk v₀, hr0, r⁻¹ • (k - k v₀ • e₀), ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩, ?_⟩
      · refine mul_nonneg (inv_nonneg.2 hr0) ?_
        rcases eq_or_ne v v₀ with rfl | hv
        · simp [he₀]
        · simpa [he₀, hv] using hk v
      · simp [← Finset.mul_sum, he₀, Finset.sum_sub_distrib, ← hr, inv_mul_cancel₀ hr'.ne',
          -Finset.univ_eq_attach]
      · simp [(hN1 v).1 hv, he₀]
      · simp [smul_smul, mul_inv_cancel₀ hr'.ne']

end Kleinian.Gluing.Pairing
