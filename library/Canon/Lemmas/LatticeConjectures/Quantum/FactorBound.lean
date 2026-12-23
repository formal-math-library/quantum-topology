import Canon.Lemmas.LatticeConjectures.Quantum.WeightedContraction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-!
# A bound for a matrix that factors through a contraction

A matrix whose entries come from those of a weighted contraction by cutting two equal junctions
at either end, between indices that are read injectively from states, is bounded by the product
of the weighted norms of the two cuts.

## Main results

* `LatticeConjectures.sum_normSq_mulVec_le_of_factor`
-/

open Matrix

namespace LatticeConjectures

/-- The Cauchy–Schwarz inequality with weights. -/
theorem normSq_sum_mul_le {J : Type*} [Fintype J] {g : J → ℝ} (hg : ∀ j, 0 < g j) (b z : J → ℂ) :
    Complex.normSq (∑ j, b j * z j) ≤
      (∑ j, Complex.normSq (b j) / g j) * ∑ j, g j * Complex.normSq (z j) := by
  simp only [Complex.normSq_eq_norm_sq]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖b j‖ / Real.sqrt (g j))
    (fun j => Real.sqrt (g j) * ‖z j‖)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (Real.sqrt_pos.2 (hg j)).ne'
    rw [norm_mul]
    field_simp
  · congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
    · rw [div_pow, Real.sq_sqrt (hg j).le]
    · rw [mul_pow, Real.sq_sqrt (hg j).le]

/-- A sum with at most one term has the squares of its terms as square. -/
theorem normSq_sum_ite {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p]
    (hp : ∀ i j, p i → p j → i = j) (z : ι → ℂ) :
    Complex.normSq (∑ i, if p i then z i else 0) =
      ∑ i, if p i then Complex.normSq (z i) else 0 := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    rw [Fintype.sum_eq_single i fun j hj => if_neg fun hpj => hj (hp j i hpj hi),
      Fintype.sum_eq_single i fun j hj => if_neg fun hpj => hj (hp j i hpj hi), if_pos hi,
      if_pos hi]
  · have h' : ∀ i, ¬p i := fun i hi => h ⟨i, hi⟩
    simp [h']

/-- A sum over at most one index of a non-negative number is at most that number. -/
theorem sum_ite_le_of_subsingleton {ι : Type*} [Fintype ι] {p : ι → Prop} [DecidablePred p]
    (hp : ∀ i j, p i → p j → i = j) {x : ℝ} (hx : 0 ≤ x) : (∑ i, if p i then x else 0) ≤ x := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    rw [Fintype.sum_eq_single i fun j hj => if_neg fun hpj => hj (hp j i hpj hi), if_pos hi]
  · have h' : ∀ i, ¬p i := fun i hi => h ⟨i, hi⟩
    simpa [h'] using hx

/-- A sum over fibres is a sum over the points, each in its own fibre. -/
theorem sum_sum_fibre {C R X : Type*} [Fintype C] [Fintype R] [Fintype X] [DecidableEq R]
    (r : C → R) (P : C → X → Prop) [∀ c, DecidablePred (P c)] (F : R → C → X → ℝ) :
    (∑ r₀, ∑ x, ∑ c, if r c = r₀ ∧ P c x then F r₀ c x else 0) =
      ∑ c, ∑ x, if P c x then F (r c) c x else 0 := by
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The weighted squares of the cuts of a vector by `a`, fibre by fibre, are at most `A` times
those of the vector. -/
theorem sum_normSq_cut_le {C R X J : Type*} [Fintype C] [Fintype R] [Fintype X]
    [Fintype J] [DecidableEq R] [DecidableEq J] {r : C → R} {Rel : C → X → Prop}
    [∀ c, DecidablePred (Rel c)] (hX : ∀ c x x', Rel c x → Rel c x' → x = x')
    (hC : ∀ c c' x, r c = r c' → Rel c x → Rel c' x → c = c')
    {g : J → ℝ} (hg : ∀ j, 0 < g j) {A : ℝ} {a : C → J → ℂ}
    (ha : ∀ c, ∑ j, g j * Complex.normSq (a c j) ≤ A) (v : C → ℂ) :
    (∑ r₀, ∑ z : X × J × J, g z.2.2 * Complex.normSq (if z.2.1 = z.2.2 then
        ∑ c, if r c = r₀ ∧ Rel c z.1 then v c * a c z.2.1 else 0 else 0)) ≤
      A * ∑ c, Complex.normSq (v c) := by
  calc _ = ∑ r₀, ∑ x, ∑ c, if r c = r₀ ∧ Rel c x then
        Complex.normSq (v c) * ∑ j, g j * Complex.normSq (a c j) else 0 := by
        refine Finset.sum_congr rfl fun r₀ _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type]
        calc _ = ∑ j, ∑ c, if r c = r₀ ∧ Rel c x then
              Complex.normSq (v c) * (g j * Complex.normSq (a c j)) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Fintype.sum_eq_single j fun j' hj' => by
                rw [if_neg (Ne.symm hj'), map_zero, mul_zero]]
              rw [if_pos rfl, normSq_sum_ite fun c₁ c₂ h₁ h₂ =>
                hC c₁ c₂ x (h₁.1.trans h₂.1.symm) h₁.2 h₂.2, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [mul_ite, mul_zero, map_mul, mul_left_comm]
          _ = _ := by
              rw [Finset.sum_comm]
              simp only [Finset.mul_sum, Finset.sum_ite_irrel, Finset.sum_const_zero]
    _ = ∑ c, ∑ x, if Rel c x then
        Complex.normSq (v c) * ∑ j, g j * Complex.normSq (a c j) else 0 :=
        sum_sum_fibre r Rel fun _ c _ => Complex.normSq (v c) * ∑ j, g j * Complex.normSq (a c j)
    _ ≤ ∑ c, Complex.normSq (v c) * A := Finset.sum_le_sum fun c _ =>
        (sum_ite_le_of_subsingleton (hX c) (mul_nonneg (Complex.normSq_nonneg _)
          (Finset.sum_nonneg fun j _ => mul_nonneg (hg j).le (Complex.normSq_nonneg _)))).trans
          (mul_le_mul_of_nonneg_left (ha c) (Complex.normSq_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- **A factored matrix is bounded.** The entries of `K` are those of the contraction `N` between
states of the two indices and pairs of equal junctions, cut by `a` and `b`, inside the fibres of
`r`. If an index has at most one state and is determined by it in its fibre, and the cuts have
weighted squares at most `A`, then `K` is bounded by `A`. -/
theorem sum_normSq_mulVec_le_of_factor {C R X J : Type*} [Fintype C] [Fintype R] [Fintype X]
    [Fintype J] [DecidableEq R] [DecidableEq J] {r : C → R} {Rel : C → X → Prop}
    [∀ c, DecidablePred (Rel c)] (hX : ∀ c x x', Rel c x → Rel c x' → x = x')
    (hC : ∀ c c' x, r c = r c' → Rel c x → Rel c' x → c = c')
    {g : J → ℝ} (hg : ∀ j, 0 < g j) {A : ℝ} (hA : 0 ≤ A) {a b : C → J → ℂ}
    (ha : ∀ c, ∑ j, g j * Complex.normSq (a c j) ≤ A)
    (hb : ∀ c, ∑ j, Complex.normSq (b c j) / g j ≤ A)
    {N : Matrix (X × J × J) (X × J × J) ℂ}
    (hN : IsWeightedContraction (fun z => g z.2.2) N) {K : Matrix C C ℂ}
    (hK : ∀ c' c, K c' c = if r c' = r c then
      ∑ x', ∑ x, if Rel c' x' ∧ Rel c x then
        ∑ j, ∑ j', a c j * b c' j' * N (x', (j', j')) (x, (j, j)) else 0
      else 0) (v : C → ℂ) :
    ∑ c, Complex.normSq ((K *ᵥ v) c) ≤ A ^ 2 * ∑ c, Complex.normSq (v c) := by
  classical
  obtain ⟨u, hu⟩ : ∃ u : R → X × J × J → ℂ, ∀ r₀ z, u r₀ z =
      if z.2.1 = z.2.2 then ∑ c, if r c = r₀ ∧ Rel c z.1 then v c * a c z.2.1 else 0 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  have happ : ∀ r₀ z', (N *ᵥ u r₀) z' =
      ∑ x, ∑ j, ∑ c, if r c = r₀ ∧ Rel c x then N z' (x, (j, j)) * (v c * a c j) else 0 := by
    intro r₀ z'
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, hu]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_eq_single j fun j' hj' => by rw [if_neg (Ne.symm hj'), mul_zero], if_pos rfl,
      Finset.mul_sum]
    simp only [mul_ite, mul_zero]
  have hKv : ∀ c', (K *ᵥ v) c' = ∑ x', if Rel c' x' then
      ∑ j', b c' j' * (N *ᵥ u (r c')) (x', (j', j')) else 0 := by
    intro c'
    calc (K *ᵥ v) c' = ∑ z : C × X × X × J × J,
          if r c' = r z.1 ∧ Rel c' z.2.1 ∧ Rel z.1 z.2.2.1 then
            a z.1 z.2.2.2.1 * b c' z.2.2.2.2 *
              N (z.2.1, (z.2.2.2.2, z.2.2.2.2)) (z.2.2.1, (z.2.2.2.1, z.2.2.2.1)) * v z.1
          else 0 := by
          simp only [mulVec, dotProduct, hK, ite_and, Finset.sum_mul, ite_mul, zero_mul,
            Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero]
      _ = ∑ z : X × J × X × J × C,
          if r c' = r z.2.2.2.2 ∧ Rel c' z.1 ∧ Rel z.2.2.2.2 z.2.2.1 then
            a z.2.2.2.2 z.2.2.2.1 * b c' z.2.1 *
              N (z.1, (z.2.1, z.2.1)) (z.2.2.1, (z.2.2.2.1, z.2.2.2.1)) * v z.2.2.2.2
          else 0 :=
        Fintype.sum_equiv
          ⟨fun z => (z.2.1, z.2.2.2.2, z.2.2.1, z.2.2.2.1, z.1),
            fun z => (z.2.2.2.2, z.1, z.2.2.1, z.2.2.2.1, z.2.1),
            fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
      _ = _ := by
          simp only [Fintype.sum_prod_type, happ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x' _ => ?_
          by_cases hx' : Rel c' x'
          · rw [if_pos hx']
            refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
            rw [mul_ite, mul_zero]
            refine if_congr ?_ (by ring) rfl
            rw [and_iff_right hx', eq_comm]
          · rw [if_neg hx']
            exact Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun x _ =>
              Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun c _ => if_neg fun h => hx' h.2.1
  have hout : ∀ c', Complex.normSq ((K *ᵥ v) c') ≤ A * ∑ x', if Rel c' x' then
      ∑ j', g j' * Complex.normSq ((N *ᵥ u (r c')) (x', (j', j'))) else 0 := by
    intro c'
    rw [hKv, normSq_sum_ite (hX c'), Finset.mul_sum]
    refine Finset.sum_le_sum fun x' _ => ?_
    rw [mul_ite, mul_zero]
    split_ifs
    · exact (normSq_sum_mul_le hg _ _).trans (mul_le_mul_of_nonneg_right (hb c')
        (Finset.sum_nonneg fun j _ => mul_nonneg (hg j).le (Complex.normSq_nonneg _)))
    · exact le_rfl
  have hmid : ∑ c', (∑ x', if Rel c' x' then
      ∑ j', g j' * Complex.normSq ((N *ᵥ u (r c')) (x', (j', j'))) else 0) ≤
      ∑ r₀, ∑ z, g z.2.2 * Complex.normSq (u r₀ z) := by
    calc _ = ∑ r₀, ∑ x', ∑ c', if r c' = r₀ ∧ Rel c' x' then
          ∑ j', g j' * Complex.normSq ((N *ᵥ u r₀) (x', (j', j'))) else 0 :=
          (sum_sum_fibre r Rel fun r₀ _ x' =>
            ∑ j', g j' * Complex.normSq ((N *ᵥ u r₀) (x', (j', j')))).symm
      _ ≤ ∑ r₀, ∑ z, g z.2.2 * Complex.normSq ((N *ᵥ u r₀) z) := by
          refine Finset.sum_le_sum fun r₀ _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun x' _ => ?_
          refine (sum_ite_le_of_subsingleton (fun c₁ c₂ h₁ h₂ => hC c₁ c₂ x'
            (h₁.1.trans h₂.1.symm) h₁.2 h₂.2) (Finset.sum_nonneg fun j _ =>
              mul_nonneg (hg j).le (Complex.normSq_nonneg _))).trans ?_
          rw [Fintype.sum_prod_type]
          exact Finset.sum_le_sum fun j _ => Finset.single_le_sum
            (f := fun j' => g j' * Complex.normSq ((N *ᵥ u r₀) (x', (j, j'))))
            (fun j' _ => mul_nonneg (hg j').le (Complex.normSq_nonneg _)) (Finset.mem_univ j)
      _ ≤ _ := Finset.sum_le_sum fun r₀ _ => hN (u r₀)
  have hin : ∑ r₀, ∑ z, g z.2.2 * Complex.normSq (u r₀ z) ≤ A * ∑ c, Complex.normSq (v c) := by
    simpa only [hu] using sum_normSq_cut_le hX hC hg ha v
  calc _ ≤ A * ∑ c', (∑ x', if Rel c' x' then
        ∑ j', g j' * Complex.normSq ((N *ᵥ u (r c')) (x', (j', j'))) else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun c' _ => hout c'
    _ ≤ A * (A * ∑ c, Complex.normSq (v c)) :=
        mul_le_mul_of_nonneg_left (hmid.trans hin) hA
    _ = _ := by ring

end LatticeConjectures
