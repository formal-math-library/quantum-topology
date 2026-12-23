import Canon.Lemmas.LanglandsStatement.MonodromicExt
import Canon.Lemmas.LanglandsStatement.WeylSymbol
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination

/-!
# Euler elements of the Weyl algebra

For weights `w i` the Euler element is `E = Σ w_i X_i ∂_i`. Its commutator is diagonal, the
generators `X_i`, `∂_i` having eigenvalues `w_i`, `-w_i`. If some weight is non-zero, right
multiplication by every `E - c` is injective: on symbols it is
`p ↦ p (q - c) + θ p` with `q = Σ w_i X_i ξ_i` and `θ = Σ w_i ξ_i ∂/∂ξ_i`, which raises the
total degree by two.

## Main results

* `Monodromic.Weyl.isEuler_euler`, `Monodromic.Weyl.eq_zero_of_mul_euler_sub_eq_zero`.
-/

noncomputable section

open MvPolynomial

universe u v

namespace Monodromic.Weyl

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] (w : ι → k)

/-- The Euler element with weights `w`. -/
def euler : WeylAlgebra k ι := ∑ i, w i • (WeylAlgebra.X i * WeylAlgebra.D i)

/-- A coordinate has eigenvalue its weight. -/
theorem euler_mul_X (j : ι) :
    euler w * WeylAlgebra.X j = WeylAlgebra.X j * euler w + w j • WeylAlgebra.X j := by
  classical
  have h : ∀ i, w i • (WeylAlgebra.X i * WeylAlgebra.D i) * WeylAlgebra.X j =
      WeylAlgebra.X j * (w i • (WeylAlgebra.X i * WeylAlgebra.D i)) +
        if i = j then w j • (WeylAlgebra.X j : WeylAlgebra k ι) else 0 := by
    intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl, smul_mul_assoc, mul_assoc, D_X_self, mul_add, mul_one, smul_add,
        mul_smul_comm]
    · rw [if_neg hij, add_zero, smul_mul_assoc, mul_assoc, D_X_of_ne hij, ← mul_assoc,
        (X_comm i j).eq, mul_assoc, mul_smul_comm]
  rw [euler, Finset.sum_mul, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j), Finset.mul_sum]

/-- A derivation has eigenvalue minus its weight. -/
theorem euler_mul_D (j : ι) :
    euler w * WeylAlgebra.D j = WeylAlgebra.D j * euler w + (-w j) • WeylAlgebra.D j := by
  classical
  have h : ∀ i, w i • (WeylAlgebra.X i * WeylAlgebra.D i) * WeylAlgebra.D j =
      WeylAlgebra.D j * (w i • (WeylAlgebra.X i * WeylAlgebra.D i)) +
        if i = j then (-w j) • (WeylAlgebra.D j : WeylAlgebra k ι) else 0 := by
    intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl, mul_smul_comm, ← mul_assoc, D_X_self, add_mul, one_mul, smul_add,
        smul_mul_assoc]
      module
    · rw [if_neg hij, add_zero, smul_mul_assoc, mul_assoc, (D_comm i j).eq, ← mul_assoc,
        ← D_X_of_ne hij.symm, mul_assoc, mul_smul_comm]
  rw [euler, Finset.sum_mul, Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j), Finset.mul_sum]

/-- The commutator with the Euler element is diagonal. -/
theorem isEuler_euler : IsEuler k (euler w) := by
  intro a
  induction a using induction_left with
  | one => exact AddSubmonoid.subset_closure ⟨0, by simp⟩
  | add _ _ ha hb => exact add_mem ha hb
  | smul c a ha =>
    induction ha using AddSubmonoid.closure_induction with
    | mem b hb =>
      obtain ⟨d, hd⟩ := hb
      exact AddSubmonoid.subset_closure ⟨d, by
        rw [mul_smul_comm, hd, smul_add, smul_mul_assoc, mul_smul_comm]⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add _ _ _ _ iha ihb => rw [smul_add]; exact add_mem iha ihb
  | X i a ha =>
    induction ha using AddSubmonoid.closure_induction with
    | mem b hb =>
      obtain ⟨d, hd⟩ := hb
      exact AddSubmonoid.subset_closure ⟨w i + d, by
        rw [← mul_assoc, euler_mul_X, add_mul, mul_assoc, hd, smul_mul_assoc, mul_add,
          ← mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, add_smul,
          add_comm (w i • (WeylAlgebra.X i * b)), add_assoc]⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ iha ihb => rw [mul_add]; exact add_mem iha ihb
  | D i a ha =>
    induction ha using AddSubmonoid.closure_induction with
    | mem b hb =>
      obtain ⟨d, hd⟩ := hb
      exact AddSubmonoid.subset_closure ⟨-w i + d, by
        rw [← mul_assoc, euler_mul_D, add_mul, mul_assoc, hd, smul_mul_assoc, mul_add,
          ← mul_assoc, ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, add_smul,
          add_comm ((-w i) • (WeylAlgebra.D i * b)), add_assoc]⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ iha ihb => rw [mul_add]; exact add_mem iha ihb

/-- The quadratic symbol of the Euler element. -/
def quadratic : MvPolynomial (ι ⊕ ι) k :=
  ∑ i, w i • (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i))

/-- The derivation `Σ w_i ξ_i ∂/∂ξ_i`. -/
def fibreEuler : Derivation k (MvPolynomial (ι ⊕ ι) k) (MvPolynomial (ι ⊕ ι) k) :=
  MvPolynomial.mkDerivation k (Sum.elim (fun _ => 0) fun i => w i • MvPolynomial.X (Sum.inr i))

/-- The symbol of the Euler element is quadratic. -/
theorem symbolAction_euler :
    WeylAlgebra.symbolAction k ι (euler w) 1 = quadratic w := by
  simp [euler, quadratic, action_X, action_D]

/-- The derivative of the quadratic symbol in a coordinate. -/
theorem pderiv_quadratic (i : ι) :
    pderiv (Sum.inl i) (quadratic w) = w i • MvPolynomial.X (Sum.inr i) := by
  classical
  rw [quadratic, map_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
  · simp [Derivation.map_smul, pderiv_X]
  · simp [Derivation.map_smul, pderiv_X, hj.symm]

omit [Fintype ι] in
/-- The fibre Euler derivation commutes with the derivatives in the coordinates. -/
theorem pderiv_fibreEuler (i : ι) (p : MvPolynomial (ι ⊕ ι) k) :
    pderiv (Sum.inl i) (fibreEuler w p) = fibreEuler w (pderiv (Sum.inl i) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    have e₁ : pderiv (Sum.inl i) (fibreEuler w (MvPolynomial.X x)) = 0 := by
      rcases x with j | j <;> simp [fibreEuler, Derivation.map_smul]
    have e₂ : fibreEuler w (pderiv (Sum.inl i) (MvPolynomial.X x)) = 0 := by
      rcases eq_or_ne x (Sum.inl i) with rfl | h
      · simp
      · simp [pderiv_X_of_ne h]
    simp only [Derivation.leibniz, map_add, smul_eq_mul, e₁, e₂, hp]
    ring

/-- Right multiplication by the Euler element, on symbols. -/
theorem symbolAction_quadratic (a : WeylAlgebra k ι) :
    WeylAlgebra.symbolAction k ι a (quadratic w) =
      WeylAlgebra.symbolAction k ι a 1 * quadratic w +
        fibreEuler w (WeylAlgebra.symbolAction k ι a 1) := by
  induction a using induction_left with
  | one => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_mul]; abel
  | smul c a ha =>
    simp only [map_smul, LinearMap.smul_apply, ha, smul_add, smul_mul_assoc, Derivation.map_smul]
  | X i a ha =>
    simp only [map_mul, Module.End.mul_apply, action_X, ha, Derivation.leibniz, smul_eq_mul,
      fibreEuler, mkDerivation_X, Sum.elim_inl, mul_zero, add_zero]
    ring
  | D i a ha =>
    simp only [map_mul, Module.End.mul_apply, action_D, ha, map_add, Derivation.leibniz,
      smul_eq_mul, pderiv_quadratic, pderiv_fibreEuler]
    rw [show fibreEuler w (MvPolynomial.X (Sum.inr i)) = w i • MvPolynomial.X (Sum.inr i) by
      simp [fibreEuler]]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring

omit [Fintype ι] in
/-- The fibre Euler derivation does not raise total degree. -/
theorem fibreEuler_totalDegree_le (p : MvPolynomial (ι ⊕ ι) k) :
    (fibreEuler w p).totalDegree ≤ p.totalDegree := by
  classical
  have key : ∀ (s : ι ⊕ ι →₀ ℕ) (a : k), fibreEuler w (monomial s a) =
      (∑ i ∈ s.support, (s i : k) * Sum.elim (fun _ : ι => (0 : k)) w i) • monomial s a := by
    intro s a
    · rw [fibreEuler, mkDerivation_monomial, Finsupp.sum, Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rcases x with j | j
      · simp
      · have h1 : 1 ≤ s (Sum.inr j) := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hx)
        rw [Sum.elim_inr, Sum.elim_inr, smul_eq_mul, mul_smul_comm,
          show MvPolynomial.X (Sum.inr j) =
            monomial (Finsupp.single (Sum.inr j) 1) (1 : k) from rfl,
          monomial_mul, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1), smul_monomial,
          smul_monomial, smul_monomial]
        congr 1
        simp
        ring
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [key]
  exact ((totalDegree_smul_le _ _).trans (totalDegree_monomial_le _ _)).trans (le_totalDegree hs)

/-- The quadratic symbol has degree two when a weight is non-zero. -/
theorem totalDegree_quadratic {i : ι} (hi : w i ≠ 0) :
    quadratic w ≠ 0 ∧ 2 ≤ (quadratic w).totalDegree := by
  classical
  have hc : coeff (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) (quadratic w) =
      w i := by
    rw [quadratic, coeff_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · simp [MvPolynomial.X, monomial_mul, smul_monomial]
    · simp only [MvPolynomial.X, monomial_mul, smul_monomial, coeff_monomial]
      rw [if_neg]
      intro h
      simpa [Finsupp.single_apply, hj] using DFunLike.congr_fun h (Sum.inl i)
  have hmem : Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1 ∈
      (quadratic w).support := mem_support_iff.2 (by rwa [hc])
  refine ⟨fun h => hi (by rw [← hc, h, coeff_zero]), ?_⟩
  refine le_trans (le_of_eq ?_) (le_totalDegree hmem)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]

/-- With a non-zero weight, right multiplication by `E - c` is injective. -/
theorem eq_zero_of_mul_euler_sub_eq_zero {i : ι} (hi : w i ≠ 0) (c : k) (a : WeylAlgebra k ι)
    (h : a * (euler w - algebraMap k (WeylAlgebra k ι) c) = 0) : a = 0 := by
  by_contra hne
  set p := WeylAlgebra.symbolAction k ι a 1 with hp
  have hp0 : p ≠ 0 := fun h0 => hne (symbol_injective
    (show WeylAlgebra.symbol k ι a = WeylAlgebra.symbol k ι 0 by rw [map_zero]; exact h0))
  have hr : p * quadratic w = c • p - fibreEuler w p := by
    have h' := congrArg (fun b => WeylAlgebra.symbolAction k ι b (1 : MvPolynomial (ι ⊕ ι) k)) h
    simp only [map_mul, map_sub, AlgHom.commutes, Module.End.mul_apply, LinearMap.sub_apply,
      Module.algebraMap_end_apply, symbolAction_euler, map_zero, LinearMap.zero_apply,
      symbolAction_quadratic, map_smul] at h'
    linear_combination h'
  obtain ⟨hq, hdeg⟩ := totalDegree_quadratic w hi
  have h1 : (p * quadratic w).totalDegree ≤ p.totalDegree := by
    rw [hr]
    exact (totalDegree_sub _ _).trans
      (max_le (totalDegree_smul_le _ _) (fibreEuler_totalDegree_le w p))
  rw [totalDegree_mul_of_isDomain hp0 hq] at h1
  omega

end Monodromic.Weyl
