/-
Polynomial functions on a vector space as polynomials in the coordinates of a basis.
-/
import Canon.RepresentationTheory.PolynomialInvariants
import Canon.Lemmas.InvariantTheory.Restriction.LinearPullback
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# Polynomial functions in coordinates

In a basis of a vector space over an infinite field the algebra of polynomial functions is the
polynomial algebra in the coordinates, homogeneous functions are homogeneous polynomials,
invariant functions are invariant polynomials and restriction along a linear map is the pullback
of polynomials.

## Main results

* `Module.Basis.polynomialFunctionHom`: a polynomial as a function.
* `Module.Basis.exists_polynomialFunctionHom_eq`: every polynomial function is one.
* `Module.Basis.polynomialFunctionHom_comp`: restriction along a linear map.
-/

noncomputable section

open MvPolynomial

namespace Module

variable {k V T : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup T] [Module k T]

/-- A polynomial function composed with a linear map is a polynomial function. -/
theorem comp_mem_polynomialFunctions {f : V → k} (hf : f ∈ polynomialFunctions k V)
    (j : T →ₗ[k] V) : f ∘ j ∈ polynomialFunctions k T := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨l, rfl⟩ := hf
    exact Algebra.subset_adjoin ⟨l ∘ₗ j, rfl⟩
  | algebraMap r => exact algebraMap_mem _ r
  | add f g _ _ hf hg => exact add_mem hf hg
  | mul f g _ _ hf hg => exact mul_mem hf hg

/-- A homogeneous function composed with a linear map is homogeneous of the same degree. -/
theorem comp_mem_homogeneousPolynomialFunctions {d : ℕ} {f : V → k}
    (hf : f ∈ homogeneousPolynomialFunctions k V d) (j : T →ₗ[k] V) :
    f ∘ j ∈ homogeneousPolynomialFunctions k T d :=
  ⟨comp_mem_polynomialFunctions hf.1 j, fun c v => by simp [hf.2]⟩

end Module

namespace Module.Basis

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype ι] (b : Basis ι k V)

/-- A polynomial in the coordinates of a basis, as a function on the space. -/
def polynomialFunctionHom : MvPolynomial ι k →ₐ[k] (V → k) :=
  MvPolynomial.aeval fun i v => b.equivFun v i

/-- The value of a polynomial at a vector. -/
@[simp]
theorem polynomialFunctionHom_apply (F : MvPolynomial ι k) (v : V) :
    b.polynomialFunctionHom F v = eval (b.equivFun v) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [polynomialFunctionHom]
  | add F G hF hG => simp only [map_add, Pi.add_apply, hF, hG]
  | mul_X F i hF =>
    rw [map_mul, Pi.mul_apply, hF, map_mul, eval_X]
    simp [polynomialFunctionHom]

/-- Distinct polynomials give distinct functions. -/
theorem polynomialFunctionHom_injective [Infinite k] :
    Function.Injective b.polynomialFunctionHom := fun F G h =>
  MvPolynomial.funext fun x => by
    simpa only [polynomialFunctionHom_apply, LinearEquiv.apply_symm_apply] using
      congrFun h (b.equivFun.symm x)

/-- A polynomial in the coordinates is a polynomial function. -/
theorem polynomialFunctionHom_mem (F : MvPolynomial ι k) :
    b.polynomialFunctionHom F ∈ polynomialFunctions k V := by
  induction F using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq, AlgHom.commutes]; exact algebraMap_mem _ c
  | add F G hF hG => rw [map_add]; exact add_mem hF hG
  | mul_X F i hF =>
    rw [map_mul]
    refine mul_mem hF (Algebra.subset_adjoin ⟨b.coord i, ?_⟩)
    ext v
    simp [Basis.equivFun_apply]

/-- Every polynomial function is a polynomial in the coordinates. -/
theorem exists_polynomialFunctionHom_eq {f : V → k} (hf : f ∈ polynomialFunctions k V) :
    ∃ F, b.polynomialFunctionHom F = f := by
  change f ∈ b.polynomialFunctionHom.range
  refine Algebra.adjoin_le ?_ hf
  rintro _ ⟨l, rfl⟩
  refine ⟨∑ i, C (l (b i)) * X i, _root_.funext fun v => ?_⟩
  change b.polynomialFunctionHom _ v = l v
  conv_rhs => rw [← b.sum_equivFun v]
  simp only [polynomialFunctionHom_apply, map_sum, map_mul, map_smul, eval_C, eval_X, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Homogeneous polynomials are homogeneous functions. -/
theorem polynomialFunctionHom_mem_homogeneous {d : ℕ} {F : MvPolynomial ι k}
    (hF : F.IsHomogeneous d) :
    b.polynomialFunctionHom F ∈ homogeneousPolynomialFunctions k V d := by
  refine ⟨b.polynomialFunctionHom_mem F, fun c v => ?_⟩
  rw [polynomialFunctionHom_apply, polynomialFunctionHom_apply, map_smul,
    eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i, m i = d := by
    rw [← hF (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- A homogeneous function is given by a homogeneous polynomial. -/
theorem exists_isHomogeneous_polynomialFunctionHom_eq [Infinite k] {d : ℕ} {f : V → k}
    (hf : f ∈ homogeneousPolynomialFunctions k V d) :
    ∃ F : MvPolynomial ι k, F.IsHomogeneous d ∧ b.polynomialFunctionHom F = f := by
  obtain ⟨F, rfl⟩ := b.exists_polynomialFunctionHom_eq hf.1
  refine ⟨F, ?_, rfl⟩
  suffices h : homogeneousComponent d F = F by
    rw [← h]
    exact homogeneousComponent_isHomogeneous d F
  refine MvPolynomial.funext fun x => ?_
  -- compare the coefficient of `t ^ d` on the line through `x`
  let u : Polynomial k := aeval (fun i => Polynomial.C (x i) * Polynomial.X) F
  have hu : ∀ G : MvPolynomial ι k, ∀ t : k,
      (aeval (fun i => Polynomial.C (x i) * Polynomial.X) G).eval t = eval (t • x) G := by
    intro G t
    induction G using MvPolynomial.induction_on with
    | C c => simp
    | add G G' hG hG' => simp only [map_add, Polynomial.eval_add, hG, hG']
    | mul_X G i hG =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, hG, Polynomial.eval_C, Polynomial.eval_X,
        eval_X, Pi.smul_apply, smul_eq_mul]
      ring
  have h1 : u = Polynomial.C (eval x F) * Polynomial.X ^ d := Polynomial.funext fun t => by
    have h := hf.2 t (b.equivFun.symm x)
    rw [polynomialFunctionHom_apply, polynomialFunctionHom_apply, map_smul,
      LinearEquiv.apply_symm_apply] at h
    rw [show u.eval t = eval (t • x) F from hu F t, h, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have h2 : ∀ n, u.coeff n = eval x (homogeneousComponent n F) := by
    intro n
    have hsum : u = ∑ m ∈ Finset.range (F.totalDegree + 1),
        Polynomial.C (eval x (homogeneousComponent m F)) * Polynomial.X ^ m :=
      Polynomial.funext fun t => by
        rw [show u.eval t = eval (t • x) F from hu F t, Polynomial.eval_finsetSum]
        conv_lhs => rw [← sum_homogeneousComponent F, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have := (b.polynomialFunctionHom_mem_homogeneous
          (homogeneousComponent_isHomogeneous m F)).2 t (b.equivFun.symm x)
        rw [polynomialFunctionHom_apply, polynomialFunctionHom_apply, map_smul,
          LinearEquiv.apply_symm_apply] at this
        rw [this, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_comm]
    rw [hsum]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range]
    split_ifs with hn
    · rfl
    · rw [homogeneousComponent_eq_zero n F (by omega), map_zero]
  rw [← h2, h1]
  simp

/-- A representation in the coordinates of a basis. -/
def coordRepresentation {G : Type*} [Monoid G] (ρ : Representation k G V) :
    Representation k G (ι → k) where
  toFun g := b.equivFun.conj (ρ g)
  map_one' := by
    rw [map_one]
    exact b.equivFun.conj_id
  map_mul' g h := by
    rw [map_mul]
    exact b.equivFun.conj_comp (ρ h) (ρ g)

/-- The values of the representation in coordinates. -/
theorem coordRepresentation_apply {G : Type*} [Monoid G] (ρ : Representation k G V) (g : G)
    (x : ι → k) : b.coordRepresentation ρ g x = b.equivFun (ρ g (b.equivFun.symm x)) :=
  rfl

/-- Invariant functions are invariant polynomials. -/
theorem polynomialFunctionHom_mem_invariants_iff {G : Type*} [Monoid G]
    (ρ : Representation k G V) (F : MvPolynomial ι k) :
    b.polynomialFunctionHom F ∈ ρ.polynomialInvariantFunctions ↔
      F ∈ MvPolynomial.pointInvariants (b.coordRepresentation ρ) := by
  refine ⟨fun h g x => ?_, fun h => ⟨b.polynomialFunctionHom_mem F, fun g v => ?_⟩⟩
  · simpa only [coordRepresentation_apply, polynomialFunctionHom_apply,
      LinearEquiv.apply_symm_apply] using h.2 g (b.equivFun.symm x)
  · simpa only [coordRepresentation_apply, polynomialFunctionHom_apply,
      LinearEquiv.symm_apply_apply] using h g (b.equivFun v)

/-- Restriction along a linear map is the pullback in coordinates. -/
theorem polynomialFunctionHom_comp {T κ : Type*} [AddCommGroup T] [Module k T] [Fintype κ]
    (c : Basis κ k T) (j : T →ₗ[k] V) (F : MvPolynomial ι k) :
    b.polynomialFunctionHom F ∘ j = c.polynomialFunctionHom (MvPolynomial.linearPullback
      (b.equivFun.toLinearMap ∘ₗ j ∘ₗ c.equivFun.symm.toLinearMap) F) :=
  _root_.funext fun v => by
    simp only [Function.comp_apply, polynomialFunctionHom_apply, eval_linearPullback,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

end Module.Basis
