/-
The rank-one lasagna algebra of the case `N = 1`.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.KoszulSign
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Pi

/-!
# The constant lasagna algebra

For `N = 1` the module of every link is free of rank one in bidegree `0` and every diagram
multiplies its labels.  This is a lasagna algebra, of the shape of `gl_1` link homology, and it
serves as the example in the tests.

## Main definitions

* `Lasagna.ConstantTheory.coefficient`, `Lasagna.ConstantTheory.scalar`: the two maps between `R`
  and a bidegree of the module.
* `Lasagna.ConstantTheory.constantTheory R`: the lasagna algebra.
-/

open scoped DirectSum Manifold

noncomputable section

namespace Lasagna.ConstantTheory

variable (R : Type) [CommRing R]

/-- Rank one in bidegree `0` and zero elsewhere. -/
abbrev Line (p : ℤ × ℤ) : Type := Fin (if p = 0 then 1 else 0) → R

/-- The coefficient of an element. -/
def coefficient (p : ℤ × ℤ) : Line R p →ₗ[R] R := ∑ j, LinearMap.proj j

/-- The element with a given coefficient, zero outside bidegree `0`. -/
def scalar (p : ℤ × ℤ) : R →ₗ[R] Line R p := LinearMap.pi fun _ => LinearMap.id

theorem coefficient_of_ne {p : ℤ × ℤ} (hp : p ≠ 0) (x : Line R p) : coefficient R p x = 0 := by
  have : IsEmpty (Fin (if p = 0 then 1 else 0)) := by rw [if_neg hp]; infer_instance
  simp [coefficient]

theorem scalar_coefficient (p : ℤ × ℤ) (x : Line R p) :
    scalar R p (coefficient R p x) = x := by
  rcases eq_or_ne p 0 with rfl | hp
  · funext j
    have hone : (if (0 : ℤ × ℤ) = 0 then 1 else 0) = 1 := if_pos rfl
    have : Subsingleton (Fin (if (0 : ℤ × ℤ) = 0 then 1 else 0)) := by rw [hone]; infer_instance
    simp [coefficient, scalar]
    exact congrArg x (Subsingleton.elim _ _)
  · have : IsEmpty (Fin (if p = 0 then 1 else 0)) := by rw [if_neg hp]; infer_instance
    funext j
    exact isEmptyElim j

theorem coefficient_scalar (r : R) : coefficient R 0 (scalar R 0 r) = r := by
  simp [coefficient, scalar]

variable {R} {ι : Type} [Fintype ι]

/-- A product of coefficients vanishes unless every bidegree is `0`. -/
theorem prod_coefficient_eq_zero {d : ι → ℤ × ℤ} {q : ℤ × ℤ} (hq : q = ∑ i, d i) (hne : q ≠ 0)
    (v : ∀ i, Line R (d i)) : ∏ i, coefficient R (d i) (v i) = 0 := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hq ▸ hne)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (coefficient_of_ne R hi _)

/-- The element of the product of coefficients, in the sum of all bidegrees, sits in bidegree
`0`. -/
theorem of_scalar_prod {d : ι → ℤ × ℤ} {q : ℤ × ℤ} (hq : q = ∑ i, d i)
    (v : ∀ i, Line R (d i)) :
    DirectSum.of (Line R) q (scalar R q (∏ i, coefficient R (d i) (v i))) =
      DirectSum.of (Line R) 0 (scalar R 0 (∏ i, coefficient R (d i) (v i))) := by
  rcases eq_or_ne q 0 with rfl | hne
  · rfl
  · simp [prod_coefficient_eq_zero hq hne v]

/-- Its coefficient is the product. -/
theorem coefficient_scalar_prod {d : ι → ℤ × ℤ} {q : ℤ × ℤ} (hq : q = ∑ i, d i)
    (v : ∀ i, Line R (d i)) :
    coefficient R q (scalar R q (∏ i, coefficient R (d i) (v i))) =
      ∏ i, coefficient R (d i) (v i) := by
  rcases eq_or_ne q 0 with rfl | hne
  · exact coefficient_scalar R _
  · simp [prod_coefficient_eq_zero hq hne v]

/-- With `N = 1` the bidegree of a surface is the sum of those of the labels. -/
theorem degree_one (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (d : ι → ℤ × ℤ) :
    S.degree 1 d = ∑ i, d i := by
  simp [Surface.degree, Prod.ext_iff]

variable (R)

/-- The coefficient on the sum of all bidegrees. -/
def totalCoefficient : (⨁ p, Line R p) →ₗ[R] R :=
  DirectSum.toModule R (ℤ × ℤ) R (coefficient R)

theorem totalCoefficient_of (p : ℤ × ℤ) (x : Line R p) :
    totalCoefficient R (DirectSum.of (Line R) p x) = coefficient R p x := by
  rw [← DirectSum.lof_eq_of R]
  exact DirectSum.toModule_lof R p x

/-- The lasagna algebra with rank one in bidegree `0` on every link and multiplication as the
value of every diagram, for `N = 1`. -/
def constantTheory : Theory.{0} R 1 where
  space _ p := ModuleCat.of R (Line R p)
  transport _ _ _ _ _ p := LinearEquiv.refl R _
  transport_refl' _ _ _ _ _ := rfl
  transport_trans' _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  evaluate D d := (scalar R (D.surface.degree 1 d)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebra R _ R).compLinearMap fun i => coefficient R (d i))
  evaluate_isotopic' := by
    intro ι _ _ L T D D' _ d v
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    rw [of_scalar_prod (degree_one _ d) v, of_scalar_prod (degree_one _ d) v]
  evaluate_natural' := by
    intro ι ι' _ _ _ _ L L' T T' D D' f e g g₀ hG _ _ _ hg₀ hT d d' v v' h
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, LinearEquiv.refl_apply]
    by_cases hd : ∀ i, d i = 0
    swap
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      have h0 : ∏ j, coefficient R (d' j) (v' j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (e i)) ?_
        have := congrArg (totalCoefficient R) (h i)
        rw [totalCoefficient_of, totalCoefficient_of] at this
        rw [this]
        exact coefficient_of_ne R hi _
      rw [h0, Finset.prod_eq_zero (Finset.mem_univ i) (coefficient_of_ne R hi (v i))]
      simp
    rw [koszulSign_eq_one fun i j _ _ => by simp [hd i], Units.val_one, one_smul]
    rw [of_scalar_prod (degree_one _ d) v, of_scalar_prod (degree_one _ d') v']
    congr 2
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    have := congrArg (totalCoefficient R) (h i)
    rwa [totalCoefficient_of, totalCoefficient_of] at this
  evaluate_radial' := by
    intro K D _ p x
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    rw [of_scalar_prod (degree_one _ _) fun _ : Unit => x]
    simp only [Fintype.univ_ofSubsingleton, Finset.prod_singleton]
    rcases eq_or_ne p 0 with rfl | hp
    · rw [scalar_coefficient]
    · rw [coefficient_of_ne R hp, ← scalar_coefficient R p x, coefficient_of_ne R hp]
      simp
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D _ d₁ d₂ v₁ v₂
    simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    rw [of_scalar_prod (degree_one _ _), of_scalar_prod (degree_one _ _)]
    congr 2
    rw [Fintype.prod_sum_type, Fintype.prod_option]
    simp only [Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    exact congrArg (· * _) (coefficient_scalar_prod (degree_one D₁.surface d₁) v₁).symm

end Lasagna.ConstantTheory

end
