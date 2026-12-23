/-
The symmetric product of the complex plane and the space of the coefficients of the monic
polynomials, as complex manifolds.
-/
import Canon.Geometry.Manifold.SymmetricProduct
import Canon.Lemmas.HeegaardFloer.VietaModel
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The symmetric product of the plane is the space of coefficients

The identity of the plane is a chart of the plane, so the coefficients of the monic polynomial
with given roots are a chart of the symmetric product `Sym^d(ℂ)` defined on the whole of it:
the homeomorphism `SymmetricProductSpace.vieta` onto `ℂ^d` is a diffeomorphism of complex
manifolds.  Composed with a linear isomorphism of `ℂ^d`, it compares the symmetric product with
the models of it used in the tests of the Heegaard Floer complexes: the plane itself for
`d = 1`, and `ℂ²` with the sum and the product of a pair for `d = 2`.

## Main definitions

* `HeegaardFloer.CoefficientDiffeomorph.diffeomorph L n`: the diffeomorphism of class `C^n`
  from `ℂ^d` to `Sym^d(ℂ)` that sends `e` to the unordered tuple of the roots of the monic
  polynomial with the lower coefficients `L e`, for a linear isomorphism `L` of `ℂ^d`.
* `HeegaardFloer.CoefficientDiffeomorph.plane n`: for `d = 1`, the diffeomorphism that sends a
  point of the plane to itself as an unordered `1`-tuple.
* `HeegaardFloer.CoefficientDiffeomorph.square n`: for `d = 2`, the diffeomorphism that sends
  the sum and the product of a pair to the unordered pair.
-/

open Polynomial

open scoped Manifold ContDiff

namespace HeegaardFloer

namespace CoefficientDiffeomorph

variable {d : ℕ}

/-- The chart of the symmetric product of the plane given by the identity of the plane belongs
to its maximal atlas. -/
theorem chart_refl_mem_maximalAtlas :
    (SymmetricProductSpace.chart (OpenPartialHomeomorph.refl ℂ) :
      OpenPartialHomeomorph (SymmetricProductSpace ℂ d) (Fin d → ℂ)) ∈
      IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace ℂ d) := by
  refine IsManifold.subset_maximalAtlas ⟨OpenPartialHomeomorph.refl ℂ, ?_, rfl⟩
  have h := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)
  rwa [chartAt_self_eq] at h

/-- The coefficients of the monic polynomial with given roots are a holomorphic function on the
symmetric product of the plane. -/
theorem contMDiff_vieta :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (SymmetricProductSpace.vieta : SymmetricProductSpace ℂ d → Fin d → ℂ) := by
  have h := contMDiffOn_of_mem_maximalAtlas (chart_refl_mem_maximalAtlas (d := d))
  have hs : (SymmetricProductSpace.chart (OpenPartialHomeomorph.refl ℂ) :
      OpenPartialHomeomorph (SymmetricProductSpace ℂ d) (Fin d → ℂ)).source = Set.univ :=
    Set.eq_univ_of_forall fun s x _ => Set.mem_univ x
  rw [hs, contMDiffOn_univ] at h
  exact h

/-- The unordered tuple of the roots of a monic polynomial is a holomorphic function of its
lower coefficients, with values in the symmetric product of the plane. -/
theorem contMDiff_vieta_symm :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
      (SymmetricProductSpace.vieta.symm : (Fin d → ℂ) → SymmetricProductSpace ℂ d) := by
  have h := contMDiffOn_symm_of_mem_maximalAtlas (chart_refl_mem_maximalAtlas (d := d))
  have hs : (SymmetricProductSpace.chart (OpenPartialHomeomorph.refl ℂ) :
      OpenPartialHomeomorph (SymmetricProductSpace ℂ d) (Fin d → ℂ)).target = Set.univ :=
    Set.eq_univ_of_forall fun s x _ => Set.mem_univ x
  rw [hs, contMDiffOn_univ] at h
  exact h

/-- The diffeomorphism of class `C^n` from `ℂ^d` to the symmetric product of the plane that
sends `e` to the unordered tuple of the roots of the monic polynomial with the lower
coefficients `L e`, for a linear isomorphism `L` of `ℂ^d`. -/
noncomputable def diffeomorph (L : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) (n : WithTop ℕ∞) :
    (Fin d → ℂ) ≃ₘ^n⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ SymmetricProductSpace ℂ d where
  toEquiv := L.toEquiv.trans SymmetricProductSpace.vieta.symm.toEquiv
  contMDiff_toFun := (contMDiff_vieta_symm.of_le le_top).comp L.contDiff.contMDiff
  contMDiff_invFun := L.symm.contDiff.contMDiff.comp (contMDiff_vieta.of_le le_top)

/-- The diffeomorphism sends `q p` to the unordered tuple `p`, for a map `q` from the product
such that `L (q p)` are the lower coefficients of the monic polynomial with the roots `p`. -/
theorem diffeomorph_apply_of_eq (L : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)) (n : WithTop ℕ∞)
    {e p : Fin d → ℂ} (h : L e = SymmetricProductSpace.vieta (SymmetricProductSpace.mk p)) :
    diffeomorph L n e = SymmetricProductSpace.mk p :=
  (congrArg SymmetricProductSpace.vieta.symm h).trans
    (SymmetricProductSpace.vieta.symm_apply_apply _)

/-- The diffeomorphism of class `C^n` from the plane to its first symmetric product: a point
goes to itself, as an unordered `1`-tuple. -/
noncomputable def plane (n : WithTop ℕ∞) :
    (Fin 1 → ℂ) ≃ₘ^n⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ SymmetricProductSpace ℂ 1 :=
  diffeomorph (ContinuousLinearEquiv.neg ℂ) n

/-- The diffeomorphism from the plane to its first symmetric product is the quotient map. -/
theorem plane_apply (n : WithTop ℕ∞) (p : Fin 1 → ℂ) :
    plane n p = SymmetricProductSpace.mk p := by
  refine diffeomorph_apply_of_eq _ n (funext fun i => ?_)
  change -p i = SymmetricProductSpace.coefficients (fun z => z) (SymmetricProductSpace.mk p) i
  rw [SymmetricProductSpace.coefficients_mk, Fin.prod_univ_one, Subsingleton.elim i 0]
  simp

/-- The linear isomorphism of `ℂ²` that sends the sum and the product of a pair to the lower
coefficients of the monic polynomial with these roots: the product, and minus the sum. -/
noncomputable def swapNeg : (Fin 2 → ℂ) ≃L[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun e => ![e 1, -e 0]
      invFun := fun e => ![-e 1, e 0]
      map_add' := fun e e' => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c e => by
        ext i
        fin_cases i <;> simp
      left_inv := fun e => by
        ext i
        fin_cases i <;> simp
      right_inv := fun e => by
        ext i
        fin_cases i <;> simp }

/-- The diffeomorphism of class `C^n` from `ℂ²` to the symmetric square of the plane that sends
the sum and the product of a pair to the unordered pair. -/
noncomputable def square (n : WithTop ℕ∞) :
    (Fin 2 → ℂ) ≃ₘ^n⟮𝓘(ℂ, Fin 2 → ℂ), 𝓘(ℂ, Fin 2 → ℂ)⟯ SymmetricProductSpace ℂ 2 :=
  diffeomorph swapNeg n

/-- The diffeomorphism from `ℂ²` to the symmetric square of the plane sends the sum and the
product of a pair to the unordered pair. -/
theorem square_vieta (n : WithTop ℕ∞) (p : Fin 2 → ℂ) :
    square n (VietaModel.vieta p) = SymmetricProductSpace.mk p := by
  refine diffeomorph_apply_of_eq _ n (funext fun i => ?_)
  change (![VietaModel.vieta p 1, -VietaModel.vieta p 0] : Fin 2 → ℂ) i =
    SymmetricProductSpace.coefficients (fun z => z) (SymmetricProductSpace.mk p) i
  rw [SymmetricProductSpace.coefficients_mk, Fin.prod_univ_two, VietaModel.vieta_zero,
    VietaModel.vieta_one]
  have h : (X - C (p 0)) * (X - C (p 1)) = X ^ 2 - C (p 0 + p 1) * X + C (p 0 * p 1) := by
    simp only [map_add, map_mul]
    ring
  rw [h]
  fin_cases i
  · simp [coeff_X, coeff_C]
  · simp [coeff_C]

end CoefficientDiffeomorph

end HeegaardFloer
