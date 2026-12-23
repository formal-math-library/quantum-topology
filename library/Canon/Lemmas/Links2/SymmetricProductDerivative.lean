/-
The real derivative of the quotient map onto the symmetric product of a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.Stab.TangentLines
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# The real derivative of the quotient map

The quotient map from the `d`-fold product of a Riemann surface onto its symmetric product is
differentiable for the underlying smooth structures.  At a tuple of distinct points its derivative
is invertible, and it does not change when the tuple and the tangent vector are renumbered.

## Main results

* `Published2.SymmetricProductDerivative.quotientDeriv p`: the derivative at the tuple `p`, with
  `hasMFDerivAt_mk`, `isInvertible_quotientDeriv` and `quotientDeriv_comp_perm`.
-/

open scoped Manifold ContDiff

namespace Published2.SymmetricProductDerivative

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The derivative of the quotient map at a tuple, as a real linear map of tuples of complex
numbers. -/
noncomputable def quotientDeriv (p : Fin d → S) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
    (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p

/-- The quotient map is differentiable for the real structures. -/
theorem hasMFDerivAt_mk (p : Fin d → S) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p (quotientDeriv p) := by
  have hc := (SymmetricProductSpace.mdifferentiable_mk (S := S) (d := d) p).hasMFDerivAt
  set D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p with hD
  have h2 : HasFDerivWithinAt
      (writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d)) D
      (Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)))
      (extChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) p p) := hc.2
  have hr : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p
      (D.restrictScalars ℝ) := ⟨hc.1, h2.restrictScalars ℝ⟩
  exact hr.mdifferentiableAt.hasMFDerivAt

/-- At a tuple of distinct points the derivative is invertible. -/
theorem isInvertible_quotientDeriv {p : Fin d → S} (hp : Function.Injective p) :
    (quotientDeriv p).IsInvertible := by
  have hb := SymmetricProductSpace.bijective_mfderiv_mk hp
  have h : ⇑(quotientDeriv p) = mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ))
      𝓘(ℂ, Fin d → ℂ) (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p :=
    funext fun v => HeegaardFloer.ComplexStructurePath.mfderiv_mk_real p v
  have hb' : Function.Bijective (quotientDeriv p) := h ▸ hb
  exact ⟨ContinuousLinearEquiv.ofBijective (quotientDeriv p) (LinearMap.ker_eq_bot.2 hb'.1)
    (LinearMap.range_eq_top.2 hb'.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- The derivative does not change when the tuple and the vector are renumbered. -/
theorem quotientDeriv_comp_perm (σ : Equiv.Perm (Fin d)) (p : Fin d → S) (v : Fin d → ℂ) :
    quotientDeriv (p ∘ σ) (v ∘ σ) = quotientDeriv p v :=
  (HeegaardFloer.ComplexStructurePath.mfderiv_mk_real (p ∘ σ) (v ∘ σ)).trans
    ((FloerAnalysis.Stab.mfderiv_mk_comp_perm σ p v).trans
      (HeegaardFloer.ComplexStructurePath.mfderiv_mk_real p v).symm)

end Published2.SymmetricProductDerivative
