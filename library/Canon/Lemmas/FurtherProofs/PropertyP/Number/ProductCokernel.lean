/-
Solutions of the adjoint equation over the product of the plane and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Interior
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# The product of the plane and a surface

On the product of the plane and a connected surface a solution of the adjoint equation vanishes if
it vanishes over an open part of the plane.

## Main results

* `FurtherProofs.PropertyP.structureFunction_planeFrame`: the frame of the plane is flat.
* `FurtherProofs.PropertyP.eq_zero_of_deformationAdjointAt_of_eq_zero`: unique continuation.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The structure functions of the standard frame of the plane vanish. -/
theorem structureFunction_planeFrame (i j k : Fin 2) (z : ℂ) :
    structureFunction isLocalFrameOn_planeFrame i j k z = 0 := by
  have h1 : ∀ k, frameDeriv planeFrame k (id : ℂ → ℂ) = fun _ => ![1, Complex.I] k := fun k =>
    funext fun z => by
      simp only [frameDeriv, mfderiv_id]
      rfl
  have h2 := frameDeriv_frameDeriv_sub isLocalFrameOn_planeFrame i j (f := (id : ℂ → ℂ))
    contMDiff_id z
  simp only [h1, frameDeriv_fun_const, sub_zero, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h2
  have h3 := congrArg Complex.re h2
  have h4 := congrArg Complex.im h2
  fin_cases k
  · simpa using h3.symm
  · simpa using h4.symm

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H' R] [IsManifold J ∞ R] [BoundarylessManifold J R] [PreconnectedSpace R]
  {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace J r}

/-- **Unique continuation** over the plane. -/
theorem eq_zero_of_deformationAdjointAt_of_eq_zero (hn : IsStableFrame J n u)
    {A : Fin 4 → ℂ × R → ℍ[ℝ]} (hA : ∀ k, ContMDiff (𝓘(ℝ, ℂ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (A k))
    {w : ℂ × R → FormSpace} (hw : ContMDiff (𝓘(ℝ, ℂ).prod J) 𝓘(ℝ, FormSpace) ∞ w)
    (hD : ∀ x, deformationAdjointAt
      (isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame hn) A w x = 0)
    {U : Set ℂ} (hU : IsOpen U) {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ U) (h0 : ∀ ζ ∈ U, ∀ r, w (ζ, r) = 0) :
    w = 0 := by
  set he := isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame hn
  have hB : Continuous fun x => ContinuousLinearMap.adjoint (deformationPotential he A x) -
      ∑ k, frameDivergence he k x • ContinuousLinearMap.adjoint (deformationSymbol k) :=
    (ContinuousLinearMap.adjoint.continuous.comp
      (contMDiff_deformationPotential he hA).continuous).sub
      (continuous_finsetSum _ fun k _ =>
        (contMDiff_frameDivergence he k).continuous.smul continuous_const)
  funext ⟨ζ, r⟩
  refine isDiracSymbol_deformationSymbol.adjoint.eqOn_zero_of_sum_add_eq_zero he isOpen_univ
    isPreconnected_univ (hw.of_le (WithTop.coe_le_coe.2 le_top)).contMDiffOn hB.continuousOn
      (fun x _ => hD x) (x₀ := (ζ₀, r)) (mem_univ _) ?_ (mem_univ _)
  filter_upwards [(hU.preimage continuous_fst).mem_nhds hζ₀] with x hx
  exact h0 x.1 hx x.2

end FurtherProofs.PropertyP
