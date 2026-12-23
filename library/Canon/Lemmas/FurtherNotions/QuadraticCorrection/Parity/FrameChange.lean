/-
Changes of positive frames of a four-manifold.
-/
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Parity.AlignedDiscs

/-!
# Changes of frames

A positive frame of a four-manifold along a map stays positive after a change by endomorphisms of
`ℝ³ × ℝ` of positive determinant.  An endomorphism of `ℝ³` extends by the identity.

## Main definitions

* `FurtherNotions.QuadraticCorrection.spaceMap g`: the extension.

## Main results

* `FurtherNotions.QuadraticCorrection.det_spaceMap`: its determinant.
* `FurtherNotions.QuadraticCorrection.isTubeReading_comp`: changes of frames.
-/

open Module Function FloerAnalysis FloerAnalysis.LoopSurgery Gauge Manifold3.KKT
open FloerTheory.NegativeDefinite
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ

/-- The map of `ℝ³ × ℝ` that is `g` on `ℝ³` and the identity on the last coordinate. -/
def spaceMap (g : V₃ →L[ℝ] V₃) : TubeVector →L[ℝ] TubeVector :=
  ((tubeCoord.symm : V₃ →L[ℝ] E3).comp (g.comp (tubeCoord : E3 →L[ℝ] V₃))).prodMap (.id ℝ ℝ)

/-- Its values. -/
theorem spaceMap_apply (g : V₃ →L[ℝ] V₃) (v : TubeVector) :
    spaceMap g v = (tubeCoord.symm (g (tubeCoord v.1)), v.2) := rfl

/-- The standard vectors of `ℝ³ × ℝ`. -/
theorem tubeBasis_eq : ⇑tubeBasis = ![(EuclideanSpace.single 0 1, 0),
    (EuclideanSpace.single 1 1, 0), (EuclideanSpace.single 2 1, 0), (0, 1)] := funext fun i =>
  tubeBasis.repr.injective <| Finsupp.ext fun j => by
    rw [Basis.repr_self, tubeBasis_repr]
    fin_cases i <;> fin_cases j <;> simp

/-- The extension has the same determinant. -/
theorem det_spaceMap (g : V₃ →L[ℝ] V₃) :
    (tubeBasis.det fun i => spaceMap g (tubeBasis i)) = g.det := by
  have h : (fun i => spaceMap g (tubeBasis i)) = ![(coefficientFrames g 0, 0),
      (coefficientFrames g 1, 0), (coefficientFrames g 2, 0), (0, 1)] := funext fun i => by
    rw [tubeBasis_eq, spaceMap_apply]
    simp only [coefficientFrames_apply]
    fin_cases i <;> simp
  rw [← det_coefficientFrames, h, Basis.det_apply, Basis.det_apply, Matrix.det_succ_row _ 3]
  simp [Basis.toMatrix_apply, tubeBasis_repr, Fin.sum_univ_four, Matrix.det_fin_three,
    Fin.succAbove]
  ring

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {Z : Type*} [TopologicalSpace Z]
  {b : Z → X} {A : ∀ z, TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (b z)}

/-- **Changes of frames** of positive determinant. -/
theorem isTubeReading_comp (hA : IsTubeReading oX b A) {P : Z → TubeVector →L[ℝ] TubeVector}
    (hP : Continuous P) (hdet : ∀ z, 0 < tubeBasis.det fun i => P z (tubeBasis i)) :
    IsTubeReading oX b fun z => (A z).comp (P z) := by
  refine ⟨hA.continuous.comp (f := fun p : Z × TubeVector => (p.1, P p.1 p.2))
    (continuous_fst.prodMk ((hP.comp continuous_fst).clm_apply continuous_snd)), fun z => ?_,
    fun z B hB => ?_⟩
  · have h : LinearMap.det (P z : TubeVector →ₗ[ℝ] TubeVector) ≠ 0 := by
      have := hdet z
      rw [show (fun i => P z (tubeBasis i)) = (P z : TubeVector →ₗ[ℝ] TubeVector) ∘ tubeBasis
        from rfl, Basis.det_comp, Basis.det_self, mul_one] at this
      exact this.ne'
    exact (hA.bijective z).comp (LinearMap.equivOfDetNeZero _ h).bijective
  · obtain ⟨B₀, hB₀, hdet₀⟩ := hA.exists_basis z
    rw [← hA.positive z B₀ hB₀, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    refine (hdet z).trans_eq ?_
    rw [← hdet₀]
    congr 1
    funext i
    simp [hB]

end FurtherNotions.QuadraticCorrection

end
