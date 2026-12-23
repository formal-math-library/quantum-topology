import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.OutEndBoundary
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Poincare.Filling
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareFilling.Proofs.EightBrieskorn
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareFilling.Proofs.EightDefinite
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareFilling.Proofs.EightSpinC
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.EightResolution.HomologySphere

/-!
# The negative definite filling of the Poincaré sphere

The Poincaré sphere is the boundary of the sublevel of the minimal resolution of
`z₀² + z₁³ + z₂⁵ = 0`, which is framed, negative definite and has second Betti number at least
eight.  So its one `Spin^c` structure has a filling with `c₁² + b₂ ≥ 8`.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.Poincare.isRationalHomologySphere_and_hasFillingAtLeast_eight`.
  -/

open CategoryTheory Module Manifold3.EightResolution
  FurtherProofs.DInvariant.Manifold3.EightResolution AlgebraicTopology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Poincare

open FurtherProofs.DInvariant

/-- The Poincaré sphere is an integral homology sphere. -/
theorem isIntegralHomologySphere_of_isBrieskornManifold {P : Type} [TopologicalSpace P]
    [T2Space P] [CompactSpace P] [ConnectedSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    {o : Manifold.Orientation (𝓡 3) P} (hP : Manifold3.IsBrieskornManifold ![2, 3, 5] P o) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) P := by
  obtain ⟨T, -, -⟩ := exists_resolution
  obtain ⟨Φ, -⟩ := T.exists_diffeomorph_of_isBrieskornManifold hP
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    have := T.isIntegralHomologySphere_link.2.2.2.2.2
    ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of T.Link) (Y := TopCat.of P)
          Φ.toHomeomorph)).toLinearEquiv.toEquiv.symm).subsingleton⟩

/-- **The filling of the Poincaré sphere.** -/
theorem isRationalHomologySphere_and_hasFillingAtLeast_eight {P : Type} [TopologicalSpace P]
    [T2Space P] [CompactSpace P] [ConnectedSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    {o : Manifold.Orientation (𝓡 3) P} (t : Manifold.VectorFieldClass (𝓡 3) P)
    (hP : Manifold3.IsBrieskornManifold ![2, 3, 5] P o) :
    Manifold3.IsRationalHomologySphere (𝓡 3) P ∧
      HasFillingAtLeast { carrier := P, orientation := o } t 8 := by
  obtain ⟨T, hF, hR⟩ := exists_resolution
  obtain ⟨Φ, hΦ⟩ := T.exists_diffeomorph_of_isBrieskornManifold hP
  have hZ := isIntegralHomologySphere_of_isBrieskornManifold hP
  refine ⟨InvolutiveCobordism.isRationalHomologySphere hZ, ?_⟩
  obtain ⟨W, j, hconn, hj, hinj, hr, ho, hint⟩ := T.exists_bordism
  obtain ⟨hneg, h8⟩ := T.isNegativeDefinite_and_eight_le hR W j hj hinj hr ho hint
  obtain ⟨A, hA, hAc⟩ := hF
  let A' : W.carrier → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ := fun w =>
    (A (j w)).comp (show EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j w)
  have hA' : Manifold.IsPositiveFraming W.orientation Plane.standard A' :=
    ⟨fun w => (hA (j w)).comp_mfderiv (ho w),
      hAc.comp ((hj.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_tangentMap le_rfl)⟩
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := P, orientation := o }
  let W' : BordismB (BordismB.ClosedOrientedManifold.empty 3) N := W.relabelOut (N' := N) Φ hΦ
  have : ConnectedSpace N.carrier := ‹ConnectedSpace P›
  obtain ⟨s, hs, hq⟩ := exists_restrictsTo_isChernSquare_zero hZ W' (A := A') hA' t
  refine ⟨W.carrier, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    W.orientation, W'.outEnd, s, 0, W'.isBoundary_outEnd_of_empty, hneg, hs, hq, ?_⟩
  rw [zero_add]
  exact_mod_cast h8

end FurtherProofs.DInvariant.FloerTheory.Poincare

end
