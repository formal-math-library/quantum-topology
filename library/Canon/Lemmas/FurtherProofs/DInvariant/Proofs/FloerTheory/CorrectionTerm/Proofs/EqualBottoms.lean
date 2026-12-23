import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.BottomInvariance
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.SphereInvariance

/-!
# Equal bottoms on all diagrams of a rational homology sphere

The hypothesis `FurtherProofs.DInvariant.FloerTheory.HaveEqualBottoms` of the well-definedness of
the correction term follows from one rational tower in `HF^∞` over `ℤ` and the matchings of the
steps between stages at the plus flavour: these give one ungraded `HF⁺` over `ℤ[U]`, whose tower
fixes the bottom.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.haveEqualBottoms_of_plusHomology_equiv`: from
  one `HF⁺`.
* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.haveEqualBottoms_of_stageSteps`: from the
  steps between stages.
-/

open scoped Manifold ContDiff Polynomial

open Set HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Equal bottoms from one plus homology**: where `HF^∞` is one rational tower, isomorphic `HF⁺`
over `ℤ[U]` on any two diagrams gives them one bottom in every absolute grading. -/
theorem haveEqualBottoms_of_plusHomology_equiv
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hinf : HasRationalTowers o t)
    (hiso : ∀ D D' : AnalyticDiagram o, 0 < D.genus → 0 < D'.genus →
      ∀ (or : D.Orientations) (or' : D'.Orientations),
        D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
          Nonempty (plusHomology or J (D.spinGenerators t) ≃ₗ[ℤ[X]]
            plusHomology or' J' (D'.spinGenerators t))) :
    HaveEqualBottoms o t := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  intro deg D D' hg hg' or or'
  exact holdsForGenericPath_isBottomIn_congr hY hY (Diffeomorph.refl (𝓡 3) Y ∞)
    o.preserves_diffeomorph_refl (isCarriedBy_refl t) deg D D' hg hg' or or' (hinf D hg or)
    (hinf D' hg' or') (hiso D D' hg hg' or or')

/-- **Equal bottoms from the steps between stages**, granted one rational tower in `HF^∞`. -/
theorem haveEqualBottoms_of_stageSteps [ConnectedSpace Y]
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hinf : HasRationalTowers o t)
    (hstep : ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } .plus t A B →
        HaveMatchedHomologies A B .plus t) :
    HaveEqualBottoms o t :=
  haveEqualBottoms_of_plusHomology_equiv hY hinf fun _ _ hg hg' or or' =>
    holdsForGenericPath_plusHomology_equiv hY hstep hstep (Diffeomorph.refl (𝓡 3) Y ∞)
      o.preserves_diffeomorph_refl (isCarriedBy_refl t) hg hg' or or'

end FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

end
