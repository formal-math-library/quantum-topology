import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.EqualBottoms
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.SphereValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorSigns.Proofs.MirroredCorrectionTerm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Integral.Proofs.SignedMaps

/-!
# The correction term over the integers as the bound uses it

Given an absolute grading, rational towers of `HF^∞` over `ℤ` and the matchings of the steps
between stages, every structure of a rational homology sphere has exactly one correction term over
the integers, read in every diagram as the bottom of a tower; that of the three-sphere is zero; and,
given the towers over the field with two elements too, a cobordism raises these numbers when it
does so upside down.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.existsUnique_integralCorrectionTerms`:
  exactly one number.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.hasIntegralTowers_of_steps`: the towers of
  all diagrams.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.integralCorrectionTerms_sphere`: zero on
  the sphere.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.integralCorrectionTerms_reverse`: the
  sign changes with the orientation.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.raises_integral_of_upsideDown_sameClass`:
  upside down. -/

open scoped Manifold ContDiff

open HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerTheory.CorrectionTerm
  FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable
  (hinf : ∀ (M : BordismB.ClosedOrientedManifold 3)
    (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → HasRationalTowers M.orientation t)
  (hstep : ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y), Manifold3.IsRationalHomologySphere (𝓡 3) Y →
    ∀ (t : Manifold.VectorFieldClass (𝓡 3) Y) (A B : AnalyticDiagram o),
      IsStageStep { carrier := Y, orientation := o.toOther } .plus t A B →
        HaveMatchedHomologies A B .plus t)
  {M N : BordismB.ClosedOrientedManifold 3}

include hinf hstep

/-- Two absolute gradings agreeing, the bottoms of all diagrams are one number, so there is
exactly one, given one grading. -/
theorem existsUnique_integralCorrectionTerms (hdef : ∃ deg, IsAbsoluteGrading deg)
    (M : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    ∃! d, integralCorrectionTerms M t d := by
  obtain ⟨deg, hdeg⟩ := hdef
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  obtain ⟨d, hiff, -⟩ := existsUnique_isCorrectionTerm hM ⟨deg, hdeg⟩ (hinf M t hM)
    (haveEqualBottoms_of_stageSteps hM (hinf M t hM) (hstep M.orientation hM t))
    fun _ _ h h' D hg => GradingAgreement.agree_of_isAbsoluteGrading M.orientation hM t h h' D hg
  exact ⟨d, (hiff d).2 rfl, fun d' hd' => (hiff d').1 hd'⟩

/-- The number is the bottom of a tower in every diagram. -/
theorem hasIntegralTowers_of_steps (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) :
    HasIntegralTowers M :=
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  hasIntegralTowers hM (fun t => hinf M t hM)
    (fun t => haveEqualBottoms_of_stageSteps hM (hinf M t hM) (hstep M.orientation hM t))
    fun t _ _ h h' D hg => GradingAgreement.agree_of_isAbsoluteGrading M.orientation hM t h h' D hg

/-- The number of the three-sphere is zero. -/
theorem integralCorrectionTerms_sphere (hdef : ∃ deg, IsAbsoluteGrading deg)
    (M : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (h : Nonempty (M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    integralCorrectionTerms M t 0 := by
  obtain ⟨deg, hdeg⟩ := hdef
  obtain ⟨Φ⟩ := h
  have hM := isRationalHomologySphere_of_homeomorph_sphere Φ.toHomeomorph
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  obtain ⟨D, or, hg, hd⟩ :=
    exists_isBottomIn_zero_of_diffeomorph_sphere ⟨deg, hdeg⟩ M.orientation Φ t
  exact isCorrectionTerm_of_bottom hM ⟨deg, hdeg⟩ (hinf M t hM)
    (haveEqualBottoms_of_stageSteps hM (hinf M t hM) (hstep M.orientation hM t))
    (fun _ _ h h' D hg => GradingAgreement.agree_of_isAbsoluteGrading M.orientation hM t h h' D hg)
    hg hd

/-- The number of the reversed manifold is the negative one, given the towers over the field with
two elements. -/
theorem integralCorrectionTerms_reverse (hmod : MirrorDegree.HaveInfinityTowers)
    {t : Manifold.VectorFieldClass (𝓡 3) M.carrier} {d : ℚ}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hd : integralCorrectionTerms M t d) : integralCorrectionTerms M.reverse t (-d) :=
  have : ConnectedSpace M.carrier := hM.2.2.2.2.1
  have := Manifold.metrizableSpace (𝓡 3) M.carrier
  have hM' := hinf M.reverse t hM
  MirrorSigns.isCorrectionTerm_neg_of_towers hmod hM (hinf M t hM) hM'
    (haveEqualBottoms_of_stageSteps hM hM' (hstep (-M.orientation) hM t)) hd

/-- A cobordism raises the numbers when it does so upside down. -/
theorem raises_integral_of_upsideDown_sameClass (hmod : MirrorDegree.HaveInfinityTowers)
    {W : BordismB M N}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (h : Raises integralCorrectionTerms W.upsideDown) : Raises integralCorrectionTerms W :=
  Raises.of_upsideDown hM hN
    (fun _ _ _ hX hd => integralCorrectionTerms_reverse hinf hstep hmod hX hd) h

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
