import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.SphereNormalisation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.FromSteps
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.StepCases

/-!
# All systems on a rational homology sphere

A map of a rational homology sphere to the circle has a logarithm, so a character of these maps
into the units is one and all systems of orientations are equivalent.  So, granted the matchings of
the steps between stages, two diagrams have one `HF⁺` over `ℤ` for any systems of orientations.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.monoidHom_eq_one`: characters on a rational homology sphere
  are trivial.
* `FurtherProofs.DInvariant.FloerTheory.holdsForGenericPath_plusHomology_equiv`: one integral plus
  homology.
* `FurtherProofs.DInvariant.FloerTheory.hasSphereInvariance_of_stageSteps`: the case of the
  three-sphere. -/

open scoped Manifold ContDiff Polynomial

open Set Metric HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

/-- **Characters are trivial** on the maps of a rational homology sphere to the circle. -/
theorem monoidHom_eq_one {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (δ : C(Y, Circle) →* ℤˣ) : δ = 1 := by
  obtain ⟨-, -, -, -, _, _⟩ := hY
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  ext θ : 1
  obtain ⟨α, hα⟩ := AlgebraicTopology.exists_isWindingHom_of_continuous
    (F := fun y => (θ y : ℂ)) (continuous_subtype_val.comp θ.continuous)
    fun y => Circle.norm_coe _
  obtain rfl : α = 0 := by
    ext z
    obtain ⟨n, hn, hz⟩ := (isOfFinAddOrder_of_finite z).exists_nsmul_eq_zero
    have h : n • α z = 0 := by rw [← map_nsmul, hz, map_zero]
    simpa [hn.ne'] using h
  obtain ⟨g, hg⟩ := AlgebraicTopology.exists_real_lift_of_isWindingHom_zero hα
  refine monoidHom_eq_one_of_exp δ θ (l := fun y => 2 * Real.pi * g y)
    (continuous_const.mul g.continuous) fun y => Circle.ext ?_
  rw [Circle.coe_exp, hg y]
  push_cast
  ring_nf

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y'] [ConnectedSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

/-- **One integral plus homology** for diagrams of diffeomorphic rational homology spheres and any
systems of orientations, granted the matchings of the steps. -/
theorem holdsForGenericPath_plusHomology_equiv
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}
    (hstep : ∀ A B : AnalyticDiagram o,
      IsStageStep { carrier := Y, orientation := o.toOther } .plus s A B →
        HaveMatchedHomologies A B .plus s)
    (hstep' : ∀ A B : AnalyticDiagram o',
      IsStageStep { carrier := Y', orientation := o'.toOther } .plus s' A B →
        HaveMatchedHomologies A B .plus s')
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ) (hs : IsCarriedBy Φ s s')
    {D : AnalyticDiagram o} {D' : AnalyticDiagram o'} (hg : 0 < D.genus) (hg' : 0 < D'.genus)
    (or : D.Orientations) (or' : D'.Orientations) :
    D.HoldsForGenericPath fun J => D'.HoldsForGenericPath fun J' =>
      Nonempty (plusHomology or J (D.spinGenerators s) ≃ₗ[ℤ[X]]
        plusHomology or' J' (D'.spinGenerators s')) := by
  have hY' := CorrectionTerm.isRationalHomologySphere_of_homeomorph Φ.toHomeomorph hY
  obtain ⟨-, -, ⟨m, -, hiso⟩, -⟩ := exists_linearEquiv_homology_of_stageSteps hstep Φ hΦ hs hg hg'
    (RationalGrading.isAdmissibleFor hY D .plus s) (RationalGrading.isAdmissibleFor hY' D' .plus s')
  obtain ⟨-, htor, -, hequiv⟩ := exists_linearEquiv_homology_of_stageSteps hstep'
    (Diffeomorph.refl (𝓡 3) Y' ∞) o'.preserves_diffeomorph_refl (CorrectionTerm.isCarriedBy_refl s')
        hg' hg'
    (RationalGrading.isAdmissibleFor hY' D' .plus s')
        (RationalGrading.isAdmissibleFor hY' D' .plus s')
  obtain ⟨hdiff, -, hiff⟩ := htor (SpinClass.spinGenerators_nonempty D' hY' hg' s')
  obtain ⟨δ, hδ, -⟩ := hdiff (m or) or'
  rw [monoidHom_eq_one hY' δ] at hδ
  have hself := hequiv (m or) or' ((hiff _ _).2 hδ)
  refine AnalyticDiagram.holdsForGenericPath_mono hiso fun J hJ => ?_
  obtain ⟨J₁, ⟨-, ha⟩, hJ₁⟩ := FlavourLevels.exists_path_and D' hJ hself
  obtain ⟨a⟩ := ha or
  exact AnalyticDiagram.holdsForGenericPath_mono hJ₁ fun J' ⟨b⟩ => ⟨a.trans b⟩

/-- **Invariance on the three-sphere** from the matchings of the steps at the plus flavour. -/
theorem hasSphereInvariance_of_stageSteps
    (hstep : ∀ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (s)
      (A B : AnalyticDiagram o),
      IsStageStep { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, orientation := o.toOther }
          .plus s A B →
        HaveMatchedHomologies A B .plus s) :
    HasSphereInvariance := by
  intro o o' Φ s s' hΦ hs D D' hg hg' or or'
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  exact holdsForGenericPath_plusHomology_equiv hS (hstep o s) (hstep o' s') Φ hΦ hs hg hg' or or'

end FurtherProofs.DInvariant.FloerTheory

end
