import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.SphereNormalisation

/-!
# The bottom of the tower of the three-sphere over the integers

The diagram of genus one of the three-sphere has one generator, of degree zero in every absolute
grading, so with any system of orientations and any path the bottom of its tower is zero.
Orientation preserving diffeomorphisms carry diagrams and degrees, so the value is zero on a diagram
of every manifold diffeomorphic to the sphere, with either orientation.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.CorrectionTerm.exists_preserves_of_diffeomorph_sphere`: the
  standard orientation of the sphere is carried to any orientation;
* `exists_isBottomIn_zero_of_diffeomorph_sphere`, in the same namespace: the value zero. -/

open scoped Manifold ContDiff

open Set HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

open _root_.FloerTheory
open _root_.FloerTheory.CorrectionTerm (IsBottomIn)

/-- Of a manifold diffeomorphic to the sphere every orientation is the image of the standard
one under some diffeomorphism. -/
theorem exists_preserves_of_diffeomorph_sphere {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ Ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y,
      (Manifold.sphereOrientation 3).Preserves o Ψ := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  have hc : ContMDiff (𝓡 3) (𝓡 3) 1 Φ.symm :=
    Φ.symm.contMDiff.of_le (by exact_mod_cast le_top)
  have hb : ∀ x, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) Φ.symm x) := fun x =>
    (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  obtain ⟨R, hR⟩ := CorrectionTermTests.exists_preserves_sphereOrientation (o.comap Φ.symm hc hb)
  exact ⟨R.symm.trans Φ.symm,
    hR.diffeomorph_symm.diffeomorph_trans (Manifold.Orientation.preserves_comap o Φ.symm hc hb)⟩

/-- **The bottom of the tower over the integers of the three-sphere is zero** in every absolute
grading, on some diagram for every orientation and structure of a manifold diffeomorphic to it. -/
theorem exists_isBottomIn_zero_of_diffeomorph_sphere
    (deg : {deg : DegreeFamily // IsAbsoluteGrading deg}) {Y : Type} [TopologicalSpace Y]
    [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y)
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (t : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ (D : AnalyticDiagram o) (or : D.Orientations), 0 < D.genus ∧
      D.HoldsForGenericPath fun J => IsBottomIn deg or J t 0 := by
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have hY := isRationalHomologySphere_of_homeomorph_sphere Φ.toHomeomorph
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := hS.2.2.2.2.1
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨Ψ, hΨ⟩ := exists_preserves_of_diffeomorph_sphere o Φ
  obtain ⟨s, hs⟩ := exists_isCarriedBy Ψ.symm t
  have hs : IsCarriedBy Ψ s t := IsCarriedBy.symm Ψ.symm hs
  -- the diagram with one generator, carried over
  obtain ⟨D₀, hD1, _⟩ := exists_diagram_threeSphere
  have hg : 0 < D₀.genus := by omega
  obtain ⟨x, hx⟩ := SpinClass.spinGenerators_nonempty D₀ hS hg s
  let : Unique (D₀.spinGenerators s) :=
    { default := ⟨x, hx⟩, uniq := fun u => Subtype.ext (Subsingleton.elim _ _) }
  set D := pushforwardDiagram D₀ Ψ hΨ
  have hG : D.spinGenerators t = D₀.spinGenerators s := spinGenerators_pushforwardDiagram D₀ Ψ hΨ hs
  let : Unique (D.spinGenerators t) :=
    { default := ⟨x, hG ▸ hx⟩, uniq := fun u => Subtype.ext (Subsingleton.elim (α := D₀.Generator) _ _) }
  obtain ⟨or⟩ := D.nonempty_orientations
  obtain ⟨M, a, hM⟩ :=
    deg.2.lifts D t hg (hasTorsionChernClass_of_isRationalHomologySphere o hY t)
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators t)
  have hzero : (M (default : D.spinGenerators t).1 : ℚ) + a = 0 :=
    (hM.2 _ (default : D.spinGenerators t).2).symm.trans
      ((deg_pushforwardDiagram hS deg.2 D₀ hg Ψ hΨ hs x hx).trans
        (deg_eq_zero_of_unique deg.2 D₀ hg s))
  refine ⟨D, or, hg, AnalyticDiagram.holdsForGenericPath_mono
    (holdsForGenericPath_isTowerDatum hY D hg t) fun J hJ => ⟨hJ, ⟨M, hM.1, h0⟩, a, hM, ?_⟩⟩
  have h := isLevelTowerBottom_of_unique
    (GradedTower.isGradedBy_integralCoefficients or J hM.1 h0) a
  rwa [hzero] at h

end FurtherProofs.DInvariant.FloerTheory.CorrectionTerm

end
