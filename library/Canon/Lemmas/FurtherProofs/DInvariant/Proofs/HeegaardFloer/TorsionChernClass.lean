import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.EulerStructure.FrameField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.CirclePeriod
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.PeriodLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.WindingHomCircle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SeibergWitten.FrameForm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.HalfChernPairing
import Canon.Manifold3.RationalHomologySphere
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Torsion Chern classes on rational homology spheres

A circle-valued function on a connected manifold with finite first homology has a real
logarithm, so the angular form of a smooth one is exact and pairs to zero with the half Chern
form of every field.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.exists_isWindingHom_of_continuous`: every continuous
  function of modulus one has a class.
* `FurtherProofs.DInvariant.Manifold.exists_contMDiff_log_of_finite_homology`: the smooth
  logarithm.
* `FurtherProofs.DInvariant.FloerAnalysis.hasTorsionChernClass_of_isRationalHomologySphere`: every
  `Spin^c` structure on a rational homology sphere has torsion first Chern class. -/

open CategoryTheory AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open FurtherProofs.DInvariant

/-- Every continuous function of modulus one has a class in `Hom(H₁(X), ℤ)`: the pull-back of
the class of the circle. -/
theorem exists_isWindingHom_of_continuous {X : Type} [TopologicalSpace X] {F : X → ℂ}
    (hF : Continuous F) (h1 : ∀ x, ‖F x‖ = 1) : ∃ α, IsWindingHom F α := by
  obtain ⟨αc, hαc, -⟩ := Manifold.exists_windingHom_circle_coe
  have hw : IsWindingHom (fun z : Circle => (z : ℂ)) αc :=
    ⟨continuous_subtype_val, Circle.norm_coe, hαc⟩
  exact ⟨_, hw.comp_continuousMap
    (⟨fun x => ⟨F x, mem_sphere_zero_iff_norm.2 (h1 x)⟩, hF.subtype_mk _⟩ : C(X, Circle))⟩

end FurtherProofs.DInvariant.AlgebraicTopology

namespace FurtherProofs.DInvariant.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- On a path connected, locally path connected manifold with finite first homology every smooth
function of modulus one is `exp (2 π i g)` for a smooth real function `g`: a homomorphism from a
finite group to `ℤ` is zero. -/
theorem exists_contMDiff_log_of_finite_homology [PathConnectedSpace M]
    [LocallyPathConnectedSpace M]
    [Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))]
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (h1 : ∀ x, ‖F x‖ = 1) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧
      F = fun x => Complex.exp (2 * Real.pi * g x * Complex.I) := by
  obtain ⟨α, hα⟩ := exists_isWindingHom_of_continuous hF.continuous h1
  obtain rfl : α = 0 := by
    ext z
    obtain ⟨n, hn, hz⟩ := (isOfFinAddOrder_of_finite z).exists_nsmul_eq_zero
    have h : n • α z = 0 := by rw [← map_nsmul, hz, map_zero]
    simpa [hn.ne'] using h
  obtain ⟨g, hg⟩ := exists_real_lift_of_isWindingHom_zero hα
  exact ⟨g, contMDiff_of_contMDiff_exp I g.continuous (funext hg ▸ hF), funext hg⟩

end FurtherProofs.DInvariant.Manifold

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

/-- Every `Spin^c` structure on a rational homology sphere has torsion first Chern class. -/
theorem hasTorsionChernClass_of_isRationalHomologySphere {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M)
    (s : Manifold.VectorFieldClass (𝓡 3) M) : HasTorsionChernClass o s := by
  intro e he u hu θ ho _ hus hθ hθ1
  obtain ⟨-, -, -, -, _, _⟩ := hM
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  borelize M
  obtain ⟨g, hg, hθg⟩ := Manifold.exists_contMDiff_log_of_finite_homology hθ hθ1
  have hv := SmoothEulerStructure.isRelativeVectorField_frame he 0
  rw [SeibergWitten.IsTuraevClass.degree,
    SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_frameCurl o he ho hθ hθ1 hus hu.2.1
      (contMDiffOn_univ.1 (he.contMDiffOn 0)) hv.2.1 isOpen_empty isOpen_univ
      (empty_union univ) (fun x _ => hg x) (fun l x _ => ?_)
      (μ := fun _ _ => 0) (fun _ _ h => h.elim) (fun _ _ h => h.elim)]
  · exact SeibergWitten.integral_wedgeOne_halfChernForm_of_direction_const o he _ _
      (Pi.single 0 1) fun y => congrFun (SeibergWitten.direction_frame_eq he 0) y
  · rw [hθg, Manifold.angularForm_exp_apply (𝓡 3) (hg.mdifferentiableAt (by simp))]
    rfl

end FurtherProofs.DInvariant.FloerAnalysis
