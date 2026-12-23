import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.StableMappingClass.Moduli.Analysis.Wirtinger
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.PuncturedBorderedType
import Canon.Lemmas.Surface.FirstCohomologyRank
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# A compact Riemann surface as a real surface

With the same charts a Riemann surface is a smooth surface oriented by its complex structure:
changes of charts have determinant `|w'|² > 0`.  So, when compact and connected, it is a closed
orientable surface of some genus, and its classes of maps to the circle have rank twice the genus.

## Main results

* `FurtherProofs.DInvariant.StableMappingClass.Moduli.exists_orientation_real`: the complex
  orientation.
* `FurtherProofs.DInvariant.StableMappingClass.Moduli.exists_isOfType`: a compact connected
  Riemann surface has a type `(g, 0, 0)`.
* `FurtherProofs.DInvariant.StableMappingClass.Moduli.exists_isOfType_and_finrank_H1`: with the
  rank `2 g`. -/

open Set Filter Module Topology

open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherProofs.DInvariant.StableMappingClass.Moduli

variable (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The change between two preferred charts has positive real determinant. -/
theorem det_tangentCoordChange_real_pos {p q z : X} (hp : z ∈ (chartAt ℂ p).source)
    (hq : z ∈ (chartAt ℂ q).source) : 0 < (tangentCoordChange 𝓘(ℝ, ℂ) p q z).det := by
  refine lt_of_le_of_ne ?_ (Ne.symm (right_ne_zero_of_mul_eq_one
    (Manifold.det_tangentCoordChange_mul_det hp hq)))
  rw [tangentCoordChange_def]
  simp only [mfld_simps, fderivWithin_univ]
  have hm : chartAt ℂ p z ∈ ((chartAt ℂ p).symm ≫ₕ chartAt ℂ q).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(chartAt ℂ p).map_source hp, by
      rw [mem_preimage, (chartAt ℂ p).left_inv hp]
      exact hq⟩
  have hd : DifferentiableAt ℂ ((chartAt ℂ q) ∘ (chartAt ℂ p).symm) (chartAt ℂ p z) := by
    have h : ContDiffOn ℂ ω _ _ :=
      ((contDiffGroupoid ω 𝓘(ℂ)).compatible (chart_mem_atlas ℂ p) (chart_mem_atlas ℂ q)).1
    simp only [mfld_simps] at h
    refine (h.differentiableOn (by simp)).differentiableAt ?_
    have ho := ((chartAt ℂ p).symm ≫ₕ chartAt ℂ q).open_source.mem_nhds hm
    simpa only [mfld_simps] using ho
  rw [det_fderiv, (wirtinger_of_differentiableAt hd).2, map_zero, sub_zero]
  exact Complex.normSq_nonneg _

/-- A Riemann surface is oriented by its complex structure. -/
theorem exists_orientation_real : Nonempty (Manifold.Orientation 𝓘(ℝ, ℂ) X) := by
  obtain ⟨o, -⟩ := Manifold.Orientation.exists_of_sign (I := 𝓘(ℝ, ℂ)) (M := X)
    (finBasis ℝ ℂ).orientation (fun _ => 1) fun p₀ => by
      filter_upwards [(chartAt ℂ p₀).open_source.mem_nhds (mem_chart_source ℂ p₀)] with p hp
      simpa using det_tangentCoordChange_real_pos X (mem_chart_source ℂ p) hp
  exact ⟨o⟩

/-- The coordinates of the complex line, as a partial homeomorphism onto the plane. -/
def planeCoords : OpenPartialHomeomorph ℂ (EuclideanSpace ℝ (Fin 2)) :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph

/-- The coordinates are smooth in both directions. -/
theorem contMDiffOn_planeCoords :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ planeCoords planeCoords.source ∧
      ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ planeCoords.symm planeCoords.target := by
  constructor
  · exact (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.contDiff.contMDiff).contMDiffOn
  · exact (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.symm.contDiff.contMDiff)
      |>.contMDiffOn

variable [CompactSpace X] [ConnectedSpace X]

/-- A compact connected Riemann surface is a closed orientable surface of some genus. -/
theorem exists_isOfType : ∃ g : ℕ, Surface.IsOfType X g 0 0 := by
  obtain ⟨o⟩ := exists_orientation_real X
  have hmem : ∀ x : X, chartAt ℂ x x ∈ planeCoords.source := fun _ => mem_univ _
  have := Manifold.ModelChange.isManifold 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 X hmem
  let Φ := Manifold.ModelChange.diffeomorph 𝓘(ℝ, ℂ) (𝓡 2) contMDiffOn_planeCoords.1
    contMDiffOn_planeCoords.2 X hmem
  let Q := Manifold.ModelChange planeCoords X hmem
  obtain ⟨oQ, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) o Φ).exists
  let Ψ := Manifold.OverHalfSpace.diffeomorph 2 Q ∞
  obtain ⟨oK, -⟩ :=
    (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp) oQ Ψ).exists
  have e : X ≃ₜ Manifold.OverHalfSpace 2 Q := Φ.toHomeomorph.trans Ψ.toHomeomorph
  have := e.t2Space
  have := e.compactSpace
  have : ConnectedSpace (Manifold.OverHalfSpace 2 Q) :=
    e.surjective.connectedSpace e.continuous
  obtain ⟨x⟩ : Nonempty X := inferInstance
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_connectedComponent_of_boundary_eq_empty oK
    ModelWithCorners.Boundaryless.boundary_eq_empty (e x)
  refine ⟨g, hg.of_homeomorph (Homeomorph.trans ?_ e.symm)⟩
  exact (Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ (e x))).trans
    (Homeomorph.Set.univ _)

/-- The classes of maps to the circle of a compact connected Riemann surface have rank twice the
genus. -/
theorem exists_isOfType_and_finrank_H1 : ∃ g : ℕ, Surface.IsOfType X g 0 0 ∧
    Module.Finite ℤ (Bruschlinsky.H1 X) ∧ finrank ℤ (Bruschlinsky.H1 X) = 2 * g := by
  obtain ⟨g, hg⟩ := exists_isOfType X
  exact ⟨g, hg, hg.finrank_H1.1, hg.finrank_H1.2.2 rfl⟩

end FurtherProofs.DInvariant.StableMappingClass.Moduli
