/-
Lemmas only: torsion structures and torsion generators of closed three-manifolds.
-/
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Canon.Lemmas.EulerStructure.PunctureMove
import Canon.Lemmas.FloerTheory.TorsionGrading.SelfConjugate
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.NonzeroPlus
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RealisedPlus
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.FrameExists

/-!
# Torsion generators

The first field of a frame of a closed three-manifold turns into its opposite in the plane of the
first two fields, so its `Spin^c` structure is self-conjugate and its first Chern class is torsion.
The Floer homology of a torsion structure is not zero, so every admissible diagram has a generator
in such a structure.

## Main results

* `FurtherNotions.KnotFloer.exists_hasTorsionChernClass`: the structure.
* `FurtherNotions.KnotFloer.exists_isTorsionAt`: the generator.
-/

open Set Function HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading SmoothEulerStructure
open FloerAnalysis.AnalyticBridge (pointed)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **A torsion structure.**  A closed connected three-manifold has a `Spin^c` structure whose first
Chern class is torsion. -/
theorem exists_hasTorsionChernClass [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y) :
    ∃ s, HasTorsionChernClass o s := by
  obtain ⟨e, he⟩ := SpinClass.exists_isLocalFrameOn o
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have hc : ∀ i, Continuous fun x => (⟨x, e i x⟩ : TangentBundle (𝓡 3) Y) := fun i =>
    continuousOn_univ.1 (he.contMDiffOn i).continuousOn
  have hne : ∀ (r s : ℝ) (x : Y), r • e 0 x + s • e 1 x = 0 → r = 0 ∧ s = 0 := fun r s x h => by
    have h1 := Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ x)) ![r, s, 0]
      (by simpa [Fin.sum_univ_three] using h)
    exact ⟨h1 0, h1 1⟩
  have hu : IsRelativeVectorField (𝓡 3) (e 0) := ⟨hc 0, fun x h => by
    simpa using (hne 1 0 x (by simpa using h)).1, fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim⟩
  refine ⟨.mk (e 0) hu, FloerTheory.TorsionGrading.hasTorsionChernClass_of_conj_eq o ?_⟩
  obtain ⟨x₀⟩ : Nonempty Y := inferInstance
  refine (conj_mk_eq_mk_neg hu).trans (Quotient.sound (homologous_of_homotopy_off_point hu hu.neg x₀
    (F := fun t x => Real.cos (π * t) • e 0 x + Real.sin (π * t) • e 1 x) ?_ ?_ ?_).symm)
  · exact (Manifold.continuous_tangent_smul_add_smul ((hc 0).comp continuous_snd)
      ((hc 1).comp continuous_snd) (by fun_prop) (by fun_prop)).continuousOn
  · intro t _ x _ h
    obtain ⟨h1, h2⟩ := hne _ _ x h
    have := Real.sin_sq_add_cos_sq (π * t)
    simp [h1, h2] at this
  · intro x _
    simp

/-- **A torsion generator.**  An admissible diagram has a generator of a torsion structure. -/
theorem exists_isTorsionAt {D : AnalyticDiagram o} (hd : 0 < D.genus + 1 - 1)
    (hD : (pointed D hd).IsAdmissible) : ∃ x, IsTorsionAt (pointed D hd) x := by
  have := D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
  obtain ⟨t, ht⟩ := exists_hasTorsionChernClass o
  obtain ⟨J, h, hne⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (FloerTheory.TorsionNonvanishing.hasNonzeroPlus D t ht (by omega)
      (FloerTheory.TorsionNonvanishing.isAdmissibleFor_plus hD t))
  obtain ⟨x, hx⟩ := nonempty_of_ne_zero hne
  exact ⟨x, isTorsionAt_of_mem_spinGenerators ht D hd hx⟩

end FurtherNotions.KnotFloer

end
