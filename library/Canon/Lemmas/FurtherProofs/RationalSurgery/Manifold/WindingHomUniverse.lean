/-
Classes of circle-valued maps on manifolds of any universe.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.SingularHomology.UniverseCongr
import Mathlib.Topology.Instances.Shrink
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Classes of circle-valued maps on manifolds of any universe

The existence and the realisation of classes of maps to the circle are proved for spaces of the
lowest universe.  A compact manifold of any universe is homeomorphic to such a space, and classes
of maps to the circle are carried along homeomorphisms.
-/

universe u

open CategoryTheory Set Simplicial Opposite
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

include I in
omit [IsManifold I ∞ M] in
/-- A compact manifold is small. -/
theorem small_of_compactSpace : Small.{0} M := by
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact H M
  obtain ⟨B, hB, -, hBb⟩ := TopologicalSpace.exists_countable_basis M
  have : Countable B := hB.to_subtype
  refine small_of_injective (f := fun x (U : B) => x ∈ (U : Set M)) fun x y hxy => ?_
  exact inseparable_iff_eq.1
    (hBb.inseparable_iff.2 fun U hU => iff_of_eq (congrFun hxy ⟨U, hU⟩))

include I in
omit [IsManifold I ∞ M] in
/-- The first homology of a compact manifold is finitely generated. -/
theorem finite_homology_one_of_compact [IsManifold I ∞ M] :
    Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  have := small_of_compactSpace I (M := M)
  let φ : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := φ.chartedSpacePullback (H := H)
  have : T2Space (Shrink.{0} M) := φ.symm.t2Space
  have : CompactSpace (Shrink.{0} M) := φ.symm.compactSpace
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace I (Shrink.{0} M)
  exact (Module.Finite.equiv_iff (singularHomologyCongr ℤ φ 1)).1 (hN.1 1)

end FurtherProofs.RationalSurgery.Manifold
