/-
Compact sets of interior points lie in open pieces with the smooth structure of a small manifold.
-/
import Canon.Bridge.Proofs.Surface.ClosedModel

/-!
# Open pieces in the lowest universe

A compact set of interior points of an oriented Hausdorff manifold, in any universe and over any
model, lies in the image of an open embedding of a manifold without boundary, with countable basis
and in the lowest universe.

## Main results

* `FurtherProofs.CurveIsotopy.exists_openModel`
-/

noncomputable section

open Set Function Module Topology TopologicalSpace Canon
open scoped Manifold ContDiff

namespace FurtherProofs.CurveIsotopy

/-- A compact set of interior points lies in an open piece that is a manifold without boundary in
the lowest universe. -/
theorem exists_openModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}
    (hE : finrank ℝ E = m) (o : Manifold.Orientation I M) {K : Set M} (hK : IsCompact K)
    (hKi : ∀ x ∈ K, I.IsInteriorPoint x) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : SecondCountableTopology F)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) F) (_ : IsManifold (𝓡 m) ∞ F)
      (_ : ManifoldOrientation (𝓡 m) F) (f : F → M), IsLocalDiffeomorph (𝓡 m) I ∞ f ∧
        Injective f ∧ K ⊆ range f := by
  have hH : SecondCountableTopology H := I.secondCountableTopology
  -- finitely many charts cover the compact set
  obtain ⟨s, hsK, hs⟩ := hK.elim_nhds_subcover (fun x => (chartAt H x).source)
    fun x _ => chart_source_mem_nhds H x
  let U : Opens M := ⟨(⋃ x ∈ s, (chartAt H x).source) ∩ I.interior M,
    (isOpen_biUnion fun x _ => (chartAt H x).open_source).inter
      (I.isOpen_interior (n := ∞) (by simp))⟩
  have hKU : K ⊆ U := fun x hx => ⟨hs hx, hKi x hx⟩
  have hval : IsLocalDiffeomorph I I ∞ (Subtype.val : U → M) := U.isLocalDiffeomorph_val
  have : BoundarylessManifold I U := ⟨fun x =>
    ((hval x).isInteriorPoint_iff (by simp)).2 x.2.2⟩
  have : SecondCountableTopology U := by
    refine ChartedSpace.secondCountable_of_countable_cover H (s := {x : U | (x : M) ∈ s})
      (eq_univ_of_forall fun y => ?_) ((s.countable_toSet.preimage Subtype.val_injective))
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 y.2.1
    exact mem_iUnion₂.2 ⟨⟨x, hKU (hsK x hx)⟩, hx, by
      rwa [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]⟩
  obtain ⟨M₁, _, _, _, o₁, Φ, -⟩ := (o.restrictOpens U).exists_overEuclidean hE
  have : T2Space M₁ := Φ.toHomeomorph.t2Space
  have : SecondCountableTopology M₁ := Φ.toHomeomorph.symm.secondCountableTopology
  have : LocallyCompactSpace M₁ :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin m)) M₁
  obtain ⟨g, hg⟩ := exists_embedding_l_infty M₁
  obtain ⟨hc, hm, o₀, Ψ, -, -⟩ := hg.toHomeomorph.symm.exists_orientation_pullback o₁
  have : SecondCountableTopology (range g) := hg.toHomeomorph.symm.secondCountableTopology
  refine ⟨range g, inferInstance, inferInstance, inferInstance, hc, hm, o₀.toOther,
    fun x => Φ.symm (Ψ x), fun x => ?_, Subtype.val_injective.comp
      (Φ.symm.injective.comp Ψ.injective), fun x hx => ?_⟩
  · exact (Ψ.isLocalDiffeomorph x).comp (K := I) (P := M)
      ((Φ.symm.isLocalDiffeomorph (Ψ x)).comp (K := I) (P := M) (hval _))
  · exact ⟨Ψ.symm (Φ ⟨x, hKU hx⟩), by simp⟩

end FurtherProofs.CurveIsotopy
