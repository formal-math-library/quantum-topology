/-
Isotopies of a surface that fix only the marked points of the boundary.
-/
import Canon.Lemmas.FurtherTheory.GraphMarking.NearBoundary
import Canon.Lemmas.KhovanovRozansky.IsotopyCalculus
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.TopManifold.ExtendBoundaryIsotopy
import Canon.Lemmas.TopManifold.ModelWithCorners
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Isotopies that fix the marked points

An isotopy of a surface through homeomorphisms that fix the marked points may turn the boundary
circles in themselves.  A marking meets the boundary only in marked points, so the isotopy can be
corrected near the boundary, off the marking, to one that fixes the boundary pointwise.  Hence both
kinds of isotopies give the same classes of markings.

## Main results

* `Surface.ESurface.exists_isotopicThrough_fixing_boundary`: the correction.
* `FurtherTheory.Marking.mk_eq_mk_iff`: the classes by isotopies that fix the marked points.
-/

open Set Topology Surface
open Homeomorph (IsotopicThrough fixing isotopicThrough_iff)
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

namespace Surface

/-- The boundary of a surface is its boundary as a topological manifold. -/
theorem ESurface.boundary_eq (X : ESurface I S) : TopManifold.boundary 2 S = I.boundary S := by
  have := X.t2Space
  have := X.compactSpace
  ext x
  rw [(TopManifold.isTopologicalManifold_of_model I S X.finrank_eq_two).mem_boundary_iff,
    boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two]
  rfl

/-- A homeomorphism of a surface keeps the boundary. -/
theorem ESurface.apply_mem_boundary_iff (X : ESurface I S) (h : S ≃ₜ S) {x : S} :
    h x ∈ I.boundary S ↔ x ∈ I.boundary S := by
  rw [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two]
  exact (isPlanarAt_homeomorph_iff h).not

/-- **Fixing the boundary.**  Let the closed set `Z` meet the boundary of a surface only in marked
points.  If `h` is isotopic to the identity through homeomorphisms that fix the marked points, then
some `g` that agrees with `h` on `Z` is so through homeomorphisms that fix the boundary. -/
theorem ESurface.exists_isotopicThrough_fixing_boundary (X : ESurface I S) {Z : Set S}
    (hZ : IsClosed Z) (hb : Z ∩ I.boundary S ⊆ X.markedPoints) {h : S ≃ₜ S}
    (hh : IsotopicThrough (fixing X.markedPoints) h 1) :
    ∃ g : S ≃ₜ S, IsotopicThrough (fixing (I.boundary S)) g 1 ∧ EqOn g h Z := by
  have := X.t2Space
  have := X.compactSpace
  have hS := TopManifold.isTopologicalManifold_of_model I S X.finrank_eq_two
  have := hS.1
  have : TopologicalSpace.MetrizableSpace S := inferInstance
  obtain ⟨F, hF0, hF1, hF⟩ := isotopicThrough_iff.1 hh.symm
  choose f hfP hf using hF
  have hfc : Continuous fun p : unitInterval × S => f p.1 p.2 :=
    F.continuous.congr fun p => (hf p.1 p.2).symm
  obtain ⟨k, hk, hk0, -, hop⟩ := TopManifold.exists_boundaryCollar hS
  have hB (t : unitInterval) (x : S) :
      x ∈ TopManifold.boundary 2 S ↔ (f t).symm x ∈ TopManifold.boundary 2 S := by
    rw [X.boundary_eq, X.apply_mem_boundary_iff]
  obtain ⟨K, hKc, hK0, hKY, hKZ⟩ := TopManifold.exists_isotopy_extending hk hk0 hop hZ
    (f := fun t => (f t).symm.subtype (hB t))
    (((KhovanovRozansky.IsotopyCalculus.continuous_symm_of_fixes f hfc isOpen_univ isCompact_univ
      Subset.rfl (by simp)).comp (continuous_id.prodMap continuous_subtype_val)).subtype_mk _)
    (fun y => Subtype.ext ((f 0).symm_apply_eq.2 ((hf 0 y).trans (hF0 y)).symm))
    fun t y hy => Subtype.ext ((f t).symm_apply_eq.2
      (hfP t y (hb ⟨hy, X.boundary_eq ▸ y.2⟩)).symm)
  refine ⟨f 1 * K 1, .symm (isotopicThrough_iff.2 ⟨⟨fun p => f p.1 (K p.1 p.2), ?_⟩, fun x => ?_,
    fun x => rfl, fun t => ⟨f t * K t, fun x hx => ?_, fun x => rfl⟩⟩), fun z hz => ?_⟩
  · exact hfc.comp (continuous_fst.prodMk hKc)
  · exact (congrArg (f 0) (hK0 x)).trans ((hf 0 x).trans (hF0 x))
  · exact (congrArg (f t) (hKY t ⟨x, X.boundary_eq ▸ hx⟩)).trans ((f t).apply_symm_apply x)
  · exact (congrArg (f 1) (hKZ 1 z hz)).trans ((hf 1 z).trans (hF1 z))

end Surface

/-- **Isotopic markings.**  Two markings have the same class exactly when an isotopy that fixes the
marked points, but may turn the boundary circles in themselves, carries one to the other. -/
theorem FurtherTheory.Marking.mk_eq_mk_iff {X : ESurface I S} {M M' : FurtherTheory.Marking X} :
    (⟦M⟧ : FurtherTheory.MarkingClass X) = ⟦M'⟧ ↔
      ∃ h : S ≃ₜ S, IsotopicThrough (fixing X.markedPoints) h 1 ∧ M.IsImage h M' := by
  refine Quotient.eq.trans ⟨?_, ?_⟩
  · rintro ⟨h, hh, hM⟩
    obtain ⟨F, hF0, hF1, hF⟩ := isotopicThrough_iff.1 hh
    exact ⟨h, isotopicThrough_iff.2 ⟨F, hF0, hF1, fun t => (hF t).imp fun k ⟨hk, hkF⟩ =>
      ⟨fun x hx => hk x (X.markedPoints_subset hx), hkF⟩⟩, hM⟩
  · rintro ⟨h, hh, h1, h2, h3, h4⟩
    obtain ⟨Z, hZ, hc, he, hb⟩ := M.exists_isClosed
    obtain ⟨g, hg, hgh⟩ := X.exists_isotopicThrough_fixing_boundary hZ hb hh
    have e {A : Set S} (hA : A ⊆ Z) : h '' A = g '' A := image_congr fun x hx => (hgh (hA hx)).symm
    have hE {A : Set S} (hA : A ∈ M.edges) := e ((subset_sUnion_of_mem hA).trans he)
    exact ⟨⟨g, hg.mem_left⟩, hg, h1.trans (image_congr fun c hc' =>
      e ((subset_sUnion_of_mem hc').trans hc)), h2.trans (e (M.points_subset.trans hc)),
      h3.trans (image_congr fun A hA => hE hA),
      h4.trans (image_congr fun A hA => hE (M.distinguished_subset hA))⟩
