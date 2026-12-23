/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Exists
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Isotopy
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Witnesses.Trinions
import Canon.Surface.LegoGraph

/-!
# Standard marking classes and maximal markings

A marking by graphs is maximal when all its pieces are trinions.  Each maximal marking is the tripod
form of a standard marking by seams, and this gives a map onto the standard marking classes.  Two
maximal markings have the same image exactly when an isotopy carries one to the other up to the
choice of the distinguished edges.

## Main definition

* `FurtherNotions.LegoGraph.IsMaximal`: the maximal markings.

## Main result

* `FurtherNotions.LegoGraph.exists_standardMarkingClass`: the map and its fibres.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace FurtherNotions.LegoGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S}

/-- The marking by graphs is *maximal*: each of its pieces is a trinion. -/
def IsMaximal (N : FurtherTheory.Marking X) : Prop :=
  ∀ P, IsCutComponent I N.curves P → IsOfType P 0 0 3

/-- The marking `N'` is the image of `N` under an isotopy that fixes the boundary, up to the choice
of the distinguished edges. -/
def SameTripods (N N' : FurtherTheory.Marking X) : Prop :=
  ∃ k : Homeomorph.fixing (I.boundary S),
    k ∈ Homeomorph.isotopicToOne (Homeomorph.fixing (I.boundary S)) ∧
      N'.curves = (fun c => (k : S ≃ₜ S) '' c) '' N.curves ∧
      N'.points = (k : S ≃ₜ S) '' N.points ∧ N'.edges = (fun A => (k : S ≃ₜ S) '' A) '' N.edges

/-- The pieces of a tripod form are trinions. -/
theorem IsTripodForm.isMaximal {M : Surface.Marking X} {N : FurtherTheory.Marking X}
    (h : IsTripodForm M N) : IsMaximal N := fun P hP => by
  rw [h.1] at hP
  exact BordismPresentation.Markings.IsPants.isOfType (M := M) hP

/-- **Standard marking classes are maximal markings up to isotopy and the choice of the
distinguished edges.**  There is a map from the maximal markings by graphs onto the standard marking
classes which sends each tripod form of a standard marking to the class of that marking.  Two
maximal markings have the same image exactly when an isotopy that fixes the boundary carries the
cuts, their marked points and the edges of one to those of the other. -/
theorem exists_standardMarkingClass [FiniteDimensional ℝ E] :
    ∃ f : {N : FurtherTheory.Marking X // IsMaximal N} → StandardMarkingClass X,
      Function.Surjective f ∧
      (∀ (M : Surface.Marking X) N, IsTripodForm M N.1 → (f N).toMarkingClass = M.toClass) ∧
      ∀ N N', f N = f N' ↔ SameTripods N.1 N'.1 := by
  choose m hm hmN using fun N : {N : FurtherTheory.Marking X // IsMaximal N} =>
    exists_isStandard_of_isOfType N.2
  have hcl : ∀ (M : Surface.Marking X) N, IsTripodForm M N.1 → (m N).toClass = M.toClass :=
    fun M N h => (toClass_eq_iff (hmN N) h).2 ((toClass_eq_iff h h).1 rfl)
  refine ⟨fun N => ⟨(m N).toClass, m N, rfl, hm N⟩, fun a => ?_, hcl, fun N N' =>
    Subtype.ext_iff.trans (toClass_eq_iff (hmN N) (hmN N'))⟩
  obtain ⟨_, M, rfl, hM⟩ := a
  obtain ⟨N, hN⟩ := exists_isTripodForm hM
  exact ⟨⟨N, hN.isMaximal⟩, Subtype.ext (hcl M _ hN)⟩

end FurtherNotions.LegoGraph
