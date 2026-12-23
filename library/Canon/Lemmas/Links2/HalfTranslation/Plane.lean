/-
The half-translation structures of the plane and of transverse pairs of measured foliations.
-/
import Canon.Published2.HalfTranslation.Basic
import Canon.Surface.MeasuredFoliationPair
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Examples of half-translation structures

## Main definitions

* `Published2.Links.HalfTranslation.plane`: the plane.
* `Published2.Links.HalfTranslation.ofFoliations`: a transverse pair of measured foliations.
-/

open Filter Set
open Published2.HalfTranslation
open scoped Topology

namespace Published2.Links.HalfTranslation

/-- The plane with its one natural chart. -/
def plane : FlatStructure ℂ where
  t2Space := inferInstance
  singular := ∅
  charts := {OpenPartialHomeomorph.refl ℂ}
  eventually_notMem_singular x := Eventually.of_forall fun _ => notMem_empty _
  exists_chart x _ := ⟨_, rfl, mem_univ x⟩
  compatible e he e' he' x _ := by
    rw [mem_singleton_iff] at he he'
    subst he he'
    exact ⟨1, 0, Eventually.of_forall fun w => by simp⟩
  prongs q hq := absurd hq (notMem_empty q)

/-- The half-translation structure that a transverse pair of measured foliations gives the
punctured surface. -/
def ofFoliations {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
    (F : Surface.TransverseMeasuredFoliations ι) : FlatStructure S where
  t2Space := have := F.t2Space; F.isOpenEmbedding.isEmbedding.t2Space
  singular := F.singular
  charts := F.charts
  eventually_notMem_singular x := by
    have := F.t2Space
    have : T2Space S := F.isOpenEmbedding.isEmbedding.t2Space
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [(F.finite_singular.subset
      (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds (by simp)] with y hy hne hs
    exact hy ⟨hs, hne⟩
  exists_chart := F.exists_chart
  compatible := F.compatible
  prongs q hq := by
    obtain ⟨p, h, -, hp, hs, h0, hpr⟩ := F.prongs (ι q) (Or.inl (mem_image_of_mem _ hq))
    have : Nonempty S := ⟨q⟩
    exact ⟨p, hp (mem_image_of_mem _ hq), (F.isOpenEmbedding.toOpenPartialHomeomorph ι).trans h,
      ⟨mem_univ _, hs⟩, h0, fun e he x hx hxh => hpr e he x hx hxh.2⟩

end Published2.Links.HalfTranslation
