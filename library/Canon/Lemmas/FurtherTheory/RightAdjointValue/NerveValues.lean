import Canon.InfinityCat.RightAdjointValueAt
import Canon.Lemmas.FurtherTheory.RightAdjointValue.Nerve
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Values of right adjoints of functors of categories

For a functor `F` of categories a value at `d` of a right adjoint of the map of nerves is an
object `c` with a morphism `F c ⟶ d` through which every such morphism factors in exactly one way.

## Main results

* `FurtherTheory.RightAdjointValue.isRightAdjointValueAt_nerveMap_iff_isTerminal`
* `FurtherTheory.RightAdjointValue.isRightAdjointValueAt_nerveMap_iff_bijective`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FurtherTheory.RightAdjointValue

noncomputable section

variable {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D) (d : D)

/-- For a functor of categories a value at `d` of a right adjoint is the object of a terminal
morphism from a value of the functor to `d`. -/
theorem isRightAdjointValueAt_nerveMap_iff_isTerminal (c : C) :
    IsRightAdjointValueAt (nerveMap F) (nerveEquiv.symm d) (nerveEquiv.symm c) ↔
      ∃ ε : F.obj c ⟶ d, Nonempty (IsTerminal (CostructuredArrow.mk ε)) := by
  let e := asIso (toOverObjects F d)
  have hbase : ∀ s : CostructuredArrow F d, (overObjects.base (nerveMap F) _).app (op ⦋0⦌)
      ((toOverObjects F d).app (op ⦋0⦌) (nerveEquiv.symm s)) =
        (nerveEquiv.symm s.left : (nerve C) _⦋0⦌) := fun s =>
    (toOverObjects_fst F d _ _).trans (ComposableArrows.ext₀ rfl)
  have hterm : ∀ s : CostructuredArrow F d, SSet.IsHomTerminal
      (overObjects (nerveMap F) (nerveEquiv.symm d : (nerve D) _⦋0⦌))
      ((toOverObjects F d).app (op ⦋0⦌) (nerveEquiv.symm s)) ↔ Nonempty (IsTerminal s) :=
    fun s => (SSet.isHomTerminal_iff_of_iso e _).trans (SSet.isHomTerminal_nerve_iff_isTerminal s)
  constructor
  · rintro ⟨v, hv, hc⟩
    obtain ⟨w, rfl⟩ : ∃ w, e.hom.app _ w = v := ⟨e.inv.app _ v, by simp⟩
    obtain ⟨s, rfl⟩ := nerveEquiv.symm.surjective w
    obtain rfl : s.left = c := nerveEquiv.symm.injective ((hbase s).symm.trans hc)
    exact ⟨s.hom, (CostructuredArrow.eq_mk s) ▸ (hterm s).1 hv⟩
  · rintro ⟨ε, hε⟩
    exact ⟨(toOverObjects F d).app (op ⦋0⦌) (nerveEquiv.symm (CostructuredArrow.mk ε)),
      (hterm _).2 hε, hbase _⟩

/-- For a functor of categories a value at `d` of a right adjoint is an object `c` with a morphism
`F c ⟶ d` that gives bijections from the maps into `c` to the maps from values of `F` into `d`. -/
theorem isRightAdjointValueAt_nerveMap_iff_bijective (c : C) :
    IsRightAdjointValueAt (nerveMap F) (nerveEquiv.symm d) (nerveEquiv.symm c) ↔
      ∃ ε : F.obj c ⟶ d, ∀ a, Function.Bijective fun g : a ⟶ c => F.map g ≫ ε := by
  rw [isRightAdjointValueAt_nerveMap_iff_isTerminal]
  refine exists_congr fun ε => ⟨fun ⟨h⟩ a => ⟨fun g g' hg => ?_, fun f => ?_⟩, fun h => ?_⟩
  · exact congrArg CommaMorphism.left (h.hom_ext
      (CostructuredArrow.homMk g : CostructuredArrow.mk (F.map g ≫ ε) ⟶ CostructuredArrow.mk ε)
      (CostructuredArrow.homMk g' hg.symm))
  · exact ⟨(h.from (CostructuredArrow.mk f)).left, CostructuredArrow.w _⟩
  · choose g hg using fun X : CostructuredArrow F d => (h X.left).2 X.hom
    exact ⟨IsTerminal.ofUniqueHom (fun X => CostructuredArrow.homMk (g X) (hg X))
      fun X m => CostructuredArrow.hom_ext _ _ ((h X.left).1
        ((CostructuredArrow.w m).trans (hg X).symm))⟩

end

end FurtherTheory.RightAdjointValue
