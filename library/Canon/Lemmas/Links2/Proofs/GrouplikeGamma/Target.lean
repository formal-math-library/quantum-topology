/-
Grouplike targets and group-local maps, in the proofs and officially.
-/
import Canon.CobordismProgram.Excision.Proofs.GroupLocal
import Canon.Lemmas.Links2.GrouplikeGamma.Replacement

/-!
# Grouplike targets and group-local maps

The proofs of the program on cobordisms use grouplike targets, the maps that all of them see as
equivalences, and the diagrams whose Kan replacement is a grouplike target. These are the official
grouplike functors, the group completion equivalences and the very special functors.

## Main results

* `Published2.Links.GrouplikeGamma.isGrouplikeTarget_iff`: the grouplike functors.
* `Published2.Links.GrouplikeGamma.isGroupLocal_iff`: the group completion equivalences.
* `Published2.Links.GrouplikeGamma.isGrouplikeSpecial_iff`: the very special functors.
-/

open CategoryTheory HigherCat CobordismProgram.Excision CobordismLow
open Published2.GrouplikeGamma (IsGrouplike IsGroupEquivalence IsVerySpecial)

namespace Published2.Links.GrouplikeGamma

variable {N : ℕ}

/-- The grouplike targets of the proofs are the grouplike functors. -/
theorem isGrouplikeTarget_iff {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} :
    IsGrouplikeTarget C ↔ IsGrouplike C :=
  ⟨fun h => ⟨⟨h.target.segal, h.target.special⟩, fun m k => h.target.kan (m, k), h.invertible⟩,
    fun h => ⟨⟨fun d => h.kanComplex d.1 d.2, h.isSymmetricMonoidalUple.2,
      h.isSymmetricMonoidalUple.1⟩, h.isInvertibleObj⟩⟩

/-- The group-local maps of the proofs are the group completion equivalences. -/
theorem isGroupLocal_iff {X Y : Local.Diagram N} (α : X ⟶ Y) :
    IsGroupLocal α ↔ IsGroupEquivalence (Functor.curry.map α) := by
  have key : IsGroupEquivalence (Functor.curry.map α) ↔
      IsGroupLocal (Functor.uncurry.map (Functor.curry.map α)) :=
    forall_congr' fun C => imp_congr_left isGrouplikeTarget_iff.symm
  rw [key]
  let e := Functor.currying (C := SegalGamma) (D := (Fin N → SimplexCategory)ᵒᵖ) (E := SSet.{0})
  have he (Z : Local.Diagram N) : IsGroupLocal (e.counitIso.hom.app Z) :=
    isGroupLocal_of_isLocal (Local.isLocal_of_levelwise fun _ => isWeakEquivalence_of_isIso _)
  have he' (Z : Local.Diagram N) : IsGroupLocal (e.counitIso.inv.app Z) :=
    isGroupLocal_of_isLocal (Local.isLocal_of_levelwise fun _ => isWeakEquivalence_of_isIso _)
  exact ⟨fun h => .of_square (e.counitIso.inv.naturality α) (he' X) (he' Y) h,
    fun h => .of_square (e.counitIso.hom.naturality α) (he X) (he Y) h⟩

/-- The diagrams whose Kan replacement is a grouplike target are the very special functors. -/
theorem isGrouplikeSpecial_iff {A : Local.Diagram N} :
    IsGrouplikeSpecial A ↔ IsVerySpecial (Functor.curry.obj A) :=
  isGrouplikeTarget_iff.trans (Published2.GrouplikeGamma.isVerySpecial_iff_of_levelwise
    (Functor.curry.map (Functor.whiskerLeft A kanReplacementUnit))
    (fun _ _ => kanComplex_kanReplacement_obj _)
    fun _ _ => isWeakEquivalence_kanReplacementUnit_app _).symm

end Published2.Links.GrouplikeGamma
