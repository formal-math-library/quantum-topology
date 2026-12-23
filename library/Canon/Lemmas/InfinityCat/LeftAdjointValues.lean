import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses

/-!
# Values of a left adjoint

A left adjoint sends an object to the one that corepresents the arrows from it to values of the
right adjoint.  This may be tested in the homotopy categories.

See more: Lurie, *Higher topos theory*, Section 5.2.2.

## Main results

* `InfinityCat.IsLeftAdjoint.exists_isInvertibleEdge`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

/-- Objects that corepresent the same arrows to values of a functor are isomorphic. -/
private theorem nonempty_iso_of_bijective {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C}
    {x : C} {a b : D} {v : x ⟶ G.obj a} {w : x ⟶ G.obj b}
    (hv : ∀ y, Function.Bijective fun g : a ⟶ y => v ≫ G.map g)
    (hw : ∀ y, Function.Bijective fun g : b ⟶ y => w ≫ G.map g) : Nonempty (a ≅ b) := by
  obtain ⟨f, hf⟩ := (hv b).2 w
  obtain ⟨g, hg⟩ := (hw a).2 v
  exact ⟨f, g, (hv _).1 (by simp [reassoc_of% hf, hg]), (hw _).1 (by simp [reassoc_of% hg, hf])⟩

/-- **Values of a left adjoint** are the objects that corepresent the arrows to values of the right
adjoint in the homotopy category. -/
theorem IsLeftAdjoint.exists_isInvertibleEdge {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {F : C ⟶ D} {G : D ⟶ C} (h : IsLeftAdjoint F G) {x : C _⦋0⦌} {a : D _⦋0⦌}
    {e : Edge x (G.app _ a)} (he : ∀ y : D _⦋0⦌, Function.Bijective
      fun g : HomotopyCategory.mk (V := (truncation 2).obj D) a ⟶ HomotopyCategory.mk y =>
        HomotopyCategory.homMk e.toTruncated ≫
          (mapHomotopyCategory ((truncation 2).map G)).map g) :
    ∃ g : Edge (F.app _ x) a, IsInvertibleEdge g := by
  obtain ⟨u, -, -, hu⟩ := h
  obtain ⟨v, -, hv⟩ := hu x
  obtain ⟨i⟩ := nonempty_iso_of_bijective (G := mapHomotopyCategory ((truncation 2).map G))
    (fun y => (HomotopyCategory.mk_surjective y).elim fun y hy => hy ▸ hv.bijective_homMk y)
    (fun y => (HomotopyCategory.mk_surjective y).elim fun y hy => hy ▸ he y)
  exact exists_isInvertibleEdge_of_iso i

end InfinityCat
