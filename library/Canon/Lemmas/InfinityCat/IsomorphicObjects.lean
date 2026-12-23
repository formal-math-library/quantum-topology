import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Isomorphic objects of an infinity-category

## Main definition and results

* `InfinityCat.AreIsoObjects`: two objects are isomorphic.
* `InfinityCat.AreIsoObjects.of_map`, `InfinityCat.IsEquivalence.exists_areIsoObjects`: equivalences
  detect isomorphic objects and reach all objects up to isomorphism.
* `InfinityCat.AreIsoObjects.op`: opposites.
-/

universe u

open CategoryTheory Simplicial SSet

namespace InfinityCat

/-- Two objects of an infinity-category are isomorphic. -/
def AreIsoObjects (X : SSet.{u}) (x y : X _⦋0⦌) : Prop :=
  Nonempty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x ≅
    Truncated.HomotopyCategory.mk y)

variable {X Y : SSet.{u}} {x y z : X _⦋0⦌}

namespace AreIsoObjects

/-- Every object is isomorphic to itself. -/
theorem refl (x : X _⦋0⦌) : AreIsoObjects X x x := ⟨Iso.refl _⟩

/-- The relation is symmetric. -/
theorem symm (h : AreIsoObjects X x y) : AreIsoObjects X y x := h.map Iso.symm

/-- The relation is transitive. -/
theorem trans (h : AreIsoObjects X x y) (h' : AreIsoObjects X y z) : AreIsoObjects X x z :=
  h.elim fun i => h'.map fun j => i ≪≫ j

/-- Functors keep isomorphic objects. -/
theorem map (h : AreIsoObjects X x y) (f : X ⟶ Y) : AreIsoObjects Y (f.app _ x) (f.app _ y) := by
  obtain ⟨i⟩ := h
  exact ⟨(hoFunctor.map f).toFunctor.mapIso i⟩

/-- Equivalences detect isomorphic objects. -/
theorem of_map {f : X ⟶ Y} (hf : IsEquivalence f)
    (h : AreIsoObjects Y (f.app _ x) (f.app _ y)) : AreIsoObjects X x y := by
  have := isEquivalence_hoFunctor_map hf
  obtain ⟨i⟩ := h
  exact ⟨(hoFunctor.map f).toFunctor.preimageIso i⟩

end AreIsoObjects

/-- Equivalences reach all objects up to isomorphism. -/
theorem IsEquivalence.exists_areIsoObjects {f : X ⟶ Y} (hf : IsEquivalence f) (y : Y _⦋0⦌) :
    ∃ x, AreIsoObjects Y (f.app _ x) y := by
  have := isEquivalence_hoFunctor_map hf
  obtain ⟨x, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := (hoFunctor.map f).toFunctor)
    (Truncated.HomotopyCategory.mk (V := (truncation 2).obj Y) y)
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
  exact ⟨x, ⟨i⟩⟩

/-- Naturally equivalent functors have isomorphic values. -/
theorem AreNaturallyEquivalent.areIsoObjects [Quasicategory X] [Quasicategory Y] {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent f g) (x : X _⦋0⦌) : AreIsoObjects Y (f.app _ x) (g.app _ x) := by
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  exact ⟨i.app (Truncated.HomotopyCategory.mk x)⟩

/-- The ends of an invertible edge are isomorphic. -/
theorem areIsoObjects_of_isInvertibleEdge [Quasicategory X] {e : Edge x y}
    (h : X.IsInvertibleEdge e.edge) : AreIsoObjects X x y := by
  have := (isInvertibleEdge_iff_isIso_homMk e).1 h
  exact ⟨asIso (Truncated.HomotopyCategory.homMk e.toTruncated)⟩

/-- Isomorphic objects are the ends of an invertible edge. -/
theorem AreIsoObjects.exists_edge [Quasicategory X] (h : AreIsoObjects X x y) :
    ∃ e : Edge x y, X.IsInvertibleEdge e.edge := by
  obtain ⟨i⟩ := h
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
  exact ⟨e, (isInvertibleEdge_iff_isIso_homMk e).2 (he ▸ i.isIso_hom)⟩

/-- Isomorphic objects are isomorphic in the opposite infinity-category. -/
theorem AreIsoObjects.op [Quasicategory X] [Quasicategory X.op] (h : AreIsoObjects X x y) :
    AreIsoObjects X.op (opObjEquiv.symm x) (opObjEquiv.symm y) := by
  obtain ⟨e, he⟩ := h.exists_edge
  exact (areIsoObjects_of_isInvertibleEdge ((isInvertibleEdge_iff_edge (opEdge e)).1
    ((isInvertibleEdge_opEdge_iff e).2 ((isInvertibleEdge_iff_edge e).2 he)))).symm

end InfinityCat
