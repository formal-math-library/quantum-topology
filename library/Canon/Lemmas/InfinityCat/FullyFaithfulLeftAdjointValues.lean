import Canon.InfinityCat.EssentialImage
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.MappingClassesPoint
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.Operators.IndExtension
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Values of fully faithful left adjoints

If a functor `G` of quasicategories has a fully faithful left adjoint, an object `d` in the
essential image of that adjoint is the value of every left adjoint at any object equivalent to
`G d`.  Unit objects of a symmetric monoidal infinity-category are equivalent.

## Main results

* `InfinityCat.IsLeftAdjoint.exists_isInvertibleEdge_app`: left adjoints have equivalent values.
* `InfinityCat.IsLeftAdjoint.exists_edge_app_of_mem_essentialImage`.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsUnitObject.exists_isInvertibleEdge`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {L L' : C ⟶ D} {G : D ⟶ C}

/-- Two left adjoints of one functor have equivalent values. -/
theorem IsLeftAdjoint.exists_isInvertibleEdge_app (h : IsLeftAdjoint L G)
    (h' : IsLeftAdjoint L' G) (x : C _⦋0⦌) :
    ∃ e : Edge (L.app _ x) (L'.app _ x), IsInvertibleEdge e := by
  obtain ⟨u, -, -, hu⟩ := h
  obtain ⟨u', -, -, hu'⟩ := h'
  obtain ⟨e, -, he⟩ := hu x
  obtain ⟨e', -, he'⟩ := hu' x
  exact he.exists_isInvertibleEdge he'

/-- An object in the essential image of a fully faithful left adjoint of `G` is the value of every
left adjoint of `G` at the objects equivalent to its image under `G`. -/
theorem IsLeftAdjoint.exists_edge_app_of_mem_essentialImage (h : IsLeftAdjoint L G)
    (h' : IsLeftAdjoint L' G) (hff : IsFullyFaithful L') {d : D _⦋0⦌}
    (hd : d ∈ (essentialImage L').obj (op ⦋0⦌)) {v : C _⦋0⦌}
    (hv : Nonempty (HomotopyCategory.mk (V := (truncation 2).obj C) (G.app _ d) ≅
      HomotopyCategory.mk v)) :
    ∃ e : Edge (L.app _ v) d, IsInvertibleEdge e := by
  obtain ⟨w, a, ha⟩ := (vertex_mem_fullSubcomplex_iff _).1 hd
  let i₀ := @asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class a).1 ha)
  obtain ⟨b, hb⟩ := h.exists_isInvertibleEdge_app h' v
  have : IsIso (HomotopyCategory.homMk b.toTruncated) := (isInvertibleEdge_iff_isIso_class b).1 hb
  let C₁ : SSet.QCat.{u} := ⟨C, inferInstance⟩
  let D₁ : SSet.QCat.{u} := ⟨D, inferInstance⟩
  let F₁ : C₁ ⟶ D₁ := ObjectProperty.homMk L'
  let G₁ : D₁ ⟶ C₁ := ObjectProperty.homMk G
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := F₁) (G := G₁) h'
  let A := adj.homotopyCategoryAdjunction
  have : (HoCat.functor F₁).Full := ⟨fun {X Y} f => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
    exact (MappingClass.bijective_map_of_isHomotopyEquivalence L' (isFullyFaithful_iff.1 hff x y)).2
      f⟩
  have : (HoCat.functor F₁).Faithful := ⟨fun {X Y} => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
    exact (MappingClass.bijective_map_of_isHomotopyEquivalence L'
      (isFullyFaithful_iff.1 hff x y)).1⟩
  obtain ⟨i⟩ := hv
  have : IsIso A.unit := A.unit_isIso_of_L_fully_faithful
  let j : HomotopyCategory.mk (V := (truncation 2).obj C) w ≅ HomotopyCategory.mk v :=
    (asIso A.unit).app _ ≪≫ (HoCat.functor G₁).mapIso i₀ ≪≫ i
  exact exists_isInvertibleEdge_of_iso (asIso (HomotopyCategory.homMk b.toTruncated) ≪≫
    (HoCat.functor F₁).mapIso j.symm ≪≫ i₀)

/-- Any two unit objects are equivalent. -/
theorem SymmetricMonoidalInfinityCategory.IsUnitObject.nonempty_iso
    {C : SymmetricMonoidalInfinityCategory.{u}} {x y : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (hx : C.IsUnitObject x) (hy : C.IsUnitObject y) :
    Nonempty (HomotopyCategory.mk (V := (truncation 2).obj (underlying C.proj : SSet.{u})) x ≅
      HomotopyCategory.mk y) := by
  obtain ⟨z, hz, e, he⟩ := Operators.exists_edge_of_isUnitObject hx
  obtain ⟨z', hz', e', he'⟩ := Operators.exists_edge_of_isUnitObject hy
  exact Operators.nonempty_iso_of_isCoCartesianEdge_pt_zero hz hz' e e' he he'

end InfinityCat

end
