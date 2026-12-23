import Canon.Lemmas.HigherCat.HoCatMonoid
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.BicharacterLoops
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj

/-!
# A monoid as a category with one object, seen two directions deep

A monoid `M` is a category with one object; its nerve, constant in a second direction, is a 2-uple
simplicial space whose object has the elements of `M` as endomorphisms and only identities between
them.

## Main definitions

* `HigherFusion.MonoidEndomorphisms.space M`: the 2-uple simplicial space.
* `HigherFusion.MonoidEndomorphisms.chainElement`: the element of an edge of a simplex.
* `HigherFusion.MonoidEndomorphisms.realizeEndomorphisms M`: the endomorphisms of the object as
  the elements of `M`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.MonoidEndomorphisms

variable (M : Type u) [Monoid M]

/-- The nerve of the category with one object of a monoid. -/
abbrev simplices : SSet.{u} := nerve (SingleObj M)

/-- The nerve of a monoid, constant in a second direction. -/
def space : NUpleSimplicialSpace.{u} 2 :=
  (discreteSpace.obj (simplices M)).extension

/-- The object of the space. -/
def point : (space M).Obj :=
  (ComposableArrows.mk₀ (SingleObj.star M) : (simplices M) _⦋0⦌)

/-- The level at a first index is the set of simplices. -/
def levelIso (a : SimplexCategory) :
    (space M).curry.obj (op a) ≅ discreteSpace.obj (discrete.obj ((simplices M).obj (op a))) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {j j'} f => by
    change discrete.map ((simplices M).map (𝟙 (op a))) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    simp

/-- The level isomorphisms carry a structure map to itself. -/
theorem levelIso_naturality {a a' : SimplexCategory} (φ : a' ⟶ a) :
    (space M).curry.map φ.op ≫ (levelIso M a').hom =
      (levelIso M a).hom ≫ discreteSpace.map (discrete.map ((simplices M).map φ.op)) :=
  NatTrans.ext (funext fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The levels at a first index `0` are points. -/
def isTerminalFirst (j : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsTerminal (((space M).curry.obj (op ⦋0⦌)).obj j) :=
  IsTerminal.ofUniqueHom
    (fun _ => SSet.const (ComposableArrows.mk₀ (SingleObj.star M) : (simplices M) _⦋0⦌))
    fun K f => by
      ext i x
      exact ComposableArrows.ext₀ rfl

variable {M}

/-- The element of `M` of the edge of a simplex between two of its vertices. -/
def chainElement {a : SimplexCategory} (F : (simplices M).obj (op a)) (i j : Fin (a.len + 1))
    (h : i ≤ j) : M :=
  (show Fin (a.len + 1) ⥤ SingleObj M from F).map (homOfLE h)

/-- The element of a composite edge is the product, the later edge first. -/
theorem chainElement_comp {a : SimplexCategory} (F : (simplices M).obj (op a))
    {i j k : Fin (a.len + 1)} (h : i ≤ j) (h' : j ≤ k) :
    chainElement F j k h' * chainElement F i j h = chainElement F i k (h.trans h') :=
  ((show Fin (a.len + 1) ⥤ SingleObj M from F).map_comp (homOfLE h) (homOfLE h')).symm

/-- The element of a degenerate edge is the unit. -/
theorem chainElement_refl {a : SimplexCategory} (F : (simplices M).obj (op a))
    (i : Fin (a.len + 1)) : chainElement F i i le_rfl = 1 :=
  (show Fin (a.len + 1) ⥤ SingleObj M from F).map_id i

variable (M)

/-- The element of the edge of a `1`-simplex. -/
def edgeElement (F : (simplices M) _⦋1⦌) : M :=
  chainElement (a := ⦋1⦌) F (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)

theorem bijective_edgeElement : Function.Bijective (edgeElement M) := by
  refine ⟨fun F G h => ?_, fun m => ⟨ComposableArrows.mk₁ (X₀ := SingleObj.star M)
    (X₁ := SingleObj.star M) m, rfl⟩⟩
  refine ComposableArrows.ext₁ rfl rfl ?_
  simpa [edgeElement, chainElement, ComposableArrows.hom, ComposableArrows.map'] using h

/-- The elements of the monoid with only identities, from the homotopy category of a set of them. -/
def toElements {S : Type u} (f : S → M) :
    hoCat (discreteSpace.obj (discrete.obj S)) ⥤ Discrete M where
  obj p := ⟨f (discreteEl S p)⟩
  map {p q} u := Discrete.eqToHom (congrArg (fun r => f (discreteEl S r))
    (hoCat.exists_eq_eqToHom_of_discrete S u).choose)

/-- A bijection onto the monoid gives an equivalence. -/
theorem isEquivalence_toElements {S : Type u} {f : S → M} (hf : Function.Bijective f) :
    (toElements M f).IsEquivalence where
  faithful := ⟨fun {p q} u v _ => (hoCat.subsingleton_hom_of_discrete S p q).elim u v⟩
  full := ⟨fun {p q} u => by
    have h : p = q := by
      obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 p
      obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q
      exact congrArg _ (hf.1 (Discrete.eq_of_hom u))
    exact ⟨eqToHom h, Subsingleton.elim _ _⟩⟩
  essSurj := ⟨fun m => by
    obtain ⟨s, hs⟩ := hf.2 m.as
    exact ⟨hoCat.mk (X := discreteSpace.obj (discrete.obj S)) s,
      ⟨eqToIso (Discrete.ext hs)⟩⟩⟩

/-- The endomorphisms of the object, read as simplices. -/
def arrowFst : homSpace (space M) (point M) (point M) ⟶
    discreteSpace.obj (discrete.obj ((simplices M) _⦋1⦌)) :=
  homSpaceFst (space M) (point M) (point M) ≫ (levelIso M ⦋1⦌).hom

theorem isIso_arrowFst : IsIso (arrowFst M) :=
  @IsIso.comp_isIso _ _ _ _ _ _ _
    (isIso_homSpaceFst (space M) (point M) (point M) (isTerminalFirst M)) inferInstance

/-- The endomorphisms of the object as elements of the monoid. -/
def realizeEndomorphisms : hoCat (homSpace (space M) (point M) (point M)) ⥤ Discrete M :=
  hoCat.map (arrowFst M) ⋙ toElements M (edgeElement M)

theorem isEquivalence_realizeEndomorphisms : (realizeEndomorphisms M).IsEquivalence := by
  have := isIso_arrowFst M
  have := isEquivalence_hoCat_map_of_isIso (arrowFst M)
  have := isEquivalence_toElements M (bijective_edgeElement M)
  unfold realizeEndomorphisms
  infer_instance

end HigherFusion.MonoidEndomorphisms
