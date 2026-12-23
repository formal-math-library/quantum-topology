import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Core

/-!
# The classification diagram of a category

For a category `C` and a natural number `n`, the chains of `n` composable arrows of `C`, that
is, the functors from the ordered set `[n]` to `C`, and their natural isomorphisms form a
groupoid. The nerves of these groupoids form a simplicial space: the relative nerve
`N(C, Iso C)` of the category `C` with its isomorphisms as weak equivalences, also called the
classification diagram of `C`. Its levels are Kan complexes.

When every arrow of `C` is an isomorphism, every chain of arrows is isomorphic to a constant
chain, so that all the structure maps of the classification diagram are weak homotopy
equivalences.

## Main definitions

* `HigherCat.isoNerve C`: the classification diagram `N(C, Iso C)` of a category `C`.

## Main statements

* `HigherCat.kanComplex_isoNerve_obj`: the levels of the classification diagram are Kan
  complexes.
* `HigherCat.isWeakEquivalence_isoNerve_map`: when every arrow of `C` is an isomorphism, the
  structure maps of the classification diagram are weak homotopy equivalences.
* `HigherCat.isoNerveCodiscreteIso`: the classification diagram of a codiscrete category, in
  terms of the nerves of the codiscrete categories on the sets of simplices of its nerve.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable (C : Type u) [Category.{v} C]

/-- Restriction of chains of composable arrows of a category along a map of simplices: a chain
of `n` arrows, a functor from `[n]`, is composed with the monotone map `[m] → [n]`. -/
def restrictChain {m n : SimplexCategory} (θ : m ⟶ n) :
    (Fin (n.len + 1) ⥤ C) ⥤ (Fin (m.len + 1) ⥤ C) :=
  (Functor.whiskeringLeft _ _ C).obj θ.toOrderHom.monotone.functor

/-- The classification diagram `N(C, Iso C)` of a category `C`: the simplicial space whose level
`n` is the nerve of the groupoid of the chains of `n` composable arrows of `C`, the functors
from `[n]` to `C`, and their natural isomorphisms. The structure maps restrict chains along the
maps of simplices. -/
def isoNerve : SimplicialObject SSet.{max u v} where
  obj n := nerve (Core (Fin (n.unop.len + 1) ⥤ C))
  map θ := nerveMap (restrictChain C θ.unop).core
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The levels of the classification diagram of a category are Kan complexes. -/
theorem kanComplex_isoNerve_obj (n : SimplexCategoryᵒᵖ) :
    SSet.KanComplex ((isoNerve C).obj n) :=
  kanComplex_nerve_of_groupoid _

/-! ### Categories in which every arrow is an isomorphism -/

/-- In a codiscrete category every arrow is an isomorphism. -/
instance (A : Type u) : IsGroupoid (Codiscrete A) where
  all_isIso _ := ⟨⟨⟨⟩, rfl, rfl⟩⟩

section IsGroupoid

variable [IsGroupoid C]

/-- When every arrow of `C` is an isomorphism, a chain of arrows is isomorphic to the constant
chain on its first object. -/
noncomputable def chainIsoConst {n : ℕ} (F : Fin (n + 1) ⥤ C) :
    (Functor.const (Fin (n + 1))).obj (F.obj 0) ≅ F :=
  NatIso.ofComponents (fun j => asIso (F.map (homOfLE (Fin.zero_le j)))) fun {i j} f => by
    change 𝟙 _ ≫ F.map _ = F.map _ ≫ F.map f
    rw [Category.id_comp, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)

/-- When every arrow of `C` is an isomorphism, the functor sending an object to the constant
chain of `n` arrows on it is an equivalence of categories. -/
theorem isEquivalence_const_fin (n : ℕ) :
    (Functor.const (Fin (n + 1)) : C ⥤ Fin (n + 1) ⥤ C).IsEquivalence where
  faithful := ⟨fun {x y} f g h => by simpa using congrArg (fun α => α.app 0) h⟩
  full := by
    have : IsConnected (Fin (n + 1)) := isConnected_of_hasInitial _
    infer_instance
  essSurj := ⟨fun F => ⟨F.obj 0, ⟨chainIsoConst C F⟩⟩⟩

/-- When every arrow of `C` is an isomorphism, restriction of chains of arrows along any map of
simplices is an equivalence of categories. -/
theorem isEquivalence_restrictChain {m n : SimplexCategory} (θ : m ⟶ n) :
    (restrictChain C θ).IsEquivalence := by
  have := isEquivalence_const_fin C n.len
  have h : (Functor.const (Fin (n.len + 1)) ⋙ restrictChain C θ).IsEquivalence :=
    isEquivalence_const_fin C m.len
  exact Functor.isEquivalence_of_comp_left (Functor.const (Fin (n.len + 1))) (restrictChain C θ)

/-- When every arrow of `C` is an isomorphism, all the structure maps of the classification
diagram of `C` are weak homotopy equivalences. -/
theorem isWeakEquivalence_isoNerve_map {m n : SimplexCategory} (θ : m ⟶ n) :
    IsWeakEquivalence ((isoNerve C).map θ.op) := by
  have := isEquivalence_restrictChain C θ
  have : (restrictChain C θ).core.IsEquivalence :=
    (restrictChain C θ).asEquivalence.core.isEquivalence_functor
  exact isWeakEquivalence_nerveMap_of_isEquivalence (restrictChain C θ).core

end IsGroupoid

/-! ### Codiscrete categories -/

section Codiscrete

variable (T : Type u)

/-- The chains of arrows of a codiscrete category and their isomorphisms form a codiscrete
category: the functor from the groupoid of chains of `n` arrows to the codiscrete category on
the set of these chains that is the identity on objects. -/
def coreChainToCodiscrete (n : ℕ) :
    Core (Fin (n + 1) ⥤ Codiscrete T) ⥤ Codiscrete (Fin (n + 1) ⥤ Codiscrete T) where
  obj F := Codiscrete.mk F.of
  map _ := ⟨⟩

/-- The functor from the codiscrete category on the set of chains of `n` arrows of a codiscrete
category to the groupoid of these chains that is the identity on objects: two chains are joined
by their only natural isomorphism. -/
def codiscreteToCoreChain (n : ℕ) :
    Codiscrete (Fin (n + 1) ⥤ Codiscrete T) ⥤ Core (Fin (n + 1) ⥤ Codiscrete T) where
  obj F := Core.mk F.as
  map _ := ⟨Codiscrete.natIso⟩
  map_id _ := Core.hom_ext (NatTrans.ext (funext fun _ => rfl))
  map_comp _ _ := Core.hom_ext (NatTrans.ext (funext fun _ => rfl))

theorem coreChainToCodiscrete_comp_codiscreteToCoreChain (n : ℕ) :
    coreChainToCodiscrete T n ⋙ codiscreteToCoreChain T n = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    Core.hom_ext (NatTrans.ext (funext fun _ => rfl))

theorem codiscreteToCoreChain_comp_coreChainToCodiscrete (n : ℕ) :
    codiscreteToCoreChain T n ⋙ coreChainToCodiscrete T n = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => rfl

/-- The classification diagram of a codiscrete category is isomorphic to the simplicial space
that replaces every set of simplices of its nerve by the nerve of the codiscrete category on
that set. -/
def isoNerveCodiscreteIso :
    isoNerve (Codiscrete T) ≅ nerve (Codiscrete T) ⋙ Codiscrete.functorToCat ⋙ nerveFunctor :=
  NatIso.ofComponents (fun n =>
    { hom := nerveMap (coreChainToCodiscrete T n.unop.len)
      inv := nerveMap (codiscreteToCoreChain T n.unop.len)
      hom_inv_id := congrArg nerveMap (coreChainToCodiscrete_comp_codiscreteToCoreChain T _)
      inv_hom_id := congrArg nerveMap (codiscreteToCoreChain_comp_coreChainToCodiscrete T _) })
    fun _ => rfl

end Codiscrete

end HigherCat
