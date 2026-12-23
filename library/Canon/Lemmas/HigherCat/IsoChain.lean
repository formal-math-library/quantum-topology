import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Chains of isomorphisms given by all their composites

A chain of isomorphisms of a category is given by morphisms from every object of the chain to every
other one, such that the composites of any two are the third.  These chains form a simplicial set,
the nerve of the groupoid of all isomorphisms.  So an equivalence of categories is a weak
equivalence on them.

## Main definitions

* `HigherCat.IsoChain C n`: the chains of `n` isomorphisms.
* `HigherCat.isoChains C`: their simplicial set.

## Main results

* `HigherCat.isWeakEquivalence_isoChainsMap`
-/

universe v u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace HigherCat

/-- A chain of `n` isomorphisms of a category, given by the morphisms between any two objects. -/
@[ext]
structure IsoChain (C : Type u) [Category.{v} C] (n : ℕ) where
  /-- The objects of the chain. -/
  obj : Fin (n + 1) → C
  /-- The morphisms between them. -/
  hom : ∀ i j, obj i ⟶ obj j
  refl : ∀ i, hom i i = 𝟙 (obj i)
  trans : ∀ i j k, hom i j ≫ hom j k = hom i k

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- The chains of `n` isomorphisms are the functors from `[n]` to the groupoid of isomorphisms. -/
def IsoChain.equivFunctor (n : ℕ) : IsoChain C n ≃ (Fin (n + 1) ⥤ Core C) where
  toFun c :=
    { obj := fun i => ⟨c.obj i⟩
      map := fun {i j} _ => ⟨⟨c.hom i j, c.hom j i, (c.trans _ _ _).trans (c.refl _),
        (c.trans _ _ _).trans (c.refl _)⟩⟩
      map_id := fun i => Core.hom_ext (c.refl i)
      map_comp := fun {i j k} _ _ => Core.hom_ext (c.trans i j k).symm }
  invFun F :=
    { obj := fun i => (F.obj i).of
      hom := fun i j =>
        (F.map (homOfLE (Fin.zero_le i))).iso.inv ≫ (F.map (homOfLE (Fin.zero_le j))).iso.hom
      refl := fun _ => Iso.inv_hom_id _
      trans := fun _ _ _ => by simp }
  left_inv c := IsoChain.ext rfl (heq_of_eq (funext fun i => funext fun j => c.trans i 0 j))
  right_inv F := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => Core.hom_ext ?_
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    have h : F.map (homOfLE (Fin.zero_le i)) ≫ F.map f = F.map (homOfLE (Fin.zero_le j)) :=
      (F.map_comp _ _).symm
    exact (Iso.inv_comp_eq _).2 (congrArg (fun e => e.iso.hom) h.symm)

/-- The chains of isomorphisms of a full subcategory are those between its objects. -/
def IsoChain.fullEquiv (T : ObjectProperty C) (n : ℕ) :
    {c : IsoChain C n // ∀ i, T (c.obj i)} ≃ IsoChain T.FullSubcategory n where
  toFun c :=
    { obj := fun i => ⟨c.1.obj i, c.2 i⟩
      hom := fun i j => ⟨c.1.hom i j⟩
      refl := fun i => ObjectProperty.hom_ext _ (c.1.refl i)
      trans := fun i j k => ObjectProperty.hom_ext _ (c.1.trans i j k) }
  invFun c :=
    ⟨{ obj := fun i => (c.obj i).obj
       hom := fun i j => (c.hom i j).hom
       refl := fun i => congrArg InducedCategory.Hom.hom (c.refl i)
       trans := fun i j k => congrArg InducedCategory.Hom.hom (c.trans i j k) },
      fun i => (c.obj i).property⟩

variable (C) in
/-- The simplicial set of the chains of isomorphisms of a category. -/
def isoChains : SSet.{max u v} where
  obj A := IsoChain C A.unop.len
  map β := TypeCat.ofHom fun c =>
    { obj := fun i => c.obj (β.unop.toOrderHom i)
      hom := fun _ _ => c.hom _ _
      refl := fun _ => c.refl _
      trans := fun _ _ _ => c.trans _ _ _ }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (C) in
/-- The chains of isomorphisms are the nerve of the groupoid of isomorphisms. -/
def isoChainsIso : isoChains C ≅ nerve (Core C) :=
  NatIso.ofComponents (fun A => (IsoChain.equivFunctor A.unop.len).toIso) fun _ => rfl

/-- A functor takes chains of isomorphisms to chains of isomorphisms. -/
def isoChainsMap (F : C ⥤ D) : isoChains C ⟶ isoChains D where
  app A := TypeCat.ofHom fun c : IsoChain C A.unop.len =>
    ({ obj := fun i => F.obj (c.obj i)
       hom := fun i j => F.map (c.hom i j)
       refl := fun i => (congrArg F.map (c.refl i)).trans (F.map_id _)
       trans := fun i j k => (F.map_comp _ _).symm.trans (congrArg F.map (c.trans i j k)) } :
      IsoChain D A.unop.len)
  naturality _ _ _ := rfl

/-- **An equivalence of categories is a weak equivalence of the simplicial sets of chains of
isomorphisms.** -/
theorem isWeakEquivalence_isoChainsMap (F : C ⥤ D) [F.IsEquivalence] :
    IsWeakEquivalence (isoChainsMap F) := by
  have : F.core.IsEquivalence := F.asEquivalence.core.isEquivalence_functor
  have h : isoChainsMap F ≫ (isoChainsIso D).hom = (isoChainsIso C).hom ≫ nerveMap F.core := rfl
  refine IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso (isoChainsIso D).hom) ?_
  rw [h]
  exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_nerveMap_of_isEquivalence F.core)

end HigherCat

end
