import Canon.HigherCat.Adjoints
import Canon.Lemmas.FurtherNotions.FreeTangles.EquivalentNerves
import Canon.Lemmas.FurtherNotions.FreeTangles.GluedRestriction

/-!
# Endomorphisms in equivalent categories

The nerve of a category, based at an object, is free on an endomorphism `f` of it among complete
targets when the pointed maps into them are classified by their value at `f`.  An equivalence of
categories preserves and reflects this property.

## Main definitions

* `FurtherNotions.FreeTangles.objectBase i x`: an object, as a base of the nerve in the direction `i`.

## Main results

* `FurtherNotions.FreeTangles.exists_isWeakEquivalence_map_nerve_iff`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.EmptyBase HigherCat.FreeMonoidNerve

namespace FurtherNotions.FreeTangles

section Base

variable {n : ℕ} {C D : Type} [SmallCategory C] [SmallCategory D]

/-- An object of a category, as a base of its nerve. -/
def objectBase (i : Fin n) (x : C) : pointSpace n ⟶ nerveIn i C :=
  Functor.whiskerRight (G := pointPresheaf.{0} n) (H := readIn i ⋙ nerve C)
    { app := fun _ => ↾fun _ => (Functor.const _).obj x
      naturality := fun _ _ _ => rfl }
    discrete

/-- A functor carries the base at an object to the base at its image. -/
theorem objectBase_comp (i : Fin n) (x : C) (F : C ⥤ D) :
    objectBase i x ≫ nerveInMap i F = objectBase i (F.obj x) := by
  ext d m p
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ?_
  exact (F.map_id x).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

end Base

section Loop

variable {r : ℕ} {C D : Type} [SmallCategory C] [SmallCategory D]
  {c : Fin (r + 1) → SimplexCategory}

/-- A morphism between equal elements of a preorder is an identity, and so is its image. -/
theorem map_eq_of_eq {P : Type} [Preorder P] (a : P ⥤ C) {x : C} {v w : P} (g : v ⟶ w)
    (e : v = w) (hv : a.obj v = x) (hw : a.obj w = x) :
    a.map g = eqToHom hv ≫ 𝟙 x ≫ eqToHom hw.symm := by
  subst e hv
  rw [Subsingleton.elim g (𝟙 v), a.map_id, eqToHom_refl, Category.id_comp, Category.id_comp]

/-- The boundary of an endomorphism is its object. -/
theorem boundaryι_desc_loop (hc : c = line.obj ⦋1⦌) {x : C} {a : (nerve C).obj (op (c 0))}
    (ha : ∀ v, a.obj v = x) : representableBoundaryι.{u} c ≫
      representable.desc (C := nerveIn (0 : Fin (r + 1)) C ⋙ SSet.uliftFunctor.{u, 0})
        (ULift.up a) =
    Functor.whiskerRight (boundaryToPoint c) discrete ≫
      Functor.whiskerRight (objectBase (0 : Fin (r + 1)) x) SSet.uliftFunctor.{u, 0} := by
  subst hc
  ext d m q
  refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => ha _) fun i k f => ?_)
  have h := (mem_boundary_iff q.1).1 q.2
  have hi : val q.1 0 ≤ val q.1 i := val_mono q.1 (Fin.zero_le i)
  have hk : val q.1 k ≤ val q.1 (Fin.last _) := val_mono q.1 (Fin.le_last k)
  have hik : val q.1 i ≤ val q.1 k := val_mono q.1 (leOfHom f)
  let φ := (q.1.down 0).toOrderHom
  have e : φ i = φ k := Fin.ext (hik.antisymm (hk.trans (h.symm.le.trans hi)))
  exact map_eq_of_eq (P := Fin 2) a (homOfLE (φ.monotone (leOfHom f))) e (ha _) (ha _)

/-- **Equivalent categories are free on an endomorphism together.** An equivalence of categories
preserves and reflects that the pointed maps into complete targets with adjoints are classified by
their value at an endomorphism of the base object. -/
theorem exists_isWeakEquivalence_map_nerve_iff (F : C ⥤ D) [F.IsEquivalence]
    (hc : c = line.obj ⦋1⦌) {x : C} {a : (nerve C).obj (op (c 0))} (ha : ∀ v, a.obj v = x) :
    (∃ (b : representableBoundary.{u} c ⟶ pointSpace (r + 1) ⋙ SSet.uliftFunctor.{u, 0})
      (hb : representableBoundaryι c ≫ representable.desc
          (C := nerveIn (0 : Fin (r + 1)) D ⋙ SSet.uliftFunctor.{u, 0})
          (ULift.up ((nerveMap F).app _ a)) =
        b ≫ Functor.whiskerRight (objectBase 0 (F.obj x)) SSet.uliftFunctor.{u, 0}),
      ∀ X : NUpleSimplicialSpace.{u} (r + 1), IsCompleteNFoldSegal X → HasAdjoints X →
        ∀ y : X.Obj, IsWeakEquivalence (pointedMapSpace.map b _ hb X y)) ↔
    ∃ (b : representableBoundary.{u} c ⟶ pointSpace (r + 1) ⋙ SSet.uliftFunctor.{u, 0})
      (hb : representableBoundaryι c ≫ representable.desc
          (C := nerveIn (0 : Fin (r + 1)) C ⋙ SSet.uliftFunctor.{u, 0}) (ULift.up a) =
        b ≫ Functor.whiskerRight (objectBase 0 x) SSet.uliftFunctor.{u, 0}),
      ∀ X : NUpleSimplicialSpace.{u} (r + 1), IsCompleteNFoldSegal X → HasAdjoints X →
        ∀ y : X.Obj, IsWeakEquivalence (pointedMapSpace.map b _ hb X y) := by
  have hb := boundaryι_desc_loop.{u} hc ha
  have ej : Functor.whiskerRight (objectBase (0 : Fin (r + 1)) x) SSet.uliftFunctor.{u, 0} ≫
      Functor.whiskerRight (nerveInMap 0 F) SSet.uliftFunctor.{u, 0} =
        Functor.whiskerRight (objectBase 0 (F.obj x)) SSet.uliftFunctor.{u, 0} := by
    rw [← Functor.whiskerRight_comp, objectBase_comp]
  constructor
  · rintro ⟨b, hb', h⟩
    exact ⟨b, hb, fun X hX hA y => (isWeakEquivalence_map_comp_iff hb (fun K => hX.2.1 K.unop)
      (isWeakEquivalence_precomp_nerveMap hX 0 F) ej rfl hb' y).1 (h X hX hA y)⟩
  · rintro ⟨b, hb', h⟩
    refine ⟨b, (congrArg (· ≫ Functor.whiskerRight (nerveInMap 0 F) SSet.uliftFunctor.{u, 0})
      hb').trans (congrArg (b ≫ ·) ej), fun X hX hA y => ?_⟩
    exact (isWeakEquivalence_map_comp_iff hb' (fun K => hX.2.1 K.unop)
      (isWeakEquivalence_precomp_nerveMap hX 0 F) ej rfl _ y).2 (h X hX hA y)

end Loop

end FurtherNotions.FreeTangles
