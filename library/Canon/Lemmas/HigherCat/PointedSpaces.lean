import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Pointed spaces

Pointed Kan complexes form a category with the weak equivalences that keep the base point.  The maps
to a pointed space that are the base point on a part of their source are functorial in both.

## Main definitions

* `HigherCat.relativeMaps i X x`: the maps to `X` that are `x` on a part of their source.
* `HigherCat.PointedSpace`: pointed Kan complexes and their weak equivalences.
* `HigherCat.pointedMaps i`: the maps to a pointed space that are the base point on a part of a
  diagram.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite Limits

noncomputable section

namespace HigherCat

/-- The maps to `X` that are constant at `x` on a part `i` of their source. -/
def relativeMaps {L A : SSet.{u}} (i : L ⟶ A) (X : SSet.{u}) (x : X _⦋0⦌) : SSet.{u} :=
  pullback ((pre i).app X) (curry (SSet.const x) : Δ[0] ⟶ (ihom L).obj X)

namespace relativeMaps

variable {L A L' A' L'' A'' X X' X'' : SSet.{u}} {i : L ⟶ A} {i' : L' ⟶ A'} {i'' : L'' ⟶ A''}
  {x : X _⦋0⦌} {x' : X' _⦋0⦌} {x'' : X'' _⦋0⦌}

/-- Relative maps as maps. -/
def forget (i : L ⟶ A) (X : SSet.{u}) (x : X _⦋0⦌) : relativeMaps i X x ⟶ (ihom A).obj X :=
  pullback.fst _ _

/-- Maps to a space of relative maps agree if they agree as maps to the space of all maps. -/
theorem hom_ext {W : SSet.{u}} {f g : W ⟶ relativeMaps i X x}
    (h : f ≫ forget i X x = g ≫ forget i X x) : f = g :=
  pullback.hom_ext h (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Relative maps restrict along maps of pairs and compose with pointed maps. -/
def map {l : L' ⟶ L} {a : A' ⟶ A} (h : i' ≫ a = l ≫ i) {f : X ⟶ X'} (hf : f.app _ x = x') :
    relativeMaps i X x ⟶ relativeMaps i' X' x' :=
  pullback.map _ _ _ _ ((pre a).app X ≫ (ihom A').map f) (𝟙 _) ((pre l).app X ≫ (ihom L').map f)
    (by
      rw [Category.assoc, ← pre_comm_ihom_map, ← Category.assoc, ← Category.assoc,
        ← NatTrans.comp_app, ← NatTrans.comp_app, ← pre_map, ← pre_map, h])
    (by
      rw [← Category.assoc, curry_pre_app, ← curry_natural_right, Category.id_comp, SSet.comp_const,
        SSet.const_comp, hf])

@[reassoc]
theorem map_forget {l : L' ⟶ L} {a : A' ⟶ A} (h : i' ≫ a = l ≫ i) {f : X ⟶ X'}
    (hf : f.app _ x = x') : map h hf ≫ forget i' X' x' =
      forget i X x ≫ (pre a).app X ≫ (ihom A').map f :=
  pullback.lift_fst _ _ _

/-- Relative maps restricted to the whole source and composed with the identity do not change. -/
theorem map_eq_id {l : L ⟶ L} {a : A ⟶ A} (h : i ≫ a = l ≫ i) {f : X ⟶ X}
    (hf : f.app _ x = x) (ha : a = 𝟙 A) (hf' : f = 𝟙 X) : map h hf = 𝟙 _ :=
  hom_ext (by rw [map_forget, ha, hf', pre_id, CategoryTheory.Functor.map_id]; simp)

/-- Relative maps restrict and compose in several steps. -/
theorem map_comp {l : L' ⟶ L} {a : A' ⟶ A} (h : i' ≫ a = l ≫ i) {f : X ⟶ X'}
    (hf : f.app _ x = x') {l' : L'' ⟶ L'} {a' : A'' ⟶ A'} (h' : i'' ≫ a' = l' ≫ i') {f' : X' ⟶ X''}
    (hf' : f'.app _ x' = x'') {m : L'' ⟶ L} {b : A'' ⟶ A} (k : i'' ≫ b = m ≫ i) {g : X ⟶ X''}
    (kg : g.app _ x = x'') (hb : b = a' ≫ a) (hg : g = f ≫ f') :
    map h hf ≫ map h' hf' = map k kg :=
  hom_ext (by
    rw [Category.assoc, map_forget, map_forget, map_forget_assoc, hb, hg, pre_map, Functor.map_comp,
      NatTrans.comp_app, Category.assoc, reassoc_of% pre_comm_ihom_map a' f])

end relativeMaps

/-- A *pointed space* is a Kan complex with a base point. -/
structure PointedSpace where
  /-- The space. -/
  space : SSet.{0}
  /-- The base point. -/
  point : space _⦋0⦌
  kanComplex : SSet.KanComplex space

/-- The arrows between pointed spaces are the weak equivalences that keep the base point. -/
instance : Category.{0} PointedSpace where
  Hom X Y := {f : X.space ⟶ Y.space // f.app _ X.point = Y.point ∧ IsWeakEquivalence f}
  id _ := ⟨𝟙 _, rfl, isWeakEquivalence_id _⟩
  comp f g := ⟨f.1 ≫ g.1, (congrArg (g.1.app _) f.2.1).trans g.2.1, f.2.2.comp g.2.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The maps to a pointed space that are the base point on a part of a diagram. -/
def pointedMaps {J : Type*} [Category* J] {L A : J ⥤ SSet.{0}} (i : L ⟶ A) :
    PointedSpace ⥤ Jᵒᵖ ⥤ SSet.{0} where
  obj X :=
    { obj j := relativeMaps (i.app j.unop) X.space X.point
      map f := relativeMaps.map (i.naturality f.unop).symm (f := 𝟙 _) rfl
      map_id j := relativeMaps.map_eq_id _ _ (A.map_id _) rfl
      map_comp f g := (relativeMaps.map_comp _ _ _ _ _ _ (A.map_comp _ _)
        (Category.comp_id _).symm).symm }
  map {X Y} f :=
    { app j := relativeMaps.map (l := 𝟙 _) (a := 𝟙 _) (by simp) f.2.1
      naturality {j j'} g :=
        (relativeMaps.map_comp (i.naturality g.unop).symm rfl (l' := 𝟙 _) (a' := 𝟙 _) (by simp)
          f.2.1 (i.naturality g.unop).symm f.2.1 (Category.id_comp _).symm
          (Category.id_comp _).symm).trans
        (relativeMaps.map_comp (l := 𝟙 _) (a := 𝟙 _) (by simp) f.2.1 (i.naturality g.unop).symm rfl
          (i.naturality g.unop).symm f.2.1 (Category.comp_id _).symm
          (Category.comp_id _).symm).symm }
  map_id X := NatTrans.ext (funext fun j =>
    relativeMaps.map_eq_id (l := 𝟙 _) (a := 𝟙 _) (by simp) (𝟙 X :).2.1 rfl rfl)
  map_comp {X Y Z} f g := NatTrans.ext (funext fun j =>
    (relativeMaps.map_comp (l := 𝟙 _) (a := 𝟙 _) (by simp) f.2.1 (l' := 𝟙 _) (a' := 𝟙 _) (by simp)
      g.2.1 (m := 𝟙 _) (b := 𝟙 _) (by simp) (f ≫ g).2.1 (Category.comp_id _).symm rfl).symm)

end HigherCat

end
