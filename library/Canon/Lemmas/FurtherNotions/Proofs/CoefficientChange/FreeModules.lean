/-
The map of algebras that a functor of modules gives.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Assembly
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal

/-!
# The map of algebras that a functor of modules gives

Let `a` be an algebra in `A`, let `b` be one in `B`, and let `H : A ⥤ B` be a monoidal functor.  The
module `a` is the free module on the unit, and an object over `a` gives a map to it from a free
module.  A functor of modules which takes the free module on `x` to the free module on `H x` so gives
a map `H a ⟶ b`.  The objects with a dual jump in the free modules; when the functor respects the
jumps, the map respects the products with their entries.

## Main definitions

* `FurtherNotions.CoefficientChange.evalMap`: the map of modules that an object over the algebra gives.
* `FurtherNotions.CoefficientChange.inducedMap`: the map `H a ⟶ b` that a functor gives.

## Main results

* `FurtherNotions.CoefficientChange.map_evalMap`: what it is for.
* `FurtherNotions.CoefficientChange.map_mul_inducedMap`: its values on products.
-/

open CategoryTheory MonoidalCategory Canon
open Functor.OplaxMonoidal (δ)
open scoped MonObj

noncomputable section

namespace FurtherNotions.CoefficientChange

universe v u u'

section Eval

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (a : Mon A)

/-- The map of modules from the free module on `x` to the algebra with the given values on `x`. -/
def evalMap {x : A} (q : x ⟶ a.X) : (freeModule a).obj x ⟶ (freeModule a).obj (𝟙_ A) :=
  freeModuleExtend a (q ≫ (ρ_ a.X).inv)

/-- A map of the labels before an evaluation. -/
theorem map_comp_evalMap {x y : A} (h : x ⟶ y) (q : y ⟶ a.X) :
    (freeModule a).map h ≫ evalMap a q = evalMap a (h ≫ q) := by
  rw [evalMap, evalMap, map_comp_freeModuleExtend, Category.assoc]

/-- The unit of the algebra gives the identity. -/
theorem evalMap_one : evalMap a η[a.X] = 𝟙 _ := by
  rw [evalMap, ← freeModuleExtend_unit]
  congr 1
  simp [unitors_inv_equal]

/-- The values on the label determine the map. -/
theorem evalMap_injective {x : A} : Function.Injective (evalMap a (x := x)) := fun q q' h => by
  have := congrArg (fun g => freeModuleValue a g ≫ (ρ_ a.X).hom) h
  simpa [evalMap] using this

/-- The label `x` with its dual jumps before it meets the dual: its entry multiplies the other
values from the left. -/
theorem extend_comp_evalMap {V x y : A} [ExactPairing V x] (c : x ⊗ V ⟶ a.X) (q : y ⟶ a.X) :
    freeModuleExtend a (tensorRightHomEquiv x V x a.X c ▷ (V ⊗ y) ≫ (α_ a.X x (V ⊗ y)).hom) ≫
        (freeModule a).map ((α_ x V y).inv ≫ ε_ V x ▷ y ≫ (λ_ y).hom) ≫ evalMap a q =
      evalMap a ((α_ x V y).inv ≫ (c ⊗ₘ q) ≫ μ[a.X]) := by
  have hc : tensorRightHomEquiv x V x a.X c ▷ V ≫ (α_ a.X x V).hom ≫ a.X ◁ ε_ V x =
      c ≫ (ρ_ a.X).inv := by
    have h : tensorRightHomEquiv x V x a.X c ▷ V ≫ (α_ a.X x V).hom ≫ a.X ◁ ε_ V x ≫
        (ρ_ a.X).hom = c := (tensorRightHomEquiv x V x a.X).symm_apply_apply c
    rw [← cancel_mono (ρ_ a.X).hom]
    simpa using h
  rw [map_comp_evalMap, evalMap, evalMap, freeModuleExtend_comp]
  congr 1
  generalize tensorRightHomEquiv x V x a.X c = j at *
  calc
    _ = (α_ x V y).inv ≫ (j ▷ V ≫ (α_ a.X x V).hom ≫ a.X ◁ ε_ V x) ▷ y ⊗≫ a.X ◁ q ≫ μ[a.X] ⊗≫
        𝟙 _ := by
      monoidal
    _ = _ := by
      rw [hc, tensorHom_def]
      monoidal

/-- A jump of the first factor commutes with maps of the second. -/
theorem extend_comp_map_whiskerLeft {x y y' : A} (j : x ⟶ a.X ⊗ x) (h : y ⟶ y') :
    freeModuleExtend a (j ▷ y ≫ (α_ a.X x y).hom) ≫ (freeModule a).map (x ◁ h) =
      (freeModule a).map (x ◁ h) ≫ freeModuleExtend a (j ▷ y' ≫ (α_ a.X x y').hom) := by
  rw [freeModuleExtend_comp_map, map_comp_freeModuleExtend]
  congr 1
  rw [whisker_exchange_assoc, Category.assoc, associator_naturality_right]

end Eval

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {a : Mon A}
  {B : Type u'} [Category.{v} B] [MonoidalCategory B] {b : Mon B}
  {Φ : (actionMonad a A).Algebra ⥤ (actionMonad b B).Algebra} {H : A ⥤ B} [H.Monoidal]
  (κ : freeModule a ⋙ Φ ≅ H ⋙ freeModule b)

/-- **The map of algebras that a functor of modules gives**: the functor takes the multiplication,
as a map from the free module on `a` to the free module on the unit, to a map from the free module
on `H a` to the free module on the unit, and this is its value on `H a`. -/
def inducedMap : H.obj a.X ⟶ b.X :=
  freeModuleValue b (κ.inv.app a.X ≫ Φ.map (evalMap a (𝟙 a.X)) ≫ κ.hom.app (𝟙_ A) ≫
    (freeModule b).map (Functor.OplaxMonoidal.η H)) ≫ (ρ_ b.X).hom

/-- The functor takes the map of modules that an object over `a` gives to the one that its image
over `b` gives. -/
theorem map_evalMap {x : A} (q : x ⟶ a.X) :
    Φ.map (evalMap a q) ≫ κ.hom.app (𝟙_ A) ≫ (freeModule b).map (Functor.OplaxMonoidal.η H) =
      κ.hom.app x ≫ evalMap b (H.map q ≫ inducedMap κ) := by
  have h : evalMap b (inducedMap κ) = κ.inv.app a.X ≫ Φ.map (evalMap a (𝟙 a.X)) ≫
      κ.hom.app (𝟙_ A) ≫ (freeModule b).map (Functor.OplaxMonoidal.η H) := by
    rw [evalMap, inducedMap, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact freeModuleExtend_value b _
  have hκ : Φ.map ((freeModule a).map q) ≫ κ.hom.app a.X =
      κ.hom.app x ≫ (freeModule b).map (H.map q) := κ.hom.naturality q
  rw [← map_comp_evalMap, h, ← reassoc_of% hκ, Iso.hom_inv_id_app_assoc]
  erw [← Φ.map_comp_assoc]
  rw [map_comp_evalMap, Category.comp_id]

/-- The map takes the unit to the unit. -/
theorem one_inducedMap : Functor.LaxMonoidal.ε H ≫ H.map η[a.X] ≫ inducedMap κ = η[b.X] := by
  refine evalMap_injective b ?_
  have h := map_evalMap κ η[a.X]
  rw [evalMap_one, Φ.map_id] at h
  have h' := (cancel_epi (κ.hom.app (𝟙_ A))).1 ((Category.id_comp _).symm.trans h)
  rw [evalMap_one, ← map_comp_evalMap, ← h', ← Functor.map_comp]
  simp

/-- The evaluation of a label on its dual, under a monoidal functor. -/
theorem map_evaluation (V x y : A) [ExactPairing V x] :
    letI := H.mapExactPairing V x
    Functor.LaxMonoidal.μ H x (V ⊗ y) ≫ H.map ((α_ x V y).inv ≫ ε_ V x ▷ y ≫ (λ_ y).hom) =
      H.obj x ◁ δ H V y ≫ (α_ (H.obj x) (H.obj V) (H.obj y)).inv ≫
        ε_ (H.obj V) (H.obj x) ▷ H.obj y ≫ (λ_ (H.obj y)).hom := by
  let _ := H.mapExactPairing V x
  have h : ε_ (H.obj V) (H.obj x) = Functor.LaxMonoidal.μ H x V ≫ H.map (ε_ V x) ≫
    Functor.OplaxMonoidal.η H := rfl
  rw [h, H.map_comp, H.map_comp, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]

/-- **The map respects products with entries**: if the functor takes the jump of a label with the
entry `c` to the jump of its image with the entry `c'`, then the map takes the product of `c` and `q`
to the product of `c'` and the image of `q`. -/
theorem map_mul_inducedMap {V x y : A} [ExactPairing V x] {c : x ⊗ V ⟶ a.X}
    {c' : H.obj x ⊗ H.obj V ⟶ b.X}
    (h : letI := H.mapExactPairing V x
      Φ.map (freeModuleExtend a (tensorRightHomEquiv x V x a.X c ▷ (V ⊗ y) ≫
          (α_ a.X x (V ⊗ y)).hom)) ≫ κ.hom.app (x ⊗ V ⊗ y) =
        κ.hom.app (x ⊗ V ⊗ y) ≫ (freeModule b).map (δ H x (V ⊗ y)) ≫
          freeModuleExtend b (tensorRightHomEquiv (H.obj x) (H.obj V) (H.obj x) b.X c' ▷
            H.obj (V ⊗ y) ≫ (α_ b.X (H.obj x) (H.obj (V ⊗ y))).hom) ≫
            (freeModule b).map (Functor.LaxMonoidal.μ H x (V ⊗ y)))
    (q : y ⟶ a.X) :
    H.map ((α_ x V y).inv ≫ (c ⊗ₘ q) ≫ μ[a.X]) ≫ inducedMap κ =
      δ H x (V ⊗ y) ≫ H.obj x ◁ δ H V y ≫ (α_ (H.obj x) (H.obj V) (H.obj y)).inv ≫
        (c' ⊗ₘ H.map q ≫ inducedMap κ) ≫ μ[b.X] := by
  let _ := H.mapExactPairing V x
  refine evalMap_injective b ((cancel_epi (κ.hom.app (x ⊗ V ⊗ y))).1 ?_)
  have hB := extend_comp_evalMap b (V := H.obj V) (x := H.obj x) c' (H.map q ≫ inducedMap κ)
  have hn : Φ.map ((freeModule a).map ((α_ x V y).inv ≫ ε_ V x ▷ y ≫ (λ_ y).hom)) ≫
      κ.hom.app y = κ.hom.app (x ⊗ V ⊗ y) ≫
        (freeModule b).map (H.map ((α_ x V y).inv ≫ ε_ V x ▷ y ≫ (λ_ y).hom)) :=
    κ.hom.naturality _
  have hμ : (freeModule b).map (Functor.LaxMonoidal.μ H x (V ⊗ y)) ≫
      (freeModule b).map (H.map ((α_ x V y).inv ≫ ε_ V x ▷ y ≫ (λ_ y).hom)) =
        (freeModule b).map (H.obj x ◁ δ H V y ≫ (α_ (H.obj x) (H.obj V) (H.obj y)).inv ≫
          ε_ (H.obj V) (H.obj x) ▷ H.obj y ≫ (λ_ (H.obj y)).hom) := by
    rw [← Functor.map_comp, map_evaluation]
  calc
    _ = Φ.map (evalMap a ((α_ x V y).inv ≫ (c ⊗ₘ q) ≫ μ[a.X])) ≫ κ.hom.app (𝟙_ A) ≫
        (freeModule b).map (Functor.OplaxMonoidal.η H) := (map_evalMap κ _).symm
    _ = κ.hom.app (x ⊗ V ⊗ y) ≫ (freeModule b).map (δ H x (V ⊗ y)) ≫
        freeModuleExtend b (tensorRightHomEquiv (H.obj x) (H.obj V) (H.obj x) b.X c' ▷
          H.obj (V ⊗ y) ≫ (α_ b.X (H.obj x) (H.obj (V ⊗ y))).hom) ≫
          (freeModule b).map (H.obj x ◁ δ H V y ≫ (α_ (H.obj x) (H.obj V) (H.obj y)).inv ≫
            ε_ (H.obj V) (H.obj x) ▷ H.obj y ≫ (λ_ (H.obj y)).hom) ≫
            evalMap b (H.map q ≫ inducedMap κ) := by
      rw [← extend_comp_evalMap, Φ.map_comp, Φ.map_comp, Category.assoc, Category.assoc,
        map_evalMap, reassoc_of% hn, reassoc_of% h, reassoc_of% hμ]
    _ = _ := by
      rw [(freeModule b).map_comp (H.obj x ◁ δ H V y), Category.assoc,
        reassoc_of% extend_comp_map_whiskerLeft, hB, map_comp_evalMap, map_comp_evalMap]

end FurtherNotions.CoefficientChange

end
