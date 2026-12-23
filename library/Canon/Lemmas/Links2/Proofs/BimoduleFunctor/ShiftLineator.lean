import Canon.Lemmas.FusionFieldTheory.Boundary.ShiftLineator
import Canon.Lemmas.TensorCat.LaxLineator
import Canon.Lemmas.TensorCat.LineatorExt

/-!
# Two-sided lineators and bimodule functors

The proofs let an endofunctor `G` of a monoidal category `C` commute with tensoring on both sides by
isomorphisms `G ((a ⊗ m) ⊗ b) ≅ (a ⊗ G m) ⊗ b`. When `G` is right exact and linear, this is the same
as a bimodule functor from the bimodule category `C` to itself, which has an isomorphism for each
side.

## Main definitions

* `Published2.Links.ShiftLineator.equivBimoduleFunctor`: functors with two-sided isomorphisms as
  bimodule functors.
-/

open CategoryTheory MonoidalCategory TensorCat FusionFieldTheory.Boundary
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

namespace Published2.Links.ShiftLineator

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C] {G : C ⥤ C}

theorem shiftLineator_ext {ℓ ℓ' : ShiftLineator G}
    (h : ∀ a b m, (ℓ.app a b m).hom = (ℓ'.app a b m).hom) : ℓ = ℓ' := by
  cases ℓ
  cases ℓ'
  congr
  exact funext₃ fun a b m => Iso.ext (h a b m)

/-- The left lineators. -/
@[reducible]
def leftLinear (ℓ : ShiftLineator G) : G.LeftLinear C :=
  leftLinearOfLaxLineator G (fun c m => (ℓ.left c m).symm)
    (fun f m => by
      have e := ℓ.left_naturality_left f m
      change f ▷ G.obj m ≫ (ℓ.left _ m).inv = (ℓ.left _ m).inv ≫ G.map (f ▷ m)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, e])
    (fun c {m m'} f => by
      have e := ℓ.left_naturality c f
      change c ◁ G.map f ≫ (ℓ.left c m').inv = (ℓ.left c m).inv ≫ G.map (c ◁ f)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, e])
    (fun c c' m => by
      have e := ℓ.left_assoc c c' m
      change (ℓ.left (c ⊗ c') m).inv ≫ G.map (α_ c c' m).hom =
        (α_ c c' (G.obj m)).hom ≫ c ◁ (ℓ.left c' m).inv ≫ (ℓ.left c (c' ⊗ m)).inv
      rw [Iso.inv_comp_eq, reassoc_of% e]
      simp)
    (fun m => by
      have e := ℓ.left_unit m
      change (λ_ (G.obj m)).hom = (ℓ.left (𝟙_ C) m).inv ≫ G.map (λ_ m).hom
      rw [Iso.eq_inv_comp, ← Iso.eq_comp_inv, e, ← Category.assoc, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp])

/-- The right lineators. -/
@[reducible]
def rightLinear (ℓ : ShiftLineator G) : G.RightLinear C :=
  rightLinearOfLaxLineator G (fun m d => (ℓ.right m d).symm)
    (fun m {d d'} h => by
      have e := ℓ.right_naturality m h
      change G.obj m ◁ h ≫ (ℓ.right m d').inv = (ℓ.right m d).inv ≫ G.map (m ◁ h)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, e])
    (fun {m n} f d => by
      have e := ℓ.right_naturality_left f d
      change G.map f ▷ d ≫ (ℓ.right n d).inv = (ℓ.right m d).inv ≫ G.map (f ▷ d)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, e])
    (fun m d d' => by
      have e := ℓ.right_assoc m d d'
      change (ℓ.right m (d ⊗ d')).inv ≫ G.map (α_ m d d').inv =
        (α_ (G.obj m) d d').inv ≫ (ℓ.right m d).inv ▷ d' ≫ (ℓ.right (m ⊗ d) d').inv
      rw [Iso.inv_comp_eq, reassoc_of% e, hom_inv_whiskerRight_assoc, Iso.hom_inv_id,
        Category.comp_id])
    (fun m => by
      have e := ℓ.right_unit m
      change (ρ_ (G.obj m)).hom = (ℓ.right m (𝟙_ C)).inv ≫ G.map (ρ_ m).hom
      rw [Iso.eq_inv_comp, ← Iso.eq_comp_inv, e, ← Category.assoc, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp])

variable [Preadditive C] [Linear k C]

/-- The bimodule functor of a functor with a two-sided lineator. -/
def toBimoduleFunctor (hG : IsRightExactLinear k G) (ℓ : ShiftLineator G) :
    BimoduleFunctor k C C C C where
  toFunctor := G
  leftLinear := leftLinear ℓ
  rightLinear := rightLinear ℓ
  isRightExactLinear := hG
  middle c m d := ℓ.middle c m d

/-- The left lineator of a bimodule functor, as an isomorphism. -/
def leftIso (F : BimoduleFunctor k C C C C) (c m : C) :
    F.toFunctor.obj (c ⊗ m) ≅ c ⊗ F.toFunctor.obj m :=
  (Functor.LeftLinear.μₗIso F.toFunctor c m).symm

/-- The right lineator of a bimodule functor, as an isomorphism. -/
def rightIso (F : BimoduleFunctor k C C C C) (m d : C) :
    F.toFunctor.obj (m ⊗ d) ≅ F.toFunctor.obj m ⊗ d :=
  (Functor.RightLinear.μᵣIso F.toFunctor m d).symm

section

variable (F : BimoduleFunctor k C C C C)

theorem left_naturality_left {c c' : C} (f : c ⟶ c') (m : C) :
    F.toFunctor.map (f ▷ m) ≫ (leftIso F c' m).hom =
      (leftIso F c m).hom ≫ f ▷ F.toFunctor.obj m :=
  δₗ_naturality_left F.toFunctor f m

theorem left_naturality (c : C) {m n : C} (f : m ⟶ n) :
    F.toFunctor.map (c ◁ f) ≫ (leftIso F c n).hom = (leftIso F c m).hom ≫ c ◁ F.toFunctor.map f :=
  δₗ_naturality_right F.toFunctor c f

theorem right_naturality (m : C) {d d' : C} (h : d ⟶ d') :
    F.toFunctor.map (m ◁ h) ≫ (rightIso F m d').hom =
      (rightIso F m d).hom ≫ F.toFunctor.obj m ◁ h :=
  δᵣ_naturality_right F.toFunctor m h

theorem right_naturality_left {m n : C} (f : m ⟶ n) (d : C) :
    F.toFunctor.map (f ▷ d) ≫ (rightIso F n d).hom = (rightIso F m d).hom ≫ F.toFunctor.map f ▷ d :=
  δᵣ_naturality_left F.toFunctor f d

theorem left_assoc (c c' m : C) :
    (leftIso F (c ⊗ c') m).hom ≫ (α_ c c' (F.toFunctor.obj m)).hom =
      F.toFunctor.map (α_ c c' m).hom ≫ (leftIso F c (c' ⊗ m)).hom ≫ c ◁ (leftIso F c' m).hom :=
  δₗ_associativity F.toFunctor c c' m

theorem right_assoc (m d d' : C) :
    (rightIso F m (d ⊗ d')).hom ≫ (α_ (F.toFunctor.obj m) d d').inv =
      F.toFunctor.map (α_ m d d').inv ≫ (rightIso F (m ⊗ d) d').hom ≫ (rightIso F m d).hom ▷ d' :=
  δᵣ_associativity F.toFunctor m d d'

theorem middle (a m b : C) :
    F.toFunctor.map (α_ a m b).hom ≫ (leftIso F a (m ⊗ b)).hom ≫ a ◁ (rightIso F m b).hom =
      (rightIso F (a ⊗ m) b).hom ≫ (leftIso F a m).hom ▷ b ≫ (α_ a (F.toFunctor.obj m) b).hom :=
  F.middle a m b

/-- The two-sided lineator of a bimodule functor. -/
def ofBimoduleFunctor : ShiftLineator F.toFunctor where
  app a b m := rightIso F (a ⊗ m) b ≪≫ whiskerRightIso (leftIso F a m) b
  naturality_pair {a a' b b'} f h m := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, tensorHom_def, Functor.map_comp, Category.assoc]
    rw [reassoc_of% right_naturality F (a' ⊗ m) h, whisker_exchange,
      reassoc_of% right_naturality_left F (f ▷ m) b, ← comp_whiskerRight_assoc,
      left_naturality_left, comp_whiskerRight_assoc]
  naturality a b {m n} f := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
    rw [reassoc_of% right_naturality_left F (a ◁ f) b, ← comp_whiskerRight, left_naturality,
      comp_whiskerRight]
  app_tensor a a' b b' m := by
    simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc, Functor.map_comp]
    have h1 := right_naturality_left F ((α_ a a' m).hom ▷ b' ≫ (α_ a (a' ⊗ m) b').hom) b
    have h2 : F.toFunctor.map ((α_ a a' m).hom ▷ b' ≫ (α_ a (a' ⊗ m) b').hom) ≫
        (leftIso F a ((a' ⊗ m) ⊗ b')).hom ≫
          a ◁ ((rightIso F (a' ⊗ m) b').hom ≫ (leftIso F a' m).hom ▷ b') =
        (rightIso F ((a ⊗ a') ⊗ m) b').hom ≫ (leftIso F (a ⊗ a') m).hom ▷ b' ≫
          (α_ a a' (F.toFunctor.obj m)).hom ▷ b' ≫ (α_ a (a' ⊗ F.toFunctor.obj m) b').hom := by
      rw [Functor.map_comp, Category.assoc, MonoidalCategory.whiskerLeft_comp,
        reassoc_of% middle F a (a' ⊗ m) b',
        reassoc_of% right_naturality_left F (α_ a a' m).hom b', ← associator_naturality_middle,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        left_assoc]
      simp only [Category.assoc]
    rw [reassoc_of% h1, ← comp_whiskerRight, ← comp_whiskerRight, h2,
      comp_whiskerRight, comp_whiskerRight, ← reassoc_of% right_assoc F ((a ⊗ a') ⊗ m) b' b,
      associator_inv_naturality_left_assoc]

end

/-- **Two-sided lineators.** The right exact linear endofunctors of a linear monoidal category `C`
with a lineator for the two-sided translations are the bimodule functors from the bimodule category
`C` to itself. -/
def equivBimoduleFunctor :
    {p : Σ G : C ⥤ C, ShiftLineator G // IsRightExactLinear k p.1} ≃ BimoduleFunctor k C C C C where
  toFun p := toBimoduleFunctor p.2 p.1.2
  invFun F := ⟨⟨F.toFunctor, ofBimoduleFunctor F⟩, F.isRightExactLinear⟩
  left_inv p := by
    refine Subtype.ext (congrArg (Sigma.mk p.1.1) (shiftLineator_ext fun a b m => ?_))
    exact (p.1.2.app_eq a b m).symm
  right_inv F := by
    refine BimoduleFunctor.ext_of_δ _ _ rfl (fun c m => heq_of_eq ?_) fun m d => heq_of_eq ?_
    · change ((ofBimoduleFunctor F).left c m).hom = (leftIso F c m).hom
      have h : F.toFunctor.map (ρ_ (c ⊗ m)).inv ≫ (rightIso F (c ⊗ m) (𝟙_ C)).hom =
          (ρ_ (F.toFunctor.obj (c ⊗ m))).inv := (δᵣ_unitality_inv (C := C) F.toFunctor (c ⊗ m)).symm
      simp only [ShiftLineator.left, ofBimoduleFunctor, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
      rw [reassoc_of% h, rightUnitor_naturality, Iso.inv_hom_id_assoc]
    · change ((ofBimoduleFunctor F).right m d).hom = (rightIso F m d).hom
      have h : F.toFunctor.map (λ_ m).inv ≫ (leftIso F (𝟙_ C) m).hom =
          (λ_ (F.toFunctor.obj m)).inv := (δₗ_unitality_inv (C := C) F.toFunctor m).symm
      simp only [ShiftLineator.right, ofBimoduleFunctor, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
      rw [reassoc_of% right_naturality_left F (λ_ m).inv d, ← comp_whiskerRight_assoc, h,
        ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]

end Published2.Links.ShiftLineator
