import Canon.Lemmas.ModularExtension.Mext.EquivalenceOrbit
import Canon.Lemmas.TensorCat.Orbit.Basic
import Canon.Published.TensorCat.OrbitCategory
import Mathlib.Data.ZMod.Basic

/-!
# The orbit category of a central involution

A central involution `B` of a monoidal category `C` is an object `Z` of the centre with `Z ⊗ Z ≅ 𝟙`.
The group with two elements then acts on `C` by `X ↦ X ⊗ Z`, and the orbit category of this action
is written in two ways: as `TensorCat.Orbit B`, whose morphisms are pairs of an untwisted and a
twisted morphism of `C`, and as `Published.TensorCat.OrbitCategory C (ZMod 2)`, the orbit category
of any group that acts on `C`. Here the two are identified.

## Main definitions

* `Published.Links.OrbitCategory.shift B`: the action of the group with two elements.
* `Published.Links.OrbitCategory.homEquiv B V W`: the isomorphism of the groups of morphisms.
* `Published.Links.OrbitCategory.orbitFunctor B`: the isomorphism of the categories.

## Main results

* `Published.Links.OrbitCategory.bijective_obj` and `Published.Links.OrbitCategory.fullyFaithful`:
  the functor is bijective on objects and on morphisms.
* `Published.Links.OrbitCategory.functor_comp_orbitFunctor`: it carries the canonical functor from
  `C` to the canonical functor.
* `Published.Links.OrbitCategory.mapIso_tensorInvolutionIso`: it carries the isomorphism of `V ⊗ Z`
  with `V` to that of the shift of `V` with `V`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat Published.TensorCat

namespace Published.Links.OrbitCategory

universe v u

section Pair

variable {C : Type u} [Category.{v} C] [Preadditive C] {A : Type*} [AddGroup A] [HasShift C A]
  {X Y : C}

/-- The component of a morphism of one degree in this degree. -/
theorem of_apply_self (a : A) (f : ShiftedHom X Y a) : OrbitHom.of a f a = f := by
  classical
  exact DirectSum.of_eq_same a f

/-- The other components of a morphism of one degree. -/
theorem of_apply_of_ne {a b : A} (f : ShiftedHom X Y a) (h : b ≠ a) : OrbitHom.of a f b = 0 := by
  classical
  exact DirectSum.of_eq_of_ne a b f h

variable [HasShift C (ZMod 2)]

/-- The component of degree `0` of a sum of morphisms of degrees `0` and `1`. -/
theorem of_add_of_zero (f : ShiftedHom X Y (0 : ZMod 2)) (g : ShiftedHom X Y (1 : ZMod 2)) :
    (OrbitHom.of 0 f + OrbitHom.of 1 g) 0 = f := by
  rw [DirectSum.add_apply, of_apply_self, of_apply_of_ne g (by decide), add_zero]

/-- The component of degree `1` of a sum of morphisms of degrees `0` and `1`. -/
theorem of_add_of_one (f : ShiftedHom X Y (0 : ZMod 2)) (g : ShiftedHom X Y (1 : ZMod 2)) :
    (OrbitHom.of 0 f + OrbitHom.of 1 g) 1 = g := by
  rw [DirectSum.add_apply, of_apply_self, of_apply_of_ne f (by decide), zero_add]

/-- A morphism of the orbit category of an action of the group with two elements is the sum of its
components. -/
theorem eq_of_add_of (F : OrbitHom (ZMod 2) X Y) : OrbitHom.of 0 (F 0) + OrbitHom.of 1 (F 1) = F :=
  DFinsupp.ext fun a => by
    rcases (by decide +revert : a = 0 ∨ a = 1) with rfl | rfl
    · exact of_add_of_zero _ _
    · exact of_add_of_one _ _

end Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The element `0` of the group with two elements acts by the identity, and the element `1` by
tensoring with the object of a central involution on the right. -/
def twist (B : CentralInvolution C) : ZMod 2 → C ⥤ C
  | ⟨0, _⟩ => 𝟭 C
  | ⟨1, _⟩ => tensorRight B.Z.1

/-- Tensoring twice with the object of a central involution is isomorphic to the identity. -/
def contractIso (B : CentralInvolution C) : tensorRight B.Z.1 ⋙ tensorRight B.Z.1 ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => α_ X B.Z.1 B.Z.1 ≪≫ whiskerLeftIso X B.ι ≪≫ ρ_ X)
    fun f => by simpa [Orbit.contract] using Orbit.contract_naturality B f

/-- Contracting the last two of three factors is contracting the first two. -/
theorem contractIso_inv_app_tensor (B : CentralInvolution C) (X : C) :
    (contractIso B).inv.app (X ⊗ B.Z.1) = (contractIso B).inv.app X ▷ B.Z.1 :=
  congrArg Iso.inv (show (contractIso B).app (X ⊗ B.Z.1) =
    whiskerRightIso ((contractIso B).app X) B.Z.1 from Iso.ext (Orbit.contract_tensor B X))

/-- The action of a sum. -/
def twistAdd (B : CentralInvolution C) : ∀ n m : ZMod 2, twist B (n + m) ≅ twist B n ⋙ twist B m
  | ⟨0, _⟩, ⟨0, _⟩ => (Functor.leftUnitor (𝟭 C)).symm
  | ⟨0, _⟩, ⟨1, _⟩ => (Functor.leftUnitor (tensorRight B.Z.1)).symm
  | ⟨1, _⟩, ⟨0, _⟩ => (Functor.rightUnitor (tensorRight B.Z.1)).symm
  | ⟨1, _⟩, ⟨1, _⟩ => (contractIso B).symm

/-- The action of the group with two elements given by a central involution. -/
def shiftCore (B : CentralInvolution C) : ShiftMkCore C (ZMod 2) where
  F := twist B
  zero := Iso.refl _
  add := twistAdd B
  assoc_hom_app := fun a b c X => by
    match a, b, c with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
      change 𝟙 X ≫ 𝟙 X = 𝟙 X ≫ 𝟙 X ≫ 𝟙 X
      simp
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
      change 𝟙 (X ⊗ B.Z.1) ≫ 𝟙 X ▷ B.Z.1 = 𝟙 (X ⊗ B.Z.1) ≫ 𝟙 (X ⊗ B.Z.1) ≫ 𝟙 (X ⊗ B.Z.1)
      simp
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
      change 𝟙 (X ⊗ B.Z.1) ≫ 𝟙 (X ⊗ B.Z.1) =
        𝟙 (X ⊗ B.Z.1) ≫ 𝟙 (X ⊗ B.Z.1) ≫ 𝟙 (X ⊗ B.Z.1)
      simp
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
      change (contractIso B).inv.app X ≫ 𝟙 (X ⊗ B.Z.1) ▷ B.Z.1 =
        𝟙 X ≫ 𝟙 X ≫ (contractIso B).inv.app X
      simp
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ =>
      change 𝟙 (X ⊗ B.Z.1) ≫ 𝟙 (X ⊗ B.Z.1) =
        𝟙 (X ⊗ B.Z.1) ≫ 𝟙 (X ⊗ B.Z.1) ≫ 𝟙 (X ⊗ B.Z.1)
      simp
    | ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩ =>
      change (contractIso B).inv.app X ≫ 𝟙 (X ⊗ B.Z.1) ▷ B.Z.1 =
        𝟙 X ≫ (contractIso B).inv.app X ≫ 𝟙 ((X ⊗ B.Z.1) ⊗ B.Z.1)
      simp
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩ =>
      change 𝟙 X ≫ (contractIso B).inv.app X =
        𝟙 X ≫ (contractIso B).inv.app X ≫ 𝟙 ((X ⊗ B.Z.1) ⊗ B.Z.1)
      simp
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩ =>
      change 𝟙 (X ⊗ B.Z.1) ≫ (contractIso B).inv.app X ▷ B.Z.1 =
        𝟙 (X ⊗ B.Z.1) ≫ 𝟙 (X ⊗ B.Z.1) ≫ (contractIso B).inv.app (X ⊗ B.Z.1)
      rw [contractIso_inv_app_tensor, Category.id_comp, Category.id_comp]
  zero_add_hom_app := fun a X => by
    match a with
    | ⟨0, _⟩ =>
      change 𝟙 X = 𝟙 X ≫ 𝟙 X
      simp
    | ⟨1, _⟩ =>
      change 𝟙 (X ⊗ B.Z.1) = 𝟙 (X ⊗ B.Z.1) ≫ 𝟙 X ▷ B.Z.1
      simp
  add_zero_hom_app := fun a X => by
    match a with
    | ⟨0, _⟩ =>
      change 𝟙 X = 𝟙 X ≫ 𝟙 X
      simp
    | ⟨1, _⟩ =>
      change 𝟙 (X ⊗ B.Z.1) = 𝟙 (X ⊗ B.Z.1) ≫ 𝟙 (X ⊗ B.Z.1)
      simp

/-- The action of the group with two elements given by a central involution, as a shift. -/
@[instance_reducible]
def shift (B : CentralInvolution C) : HasShift C (ZMod 2) :=
  hasShiftMk C (ZMod 2) (shiftCore B)

variable [Preadditive C] [MonoidalPreadditive C]

/-- The action is additive. -/
theorem additive_shiftFunctor (B : CentralInvolution C) (a : ZMod 2) :
    letI := shift B
    (shiftFunctor C a).Additive :=
  match a with
  | ⟨0, _⟩ => inferInstanceAs (𝟭 C).Additive
  | ⟨1, _⟩ => inferInstanceAs (tensorRight B.Z.1).Additive

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The composite of two morphisms of the orbit category, of degrees `a` and `b`. -/
theorem shiftedHom_comp (B : CentralInvolution C) (a b : ZMod 2) {X Y W : C}
    (f : X ⟶ (twist B a).obj Y) (g : Y ⟶ (twist B b).obj W) :
    letI := shift B
    ShiftedHom.comp (M := ZMod 2) (a := a) (b := b) f g rfl =
      f ≫ (twist B a).map g ≫ (twistAdd B b a).inv.app W := by
  let _ := shift B
  exact congrArg (fun e : shiftFunctor C (b + a) ≅ shiftFunctor C b ⋙ shiftFunctor C a =>
    f ≫ (twist B a).map g ≫ e.inv.app W) (shiftFunctorAdd'_eq_shiftFunctorAdd C b a)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A morphism as a morphism of degree zero. -/
theorem shiftedHom_mk₀ (B : CentralInvolution C) {X Y : C} (f : X ⟶ Y) :
    letI := shift B
    ShiftedHom.mk₀ (0 : ZMod 2) rfl f = f := by
  let _ := shift B
  change f ≫ 𝟙 Y ≫ 𝟙 Y = f
  rw [Category.comp_id, Category.comp_id]

/-- **Morphisms of the orbit categories.** A morphism `TensorCat.Orbit.Hom`, a pair of an untwisted
and a twisted morphism of `C`, is a morphism `Published.TensorCat.OrbitHom` for the action of the
group with two elements: the sum of its two parts, in the degrees `0` and `1`. -/
def homEquiv (B : CentralInvolution C) (V W : Orbit B) :
    letI := shift B
    (V ⟶ W) ≃+ OrbitHom (ZMod 2) V.obj W.obj :=
  letI := shift B
  { toFun f := OrbitHom.of (A := ZMod 2) (X := V.obj) (Y := W.obj) 0 f.f₀ +
      OrbitHom.of (A := ZMod 2) (X := V.obj) (Y := W.obj) 1 f.f₁
    invFun F := ⟨F 0, F 1⟩
    left_inv f := Orbit.Hom.ext (of_add_of_zero (X := V.obj) (Y := W.obj) f.f₀ f.f₁)
      (of_add_of_one (X := V.obj) (Y := W.obj) f.f₀ f.f₁)
    right_inv F := eq_of_add_of F
    map_add' _ _ := (congrArg₂ (· + ·) (map_add (OrbitHom.of (0 : ZMod 2)) _ _)
      (map_add (OrbitHom.of (1 : ZMod 2)) _ _)).trans (add_add_add_comm _ _ _ _) }

omit [MonoidalPreadditive C] in
/-- The identities of the two orbit categories agree. -/
theorem homEquiv_id (B : CentralInvolution C) (V : Orbit B) :
    letI := shift B
    homEquiv B V V (𝟙 V) = OrbitHom.of 0 (ShiftedHom.mk₀ 0 rfl (𝟙 V.obj)) :=
  letI := shift B
  (congrArg₂ (· + ·) (congrArg (OrbitHom.of (0 : ZMod 2)) (shiftedHom_mk₀ B (𝟙 V.obj)).symm)
    (map_zero (OrbitHom.of (1 : ZMod 2)))).trans (add_zero _)

/-- The compositions of the two orbit categories agree. -/
theorem homEquiv_comp (B : CentralInvolution C) {V W U : Orbit B} (f : V ⟶ W) (g : W ⟶ U) :
    letI := shift B
    haveI := additive_shiftFunctor B
    homEquiv B V U (f ≫ g) = OrbitHom.comp (homEquiv B V W f) (homEquiv B W U g) := by
  let _ := shift B
  have := additive_shiftFunctor B
  have h00 : OrbitHom.comp (OrbitHom.of 0 f.f₀) (OrbitHom.of 0 g.f₀) =
      OrbitHom.of (A := ZMod 2) (X := V.obj) (Y := U.obj) 0 (f.f₀ ≫ g.f₀) :=
    (OrbitHom.comp_of_of _ _ rfl).trans (congrArg _ ((shiftedHom_comp B 0 0 f.f₀ g.f₀).trans 
      (congrArg (f.f₀ ≫ ·) (Category.comp_id _))))
  have h01 : OrbitHom.comp (OrbitHom.of 0 f.f₀) (OrbitHom.of 1 g.f₁) =
      OrbitHom.of (A := ZMod 2) (X := V.obj) (Y := U.obj) 1 (f.f₀ ≫ g.f₁) :=
    (OrbitHom.comp_of_of _ _ rfl).trans (congrArg _ ((shiftedHom_comp B 0 1 f.f₀ g.f₁).trans 
      (congrArg (f.f₀ ≫ ·) (Category.comp_id _))))
  have h10 : OrbitHom.comp (OrbitHom.of 1 f.f₁) (OrbitHom.of 0 g.f₀) =
      OrbitHom.of (A := ZMod 2) (X := V.obj) (Y := U.obj) 1 (f.f₁ ≫ g.f₀ ▷ B.Z.1) :=
    (OrbitHom.comp_of_of _ _ rfl).trans (congrArg _ ((shiftedHom_comp B 1 0 f.f₁ g.f₀).trans 
      (congrArg (f.f₁ ≫ ·) (Category.comp_id _))))
  have h11 : OrbitHom.comp (OrbitHom.of 1 f.f₁) (OrbitHom.of 1 g.f₁) =
      OrbitHom.of (A := ZMod 2) (X := V.obj) (Y := U.obj) 0
        (f.f₁ ≫ g.f₁ ▷ B.Z.1 ≫ Orbit.contract B U.obj) :=
    (OrbitHom.comp_of_of _ _ rfl).trans (congrArg _ (shiftedHom_comp B 1 1 f.f₁ g.f₁))
  change OrbitHom.of (A := ZMod 2) (X := V.obj) (Y := U.obj) 0
      (f.f₀ ≫ g.f₀ + f.f₁ ≫ g.f₁ ▷ B.Z.1 ≫ Orbit.contract B U.obj) +
    OrbitHom.of (A := ZMod 2) (X := V.obj) (Y := U.obj) 1 (f.f₀ ≫ g.f₁ + f.f₁ ≫ g.f₀ ▷ B.Z.1) =
      OrbitHom.comp (OrbitHom.of 0 f.f₀ + OrbitHom.of 1 f.f₁)
        (OrbitHom.of 0 g.f₀ + OrbitHom.of 1 g.f₁)
  rw [map_add OrbitHom.comp, AddMonoidHom.add_apply, map_add, map_add, h00, h01, h10, h11]
  have key (a b c d : OrbitHom (ZMod 2) V.obj U.obj) : a + d + (b + c) = a + b + (c + d) := by abel
  exact (congrArg₂ (· + ·) (map_add (OrbitHom.of (0 : ZMod 2)) _ _)
    (map_add (OrbitHom.of (1 : ZMod 2)) _ _)).trans (key _ _ _ _)

/-- **The isomorphism of the orbit categories** `TensorCat.Orbit B` and
`Published.TensorCat.OrbitCategory C (ZMod 2)`, for a central involution `B` of `C`. It does not
change the objects of `C`, and it sends a pair of an untwisted and a twisted morphism to their
sum. -/
def orbitFunctor (B : CentralInvolution C) :
    letI := shift B
    haveI := additive_shiftFunctor B
    Orbit B ⥤ Published.TensorCat.OrbitCategory C (ZMod 2) :=
  letI := shift B
  haveI := additive_shiftFunctor B
  { obj V := V.obj
    map {V W} f := homEquiv B V W f
    map_id V := homEquiv_id B V
    map_comp f g := homEquiv_comp B f g }

/-- The isomorphism of the orbit categories is bijective on morphisms. -/
def fullyFaithful (B : CentralInvolution C) :
    letI := shift B
    haveI := additive_shiftFunctor B
    (orbitFunctor B).FullyFaithful :=
  letI := shift B
  haveI := additive_shiftFunctor B
  { preimage {V W} F := (homEquiv B V W).symm F
    map_preimage {V W} F := (homEquiv B V W).apply_symm_apply F
    preimage_map {V W} f := (homEquiv B V W).symm_apply_apply f }

/-- The isomorphism of the orbit categories is bijective on objects. -/
theorem bijective_obj (B : CentralInvolution C) :
    letI := shift B
    haveI := additive_shiftFunctor B
    Function.Bijective (orbitFunctor B).obj :=
  ⟨fun _ _ h => congrArg Orbit.of h, fun X => ⟨Orbit.of X, rfl⟩⟩

/-- The morphism `TensorCat.Orbit.inc f` given by a morphism `f` of `C` is its image under the
canonical functor `Published.TensorCat.OrbitCategory.functor`. -/
theorem map_inc (B : CentralInvolution C) {V W : C} (f : V ⟶ W) :
    letI := shift B
    haveI := additive_shiftFunctor B
    (orbitFunctor B).map (Orbit.inc f) =
      (Published.TensorCat.OrbitCategory.functor C (ZMod 2)).map f :=
  letI := shift B
  (congrArg₂ (· + ·) (congrArg (OrbitHom.of (0 : ZMod 2)) (shiftedHom_mk₀ B f).symm)
    (map_zero (OrbitHom.of (1 : ZMod 2)))).trans (add_zero _)

/-- **The canonical functors** `TensorCat.Orbit.functor` and
`Published.TensorCat.OrbitCategory.functor` from `C` to its orbit category agree. -/
theorem functor_comp_orbitFunctor (B : CentralInvolution C) :
    letI := shift B
    haveI := additive_shiftFunctor B
    Orbit.functor B ⋙ orbitFunctor B = Published.TensorCat.OrbitCategory.functor C (ZMod 2) := by
  let _ := shift B
  have := additive_shiftFunctor B
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f => (map_inc B f).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- **The isomorphisms agree**: for every central involution and every object `V`, the isomorphism
of `V ⊗ Z` with `V` in the orbit category is that of the shift of `V` by `1` with `V`. -/
theorem mapIso_tensorInvolutionIso (B : CentralInvolution C) (V : C) :
    letI := shift B
    haveI := additive_shiftFunctor B
    (orbitFunctor B).mapIso (Orbit.tensorInvolutionIso B V) =
      Published.TensorCat.OrbitCategory.shiftIso V (1 : ZMod 2) := by
  let _ := shift B
  have := additive_shiftFunctor B
  exact Iso.ext ((congrArg (· + OrbitHom.of (A := ZMod 2) (X := V ⊗ B.Z.1) (Y := V) 1
    (𝟙 (V ⊗ B.Z.1))) (map_zero (OrbitHom.of (X := V ⊗ B.Z.1) (Y := V) (0 : ZMod 2)))).trans
      (zero_add _))

end Published.Links.OrbitCategory
