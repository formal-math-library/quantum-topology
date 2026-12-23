import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscEndo

/-!
# A module endofunctor with nonzero constraints

On the regular module of `DiscBase.base f` the identity on cells with unit constraint `d`, hence
composition constraint `-d`, is a module 2-functor whose squares of `χ` are `d m - d (c + m)`. It
lets the tests of whiskering see the squares of `χ` and the composition constraints with their
signs.

## Main definitions

* `HigherFusion.DiscScaled.functor d`: the pseudofunctor with constraints `d` and `-d`.
* `HigherFusion.DiscScaled.endo d`: the module 2-functor on it.
* `HigherFusion.DiscScaled.trans d d' φ`: a module transformation between two of them with
  squares `d - d'` and comparison `φ`.
-/

namespace HigherFusion.DiscScaled

open CategoryTheory Bicategory DiscDeloop DiscBase
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable {G A : Type} [AddMonoid G] [AddCommGroup A] {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}

omit [AddMonoid G] in
/-- The identity on cells with unit constraint `d`. -/
def functor (d : G → A) : DiscDeloop G A ⥤ᵖ DiscDeloop G A where
  obj x := x
  map p := p
  map₂ η := η
  mapId x := isoOf (d x.pt)
  mapComp {x _ _} _ _ := isoOf (-d x.pt)
  map₂_whisker_left := fun {x y z} p {_ _} _ => by
    obtain ⟨rfl⟩ := p
    apply val_injective
    simp
  map₂_whisker_right := fun {x y z} {p _} _ _ => by
    obtain ⟨rfl⟩ := p
    apply val_injective
    simp
  map₂_associator := fun {x y z t} p _ _ => by
    obtain ⟨rfl⟩ := p
    apply val_injective
    simp
  map₂_left_unitor := fun _ => by
    apply val_injective
    simp
  map₂_right_unitor := fun {x y} p => by
    obtain ⟨rfl⟩ := p
    apply val_injective
    simp

variable (f hf h₂ h₃) in
/-- The pseudofunctor with identity 1-cells as `χ`. -/
def data (d : G → A) : ModuleTwoFunctorData (ModuleTwoCategory.regular (base f hf h₂ h₃))
    (ModuleTwoCategory.regular (base f hf h₂ h₃)) where
  toPseudofunctor := functor d
  χ :=
    { app := fun _ => ⟨rfl⟩
      naturality := fun {p _} _ => isoOf (d p.2.pt - d (p.1.pt + p.2.pt))
      naturality_naturality := fun η => by
        apply val_injective
        simp [functor]
        abel
      naturality_id := fun p => by
        apply val_injective
        simp [functor]
        change d p.2.pt - d (p.1.pt + p.2.pt) + ((0 : A) + d (p.1.pt + p.2.pt)) =
          ((0 : A) + d p.2.pt) + 0
        abel
      naturality_comp := fun {p q r} u v => by
        obtain ⟨p₁, p₂⟩ := p
        obtain ⟨q₁, q₂⟩ := q
        obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := u
        obtain rfl : p₁ = q₁ := e₁
        obtain rfl : p₂ = q₂ := e₂
        apply val_injective
        simp [functor]
        change d p₂.pt - d (p₁.pt + p₂.pt) + ((0 : A) + -d (p₁.pt + p₂.pt)) =
          ((0 : A) + -d p₂.pt) + 0 + (d p₂.pt - d (p₁.pt + p₂.pt) + (d p₂.pt - d (p₁.pt + p₂.pt)))
        abel }
  χ_isEquivalence := fun _ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := ⟨rfl⟩) (g := ⟨rfl⟩)
    (isoOf 0) (isoOf 0), rfl⟩

variable {d : G → A}

/-- The squares of `χ` are `d m - d (c + m)`. -/
@[simp] theorem val_data_χNat {c c' m m' : DiscDeloop G A} (p : c ⟶ c') (x : m ⟶ m') :
    val A ((data f hf h₂ h₃ d).χNat p x).hom = d m.pt - d (c.pt + m.pt) := rfl

/-- The pseudofunctor fixes objects. -/
theorem data_obj (x : DiscDeloop G A) : (data f hf h₂ h₃ d).obj x = x := rfl

/-- The pseudofunctor has the same 2-cells. -/
@[simp] theorem data_map₂ {x y : DiscDeloop G A} {p q : x ⟶ y} (η : p ⟶ q) :
    (data f hf h₂ h₃ d).map₂ η = η := rfl

/-- The unit constraint is `d`. -/
@[simp] theorem val_data_mapId (x : DiscDeloop G A) :
    val A ((data f hf h₂ h₃ d).toPseudofunctor.mapId x).hom = d x.pt := rfl

/-- The composition constraint is `-d`. -/
@[simp] theorem val_data_mapComp {x y z : DiscDeloop G A} (p : x ⟶ y) (q : y ⟶ z) :
    val A ((data f hf h₂ h₃ d).toPseudofunctor.mapComp p q).hom = -d x.pt := rfl

/-- The constraint on composites of three is `-2 d`. -/
@[simp] theorem val_data_mapComp₃ {x y z t : DiscDeloop G A} (p : x ⟶ y) (q : y ⟶ z)
    (r : z ⟶ t) :
    val A ((data f hf h₂ h₃ d).toPseudofunctor.mapComp₃ p q r).hom = -d x.pt + -d y.pt := by
  simp [Pseudofunctor.mapComp₃]

variable (f hf h₂ h₃) in
/-- The module 2-functor with constraints `d` and `-d`. -/
def endo (d : G → A) : ModuleTwoFunctor (ModuleTwoCategory.regular (base f hf h₂ h₃))
    (ModuleTwoCategory.regular (base f hf h₂ h₃)) where
  toModuleTwoFunctorData := data f hf h₂ h₃ d
  ω a b m := isoOf (d (a.pt + b.pt + m.pt))
  ω_naturality := by
    intro a b a' b' m m' p p' x
    obtain ⟨rfl⟩ := p; obtain ⟨rfl⟩ := p'; obtain ⟨rfl⟩ := x
    apply val_injective
    simp [Pseudofunctor.mapSquare, ActionData.actNat]
    simp only [base_tensorObj, DiscEndo.regular_actObj, add_assoc]
    abel
  γ m := isoOf (-d m.pt)
  γ_naturality := by
    intro m m' x
    obtain ⟨rfl⟩ := x
    apply val_injective
    simp [Pseudofunctor.mapSquare]
    simp only [base_unit, zero_add]
    abel
  assoc_axiom := fun a b c m => by
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_tensorObj, data_obj, DiscEndo.regular_actObj, add_assoc]
    abel
  unit_axiom := fun a m => by
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_unit, base_tensorObj, DiscEndo.regular_actObj, zero_add, add_zero]
    abel

/-- The transformation with identity components between two of the pseudofunctors. -/
def functorTrans (d d' : G → A) : functor (G := G) (A := A) d ⟶ functor d' :=
  { app := fun _ => ⟨rfl⟩
    naturality := fun {x _} _ => isoOf (d x.pt - d' x.pt)
    naturality_naturality := fun {x y} _ _ η => by
      apply val_injective
      simp [functor]
      abel
    naturality_id := fun x => by
      apply val_injective
      simp [functor]
    naturality_comp := fun {x y z} u v => by
      obtain ⟨rfl⟩ := u
      apply val_injective
      simp [functor]
      abel }

omit [AddMonoid G] in
/-- The squares of the transformation between the pseudofunctors are `d - d'`. -/
@[simp] theorem val_functorTrans_naturality {d d' : G → A} {x y : DiscDeloop G A} (p : x ⟶ y) :
    val A ((functorTrans d d').naturality p).hom = d x.pt - d' x.pt := rfl

/-- The squares of `χ` of the module 2-functor are `d m - d (c + m)`. -/
@[simp] theorem val_endo_χNat {d : G → A} {c c' m m' : DiscDeloop G A} (p : c ⟶ c') (x : m ⟶ m') :
    val A ((endo f hf h₂ h₃ d).χNat p x).hom = d m.pt - d (c.pt + m.pt) := rfl

/-- The value of `ω` is `d (a + b + m)`. -/
@[simp] theorem val_endo_ω {d : G → A} (a b m : DiscDeloop G A) :
    val A ((endo f hf h₂ h₃ d).ω a b m).hom = d (a.pt + b.pt + m.pt) := rfl

/-- The value of `γ` is `-d`. -/
@[simp] theorem val_endo_γ {d : G → A} (m : DiscDeloop G A) :
    val A ((endo f hf h₂ h₃ d).γ m).hom = -d m.pt := rfl

/-- The composition constraint of the module 2-functor is `-d`. -/
@[simp] theorem val_endo_mapComp {d : G → A} {x y z : DiscDeloop G A} (p : x ⟶ y) (q : y ⟶ z) :
    val A ((endo f hf h₂ h₃ d).toPseudofunctor.mapComp p q).hom = -d x.pt := rfl

/-- The constraint of the module 2-functor on composites of three is `-d` at the first two
objects. -/
@[simp] theorem val_endo_mapComp₃ {d : G → A} {x y z t : DiscDeloop G A} (p : x ⟶ y) (q : y ⟶ z)
    (r : z ⟶ t) :
    val A ((endo f hf h₂ h₃ d).toPseudofunctor.mapComp₃ p q r).hom = -d x.pt + -d y.pt := by
  simp [Pseudofunctor.mapComp₃]

/-- The module 2-functor has the same 2-cells. -/
@[simp] theorem endo_map₂ {d : G → A} {x y : DiscDeloop G A} {p q : x ⟶ y} (η : p ⟶ q) :
    (endo f hf h₂ h₃ d).map₂ η = η := rfl

/-- The module 2-functor fixes objects. -/
theorem endo_obj {d : G → A} (x : DiscDeloop G A) : (endo f hf h₂ h₃ d).obj x = x := rfl

variable (f hf h₂ h₃) in
/-- The module transformation with identity components and comparison `φ c`. -/
def trans (d d' : G → A) (φ : G →+ A) :
    ModuleTwoFunctor.Transformation (endo f hf h₂ h₃ d) (endo f hf h₂ h₃ d') where
  trans := functorTrans d d'
  comparison c _ := isoOf (φ c.pt)
  comparison_naturality := by
    intro c c' m m' p x
    obtain ⟨rfl⟩ := p; obtain ⟨rfl⟩ := x
    apply val_injective
    simp [ActionData.actNat, pasteNat]
    simp only [DiscEndo.regular_actObj]
    abel
  assoc_axiom a b m := by
    apply val_injective
    simp [bicategoricalComp]
    simp only [DiscEndo.regular_actObj, base_tensorObj, map_add, add_assoc]
    abel
  unit_axiom m := by
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_unit, DiscEndo.regular_actObj, zero_add, map_zero]
    abel

/-- The comparison of the transformation is `φ c`. -/
@[simp] theorem val_trans_comparison {d d' : G → A} {φ : G →+ A} (c m : DiscDeloop G A) :
    val A ((trans f hf h₂ h₃ d d' φ).comparison c m).hom = φ c.pt := rfl

/-- The squares of the transformation are `d - d'`. -/
@[simp] theorem val_trans_trans_naturality {d d' : G → A} {φ : G →+ A} {x y : DiscDeloop G A}
    (p : x ⟶ y) :
    val A ((trans f hf h₂ h₃ d d' φ).trans.naturality p).hom = d x.pt - d' x.pt := rfl

end HigherFusion.DiscScaled
