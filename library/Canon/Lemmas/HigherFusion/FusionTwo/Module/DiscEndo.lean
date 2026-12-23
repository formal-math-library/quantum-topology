import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.Lemmas.HigherFusion.FusionTwo.Module.DiscBase

/-!
# Module endofunctors of the regular module of a discrete delooping

On the regular module of `DiscBase.base f` a 3-cocycle `q` on `G` with values in `A` whose value
at a unit in the middle is `r` is the pair of cells `ω`, `γ` of a module 2-functor over the
identity pseudofunctor, and a 2-cochain `h` with the boundary condition of `q` and `q'` is the
comparison of a module transformation between two of them.

## Main definitions

* `HigherFusion.DiscEndo.endo`: the module 2-functor of a cocycle.
* `HigherFusion.DiscEndo.trans`: the module transformation of a cochain.
-/

namespace HigherFusion.DiscEndo

open CategoryTheory Bicategory DiscDeloop DiscBase
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable {G A : Type} [AddMonoid G] [AddCommGroup A] {f : G → G → G → G → A}
  {hf : ∀ a b c d e : G, f b c d e + f a (b + c) d e + f a b c (d + e) =
      f a b c d + f a b (c + d) e + f (a + b) c d e}
  {h₂ : ∀ a c d : G, f a 0 c d = 0} {h₃ : ∀ a b d : G, f a b 0 d = 0}

variable (f hf h₂ h₃) in
/-- The identity pseudofunctor with identity 1-cells as `χ`. -/
def data : ModuleTwoFunctorData (ModuleTwoCategory.regular (base f hf h₂ h₃))
    (ModuleTwoCategory.regular (base f hf h₂ h₃)) where
  toPseudofunctor := Pseudofunctor.id _
  χ := transOfEq (fun _ => rfl) (fun _ => rfl) (fun _ => by
      change ((0 : A) + 0) + (0 : A) = (0 : A) + 0; simp)
    fun _ _ => by change ((0 : A) + 0) + (0 : A) = (0 : A) + 0; simp
  χ_isEquivalence := fun _ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit (f := ⟨rfl⟩) (g := ⟨rfl⟩)
    (isoOf 0) (isoOf 0), rfl⟩

section Pasting

variable {x y z : DiscDeloop G A}

omit [AddMonoid G] in
/-- The value of a composite of invertible 2-cells. -/
@[simp] theorem val_isoTrans {p p' p'' : x ⟶ y} (e : p ≅ p') (e' : p' ≅ p'') :
    val A (e ≪≫ e').hom = val A e.hom + val A e'.hom := rfl

omit [AddMonoid G] in
/-- The value of the inverse of an invertible 2-cell. -/
@[simp] theorem val_isoSymm {p p' : x ⟶ y} (e : p ≅ p') : val A e.symm.hom = -val A e.hom :=
  val_inv e

omit [AddMonoid G] in
/-- Whiskering on the left keeps the value of an invertible 2-cell. -/
@[simp] theorem val_whiskerLeftIso (p : x ⟶ y) {q q' : y ⟶ z} (e : q ≅ q') :
    val A (whiskerLeftIso p e).hom = val A e.hom := rfl

omit [AddMonoid G] in
/-- Whiskering on the right keeps the value of an invertible 2-cell. -/
@[simp] theorem val_whiskerRightIso {p p' : x ⟶ y} (e : p ≅ p') (q : y ⟶ z) :
    val A (whiskerRightIso e q).hom = val A e.hom := rfl

end Pasting

/-- The squares of `χ` are zero. -/
@[simp] theorem val_data_χNat {c c' m m' : DiscDeloop G A} (p : c ⟶ c') (x : m ⟶ m') :
    val A ((data f hf h₂ h₃).χNat p x).hom = 0 := by
  simp only [ModuleTwoFunctorData.χNat, data]; rfl

/-- The pseudofunctor has the same 2-cells. -/
@[simp] theorem data_map₂ {x y : DiscDeloop G A} {p q : x ⟶ y} (η : p ⟶ q) :
    (data f hf h₂ h₃).map₂ η = η := rfl

/-- The unit constraints are trivial. -/
@[simp] theorem val_data_mapId (x : DiscDeloop G A) :
    val A ((data f hf h₂ h₃).toPseudofunctor.mapId x).hom = 0 := rfl

/-- The composition constraints are trivial. -/
@[simp] theorem val_data_mapComp {x y z : DiscDeloop G A} (p : x ⟶ y) (q : y ⟶ z) :
    val A ((data f hf h₂ h₃).toPseudofunctor.mapComp p q).hom = 0 := rfl

/-- The constraints on composites of three are trivial. -/
@[simp] theorem val_data_mapComp₃ {x y z t : DiscDeloop G A} (p : x ⟶ y) (q : y ⟶ z)
    (r : z ⟶ t) : val A ((data f hf h₂ h₃).toPseudofunctor.mapComp₃ p q r).hom = 0 := by
  simp [Pseudofunctor.mapComp₃]

/-- The regular action at two invertible 2-cells has the sum of their values. -/
@[simp] theorem val_actHomIso {c c' m m' : DiscDeloop G A} {p p' : c ⟶ c'} {q q' : m ⟶ m'}
    (e₁ : p ≅ p') (e₂ : q ≅ q') :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).actHomIso e₁ e₂).hom =
      val A e₁.hom + val A e₂.hom := rfl

/-- The composition comparison of the regular action is `0`. -/
@[simp] theorem val_actComp {a a' a'' b b' b'' : DiscDeloop G A} (p : a ⟶ a')
    (p' : a' ⟶ a'') (q : b ⟶ b') (q' : b' ⟶ b'') :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).actComp p p' q q').hom = 0 := neg_zero

/-- The unit comparison of the regular action is `0`. -/
@[simp] theorem val_actIdIso (a b : DiscDeloop G A) :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).actIdIso a b).hom = 0 := rfl

/-- The associativity squares of the regular action are `0`. -/
@[simp] theorem val_assocNat {a a' b b' m m' : DiscDeloop G A} (p : a ⟶ a') (q : b ⟶ b')
    (r : m ⟶ m') :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).assocNat p q r).hom = 0 := rfl

/-- The unit squares of the regular action are `0`. -/
@[simp] theorem val_unitNat {m m' : DiscDeloop G A} (x : m ⟶ m') :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).unitNat x).hom = 0 := rfl

/-- The pentagonator of the regular module is that of the monoidal structure. -/
@[simp] theorem val_regular_pentagonator (a b c m : DiscDeloop G A) :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).pentagonator a b c m).hom =
      f a.pt b.pt c.pt m.pt := rfl

/-- The triangles of the regular module are `0`. -/
@[simp] theorem val_mu (x y : DiscDeloop G A) :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).mu x y).hom = 0 := by
  exact neg_zero

/-- The regular action on 2-cells is the sum. -/
@[simp] theorem val_act_map₂ {p p' : DiscDeloop G A × DiscDeloop G A} {x y : p ⟶ p'} (η : x ⟶ y) :
    val A ((ModuleTwoCategory.regular (base f hf h₂ h₃)).act.map₂ η) =
      val A η.1 + val A η.2 := rfl

/-- The pseudofunctor fixes objects. -/
theorem data_obj (x : DiscDeloop G A) : (data f hf h₂ h₃).obj x = x := rfl

/-- The regular action is the sum. -/
theorem regular_actObj (x y : DiscDeloop G A) :
    (ModuleTwoCategory.regular (base f hf h₂ h₃)).actObj x y = ⟨x.pt + y.pt⟩ := rfl

variable (f hf h₂ h₃) in
/-- The module 2-functor of a 3-cocycle `q` with value `r` at a unit in the middle. -/
def endo (q : G → G → G → A) (r : G → A)
    (hq : ∀ a b c m, q b c m + q a (b + c) m = q a b (c + m) + q (a + b) c m)
    (hr : ∀ a m, q a 0 m = r m) :
    ModuleTwoFunctor (ModuleTwoCategory.regular (base f hf h₂ h₃))
      (ModuleTwoCategory.regular (base f hf h₂ h₃)) where
  toModuleTwoFunctorData := data f hf h₂ h₃
  ω a b m := isoOf (q a.pt b.pt m.pt)
  ω_naturality := by
    intro a b a' b' m m' p p' x
    obtain ⟨rfl⟩ := p; obtain ⟨rfl⟩ := p'; obtain ⟨rfl⟩ := x
    apply val_injective
    simp [Pseudofunctor.mapSquare, ActionData.actNat]
  γ m := isoOf (r m.pt)
  γ_naturality := by
    intro m m' x
    obtain ⟨rfl⟩ := x
    apply val_injective
    simp [Pseudofunctor.mapSquare]
  assoc_axiom := fun a b c m => by
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_tensorObj, data_obj, regular_actObj]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (hq a.pt b.pt c.pt m.pt)
  unit_axiom := fun a m => by
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_unit]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (hr a.pt m.pt)

section Endo

variable {q : G → G → G → A} {r : G → A}
  {hq : ∀ a b c m, q b c m + q a (b + c) m = q a b (c + m) + q (a + b) c m}
  {hr : ∀ a m, q a 0 m = r m}

/-- `ω` of the functor of `q` is `q`. -/
@[simp] theorem val_endo_ω (a b m : DiscDeloop G A) :
    val A ((endo f hf h₂ h₃ q r hq hr).ω a b m).hom = q a.pt b.pt m.pt := rfl

/-- `γ` of the functor of `q` is `r`. -/
@[simp] theorem val_endo_γ (m : DiscDeloop G A) :
    val A ((endo f hf h₂ h₃ q r hq hr).γ m).hom = r m.pt := rfl

/-- The functor of `q` fixes objects. -/
theorem endo_obj (x : DiscDeloop G A) : (endo f hf h₂ h₃ q r hq hr).obj x = x := rfl

/-- The squares of `χ` of the functor of `q` are zero. -/
@[simp] theorem val_endo_χNat {c c' m m' : DiscDeloop G A} (p : c ⟶ c') (x : m ⟶ m') :
    val A ((endo f hf h₂ h₃ q r hq hr).χNat p x).hom = 0 := val_data_χNat p x

/-- The functor of `q` has the same 2-cells. -/
@[simp] theorem endo_map₂ {x y : DiscDeloop G A} {p p' : x ⟶ y} (η : p ⟶ p') :
    (endo f hf h₂ h₃ q r hq hr).map₂ η = η := rfl

/-- The functor of `q` keeps invertible 2-cells. -/
@[simp] theorem val_endo_map₂Iso {x y : DiscDeloop G A} {p p' : x ⟶ y} (e : p ≅ p') :
    val A ((endo f hf h₂ h₃ q r hq hr).toPseudofunctor.map₂Iso e).hom = val A e.hom := rfl

/-- The unit constraints of the functor of `q` are trivial. -/
@[simp] theorem val_endo_mapId (x : DiscDeloop G A) :
    val A ((endo f hf h₂ h₃ q r hq hr).toPseudofunctor.mapId x).hom = 0 := rfl

/-- The composition constraints of the functor of `q` are trivial. -/
@[simp] theorem val_endo_mapComp {x y z : DiscDeloop G A} (p : x ⟶ y) (p' : y ⟶ z) :
    val A ((endo f hf h₂ h₃ q r hq hr).toPseudofunctor.mapComp p p').hom = 0 := rfl

/-- The constraints of the functor of `q` on composites of three are trivial. -/
@[simp] theorem val_endo_mapComp₃ {x y z t : DiscDeloop G A} (p : x ⟶ y) (p' : y ⟶ z)
    (p'' : z ⟶ t) :
    val A ((endo f hf h₂ h₃ q r hq hr).toPseudofunctor.mapComp₃ p p' p'').hom = 0 := by
  simp [Pseudofunctor.mapComp₃]

variable {q' : G → G → G → A} {r' : G → A}
  {hq' : ∀ a b c m, q' b c m + q' a (b + c) m = q' a b (c + m) + q' (a + b) c m}
  {hr' : ∀ a m, q' a 0 m = r' m}

variable (hq hr hq' hr') in
/-- The identity transformation with comparison `h`, between the functors of `q` and `q'`. -/
def trans (h : G → G → A)
    (hh : ∀ a b m, q a b m + h a (b + m) + h b m = h (a + b) m + q' a b m)
    (hu : ∀ m, r m + h 0 m = r' m) :
    ModuleTwoFunctor.Transformation (endo f hf h₂ h₃ q r hq hr)
      (endo f hf h₂ h₃ q' r' hq' hr') where
  trans := 𝟙 (endo f hf h₂ h₃ q r hq hr).toPseudofunctor
  comparison c m := isoOf (h c.pt m.pt)
  comparison_naturality := by
    intro c c' m m' p x
    obtain ⟨rfl⟩ := p; obtain ⟨rfl⟩ := x
    apply val_injective
    simp [ActionData.actNat]
  assoc_axiom a b m := by
    apply val_injective
    simp [bicategoricalComp]
    simp only [regular_actObj, base_tensorObj]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (hh a.pt b.pt m.pt)
  unit_axiom m := by
    apply val_injective
    simp [bicategoricalComp]
    simp only [base_unit]
    exact (eq_iff_eq_of_sub_eq_sub (by abel)).mp (hu m.pt)

/-- The comparison of the transformation of `h` is `h`. -/
@[simp] theorem val_trans_comparison {h : G → G → A}
    {hh : ∀ a b m, q a b m + h a (b + m) + h b m = h (a + b) m + q' a b m}
    {hu : ∀ m, r m + h 0 m = r' m} (c m : DiscDeloop G A) :
    val A ((trans (f := f) (hf := hf) (h₂ := h₂) (h₃ := h₃) hq hr hq' hr' h hh hu).comparison
      c m).hom = h c.pt m.pt := rfl

/-- The squares of the transformation of `h` are zero. -/
@[simp] theorem val_trans_trans_naturality {h : G → G → A}
    {hh : ∀ a b m, q a b m + h a (b + m) + h b m = h (a + b) m + q' a b m}
    {hu : ∀ m, r m + h 0 m = r' m} {m m' : DiscDeloop G A} (x : m ⟶ m') :
    val A ((trans (f := f) (hf := hf) (h₂ := h₂) (h₃ := h₃) hq hr hq' hr' h hh hu).trans.naturality
      x).hom = 0 :=
  val_id_naturality_hom x

end Endo

variable (f hf h₂ h₃) in
/-- The functor of the zero cocycle. -/
abbrev zero : ModuleTwoFunctor (ModuleTwoCategory.regular (base f hf h₂ h₃))
    (ModuleTwoCategory.regular (base f hf h₂ h₃)) :=
  endo f hf h₂ h₃ (fun _ _ _ => 0) (fun _ => 0) (fun _ _ _ _ => rfl) fun _ _ => rfl

variable (f hf h₂ h₃) in
/-- The endotransformation of the zero functor with an additive function as comparison. -/
def additive (φ : G →+ A) :
    ModuleTwoFunctor.Transformation (zero f hf h₂ h₃) (zero f hf h₂ h₃) :=
  trans _ _ _ _ (fun c _ => φ c) (fun a b _ => by simp [map_add]) fun _ => by simp

end HigherFusion.DiscEndo
