/-
Objects of a bimodule category on which the right action is the left action through a tensor
functor.
-/
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Intertwiners

Let `M` be an `A`–`D`-bimodule category, `x` an object of `M` and `F : D ⥤ A` a monoidal functor.
An intertwiner is a coherent family of isomorphisms `x ⊙ᵣ d ≅ F d ⊙ₗ x`. For `M = A` and `F` the
identity it is a half-braiding.

* `FurtherTheory.OuterTwist.Exchange F x`: natural isomorphisms `x ⊙ᵣ d ≅ F d ⊙ₗ x`.
* `FurtherTheory.OuterTwist.Intertwiner F x`: coherent ones.
* `FurtherTheory.OuterTwist.Exchange.lineator`: the isomorphisms `(a ⊙ₗ x) ⊙ᵣ d ≅ (a ⊗ F d) ⊙ₗ x`.
* `FurtherTheory.OuterTwist.Exchange.exists_intertwiner`: if `a ↦ a ⊙ₗ x` is fully faithful, an
  exchange on `x` is an intertwiner for some monoidal structure on its functor.
-/

noncomputable section

namespace FurtherTheory.OuterTwist

open CategoryTheory MonoidalCategory TensorCat BimoduleCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u

variable {A D M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction D M]

section Middle

variable [BimoduleCategory A D M]

/-- The middle associator is natural in the object acting from the right. -/
theorem middle_naturality_right (a : A) (m : M) {d d' : D} (f : d ⟶ d') :
    (a ⊙ₗ m) ⊴ᵣ f ≫ (middleAssocIso a m d').hom =
      (middleAssocIso a m d).hom ≫ a ⊴ₗ (m ⊴ᵣ f) := by
  simpa using middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) f

/-- The middle associator is natural in the object acted on. -/
theorem middle_naturality_middle (a : A) {m m' : M} (f : m ⟶ m') (d : D) :
    (a ⊴ₗ f) ⊵ᵣ d ≫ (middleAssocIso a m' d).hom =
      (middleAssocIso a m d).hom ≫ a ⊴ₗ (f ⊵ᵣ d) := by
  simpa using middleAssocIso_hom_naturality (𝟙 a) f (𝟙 d)

/-- The middle associator is natural in the object acting from the left. -/
theorem middle_naturality_left {a a' : A} (f : a ⟶ a') (m : M) (d : D) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (middleAssocIso a' m d).hom =
      (middleAssocIso a m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
  simpa using middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)

end Middle

/-- Isomorphisms `x ⊙ᵣ d ≅ F d ⊙ₗ x`, natural in `d`. -/
@[ext]
structure Exchange (F : D ⥤ A) (x : M) where
  /-- The isomorphisms. -/
  iso (d : D) : x ⊙ᵣ d ≅ F.obj d ⊙ₗ x
  /-- They are natural. -/
  naturality {d d' : D} (f : d ⟶ d') : x ⊴ᵣ f ≫ (iso d').hom = (iso d).hom ≫ F.map f ⊵ₗ x

namespace Exchange

variable [BimoduleCategory A D M] {F : D ⥤ A} {x : M} (θ : Exchange F x)

/-- The isomorphism `(a ⊙ₗ x) ⊙ᵣ d ≅ (a ⊗ F d) ⊙ₗ x`. -/
def lineator (a : A) (d : D) : (a ⊙ₗ x) ⊙ᵣ d ≅ (a ⊗ F.obj d) ⊙ₗ x :=
  middleAssocIso a x d ≪≫ ((MonoidalLeftAction.curriedAction A M).obj a).mapIso (θ.iso d) ≪≫
    (αₗ a (F.obj d) x).symm

/-- The three steps of the lineator. -/
theorem lineator_hom (a : A) (d : D) : (θ.lineator a d).hom =
    (middleAssocIso a x d).hom ≫ a ⊴ₗ (θ.iso d).hom ≫ (αₗ a (F.obj d) x).inv := rfl

/-- The lineator is natural in the object acting from the right. -/
theorem lineator_naturality_right (a : A) {d d' : D} (f : d ⟶ d') :
    (a ⊙ₗ x) ⊴ᵣ f ≫ (θ.lineator a d').hom =
      (θ.lineator a d).hom ≫ (a ◁ F.map f) ⊵ₗ x := by
  rw [lineator_hom, lineator_hom, reassoc_of% middle_naturality_right a x f,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, θ.naturality,
    MonoidalLeftAction.actionHomRight_comp_assoc]
  simp

/-- The lineator is natural in the object acting from the left. -/
theorem lineator_naturality_left {a a' : A} (g : a ⟶ a') (d : D) :
    (g ⊵ₗ x) ⊵ᵣ d ≫ (θ.lineator a' d).hom =
      (θ.lineator a d).hom ≫ (g ▷ F.obj d) ⊵ₗ x := by
  rw [lineator_hom, lineator_hom, reassoc_of% middle_naturality_left g x d,
    ← MonoidalLeftAction.action_exchange_assoc]
  simp

/-- The lineator is compatible with the left action. -/
theorem lineator_middle (a b : A) (d : D) :
    (αₗ a b x).hom ⊵ᵣ d ≫ (middleAssocIso a (b ⊙ₗ x) d).hom ≫ a ⊴ₗ (θ.lineator b d).hom =
      (θ.lineator (a ⊗ b) d).hom ≫ (α_ a b (F.obj d)).hom ⊵ₗ x ≫ (αₗ a (b ⊗ F.obj d) x).hom := by
  rw [← cancel_mono (a ⊴ₗ (αₗ b (F.obj d) x).hom)]
  have h := pentagon_left a b x d
  simp only [lineator_hom, Category.assoc, MonoidalLeftAction.associator_actionHom,
    MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id_assoc,
    MonoidalLeftAction.actionHomRight_inv_hom, Category.comp_id]
  rw [reassoc_of% h]
  simp

/-- A morphism `F (d ⊗ d') ⟶ F d ⊗ F d'` is compatible with the two actions on `x`. -/
def IsTensor {d d' : D} (t : F.obj (d ⊗ d') ⟶ F.obj d ⊗ F.obj d') : Prop :=
  (θ.iso (d ⊗ d')).hom ≫ t ⊵ₗ x =
    (αᵣ x d d').hom ≫ (θ.iso d).hom ⊵ᵣ d' ≫ (θ.lineator (F.obj d) d').hom

/-- The lineator is compatible with the tensor product of the objects acting from the right. -/
theorem lineator_associativity (a : A) {d d' : D} {t : F.obj (d ⊗ d') ⟶ F.obj d ⊗ F.obj d'}
    (ht : θ.IsTensor t) :
    (θ.lineator a (d ⊗ d')).hom ≫ (a ◁ t ≫ (α_ a (F.obj d) (F.obj d')).inv) ⊵ₗ x =
      (αᵣ (a ⊙ₗ x) d d').hom ≫ (θ.lineator a d).hom ⊵ᵣ d' ≫
        (θ.lineator (a ⊗ F.obj d) d').hom := by
  rw [← cancel_mono ((α_ a (F.obj d) (F.obj d')).hom ⊵ₗ x),
    ← cancel_mono (αₗ a (F.obj d ⊗ F.obj d') x).hom]
  have h₂ := θ.lineator_middle a (F.obj d) d'
  have h₃ := pentagon_right a x d d'
  have h₅ := middle_naturality_middle a (θ.iso d).hom d'
  have h₆ : (αₗ a (F.obj (d ⊗ d')) x).inv ≫ (a ◁ t) ⊵ₗ x ≫
      (αₗ a (F.obj d ⊗ F.obj d') x).hom = a ⊴ₗ (t ⊵ₗ x) := by simp
  rw [lineator_hom, MonoidalLeftAction.comp_actionHomLeft]
  simp only [Category.assoc, MonoidalLeftAction.inv_hom_actionHomLeft_assoc]
  rw [h₆, ← MonoidalLeftAction.actionHomRight_comp, ht, ← h₂]
  simp only [MonoidalLeftAction.actionHomRight_comp]
  have h₇ : (θ.lineator a d).hom ⊵ᵣ d' ≫ (αₗ a (F.obj d) x).hom ⊵ᵣ d' =
      (middleAssocIso a x d).hom ⊵ᵣ d' ≫ (a ⊴ₗ (θ.iso d).hom) ⊵ᵣ d' := by
    rw [lineator_hom, ← MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, MonoidalRightAction.comp_actionHomLeft]
  rw [reassoc_of% h₃, ← reassoc_of% h₅, reassoc_of% h₇]

/-- A morphism `F 𝟙 ⟶ 𝟙` is compatible with the two actions on `x`. -/
def IsUnit (t : F.obj (𝟙_ D) ⟶ 𝟙_ A) : Prop :=
  (θ.iso (𝟙_ D)).hom ≫ t ⊵ₗ x ≫ (λₗ x).hom = (ρᵣ x).hom

/-- The lineator is compatible with the unit. -/
theorem lineator_unitality (a : A) {t : F.obj (𝟙_ D) ⟶ 𝟙_ A} (ht : θ.IsUnit t) :
    (ρᵣ (a ⊙ₗ x)).hom = (θ.lineator a (𝟙_ D)).hom ≫ (a ◁ t ≫ (ρ_ a).hom) ⊵ₗ x := by
  have h : a ⊴ₗ (ρᵣ x).hom =
      a ⊴ₗ (θ.iso (𝟙_ D)).hom ≫ a ⊴ₗ t ⊵ₗ x ≫ a ⊴ₗ (λₗ x).hom := by
    rw [← ht]
    simp
  rw [lineator_hom, ← triangle_right, h]
  simp

end Exchange

/-- An exchange along a monoidal functor that is compatible with its tensor structure. -/
structure Intertwiner [BimoduleCategory A D M] (F : D ⥤ A) [F.Monoidal] (x : M) extends
    Exchange F x where
  /-- It is compatible with the tensor product. -/
  tensor (d d' : D) : toExchange.IsTensor (δ F d d')
  /-- It is compatible with the unit. -/
  unit : toExchange.IsUnit (η F)

section Laws

variable [BimoduleCategory A D M] {F : D ⥤ A} {x : M} (θ : Exchange F x)

namespace Exchange

variable {θ}

/-- Compatible morphisms are natural in the first variable, seen on `x`. -/
theorem IsTensor.naturality_left {c d e : D} (f : c ⟶ d)
    {t : F.obj (c ⊗ e) ⟶ F.obj c ⊗ F.obj e} {t' : F.obj (d ⊗ e) ⟶ F.obj d ⊗ F.obj e}
    (ht : θ.IsTensor t) (ht' : θ.IsTensor t') :
    (t ≫ F.map f ▷ F.obj e) ⊵ₗ x = (F.map (f ▷ e) ≫ t') ⊵ₗ x := by
  rw [← cancel_epi (θ.iso (c ⊗ e)).hom, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.comp_actionHomLeft, reassoc_of% ht, ← lineator_naturality_left,
    ← reassoc_of% θ.naturality (f ▷ e), ht', ← MonoidalRightAction.comp_actionHomLeft_assoc,
    ← θ.naturality]
  simp

/-- Compatible morphisms are natural in the second variable, seen on `x`. -/
theorem IsTensor.naturality_right {c d e : D} (f : d ⟶ e)
    {t : F.obj (c ⊗ d) ⟶ F.obj c ⊗ F.obj d} {t' : F.obj (c ⊗ e) ⟶ F.obj c ⊗ F.obj e}
    (ht : θ.IsTensor t) (ht' : θ.IsTensor t') :
    (t ≫ F.obj c ◁ F.map f) ⊵ₗ x = (F.map (c ◁ f) ≫ t') ⊵ₗ x := by
  rw [← cancel_epi (θ.iso (c ⊗ d)).hom, MonoidalLeftAction.comp_actionHomLeft,
    MonoidalLeftAction.comp_actionHomLeft, reassoc_of% ht, ← lineator_naturality_right,
    ← reassoc_of% θ.naturality (c ◁ f), ht', ← MonoidalRightAction.action_exchange_assoc]
  simp

/-- Compatible morphisms are associative, seen on `x`. -/
theorem IsTensor.associativity {c d e : D}
    {t : F.obj (c ⊗ d) ⟶ F.obj c ⊗ F.obj d} {t' : F.obj (d ⊗ e) ⟶ F.obj d ⊗ F.obj e}
    {s : F.obj ((c ⊗ d) ⊗ e) ⟶ F.obj (c ⊗ d) ⊗ F.obj e}
    {s' : F.obj (c ⊗ (d ⊗ e)) ⟶ F.obj c ⊗ F.obj (d ⊗ e)}
    (ht : θ.IsTensor t) (ht' : θ.IsTensor t') (hs : θ.IsTensor s) (hs' : θ.IsTensor s') :
    (s ≫ t ▷ F.obj e ≫ (α_ (F.obj c) (F.obj d) (F.obj e)).hom) ⊵ₗ x =
      (F.map (α_ c d e).hom ≫ s' ≫ F.obj c ◁ t') ⊵ₗ x := by
  have h₁ := θ.lineator_associativity (F.obj c) ht'
  have h₂ := θ.lineator_naturality_left t e
  rw [← cancel_epi (θ.iso ((c ⊗ d) ⊗ e)).hom,
    ← cancel_mono ((α_ (F.obj c) (F.obj d) (F.obj e)).inv ⊵ₗ x)]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.hom_inv_actionHomLeft, Category.comp_id] at h₁ ⊢
  rw [reassoc_of% hs, ← h₂, ← reassoc_of% θ.naturality (α_ c d e).hom, reassoc_of% hs', h₁,
    ← MonoidalRightAction.comp_actionHomLeft_assoc, ht]
  simp

/-- Compatible morphisms are unital on the left, seen on `x`. -/
theorem IsTensor.left_unitality {d : D} {t : F.obj (𝟙_ D ⊗ d) ⟶ F.obj (𝟙_ D) ⊗ F.obj d}
    {u : F.obj (𝟙_ D) ⟶ 𝟙_ A} (ht : θ.IsTensor t) (hu : θ.IsUnit u) :
    (t ≫ u ▷ F.obj d ≫ (λ_ (F.obj d)).hom) ⊵ₗ x = F.map (λ_ d).hom ⊵ₗ x := by
  have h₁ : (θ.lineator (𝟙_ A) d).hom ≫ (λ_ (F.obj d)).hom ⊵ₗ x =
      (λₗ x).hom ⊵ᵣ d ≫ (θ.iso d).hom := by
    rw [lineator_hom, ← triangle_left]
    simp
  rw [← cancel_epi (θ.iso (𝟙_ D ⊗ d)).hom]
  simp only [MonoidalLeftAction.comp_actionHomLeft]
  rw [reassoc_of% ht, ← reassoc_of% θ.lineator_naturality_left u d, h₁,
    ← θ.naturality (λ_ d).hom, MonoidalRightAction.actionHom_leftUnitor, ← hu]
  simp

/-- Compatible morphisms are unital on the right, seen on `x`. -/
theorem IsTensor.right_unitality {d : D} {t : F.obj (d ⊗ 𝟙_ D) ⟶ F.obj d ⊗ F.obj (𝟙_ D)}
    {u : F.obj (𝟙_ D) ⟶ 𝟙_ A} (ht : θ.IsTensor t) (hu : θ.IsUnit u) :
    (t ≫ F.obj d ◁ u ≫ (ρ_ (F.obj d)).hom) ⊵ₗ x = F.map (ρ_ d).hom ⊵ₗ x := by
  rw [← cancel_epi (θ.iso (d ⊗ 𝟙_ D)).hom, MonoidalLeftAction.comp_actionHomLeft,
    reassoc_of% ht, ← θ.lineator_unitality (F.obj d) hu, ← θ.naturality (ρ_ d).hom,
    MonoidalRightAction.actionHom_rightUnitor]
  simp

end Exchange

end Laws

section Exists

variable [BimoduleCategory A D M]

/-- An exchange on an object on which `A` acts fully faithfully is an intertwiner for some monoidal
structure on the functor. -/
theorem Exchange.exists_intertwiner {F : D ⥤ A} {x : M} (θ : Exchange F x)
    (h : ((MonoidalLeftAction.curriedAction A M).flip.obj x).FullyFaithful) :
    ∃ _ : F.Monoidal, ∃ φ : Intertwiner F x, φ.toExchange = θ := by
  let τ (d d' : D) : F.obj (d ⊗ d') ≅ F.obj d ⊗ F.obj d' := h.preimageIso
    ((θ.iso (d ⊗ d')).symm ≪≫ αᵣ x d d' ≪≫
      ((MonoidalRightAction.curriedAction D M).obj d').mapIso (θ.iso d) ≪≫
        θ.lineator (F.obj d) d')
  let υ : F.obj (𝟙_ D) ≅ 𝟙_ A := h.preimageIso ((θ.iso (𝟙_ D)).symm ≪≫ ρᵣ x ≪≫ (λₗ x).symm)
  have hτ (d d' : D) : θ.IsTensor (τ d d').hom := by
    have e : (τ d d').hom ⊵ₗ x = (θ.iso (d ⊗ d')).inv ≫ (αᵣ x d d').hom ≫
        (θ.iso d).hom ⊵ᵣ d' ≫ (θ.lineator (F.obj d) d').hom := h.map_preimage _
    rw [Exchange.IsTensor, e, Iso.hom_inv_id_assoc]
  have hυ : θ.IsUnit υ.hom := by
    have e : υ.hom ⊵ₗ x = (θ.iso (𝟙_ D)).inv ≫ (ρᵣ x).hom ≫ (λₗ x).inv := h.map_preimage _
    rw [Exchange.IsUnit, e]
    simp
  have ext {a b : A} {f g : a ⟶ b} (e : f ⊵ₗ x = g ⊵ₗ x) : f = g := h.map_injective e
  let i : F.CoreMonoidal := .mk' υ.symm (fun d d' => (τ d d').symm)
    (fun {c d} f e => ext ((hτ c e).naturality_left f (hτ d e)))
    (fun {d e} c f => ext ((hτ c d).naturality_right f (hτ c e)))
    (fun c d e => ext ((hτ c d).associativity (hτ d e) (hτ _ e) (hτ c _)))
    (fun d => by
      have h := ext ((hτ (𝟙_ D) d).left_unitality hυ)
      rw [← cancel_mono (λ_ (F.obj d)).hom, Iso.inv_hom_id, Category.assoc, Category.assoc]
      exact ((F.mapIso (λ_ d)).inv_comp_eq.2 (h.trans (Category.comp_id _).symm)).symm)
    (fun d => by
      have h := ext ((hτ d (𝟙_ D)).right_unitality hυ)
      rw [← cancel_mono (ρ_ (F.obj d)).hom, Iso.inv_hom_id, Category.assoc, Category.assoc]
      exact ((F.mapIso (ρ_ d)).inv_comp_eq.2 (h.trans (Category.comp_id _).symm)).symm)
  let _ := i.toMonoidal
  exact ⟨i.toMonoidal, ⟨θ, hτ, hυ⟩, rfl⟩

end Exists

end FurtherTheory.OuterTwist
