import Canon.Lemmas.Ostrik.InternalHom
import Canon.Lemmas.TensorCat.GroupTheoretical.RightInternalHom
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Universal evaluations and internal Homs

For a right action of a monoidal category `C` on `D`, an internal Hom from `m` to `n` is given by an
object `h` of `C` and an evaluation `m ⊙ᵣ h ⟶ n` with the universal property
`TensorCat.RightAction.IsUniversalEvaluation`. The notion `TensorCat.InternalHom` is for left
actions and asks for natural bijections instead. A right action of `C` is a left action of its
monoidal opposite, and for this left action the two notions agree.

## Main results

* `Published.Links.UniversalEvaluation.internalHomEquiv`: the objects with a universal evaluation
  are the internal Homs.
* `Published.Links.UniversalEvaluation.isUniversalEvaluation_iff`: an evaluation is universal
  exactly when it is the evaluation of an internal Hom.
* `Published.Links.UniversalEvaluation.evaluationsEquiv`: the choices
  `TensorCat.RightAction.Evaluations` of universal evaluations out of an object are the families of
  internal Homs.
-/

namespace Published.Links.UniversalEvaluation

open CategoryTheory MonoidalCategory MonoidalRightAction MonoidalOpposite TensorCat.RightAction

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

universe v u v₂ u₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalRightAction C D]

/-- The internal Hom of a universal evaluation, for the left action of the monoidal opposite. -/
noncomputable def toInternalHom {m n : D} {h : C} {ev : m ⊙ᵣ h ⟶ n}
    (hev : IsUniversalEvaluation ev) : TensorCat.InternalHom Cᴹᵒᵖ m n where
  obj := mop h
  homEquiv Z := (Equiv.ofBijective _ (hev Z.unmop)).symm.trans ⟨fun f => f.mop, fun f => f.unmop,
    fun _ => rfl, fun _ => rfl⟩
  homEquiv_naturality {Z Z'} f g := by
    refine congrArg Quiver.Hom.mop ((Equiv.symm_apply_eq (Equiv.ofBijective _ (hev Z.unmop))).2 ?_)
    have h := (Equiv.ofBijective _ (hev Z'.unmop)).apply_symm_apply g
    change m ⊴ᵣ f.unmop ≫ g =
      m ⊴ᵣ (f.unmop ≫ (Equiv.ofBijective _ (hev Z'.unmop)).symm g) ≫ ev
    rw [actionHomRight_comp, Category.assoc]
    exact congrArg _ h.symm

/-- The evaluation of the internal Hom of a universal evaluation. -/
theorem toInternalHom_ev {m n : D} {h : C} {ev : m ⊙ᵣ h ⟶ n} (hev : IsUniversalEvaluation ev) :
    (toInternalHom hev).ev = ev := by
  change m ⊴ᵣ 𝟙 h ≫ ev = ev
  rw [actionHomRight_id, Category.id_comp]

/-- The evaluation of an internal Hom is universal. -/
theorem isUniversalEvaluation_ev {m n : D} (H : TensorCat.InternalHom Cᴹᵒᵖ m n) :
    IsUniversalEvaluation (C := C) (h := H.obj.unmop) (show m ⊙ᵣ H.obj.unmop ⟶ n from H.ev) := by
  intro X
  let e : (X ⟶ H.obj.unmop) ≃ (m ⊙ᵣ X ⟶ n) :=
    Equiv.trans ⟨fun f => f.mop, fun f => f.unmop, fun _ => rfl, fun _ => rfl⟩
      (H.homEquiv (mop X)).symm
  convert e.bijective using 1
  exact funext fun f => (H.homEquiv_symm_apply f.mop).symm

/-- **Objects with a universal evaluation are internal Homs**: the pairs of an object `h` of `C` and
an evaluation `m ⊙ᵣ h ⟶ n` with `TensorCat.RightAction.IsUniversalEvaluation` are in bijection with
the internal Homs `TensorCat.InternalHom` from `m` to `n` for the left action of the monoidal
opposite of `C`. -/
noncomputable def internalHomEquiv (m n : D) :
    (Σ h : C, {ev : m ⊙ᵣ h ⟶ n // IsUniversalEvaluation ev}) ≃ TensorCat.InternalHom Cᴹᵒᵖ m n where
  toFun x := toInternalHom x.2.2
  invFun H := ⟨H.obj.unmop, H.ev, isUniversalEvaluation_ev H⟩
  left_inv x := by
    obtain ⟨h, ev, hev⟩ := x
    exact congrArg (Sigma.mk h) (Subtype.ext (toInternalHom_ev hev))
  right_inv H := by
    have h (Z : Cᴹᵒᵖ) : (toInternalHom (isUniversalEvaluation_ev H)).homEquiv Z = H.homEquiv Z :=
      Equiv.symm_bijective.injective (Equiv.ext fun f => (H.homEquiv_symm_apply f).symm)
    have h' : (toInternalHom (isUniversalEvaluation_ev H)).homEquiv = H.homEquiv := funext h
    obtain ⟨X, e, he⟩ := H
    change TensorCat.InternalHom.mk X _ _ = _
    congr 1

/-- **An evaluation is universal exactly when it belongs to an internal Hom**: a morphism
`m ⊙ᵣ h ⟶ n` satisfies `TensorCat.RightAction.IsUniversalEvaluation` exactly when some internal Hom
`TensorCat.InternalHom`, for the left action of the monoidal opposite, has the object `h` and this
evaluation. -/
theorem isUniversalEvaluation_iff {m n : D} {h : C} (ev : m ⊙ᵣ h ⟶ n) :
    IsUniversalEvaluation ev ↔ ∃ H : TensorCat.InternalHom Cᴹᵒᵖ m n,
      (⟨H.obj.unmop, H.ev⟩ : Σ h' : C, (m ⊙ᵣ h' ⟶ n)) = ⟨h, ev⟩ := by
  refine ⟨fun hev => ⟨toInternalHom hev, congrArg (Sigma.mk h) (toInternalHom_ev hev)⟩, ?_⟩
  rintro ⟨H, hH⟩
  exact (congrArg (fun x : Σ h' : C, (m ⊙ᵣ h' ⟶ n) => IsUniversalEvaluation x.2) hH).mp
    (isUniversalEvaluation_ev H)

/-- **Choices of universal evaluations are families of internal Homs**: the structures
`TensorCat.RightAction.Evaluations` out of `m` are in bijection with the choices, for every `n`, of
an internal Hom `TensorCat.InternalHom` from `m` to `n` for the left action of the monoidal
opposite. -/
noncomputable def evaluationsEquiv (m : D) :
    Evaluations C m ≃ ∀ n : D, TensorCat.InternalHom Cᴹᵒᵖ m n :=
  Equiv.trans ⟨fun E n => (⟨E.obj n, E.ev n, E.universal n⟩ :
      Σ h : C, {ev : m ⊙ᵣ h ⟶ n // IsUniversalEvaluation ev}),
    fun F => ⟨fun n => (F n).1, fun n => (F n).2.1, fun n => (F n).2.2⟩, fun _ => rfl, fun _ => rfl⟩
    (Equiv.piCongrRight fun n => internalHomEquiv m n)

/-- The bijection keeps the objects. -/
theorem evaluationsEquiv_obj {m : D} (E : Evaluations C m) (n : D) :
    (evaluationsEquiv m E n).obj = mop (E.obj n) := rfl

/-- The bijection keeps the evaluations. -/
theorem evaluationsEquiv_ev {m : D} (E : Evaluations C m) (n : D) :
    (evaluationsEquiv m E n).ev = E.ev n :=
  toInternalHom_ev (E.universal n)

end Published.Links.UniversalEvaluation
