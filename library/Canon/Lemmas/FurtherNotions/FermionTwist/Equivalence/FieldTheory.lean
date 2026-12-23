import Canon.Lemmas.FurtherNotions.FermionTwist.FlatTwist
import Canon.Lemmas.FurtherNotions.RealScalars
import Canon.Supergeometry.EuclideanLine.FieldTheory

/-!
# Field theories given on fibres

If a twist acts on the algebras of another one, then these form a field theory.

## Main definitions

* `FurtherNotions.FlatTwist.Action P T`: the actions of the twist `P` on the algebras of the twist `T`.
* `FurtherNotions.FlatTwist.Action.fieldTheory`: the field theory of such an action.
-/

open TopologicalSpace
open scoped Manifold

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

/-- An action of the twist `P` on the algebras of the twist `T`. -/
structure Action (P T : FlatTwist.{u}) where
  /-- The action of a bordism. -/
  act : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁),
    Mul (P.obj B) (T.obj Y₀.refl) (T.obj Y₁.refl)
  one_act : ∀ {S : Supermanifold.{u}} (Y : LineObject S) s a,
    (act Y.refl).app s ((P.one Y).1 ⟨s, trivial⟩) a = a
  glue_act : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {B₁ : LineBordism Y₀ Y₁}
    {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂} {g₁ : Germ B₁.core B.core}
    {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) s x₂ x₁ a,
      (act B).app s ((P.glue g).app s x₂ x₁) a = (act B₂).app s x₂ ((act B₁).app s x₁ a)
  map_act : ∀ {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
    {Y₀ Y₁ : LineObject S} {B' : LineBordism Y₀' Y₁'} {B : LineBordism Y₀ Y₁}
    {φ : LineBordism.Map f B' B} (h : φ.IsFibrewise) t x a,
      (T.map (Map.isFibrewise_ofObject h.2.1)).app t ((act B).app (f t) x a) =
        (act B').app t ((P.map h).app t x) ((T.map (Map.isFibrewise_ofObject h.1)).app t a)
  act_union : ∀ {S : Supermanifold.{u}} {Y₀ Y₁ Z₀ Z₁ W₀ W₁ : LineObject S} {B : LineBordism Y₀ Y₁}
    {C : LineBordism Z₀ Z₁} {D : LineBordism W₀ W₁} {φ : LineBordism.Map (.id S) B D}
    {ψ : LineBordism.Map (.id S) C D} (w : φ.IsUnion ψ) s x y a b (p q : ℕ),
      (T.obj Y₀.refl).parity s a = (-1 : ℤ) ^ p • a → (P.obj C).parity s y = (-1 : ℤ) ^ q • y →
        (act D).app s ((P.union w).app s x y) ((T.union (Map.isUnion_ofObject w.1)).app s a b) =
          (-1 : ℤ) ^ (p * q) • (T.union (Map.isUnion_ofObject w.2.1)).app s ((act B).app s x a)
            ((act C).app s y b)

/-- The twist over the point. -/
abbrev overPoint (T : FlatTwist.{u}) : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} :=
  T.toLineTwist _ _

variable {P T : FlatTwist.{u}}

/-- The field theory given by an action on algebras. -/
def Action.fieldTheory (r : Action P T) :
    LineFieldTheory P.overPoint 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1} where
  obj A := T.overPoint.obj (Over.refl A)
  map φ := T.overPoint.map φ
  isPullback_map φ := T.overPoint.isPullback_map φ
  map_id φ := T.overPoint.map_id φ
  map_comp φ ψ χ := T.overPoint.map_comp φ ψ χ
  map_flip φ := T.overPoint.map_flip φ
  act B := (r.act B.toLineBordism).bilinear
  one_act A _ := Mul.one_bilinear (P.flip_one _) (r.one_act A.1)
  glue_act k U x₂ x₁ e := Mul.bilinear_assoc (r.glue_act k.isGluing) x₂ x₁ e
  map_act φ φ₀ φ₁ h₀ h₁ _ := Map.pullback_bilinear (φ := T.map φ₁.isFibrewise)
    (φ₂ := P.map φ.isFibrewise) (φ₁ := T.map φ₀.isFibrewise) fun t x a =>
      (T.map_eq_map (Map.eq_of_onSource h₁) _ _ t _).trans ((r.map_act φ.isFibrewise t x a).trans
        (congrArg _ (T.map_eq_map (Map.eq_of_onSource h₀) _ _ t a).symm))
  union w := T.overPoint.union w
  isTensor_union w := .of_real (T.overPoint.isTensor_union w)
  union_comm w w' := T.overPoint.union_comm w w'
  union_assoc w₁₂ w w₂₃ w' := T.overPoint.union_assoc w₁₂ w w₂₃ w'
  map_union w' w φ ψ χ := T.overPoint.map_union w' w φ ψ χ
  act_union w w₀ w₁ h₁ h₂ h₃ h₄ U x y e e' p q hy he := by
    have h := Mul.bilinear_exchange (r.act_union w.isUnion) x e' he hy
    rw [← T.union_eq_union (Map.eq_of_onSource h₁) (Map.eq_of_onSource h₂) w₀.isUnion,
      ← T.union_eq_union (Map.eq_of_onSource h₃) (Map.eq_of_onSource h₄) w₁.isUnion,
      mul_comm q] at h
    exact h
  unit A _ := T.overPoint.one A
  isFreeOn_unit A h := .of_real (T.overPoint.isFreeOn_one A h)
    ((parity_flat _).trans (congrArg (T.obj _).flat (T.flip_one A.1)))
  map_unit φ _ _ := T.overPoint.map_one φ
  unit_union w h φ := T.overPoint.one_union w φ h

end FurtherNotions.FlatTwist

end
