import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse
import Canon.Lemmas.FurtherNotions.FermionTwist.Powers.Tensor

/-!
# The action of a twist and its inverse

A linear form on the bimodule of a bordism and a vector of the bimodule give a linear map from the
algebra of the incoming end to that of the outgoing end.

## Main definitions

* `FurtherNotions.FlatTwist.act T B`: the action of linear forms and vectors on the algebras.
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

section

variable (T : FlatTwist.{u}) {S' S : Supermanifold.{u}} {Y₀' Y₁' : LineObject S'}
  {Y₀ Y₁ : LineObject S} (B : LineBordism Y₀ Y₁) (s : S.space)

/-- The value of a linear form, with the sign for exchanging it and its argument. -/
def value : (T.forms B).fibre s →ₗ[ℝ] (T.obj B).fibre s →ₗ[ℝ] (T.obj Y₁.refl).fibre s :=
  signed ((T.forms B).parity s) ((T.obj B).parity s) ((T.ev B).app s).flip

/-- The linear map of a linear form and a vector. -/
def actMap : ((T.forms B).tensor (T.obj B)).fibre s →ₗ[ℝ]
    (T.obj Y₀.refl).fibre s →ₗ[ℝ] (T.obj Y₁.refl).fibre s :=
  lift ((LinearMap.llcomp ℝ _ _ _).compl₁₂ (T.value B s) ((T.right B).app s))

variable {B s}

/-- Isomorphisms of all structures preserve the action. -/
theorem map_actMap {B' : LineBordism Y₀' Y₁'} {t : S'.space}
    {b : (T.obj B).fibre s →ₗ[ℝ] (T.obj B').fibre t}
    {c₀ : (T.obj Y₀.refl).fibre s →ₗ[ℝ] (T.obj Y₀'.refl).fibre t}
    {c₁ : (T.obj Y₁.refl).fibre s →ₗ[ℝ] (T.obj Y₁'.refl).fibre t}
    {n : (T.forms B).fibre s →ₗ[ℝ] (T.forms B').fibre t}
    (hb : ∀ x a, b ((T.right B).app s x a) = (T.right B').app t (b x) (c₀ a))
    (hn : ∀ x φ, (T.ev B').app t (b x) (n φ) = c₁ ((T.ev B).app s x φ))
    (pb : ∀ x, b ((T.obj B).parity s x) = (T.obj B').parity t (b x))
    (pn : ∀ φ, n ((T.forms B).parity s φ) = (T.forms B').parity t (n φ))
    (z : ((T.forms B).tensor (T.obj B)).fibre s) (a : (T.obj Y₀.refl).fibre s) :
    c₁ (T.actMap B s z a) = T.actMap B' t (TensorProduct.map n b z) (c₀ a) := by
  have h φ x : c₁ (T.value B s φ x) = T.value B' t (n φ) (b x) :=
    map_signed (fun φ x => (hn x φ).symm) pn pb φ x
  refine tensor_ext (φ := c₁.comp ((T.actMap B s).flip a))
    (ψ := ((T.actMap B' t).flip (c₀ a)).comp (TensorProduct.map n b)) (fun φ x => ?_) z
  exact (h φ _).trans (congrArg (T.value B' t (n φ)) (hb x a))

variable (B) in
/-- The action of linear forms and vectors on the algebras of the ends. -/
def act : Mul ((T.forms B).tensor (T.obj B)) (T.obj Y₀.refl) (T.obj Y₁.refl) where
  app := T.actMap B
  app_parity s := T.map_actMap ((T.right B).app_parity s)
    (fun x φ => ((T.ev B).app_parity s x φ).symm) (fun _ => rfl) fun _ => rfl
  app_move s := by
    filter_upwards [(T.right B).app_move s, (T.ev B).app_move s, (T.obj B).move_parity s,
      (T.forms B).move_parity s] with t h₁ h₂ h₃ h₄
    exact T.map_actMap h₁ (fun x φ => (h₂ x φ).symm) h₃ h₄

variable {T}

theorem act_tmul {φ : (T.forms B).fibre s} {x : (T.obj B).fibre s} {a : (T.obj Y₀.refl).fibre s}
    {p q r : ℕ} (hφ : (T.forms B).parity s φ = (-1 : ℤ) ^ p • φ)
    (hx : (T.obj B).parity s x = (-1 : ℤ) ^ q • x)
    (ha : (T.obj Y₀.refl).parity s a = (-1 : ℤ) ^ r • a) :
    (T.act B).app s ((tmul _ _).app s φ x) a =
      (-1 : ℤ) ^ (p * (q + r)) • (T.ev B).app s ((T.right B).app s x a) φ :=
  signed_apply hφ ((T.right B).parity_app hx ha) _

end

end FurtherNotions.FlatTwist

end
