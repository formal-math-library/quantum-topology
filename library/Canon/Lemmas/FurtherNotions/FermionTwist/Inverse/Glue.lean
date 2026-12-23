import Canon.Lemmas.FurtherNotions.FermionTwist.CommonEnds
import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.Composite

/-!
# Products of linear forms for gluings

## Main definitions

* `FurtherNotions.FlatTwist.glueForms T g`: the product of linear forms for a gluing, which is their
  composite with the sign for exchanging them.
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

section

variable (T : FlatTwist.{u}) {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S}
  {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂)

theorem parity_composite (s : S.space) (φ : (T.forms B₂).fibre s) (ψ : (T.forms B₁).fibre s) :
    (T.forms B).parity s (T.composite g s φ ψ) =
      T.composite g s ((T.forms B₂).parity s φ) ((T.forms B₁).parity s ψ) :=
  have h {L : LocalSystem S} : Function.Surjective (L.parity s) := (L.parityEquiv s).surjective
  T.map_composite g h h ((T.glue g).app_parity s) ((T.right B₂).app_parity s)
    (fun x φ => ((T.ev B₁).app_parity s x φ).symm) (fun x φ => ((T.ev B₂).app_parity s x φ).symm)
    (fun x φ => ((T.ev B).app_parity s x φ).symm) φ ψ

/-- The product of linear forms for a gluing. -/
def glueForms : Mul (T.forms B₂) (T.forms B₁) (T.forms B) where
  app s := signed ((T.forms B₂).parity s) ((T.forms B₁).parity s) (T.composite g s)
  app_parity s := map_signed (T.parity_composite g s) (fun _ => rfl) fun _ => rfl
  app_move s := by
    filter_upwards [(T.glue g).app_move s, (T.right B₂).app_move s, (T.ev B₁).app_move s,
      (T.ev B₂).app_move s, (T.ev B).app_move s, (T.obj B₁).move_move s, (T.obj B₂).move_move s,
      (T.forms B₁).move_parity s, (T.forms B₂).move_parity s] with t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    exact map_signed (T.map_composite g h₆.1.2 h₇.1.2 h₁ h₂ (fun x φ => (h₃ x φ).symm)
      (fun x φ => (h₄ x φ).symm) fun x φ => (h₅ x φ).symm) h₉ h₈

variable {T g} in
theorem ev_glueForms {s : S.space} {φ : (T.forms B₂).fibre s} {ψ : (T.forms B₁).fibre s} {p q : ℕ}
    (hφ : (T.forms B₂).parity s φ = (-1 : ℤ) ^ p • φ)
    (hψ : (T.forms B₁).parity s ψ = (-1 : ℤ) ^ q • ψ) (x : (T.obj B₂).fibre s)
    (y : (T.obj B₁).fibre s) :
    (T.ev B).app s ((T.glue g).app s x y) ((T.glueForms g).app s φ ψ) = (-1 : ℤ) ^ (p * q) •
      (T.ev B₂).app s ((T.right B₂).app s x ((T.ev B₁).app s y ψ)) φ := by
  refine (congrArg _ (signed_apply hφ hψ _)).trans ((map_zsmul _ _ _).trans ?_)
  rw [ev_composite]

end

section Assoc

variable {T : FlatTwist.{u}} {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ Y₃ : LineObject S}
  {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B₃ : LineBordism Y₂ Y₃}
  {B₁₂ : LineBordism Y₀ Y₂} {B₂₃ : LineBordism Y₁ Y₃} {B : LineBordism Y₀ Y₃}
  {a₁ : Germ B₁.core B₁₂.core} {a₂ : Germ B₂.core B₁₂.core} {b₁ : Germ B₁₂.core B.core}
  {b₂ : Germ B₃.core B.core} {c₁ : Germ B₂.core B₂₃.core} {c₂ : Germ B₃.core B₂₃.core}
  {d₁ : Germ B₁.core B.core} {d₂ : Germ B₂₃.core B.core} {s : S.space}

theorem forms_ext_glue {a : IsGluing a₁ a₂} {b : IsGluing b₁ b₂} {φ ψ : (T.forms B).fibre s}
    (h : ∀ x y z, (T.ev B).app s ((T.glue b).app s x ((T.glue a).app s y z)) φ =
      (T.ev B).app s ((T.glue b).app s x ((T.glue a).app s y z)) ψ) : φ = ψ :=
  forms_ext (g := b) fun x => LinearMap.congr_fun
    (f := (((T.ev B).app s).flip φ).comp ((T.glue b).app s x))
    (g := (((T.ev B).app s).flip ψ).comp ((T.glue b).app s x)) (ext_glue a (h x))

/-- Products of linear forms are associative. -/
theorem glueForms_assoc (a : IsGluing a₁ a₂) (b : IsGluing b₁ b₂) (c : IsGluing c₁ c₂)
    (d : IsGluing d₁ d₂) (h : b₁.comp a₁ = d₁) (h' : b₁.comp a₂ = d₂.comp c₁)
    (h'' : b₂ = d₂.comp c₂) (x : (T.forms B₁).fibre s) (y : (T.forms B₂).fibre s)
    (z : (T.forms B₃).fibre s) : (T.glueForms b).app s z ((T.glueForms a).app s y x) =
      (T.glueForms d).app s ((T.glueForms c).app s z y) x := by
  induction x using induction_homogeneous ((T.forms B₁).parity_parity s) with
  | hadd x x' hx hx' => simp only [map_add, hx, hx']
  | h p x hx =>
  induction y using induction_homogeneous ((T.forms B₂).parity_parity s) with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | h q y hy =>
  induction z using induction_homogeneous ((T.forms B₃).parity_parity s) with
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | h r z hz =>
  refine forms_ext_glue (a := a) (b := b) fun u v w => ?_
  rw [ev_glueForms hz ((T.glueForms a).parity_app hy hx), ev_glueForms hy hx,
    T.glue_assoc a b c d h h' h'' s w v u, ev_glueForms ((T.glueForms c).parity_app hz hy) hx,
    right_glue, ev_glueForms hz hy]
  simp only [map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add]
  congr 2
  ring

end Assoc

section Map

variable (T : FlatTwist.{0}) {S' S : Supermanifold.{0}} {f : Hom S' S} {Y₀' Y₁' Y₂' : LineObject S'}
  {Y₀ Y₁ Y₂ : LineObject S} {B₁' : LineBordism Y₀' Y₁'} {B₂' : LineBordism Y₁' Y₂'}
  {B' : LineBordism Y₀' Y₂'} {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂}
  {B : LineBordism Y₀ Y₂} {g₁' : Germ B₁'.core B'.core} {g₂' : Germ B₂'.core B'.core}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} {φ₁ : LineBordism.Map f B₁' B₁}
  {φ₂ : LineBordism.Map f B₂' B₂} {φ : LineBordism.Map f B' B}

/-- Maps of bordisms preserve the products of linear forms. -/
theorem map_glueForms (g' : IsGluing g₁' g₂') (g : IsGluing g₁ g₂) (h₁ : φ₁.IsFibrewise)
    (h₂ : φ₂.IsFibrewise) (h : φ.IsFibrewise) (e : φ.onFamily.comp g₁' = g₁.comp φ₁.onFamily)
    (e' : φ.onFamily.comp g₂' = g₂.comp φ₂.onFamily) (t : S'.space) (x : (T.forms B₂).fibre (f t))
    (y : (T.forms B₁).fibre (f t)) : (T.mapForms h).app t ((T.glueForms g).app (f t) x y) =
      (T.glueForms g').app t ((T.mapForms h₂).app t x) ((T.mapForms h₁).app t y) := by
  have k₁ (a : (T.obj Y₁.refl).fibre (f t)) :
      (T.onSource h₂).app t a = (T.onTarget h₁).app t a :=
    T.map_eq_map (congrArg Map.ofObject (g'.onTarget_eq_onSource g e e').symm) _ _ t a
  have k₂ (a : (T.obj Y₂.refl).fibre (f t)) : (T.onTarget h).app t a = (T.onTarget h₂).app t a :=
    T.map_eq_map (congrArg Map.ofObject (g'.onTarget_eq_onTarget g e').symm) _ _ t a
  exact map_signed (T.map_composite g (T.bijective_map h₁ t).2 (T.bijective_map h₂ t).2
    (T.map_glue g' g h₁ h₂ h e e' t)
    (fun x a => (T.map_right h₂ t x a).trans (congrArg _ (k₁ a))) (T.ev_map h₁ t) (T.ev_map h₂ t)
    fun x φ => (T.ev_map h t x φ).trans (k₂ _)) ((T.mapForms h₂).app_parity t)
    ((T.mapForms h₁).app_parity t) x y

end Map

end FurtherNotions.FlatTwist

end
