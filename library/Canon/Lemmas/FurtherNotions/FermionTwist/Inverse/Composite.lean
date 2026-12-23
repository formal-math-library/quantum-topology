import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.Actions
import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.LinearForms

/-!
# Linear forms on the bimodules of a twist

The linear maps from the bimodule of a bordism to the algebra of its outgoing end can be composed if
bordisms are glued.

## Main definitions

* `FurtherNotions.FlatTwist.forms T B`: the linear maps from the bimodule of the bordism `B` to the
  algebra of its outgoing end.
* `FurtherNotions.FlatTwist.composite T g`: the composite of such maps for a gluing `g`.
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

variable (T : FlatTwist.{u}) {S' S : Supermanifold.{u}} {f : Hom S' S} {Y₀' Y₁' : LineObject S'}
  {Y Y₀ Y₁ Y₂ : LineObject S} {B' : LineBordism Y₀' Y₁'}

/-- The linear maps from the bimodule of a bordism to the algebra of the outgoing end. -/
def forms (B : LineBordism Y₀ Y₁) : LocalSystem S := dual (T.left B) (T.left Y₁.refl)

/-- The evaluation of linear forms. -/
def ev (B : LineBordism Y₀ Y₁) : Mul (T.obj B) (T.forms B) (T.obj Y₁.refl) := eval _ _

variable {T} in
theorem ev_ext {B : LineBordism Y₀ Y₁} {s : S.space} {φ ψ : (T.forms B).fibre s}
    (h : ∀ x, (T.ev B).app s x φ = (T.ev B).app s x ψ) : φ = ψ :=
  Subtype.ext (LinearMap.ext h)

theorem ev_left (B : LineBordism Y₀ Y₁) {s : S.space} (a : (T.obj Y₁.refl).fibre s)
    (x : (T.obj B).fibre s) (φ : (T.forms B).fibre s) :
    (T.ev B).app s ((T.left B).app s a x) φ = (T.left Y₁.refl).app s a ((T.ev B).app s x φ) :=
  φ.2 a x

/-- The isomorphism of linear forms that belongs to a map of bordisms. -/
def mapForms {B : LineBordism Y₀ Y₁} {φ : LineBordism.Map f B' B} (h : φ.IsFibrewise) :
    LocalSystem.Map f (T.forms B) (T.forms B') :=
  Map.dual (T.bijective_map h) (T.bijective_map (Map.isFibrewise_ofObject h.2.1)) (T.map_left h)
    (T.map_left (Map.isFibrewise_ofObject h.2.1))

theorem ev_map {B : LineBordism Y₀ Y₁} {φ : LineBordism.Map f B' B} (h : φ.IsFibrewise)
    (t : S'.space) (x : (T.obj B).fibre (f t)) (ω : (T.forms B).fibre (f t)) :
    (T.ev B').app t ((T.map h).app t x) ((T.mapForms h).app t ω) =
      (T.onTarget h).app t ((T.ev B).app (f t) x ω) :=
  Map.dualEquiv_apply (T.bijective_map h) (T.bijective_map (Map.isFibrewise_ofObject h.2.1))
    (T.map_left h) (T.map_left (Map.isFibrewise_ofObject h.2.1)) t ω x

section Gluing

variable {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core} (g : IsGluing g₁ g₂) {s : S.space}

variable {T} in
theorem ext_glue {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {φ ψ : (T.obj B).fibre s →ₗ[ℝ] Z}
    (h : ∀ x y, φ ((T.glue g).app s x y) = ψ ((T.glue g).app s x y)) : φ = ψ :=
  (LinearMap.cancel_right (T.surjective_glue g s)).1 (TensorProduct.ext' h)

theorem exists_factor {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (F : (T.obj B₂).fibre s →ₗ[ℝ] (T.obj B₁).fibre s →ₗ[ℝ] Z)
    (hF : ∀ x a y, F ((T.right B₂).app s x a) y = F x ((T.left B₁).app s a y)) :
    ∃ φ : (T.obj B).fibre s →ₗ[ℝ] Z, ∀ x y, φ ((T.glue g).app s x y) = F x y := by
  obtain ⟨σ, hσ⟩ := (lift ((T.glue g).app s)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (T.surjective_glue g s))
  refine ⟨(lift F).comp σ, fun x y => ?_⟩
  have h : σ ((T.glue g).app s x y) - x ⊗ₜ y ∈ LinearMap.ker (lift F) := by
    refine ((T.ker_glue g s).trans (Submodule.span_le.2 ?_)) ?_
    · rintro _ ⟨x, a, y, rfl⟩
      exact (map_sub (lift F) _ _).trans (sub_eq_zero.2 (hF x a y))
    · exact (map_sub _ _ _).trans (sub_eq_zero.2 (LinearMap.congr_fun hσ _))
  exact sub_eq_zero.1 ((map_sub (lift F) _ _).symm.trans h)

theorem exists_composite (φ : (T.forms B₂).fibre s) (ψ : (T.forms B₁).fibre s) :
    ∃ ω : (T.forms B).fibre s, ∀ x y, (T.ev B).app s ((T.glue g).app s x y) ω =
      (T.ev B₂).app s ((T.right B₂).app s x ((T.ev B₁).app s y ψ)) φ := by
  obtain ⟨ω, hω⟩ := T.exists_factor g ((((T.right B₂).app s).compr₂ φ.1).compl₂ ψ.1) fun x a y =>
    congrArg φ.1 ((T.right_right B₂ s x a (ψ.1 y)).trans
      (congrArg ((T.right B₂).app s x) (ψ.2 a y).symm))
  refine ⟨⟨ω, fun a => LinearMap.congr_fun (f := ω.comp ((T.left B).app s a))
    (g := ((T.left Y₂.refl).app s a).comp ω) (ext_glue g fun x y => ?_)⟩, hω⟩
  refine (congrArg ω (T.left_glue g s a x y)).trans ((hω _ _).trans ?_)
  refine (congrArg φ.1 (T.right_left B₂ s a x (ψ.1 y))).trans ((φ.2 a _).trans ?_)
  exact congrArg ((T.left Y₂.refl).app s a) (hω x y).symm

variable {T g} in
theorem forms_ext {φ ψ : (T.forms B).fibre s} (h : ∀ x y,
    (T.ev B).app s ((T.glue g).app s x y) φ = (T.ev B).app s ((T.glue g).app s x y) ψ) : φ = ψ :=
  Subtype.ext (ext_glue g h)

/-- The composite of linear forms on two bordisms, as a linear form on the glued bordism. -/
def composite (s : S.space) : (T.forms B₂).fibre s →ₗ[ℝ] (T.forms B₁).fibre s →ₗ[ℝ]
    (T.forms B).fibre s :=
  have h (φ : (T.forms B₂).fibre s) ψ := (T.exists_composite g φ ψ).choose_spec
  LinearMap.mk₂ ℝ (fun φ ψ => (T.exists_composite g φ ψ).choose)
    (fun φ φ' ψ => forms_ext (g := g) fun x y => (h _ ψ x y).trans
      (by rw [map_add, map_add, h, h]))
    (fun c φ ψ => forms_ext (g := g) fun x y => (h _ ψ x y).trans (by rw [map_smul, map_smul, h]))
    (fun φ ψ ψ' => forms_ext (g := g) fun x y => (h φ _ x y).trans
      (by rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, h, h]))
    fun c φ ψ => forms_ext (g := g) fun x y => (h φ _ x y).trans
      (by rw [map_smul, map_smul, map_smul, map_smul, LinearMap.smul_apply, h])

theorem ev_composite (x : (T.obj B₂).fibre s) (y : (T.obj B₁).fibre s) (φ : (T.forms B₂).fibre s)
    (ψ : (T.forms B₁).fibre s) : (T.ev B).app s ((T.glue g).app s x y) (T.composite g s φ ψ) =
      (T.ev B₂).app s ((T.right B₂).app s x ((T.ev B₁).app s y ψ)) φ :=
  (T.exists_composite g φ ψ).choose_spec x y

/-- Isomorphisms of all structures preserve composites. -/
theorem map_composite {Y₂' : LineObject S'} {B₁' : LineBordism Y₀' Y₁'} {B₂' : LineBordism Y₁' Y₂'}
    {B' : LineBordism Y₀' Y₂'} {g₁' : Germ B₁'.core B'.core} {g₂' : Germ B₂'.core B'.core}
    {g' : IsGluing g₁' g₂'} {t : S'.space} {e₁ : (T.obj B₁).fibre s →ₗ[ℝ] (T.obj B₁').fibre t}
    {e₂ : (T.obj B₂).fibre s →ₗ[ℝ] (T.obj B₂').fibre t}
    {e : (T.obj B).fibre s →ₗ[ℝ] (T.obj B').fibre t}
    {c₁ : (T.obj Y₁.refl).fibre s →ₗ[ℝ] (T.obj Y₁'.refl).fibre t}
    {c₂ : (T.obj Y₂.refl).fibre s →ₗ[ℝ] (T.obj Y₂'.refl).fibre t}
    {n₁ : (T.forms B₁).fibre s →ₗ[ℝ] (T.forms B₁').fibre t}
    {n₂ : (T.forms B₂).fibre s →ₗ[ℝ] (T.forms B₂').fibre t}
    {n : (T.forms B).fibre s →ₗ[ℝ] (T.forms B').fibre t} (h₁ : Function.Surjective e₁)
    (h₂ : Function.Surjective e₂)
    (he : ∀ x y, e ((T.glue g).app s x y) = (T.glue g').app t (e₂ x) (e₁ y))
    (hr : ∀ x a, e₂ ((T.right B₂).app s x a) = (T.right B₂').app t (e₂ x) (c₁ a))
    (hn₁ : ∀ x φ, (T.ev B₁').app t (e₁ x) (n₁ φ) = c₁ ((T.ev B₁).app s x φ))
    (hn₂ : ∀ x φ, (T.ev B₂').app t (e₂ x) (n₂ φ) = c₂ ((T.ev B₂).app s x φ))
    (hn : ∀ x φ, (T.ev B').app t (e x) (n φ) = c₂ ((T.ev B).app s x φ))
    (φ : (T.forms B₂).fibre s) (ψ : (T.forms B₁).fibre s) :
    n (T.composite g s φ ψ) = T.composite g' t (n₂ φ) (n₁ ψ) := by
  refine forms_ext (g := g') (h₂.forall.2 fun x => h₁.forall.2 fun y => ?_)
  rw [ev_composite, hn₁, ← hr, hn₂, ← ev_composite, ← he, hn]

end Gluing

end FurtherNotions.FlatTwist

end
