import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.Invertible
import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.SignTwist
import Canon.Lemmas.FurtherNotions.FermionTwist.Inverse.Units

/-!
# Linear forms on glued bordisms

For an invertible twist the linear forms on a glued bordism are the tensor product of those on its
parts.

## Main results

* `FurtherNotions.FlatTwist.IsInvertible.surjective_glueForms`,
  `FurtherNotions.FlatTwist.IsInvertible.ker_glueForms`
-/

open TopologicalSpace TensorProduct

noncomputable section

universe u

namespace FurtherNotions.FlatTwist

open Supermanifold LineBordism LocalSystem

variable {T : FlatTwist.{u}} {S : Supermanifold.{u}} {Y₀ Y₁ Y₂ : LineObject S} {s : S.space}

/-- The multiplication of the values of a linear form by elements of the algebra. -/
def mulForm {B : LineBordism Y₀ Y₁} (φ : (T.forms B).fibre s) :
    (T.obj Y₁.refl).fibre s →ₗ[ℝ] (T.forms B).fibre s :=
  ((LinearMap.lcomp ℝ _ φ.1).comp ((T.left Y₁.refl).app s).flip).codRestrict (linearForms _ _)
    fun a b x => (congrArg ((T.left Y₁.refl).app s · a) (φ.2 b x)).trans
      (T.left_left Y₁.refl s b (φ.1 x) a).symm

theorem ev_mulForm {B : LineBordism Y₀ Y₁} (φ : (T.forms B).fibre s) (a : (T.obj Y₁.refl).fibre s)
    (x : (T.obj B).fibre s) : (T.ev B).app s x (mulForm φ a) =
      (T.left Y₁.refl).app s ((T.ev B).app s x φ) a :=
  rfl

variable {B₁ : LineBordism Y₀ Y₁} {B₂ : LineBordism Y₁ Y₂} {B : LineBordism Y₀ Y₂}
  {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}

/-- A linear form on a glued bordism, with one argument fixed. -/
def slice (g : IsGluing g₁ g₂) (y : (T.obj B₁).fibre s) :
    (T.forms B).fibre s →ₗ[ℝ] (T.forms B₂).fibre s :=
  ((LinearMap.lcomp ℝ _ (((T.glue g).app s).flip y)).comp (linearForms _ _).subtype).codRestrict
    (linearForms _ _) fun φ a x => (congrArg φ.1 (T.left_glue g s a x y)).symm.trans (φ.2 a _)

theorem ev_slice (g : IsGluing g₁ g₂) (y : (T.obj B₁).fibre s) (φ : (T.forms B).fibre s)
    (x : (T.obj B₂).fibre s) : (T.ev B₂).app s x (slice g y φ) =
      (T.ev B).app s ((T.glue g).app s x y) φ :=
  rfl

/-- Every linear form on a glued bordism is a sum of products. -/
theorem IsInvertible.surjective_glueForms (hT : T.IsInvertible) (g : IsGluing g₁ g₂) (s : S.space) :
    Function.Surjective (lift ((T.glueForms g).app s)) := by
  refine surjective_lift_signed ((T.forms B₂).parity_parity s) ((T.forms B₁).parity_parity s)
    fun θ => ?_
  obtain ⟨n, _, φ, y, -, -, h⟩ := hT.exists_dualBasis B₁ s
  refine ⟨∑ j, slice g (y j) θ ⊗ₜ φ j, forms_ext (g := g) fun x v => ?_⟩
  simp only [map_sum, lift.tmul, ev_composite, ev_slice, glue_right]
  rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, h]

/-- The relations between products of linear forms come from the algebra of the object in the
middle. -/
theorem IsInvertible.ker_glueForms (hT : T.IsInvertible) (g : IsGluing g₁ g₂) (s : S.space) :
    LinearMap.ker (lift ((T.glueForms g).app s)) ≤ Submodule.span ℝ {z | ∃ x a y,
      z = (T.glueForms (isGluing_reflLeft B₂)).app s x a ⊗ₜ[ℝ] y -
        x ⊗ₜ[ℝ] (T.glueForms (isGluing_reflRight B₁)).app s a y} := by
  refine ker_signed ((T.forms B₂).parity_parity s) ((T.forms B₁).parity_parity s)
    ((T.forms Y₁.refl).parity_parity s) (T.parity_composite _ s) (T.parity_composite _ s) ?_
  set K := Submodule.span ℝ {z | ∃ x a y, z = T.composite (isGluing_reflLeft B₂) s x a ⊗ₜ[ℝ] y -
    x ⊗ₜ[ℝ] T.composite (isGluing_reflRight B₁) s a y}
  have hK x a y : K.mkQ (T.composite (isGluing_reflLeft B₂) s x a ⊗ₜ[ℝ] y) =
      K.mkQ (x ⊗ₜ[ℝ] T.composite (isGluing_reflRight B₁) s a y) :=
    (Submodule.Quotient.eq K).2 (Submodule.subset_span ⟨x, a, y, rfl⟩)
  obtain ⟨n, _, φ, y, -, -, h⟩ := hT.exists_dualBasis B₁ s
  have key z : K.mkQ z = ∑ j, K.mkQ (slice g (y j) (lift (T.composite g s) z) ⊗ₜ[ℝ] φ j) := by
    induction z with
    | zero => simp only [map_zero, zero_tmul, Finset.sum_const_zero]
    | add z z' hz hz' => simp only [map_add, add_tmul, Finset.sum_add_distrib, hz, hz']
    | tmul β ψ =>
      let ρ (a : (T.obj Y₁.refl).fibre s) : (T.forms Y₁.refl).fibre s :=
        mulForm ((T.oneForms Y₁).1 ⟨s, trivial⟩) a
      have h₁ : ψ = ∑ j, T.composite (isGluing_reflRight B₁) s (ρ ((T.ev B₁).app s (y j) ψ))
          (φ j) := by
        refine forms_ext (g := isGluing_reflRight B₁) fun x v => ?_
        simp only [map_sum, ev_composite, ρ, ev_mulForm, ev_one, right_refl, ← left_left]
        rw [← map_sum]
        simp only [← ev_left]
        rw [← LinearMap.sum_apply, ← map_sum, h]
        exact T.ev_left B₁ x v ψ
      have h₂ j : T.composite (isGluing_reflLeft B₂) s β (ρ ((T.ev B₁).app s (y j) ψ)) =
          slice g (y j) (T.composite g s β ψ) := by
        refine forms_ext (g := isGluing_reflLeft B₂) fun x c => ?_
        rw [ev_composite, ev_slice, ev_composite, ev_mulForm, ev_one, ← right_right]
        rfl
      refine (congrArg (fun ψ => K.mkQ (β ⊗ₜ ψ)) h₁).trans ?_
      rw [tmul_sum, map_sum]
      exact Finset.sum_congr rfl fun j _ => (hK _ _ _).symm.trans
        (congrArg (K.mkQ <| · ⊗ₜ φ j) (h₂ j))
  intro z hz
  refine (Submodule.Quotient.mk_eq_zero K).1 ((key z).trans ?_)
  rw [LinearMap.mem_ker.1 hz]
  simp only [map_zero, zero_tmul, Finset.sum_const_zero]

end FurtherNotions.FlatTwist

end
