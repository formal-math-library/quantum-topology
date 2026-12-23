/-
The pointwise identity behind the transgression of the Cartan three-form.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith

/-!
# Transgression of the Cartan three-form

For a family of paths `t ↦ h x t` starting at a fixed point of a Lie group let `ρ x t` be the
pullback of the right Maurer–Cartan form to the parameters.  It is a solution of the
Maurer–Cartan equation, and the cyclic sum of the derivatives of the transgressed integrand
`(ρ u, ∂ₜ ρ v) - (ρ v, ∂ₜ ρ u)` is minus the time derivative of the three-form on three paths.

## Main results

* `QuasiHamiltonian.cyclic_transgression`: the identity under the integral sign.
-/

open Function

noncomputable section

namespace QuasiHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {br : E →L[ℝ] E →L[ℝ] E}
  {B : E →L[ℝ] E →L[ℝ] ℝ}

/-- The cyclic sum of the derivatives of the integrand is minus the derivative of the three-form
on the three paths. -/
theorem cyclic_transgression (hanti : ∀ a b, br a b = -br b a) (hs : ∀ a b, B a b = B b a)
    (hinv : ∀ a b c, B (br a b) c + B b (br a c) = 0) {x y z dx dy dz : ℝ → E}
    {xy xz yz yx zx zy dxy dxz dyz dyx dzx dzy : ℝ → E}
    (hx : ∀ t, HasDerivAt x (dx t) t) (hy : ∀ t, HasDerivAt y (dy t) t)
    (hz : ∀ t, HasDerivAt z (dz t) t) (hxy : ∀ t, HasDerivAt xy (dxy t) t)
    (hxz : ∀ t, HasDerivAt xz (dxz t) t) (hyz : ∀ t, HasDerivAt yz (dyz t) t)
    (hyx : ∀ t, HasDerivAt yx (dyx t) t) (hzx : ∀ t, HasDerivAt zx (dzx t) t)
    (hzy : ∀ t, HasDerivAt zy (dzy t) t) (exy : ∀ t, xy t - yx t = br (x t) (y t))
    (eyz : ∀ t, yz t - zy t = br (y t) (z t)) (ezx : ∀ t, zx t - xz t = br (z t) (x t)) (t : ℝ) :
    (B (xy t) (dz t) + B (y t) (dxz t) - (B (xz t) (dy t) + B (z t) (dxy t))) +
        (B (yz t) (dx t) + B (z t) (dyx t) - (B (yx t) (dz t) + B (x t) (dyz t))) +
        (B (zx t) (dy t) + B (x t) (dzy t) - (B (zy t) (dx t) + B (y t) (dzx t))) =
      -(B (x t) (br (dy t) (z t) + br (y t) (dz t)) + B (dx t) (br (y t) (z t))) := by
  have hd : ∀ {f g df dg a b da db : ℝ → E}, (∀ r, HasDerivAt f (df r) r) →
      (∀ r, HasDerivAt g (dg r) r) → (∀ r, HasDerivAt a (da r) r) →
      (∀ r, HasDerivAt b (db r) r) → (∀ r, a r - b r = br (f r) (g r)) →
      da t - db t = br (df t) (g t) + br (f t) (dg t) := fun hf hg ha hb e => by
    have h := ((ha t).sub (hb t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => (e r).symm)
    refine h.unique ((br.hasDerivAt_of_bilinear (fun _ => hf t) fun _ => hg t).congr_deriv ?_)
    abel
  have hi : ∀ a b c, B (br a b) c = B a (br b c) := fun a b c => by
    have h := hinv b a c
    rw [hanti b a, map_neg, neg_apply] at h
    linarith
  have hc : ∀ a b c, B a (br b c) = B b (br c a) := fun a b c => by rw [← hi b c a, hs]
  have e₁ := congrArg (B (z t)) (hd hx hy hxy hyx exy)
  have e₂ := congrArg (B (x t)) (hd hy hz hyz hzy eyz)
  have e₃ := congrArg (B (y t)) (hd hz hx hzx hxz ezx)
  have f₁ := congrArg (fun w => B w (dz t)) (exy t)
  have f₂ := congrArg (fun w => B w (dx t)) (eyz t)
  have f₃ := congrArg (fun w => B w (dy t)) (ezx t)
  simp only [map_sub, map_add, sub_apply] at e₁ e₂ e₃ f₁ f₂ f₃ ⊢
  linarith [hi (x t) (y t) (dz t), hi (y t) (z t) (dx t), hi (z t) (x t) (dy t),
    hc (x t) (y t) (dz t), hc (y t) (dz t) (x t), hc (x t) (dy t) (z t), hc (dy t) (z t) (x t),
    hc (dx t) (y t) (z t), hc (y t) (z t) (dx t)]

end QuasiHamiltonian
