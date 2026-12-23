import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscArcs
import Canon.Published2.AlexanderTrick

/-!
# The Alexander isotopy in the plane and in the disc

The proofs use the Alexander isotopy of a homeomorphism of the plane that rests outside the unit
disc; the official one is that of a homeomorphism of the closed disc that fixes the unit circle.
These homeomorphisms correspond by restriction, and the two isotopies are the same.

## Main definitions

* `Published2.Links.AlexanderTrick.restrictDisc`: the homeomorphisms of the plane that rest outside
  the disc and those of the closed disc that fix the circle.

## Main results

* `Published2.Links.AlexanderTrick.alexander_eq_isotopy`: the two notions agree.
-/

open Metric

namespace Published2.Links.AlexanderTrick

/-- A homeomorphism of the plane that rests outside the open unit disc keeps the closed disc. -/
private theorem norm_le_one_iff {h : ℂ ≃ₜ ℂ} (hout : ∀ x, 1 ≤ ‖x‖ → h x = x) (x : ℂ) :
    ‖x‖ ≤ 1 ↔ ‖h x‖ ≤ 1 := by
  constructor
  · intro hx
    by_contra hlt
    exact hlt ((h.injective (hout _ (not_le.1 hlt).le)).symm ▸ hx)
  · intro hx
    by_contra hlt
    exact hlt (hout x (not_le.1 hlt).le ▸ hx)

/-- The homeomorphisms of the plane that rest outside the open unit disc correspond to those of the
closed disc that fix the unit circle, by restriction. -/
noncomputable def restrictDisc : {h : ℂ ≃ₜ ℂ // ∀ x, 1 ≤ ‖x‖ → h x = x} ≃
    Homeomorph.fixing {x : closedBall (0 : ℂ) 1 | ‖(x : ℂ)‖ = 1} where
  toFun h := ⟨h.1.subtype fun x => by
      rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_le_one_iff h.2],
    fun x hx => Subtype.ext (h.2 x (le_of_eq hx.symm))⟩
  invFun f := ⟨{
      toFun := _root_.AlexanderTrick.ext f.1
      invFun := _root_.AlexanderTrick.ext f⁻¹.1
      left_inv := fun x => (_root_.AlexanderTrick.ext_comp f⁻¹.2 f.2 x).symm.trans <|
        (congrArg (fun k => _root_.AlexanderTrick.ext k x) (funext f.1.symm_apply_apply)).trans
          (_root_.AlexanderTrick.ext_id x)
      right_inv := fun x => (_root_.AlexanderTrick.ext_comp f.2 f⁻¹.2 x).symm.trans <|
        (congrArg (fun k => _root_.AlexanderTrick.ext k x) (funext f.1.apply_symm_apply)).trans
          (_root_.AlexanderTrick.ext_id x)
      continuous_toFun := continuous_id.add (_root_.AlexanderTrick.continuous_disp f.1.continuous)
      continuous_invFun :=
        continuous_id.add (_root_.AlexanderTrick.continuous_disp f⁻¹.1.continuous) },
    fun _ hx => _root_.AlexanderTrick.ext_of_one_le f.2 hx⟩
  left_inv h := Subtype.ext <| Homeomorph.ext fun x => by
    rcases le_total ‖x‖ 1 with hx | hx
    · exact _root_.AlexanderTrick.ext_of_norm_le _ hx
    · exact (_root_.AlexanderTrick.ext_of_one_le (fun y hy => Subtype.ext (h.2 y hy.ge)) hx).trans
        (h.2 x hx).symm
  right_inv f := Subtype.ext <| Homeomorph.ext fun x => Subtype.ext <|
    _root_.AlexanderTrick.ext_of_norm_le _ (mem_closedBall_zero_iff.1 x.2)

/-- The restriction has the same values. -/
theorem coe_restrictDisc (h : {h : ℂ ≃ₜ ℂ // ∀ x, 1 ≤ ‖x‖ → h x = x}) (x : closedBall (0 : ℂ) 1) :
    ((restrictDisc h).1 x : ℂ) = h.1 x :=
  rfl

/-- **The Alexander isotopy.**  For every homeomorphism of the plane that rests outside the open
unit disc and at all times, the isotopy of the proofs restricts on the closed disc to the official
Alexander isotopy of the restricted homeomorphism. -/
theorem alexander_eq_isotopy (h : {h : ℂ ≃ₜ ℂ // ∀ x, 1 ≤ ‖x‖ → h x = x}) (t : unitInterval)
    (x : closedBall (0 : ℂ) 1) :
    Canon.alexander h.1 t x = (Published2.AlexanderTrick.isotopy (restrictDisc h) t).1 x := by
  have hd : ∀ y : ℂ, h.1 y - y = _root_.AlexanderTrick.disp (restrictDisc h).1 y := fun y => by
    have := congrArg (fun k => k.1 y) (restrictDisc.symm_apply_apply h)
    exact sub_eq_iff_eq_add'.2 this.symm
  rw [Published2.AlexanderTrick.coe_isotopy_apply, Canon.alexander, hd]
  rfl

/-- Outside the disc the isotopy of the proofs rests. -/
theorem alexander_eq_self (h : {h : ℂ ≃ₜ ℂ // ∀ x, 1 ≤ ‖x‖ → h x = x}) (t : unitInterval) {x : ℂ}
    (hx : 1 ≤ ‖x‖) : Canon.alexander h.1 t x = x := by
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · simp [Canon.alexander, ← h0]
  · have : 1 ≤ ‖(t : ℝ)⁻¹ • x‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
      exact hx.trans (le_mul_of_one_le_left (norm_nonneg x) ((one_le_inv₀ h0).2 t.2.2))
    rw [Canon.alexander, h.2 _ this, sub_self, smul_zero, add_zero]

end Published2.Links.AlexanderTrick
