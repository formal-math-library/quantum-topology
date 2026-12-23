/-
The forms of the picture of a plat datum on the slabs of its caps and cups.
-/
import Canon.Lemmas.Kontsevich.Plat.CapProfileDeriv
import Canon.Lemmas.Kontsevich.Plat.DatumMorse

/-!
# The forms of the picture of a plat datum near its caps and cups

Above the height `1` the edge `e` of the picture of a plat datum `D` is a leg of the cap of the
pair of its top place `D.τ e`: it stands at that place up to the distance `1` below the tip of
the cap and then moves to the midpoint of the pair along the profile `capProfile`.  Below the
height `-1` it is in the same way a leg of the cup of the pair of its bottom place `e`.

This file computes the derivative of the position of an edge at these heights and, from it, the
forms `Invariance.Picture.form` of the picture there:

* the form of the two legs of one cap at the distance `s` below its tip is
  `-deriv capProfile s / capProfile s`, a simple pole at the tip; for a cup the sign is the
  opposite;
* the form of a leg of a cap and an edge that stands still is `deriv capProfile s` times the
  quotient of half the width of the cap by the distance of the two edges, an inverse square root
  singularity at the tip, small when the cap is narrow compared with its distance to the other
  edge;
* the form of two edges that stand still vanishes.

## Main results

* `Kontsevich.Plat.Datum.hasDerivAt_pos_of_one_le`, `Datum.hasDerivAt_pos_of_le_neg_one`.
* `Kontsevich.Plat.Datum.form_cap_pair`, `Datum.form_cup_pair`: the forms of the two legs.
* `Kontsevich.Plat.Datum.norm_form_cap_le`, `Datum.norm_form_cup_le`: the forms of a leg and a
  standing edge.
* `Kontsevich.Plat.Datum.form_eq_zero_of_one_le`, `Datum.form_eq_zero_of_le_neg_one`: the forms
  of two standing edges.
-/

open Set Filter Topology

noncomputable section

namespace Kontsevich

namespace Plat

open LinkInvariance Invariance StrandChord.Plat

variable {n k : ℕ}

/-- The form of a pair of edges of a picture does not depend on the order of the two edges. -/
theorem _root_.Kontsevich.Invariance.Picture.form_swap (M : Picture) (e e' : Fin M.c) (t : ℝ) :
    M.form (e', e) t = M.form (e, e') t := by
  unfold Picture.form
  rw [← neg_sub (deriv (M.pos e) t), ← neg_sub (M.pos e t), neg_div_neg_eq]

/-- The two legs of a cap or a cup at the distance `s` from the level of the tip differ by the
profile at `s` times the difference of their places. -/
theorem legPos_sub_legPos_partner (x : Fin (2 * n) → ℂ) (p : Fin (2 * n)) (s : ℝ) :
    legPos x p s - legPos x (partner p) s = (capProfile s : ℂ) * (x p - x (partner p)) := by
  unfold legPos
  rw [partner_partner]
  ring

namespace Datum

variable (D : Datum n)

/-- From the height `1` on the strands of a plat stand still. -/
private theorem hasDerivAt_Z_of_one_le {D : Datum n} (hD : D.IsPlat) (e : Fin (2 * n)) {t : ℝ}
    (ht : 1 ≤ t) : HasDerivAt (D.Z e) 0 t := by
  have hd : DifferentiableAt ℝ (D.Z e) t :=
    ((hD.smooth e).differentiable (by simp)).differentiableAt
  have h1 : HasDerivWithinAt (D.Z e) (deriv (D.Z e) t) (Ici t) t := hd.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt (D.Z e) 0 (Ici t) t :=
    (hasDerivWithinAt_const t (Ici t) (D.x (D.τ e))).congr
      (fun y hy => hD.top e y (ht.trans hy)) (hD.top e t ht)
  have h0 := (uniqueDiffWithinAt_Ici t).eq_deriv _ h1 h2
  rw [← h0]
  exact hd.hasDerivAt

/-- Up to the height `-1` the strands of a plat stand still. -/
private theorem hasDerivAt_Z_of_le_neg_one {D : Datum n} (hD : D.IsPlat) (e : Fin (2 * n))
    {t : ℝ} (ht : t ≤ -1) : HasDerivAt (D.Z e) 0 t := by
  have hd : DifferentiableAt ℝ (D.Z e) t :=
    ((hD.smooth e).differentiable (by simp)).differentiableAt
  have h1 : HasDerivWithinAt (D.Z e) (deriv (D.Z e) t) (Iic t) t := hd.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt (D.Z e) 0 (Iic t) t :=
    (hasDerivWithinAt_const t (Iic t) (D.x e)).congr
      (fun y hy => hD.bot e y (le_trans hy ht)) (hD.bot e t ht)
  have h0 := (uniqueDiffWithinAt_Iic t).eq_deriv _ h1 h2
  rw [← h0]
  exact hd.hasDerivAt

/-- The velocity of an edge of a plat at a height from `1` on, below the tip of its cap: minus
the derivative of the profile at the distance to the tip, times half the difference of the two
places of the cap. -/
theorem hasDerivAt_pos_of_one_le {D : Datum n} (hD : D.IsPlat) (e : Fin (2 * n)) {t : ℝ}
    (h1 : 1 ≤ t) (ht : t < D.H (slot (D.τ e))) :
    HasDerivAt (D.pos e)
      (-((deriv capProfile (D.H (slot (D.τ e)) - t) : ℝ) : ℂ) *
        ((D.x (D.τ e) - D.x (partner (D.τ e))) / 2)) t := by
  have hZ := hasDerivAt_Z_of_one_le hD e h1
  have h2 : HasDerivAt (fun y : ℝ => ((capProfile (y + D.H (slot e)) : ℝ) : ℂ) - 1) 0 t := by
    have hev : (fun y : ℝ => ((capProfile (y + D.H (slot e)) : ℝ) : ℂ) - 1) =ᶠ[𝓝 t]
        fun _ => 0 := by
      filter_upwards [eventually_gt_nhds (show (0 : ℝ) < t by linarith)] with y hy
      rw [capProfile_of_one_le (by linarith [hD.two_le_H (slot e)])]
      simp
    exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  have h3 : HasDerivAt (fun y : ℝ => ((capProfile (D.H (slot (D.τ e)) - y) : ℝ) : ℂ) - 1)
      (-((deriv capProfile (D.H (slot (D.τ e)) - t) : ℝ) : ℂ)) t := by
    have h := ((hasDerivAt_capProfile (sub_pos.2 ht)).comp_const_sub
      (D.H (slot (D.τ e))) t).ofReal_comp
    simpa using h.sub_const 1
  have h := (hZ.add (h2.mul_const ((D.x e - D.x (partner e)) / 2))).add
    (h3.mul_const ((D.x (D.τ e) - D.x (partner (D.τ e))) / 2))
  rw [zero_mul, zero_add, zero_add] at h
  exact h

/-- The velocity of an edge of a plat at a height up to `-1`, above the tip of its cup: the
derivative of the profile at the distance to the tip, times half the difference of the two
places of the cup. -/
theorem hasDerivAt_pos_of_le_neg_one {D : Datum n} (hD : D.IsPlat) (e : Fin (2 * n)) {t : ℝ}
    (h1 : t ≤ -1) (ht : -D.H (slot e) < t) :
    HasDerivAt (D.pos e)
      (((deriv capProfile (t + D.H (slot e)) : ℝ) : ℂ) *
        ((D.x e - D.x (partner e)) / 2)) t := by
  have hZ := hasDerivAt_Z_of_le_neg_one hD e h1
  have h2 : HasDerivAt (fun y : ℝ => ((capProfile (D.H (slot (D.τ e)) - y) : ℝ) : ℂ) - 1) 0
      t := by
    have hev : (fun y : ℝ => ((capProfile (D.H (slot (D.τ e)) - y) : ℝ) : ℂ) - 1) =ᶠ[𝓝 t]
        fun _ => 0 := by
      filter_upwards [eventually_lt_nhds (show t < 0 by linarith)] with y hy
      rw [capProfile_of_one_le (by linarith [hD.two_le_H (slot (D.τ e))])]
      simp
    exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  have h3 : HasDerivAt (fun y : ℝ => ((capProfile (y + D.H (slot e)) : ℝ) : ℂ) - 1)
      ((deriv capProfile (t + D.H (slot e)) : ℝ) : ℂ) t := by
    have h := ((hasDerivAt_capProfile (show 0 < t + D.H (slot e) by linarith)).comp_add_const
      t (D.H (slot e))).ofReal_comp
    simpa using h.sub_const 1
  have h := (hZ.add (h3.mul_const ((D.x e - D.x (partner e)) / 2))).add
    (h2.mul_const ((D.x (D.τ e) - D.x (partner (D.τ e))) / 2))
  rw [zero_mul, zero_add, add_zero] at h
  exact h

/-- The form of the two legs of a cap of a plat, at a height from `1` on and below the tip:
minus the logarithmic derivative of the profile at the distance to the tip. -/
theorem form_cap_pair {D : Datum n} (hD : D.IsPlat) (f : Fin k → Fin n) (g : Fin n → Fin k)
    {e e' : Fin (2 * n)} (he : D.τ e' = partner (D.τ e)) {t : ℝ} (h1 : 1 ≤ t)
    (ht : t < D.H (slot (D.τ e))) :
    (D.picture f g).form (e, e') t =
      -((deriv capProfile (D.H (slot (D.τ e)) - t) /
        capProfile (D.H (slot (D.τ e)) - t) : ℝ) : ℂ) := by
  have hs : slot (D.τ e') = slot (D.τ e) := by rw [he, slot_partner]
  have hd := (hasDerivAt_pos_of_one_le hD e h1 ht).deriv
  have hd' := (hasDerivAt_pos_of_one_le hD e' h1 (by rw [hs]; exact ht)).deriv
  have hp := D.pos_of_ge hD e h1
  have hp' := D.pos_of_ge hD e' h1
  rw [hs, he] at hd' hp'
  rw [partner_partner] at hd'
  have hx : D.x (D.τ e) - D.x (partner (D.τ e)) ≠ 0 :=
    sub_ne_zero.2 fun h => partner_ne _ (hD.injective_x h).symm
  have hc : (capProfile (D.H (slot (D.τ e)) - t) : ℂ) ≠ 0 := by
    exact_mod_cast (capProfile_pos (sub_pos.2 ht)).ne'
  change (deriv (D.pos e) t - deriv (D.pos e') t) / (D.pos e t - D.pos e' t) = _
  rw [hd, hd', hp, hp', legPos_sub_legPos_partner]
  push_cast
  field_simp
  ring

/-- The form of the two legs of a cup of a plat, at a height up to `-1` and above the tip: the
logarithmic derivative of the profile at the distance to the tip. -/
theorem form_cup_pair {D : Datum n} (hD : D.IsPlat) (f : Fin k → Fin n) (g : Fin n → Fin k)
    (e : Fin (2 * n)) {t : ℝ} (h1 : t ≤ -1) (ht : -D.H (slot e) < t) :
    (D.picture f g).form (e, partner e) t =
      ((deriv capProfile (t + D.H (slot e)) / capProfile (t + D.H (slot e)) : ℝ) : ℂ) := by
  have hd := (hasDerivAt_pos_of_le_neg_one hD e h1 ht).deriv
  have hd' := (hasDerivAt_pos_of_le_neg_one hD (partner e) h1
    (by rw [slot_partner]; exact ht)).deriv
  have hp := D.pos_of_le hD e h1
  have hp' := D.pos_of_le hD (partner e) h1
  rw [slot_partner] at hd' hp'
  rw [partner_partner] at hd'
  have hx : D.x e - D.x (partner e) ≠ 0 :=
    sub_ne_zero.2 fun h => partner_ne _ (hD.injective_x h).symm
  have hc : (capProfile (t + D.H (slot e)) : ℂ) ≠ 0 := by
    exact_mod_cast (capProfile_pos (show 0 < t + D.H (slot e) by linarith)).ne'
  change (deriv (D.pos e) t - deriv (D.pos (partner e)) t) /
    (D.pos e t - D.pos (partner e) t) = _
  rw [hd, hd', hp, hp', legPos_sub_legPos_partner]
  push_cast
  field_simp
  ring

/-- An edge of a plat does not move at a height from `1` on at which its cap is vertical. -/
theorem deriv_pos_eq_zero_of_one_le {D : Datum n} (hD : D.IsPlat) (e : Fin (2 * n)) {t : ℝ}
    (h1 : 1 ≤ t) (ht : t + 1 ≤ D.H (slot (D.τ e))) : deriv (D.pos e) t = 0 := by
  rw [(hasDerivAt_pos_of_one_le hD e h1 (by linarith)).deriv,
    deriv_capProfile_of_one_le (by linarith)]
  simp

/-- An edge of a plat does not move at a height up to `-1` at which its cup is vertical. -/
theorem deriv_pos_eq_zero_of_le_neg_one {D : Datum n} (hD : D.IsPlat) (e : Fin (2 * n)) {t : ℝ}
    (h1 : t ≤ -1) (ht : 1 ≤ t + D.H (slot e)) : deriv (D.pos e) t = 0 := by
  rw [(hasDerivAt_pos_of_le_neg_one hD e h1 (by linarith)).deriv,
    deriv_capProfile_of_one_le ht]
  simp

/-- The form of two edges of a plat vanishes at a height from `1` on at which both their caps
are vertical. -/
theorem form_eq_zero_of_one_le {D : Datum n} (hD : D.IsPlat) (f : Fin k → Fin n)
    (g : Fin n → Fin k) {e e' : Fin (2 * n)} {t : ℝ} (h1 : 1 ≤ t)
    (ht : t + 1 ≤ D.H (slot (D.τ e))) (ht' : t + 1 ≤ D.H (slot (D.τ e'))) :
    (D.picture f g).form (e, e') t = 0 := by
  change (deriv (D.pos e) t - deriv (D.pos e') t) / (D.pos e t - D.pos e' t) = 0
  rw [deriv_pos_eq_zero_of_one_le hD e h1 ht, deriv_pos_eq_zero_of_one_le hD e' h1 ht']
  simp

/-- The form of two edges of a plat vanishes at a height up to `-1` at which both their cups
are vertical. -/
theorem form_eq_zero_of_le_neg_one {D : Datum n} (hD : D.IsPlat) (f : Fin k → Fin n)
    (g : Fin n → Fin k) {e e' : Fin (2 * n)} {t : ℝ} (h1 : t ≤ -1)
    (ht : 1 ≤ t + D.H (slot e)) (ht' : 1 ≤ t + D.H (slot e')) :
    (D.picture f g).form (e, e') t = 0 := by
  change (deriv (D.pos e) t - deriv (D.pos e') t) / (D.pos e t - D.pos e' t) = 0
  rw [deriv_pos_eq_zero_of_le_neg_one hD e h1 ht, deriv_pos_eq_zero_of_le_neg_one hD e' h1 ht']
  simp

/-- The form of a leg of a cap of a plat and an edge whose cap is vertical, at a height from
`1` on and below the tip. -/
theorem form_cap_of_vertical {D : Datum n} (hD : D.IsPlat) (f : Fin k → Fin n)
    (g : Fin n → Fin k) {e e' : Fin (2 * n)} {t : ℝ} (h1 : 1 ≤ t)
    (ht : t < D.H (slot (D.τ e))) (ht' : t + 1 ≤ D.H (slot (D.τ e'))) :
    (D.picture f g).form (e, e') t =
      -((deriv capProfile (D.H (slot (D.τ e)) - t) : ℝ) : ℂ) *
          ((D.x (D.τ e) - D.x (partner (D.τ e))) / 2) /
        (legPos D.x (D.τ e) (D.H (slot (D.τ e)) - t) - D.x (D.τ e')) := by
  change (deriv (D.pos e) t - deriv (D.pos e') t) / (D.pos e t - D.pos e' t) = _
  rw [(hasDerivAt_pos_of_one_le hD e h1 ht).deriv, deriv_pos_eq_zero_of_one_le hD e' h1 ht',
    D.pos_of_ge hD e h1, D.pos_of_ge hD e' h1,
    legPos_of_one_le D.x (D.τ e') (by linarith), sub_zero]

/-- The form of a leg of a cup of a plat and an edge whose cup is vertical, at a height up to
`-1` and above the tip. -/
theorem form_cup_of_vertical {D : Datum n} (hD : D.IsPlat) (f : Fin k → Fin n)
    (g : Fin n → Fin k) {e e' : Fin (2 * n)} {t : ℝ} (h1 : t ≤ -1)
    (ht : -D.H (slot e) < t) (ht' : 1 ≤ t + D.H (slot e')) :
    (D.picture f g).form (e, e') t =
      ((deriv capProfile (t + D.H (slot e)) : ℝ) : ℂ) * ((D.x e - D.x (partner e)) / 2) /
        (legPos D.x e (t + D.H (slot e)) - D.x e') := by
  change (deriv (D.pos e) t - deriv (D.pos e') t) / (D.pos e t - D.pos e' t) = _
  rw [(hasDerivAt_pos_of_le_neg_one hD e h1 ht).deriv,
    deriv_pos_eq_zero_of_le_neg_one hD e' h1 ht', D.pos_of_le hD e h1,
    D.pos_of_le hD e' h1, legPos_of_one_le D.x e' ht', sub_zero]

/-- The form of a leg of a cap of a plat and an edge whose cap is vertical is at most `ρ` times
the derivative of the profile at the distance to the tip, if half the width of the cap is at
most `ρ` times the distance from the leg to the other edge. -/
theorem norm_form_cap_le {D : Datum n} (hD : D.IsPlat) (f : Fin k → Fin n)
    (g : Fin n → Fin k) {e e' : Fin (2 * n)} {t ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : 1 ≤ t)
    (ht : t < D.H (slot (D.τ e))) (ht' : t + 1 ≤ D.H (slot (D.τ e')))
    (hw : ‖D.x (D.τ e) - D.x (partner (D.τ e))‖ / 2 ≤
      ρ * ‖legPos D.x (D.τ e) (D.H (slot (D.τ e)) - t) - D.x (D.τ e')‖) :
    ‖(D.picture f g).form (e, e') t‖ ≤ ρ * deriv capProfile (D.H (slot (D.τ e)) - t) := by
  have hd := deriv_capProfile_nonneg (D.H (slot (D.τ e)) - t)
  rw [form_cap_of_vertical hD f g h1 ht ht', norm_div, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hd, norm_div, Complex.norm_ofNat]
  rcases (norm_nonneg (legPos D.x (D.τ e) (D.H (slot (D.τ e)) - t) - D.x (D.τ e'))).eq_or_lt
    with h0 | h0
  · rw [← h0, div_zero]
    exact mul_nonneg hρ hd
  · rw [div_le_iff₀ h0, mul_comm ρ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hd

/-- The form of a leg of a cup of a plat and an edge whose cup is vertical is at most `ρ` times
the derivative of the profile at the distance to the tip, if half the width of the cup is at
most `ρ` times the distance from the leg to the other edge. -/
theorem norm_form_cup_le {D : Datum n} (hD : D.IsPlat) (f : Fin k → Fin n)
    (g : Fin n → Fin k) {e e' : Fin (2 * n)} {t ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : t ≤ -1)
    (ht : -D.H (slot e) < t) (ht' : 1 ≤ t + D.H (slot e'))
    (hw : ‖D.x e - D.x (partner e)‖ / 2 ≤
      ρ * ‖legPos D.x e (t + D.H (slot e)) - D.x e'‖) :
    ‖(D.picture f g).form (e, e') t‖ ≤ ρ * deriv capProfile (t + D.H (slot e)) := by
  have hd := deriv_capProfile_nonneg (t + D.H (slot e))
  rw [form_cup_of_vertical hD f g h1 ht ht', norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hd, norm_div, Complex.norm_ofNat]
  rcases (norm_nonneg (legPos D.x e (t + D.H (slot e)) - D.x e')).eq_or_lt with h0 | h0
  · rw [← h0, div_zero]
    exact mul_nonneg hρ hd
  · rw [div_le_iff₀ h0, mul_comm ρ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hw hd

end Datum

end Plat

end Kontsevich

end
