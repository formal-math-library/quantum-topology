/-
A combing of the product of the 2-sphere and the circle which is radial near one fibre.
-/
import Canon.Lemmas.Kuperberg.SphereCircle.Combing

/-!
# A combing which is radial near one fibre

Near the fibre over `(0, -1, 0)` the combing of the product of the 2-sphere and the circle has a
negative second coordinate. So it can be changed there to the direction of the fibre itself, which
is the radial direction of punctured space, through vectors with a negative second coordinate.

## Main definitions

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.radial`: the new combing.

## Main results

* `radial_of_le`, `radial_of_ge`: its values near the fibre and far from it.
* `radial_one_neg`: near the fibre its second coordinate is negative.
-/

open Set Kuperberg.SphereCircle

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

/-- The cut-off function which is `1` up to `-b`, `0` from `-a` on and linear between them. -/
def cap (a b y : ℝ) : ℝ := max 0 (min 1 ((-y - a) / (b - a)))

theorem continuous_cap (a b : ℝ) : Continuous (cap a b) := by
  unfold cap
  fun_prop

theorem cap_mem_Icc (a b y : ℝ) : cap a b y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cap_of_le {a b y : ℝ} (h : a < b) (hy : y ≤ -b) : cap a b y = 1 := by
  rw [cap, min_eq_left, max_eq_right zero_le_one]
  rw [le_div_iff₀ (sub_pos.2 h)]
  linarith

theorem cap_of_ge {a b y : ℝ} (h : a < b) (hy : -a ≤ y) : cap a b y = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.2 h).le))

/-- Near the direction `(0, -1, 0)` the second coordinate of the combing is negative. -/
theorem profile_cap {R x y : ℝ} (hR : 1 / 8 ≤ R) (hR' : R ≤ 8) (hs : x ^ 2 + y ^ 2 ≤ 1)
    (hy : y ≤ -(19 / 20)) : profilePhi R x y * y + profileG R y < 0 := by
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x]
  have hx : |x| ≤ 1 / 3 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  have hd : ∀ e, -(5 / 12) ≤ e → discPhi e y * y + y < 0 := fun e he => by
    have h1 : 0 ≤ (1 + y) * (1 - y - y ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    have h2 : 0 < discPhi e y + 1 := by
      unfold discPhi
      nlinarith
    nlinarith
  have hm : ∀ R : ℝ, 1 / 5 ≤ R → modelPhi R y * y + modelG R < 0 := fun R hR => by
    have h1 := modelG_eq hR
    have h2 : modelPhi R y * y = (fanH * y - R * y ^ 2) / fanQ := by
      rw [modelPhi]
      ring
    have h3 : modelG R = (R ^ 2 - 1) / R / (2 * fanQ) := by
      rw [eq_div_iff (by norm_num [fanQ]), eq_div_iff (by linarith)]
      linarith
    rw [h2, h3]
    have h4 : (R ^ 2 - 1) / R ≤ R := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h5 : R * (1 / 2) ≤ R * y ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    norm_num [fanH, fanQ]
    linarith
  unfold profilePhi profileG
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact hd _ (by nlinarith)
  · have h := lerp_lt (a := discPhi (-1 / 4) y * y + y) (b := -y - 2) (c := 0)
      (t := 42 * (R - 1 / 7)) (hd _ (by norm_num)) (by linarith) (by linarith) (by linarith)
    linarith
  · have h := lerp_lt (a := -y - 2) (b := modelPhi (1 / 5) y * y + modelG (1 / 5)) (c := 0)
      (t := 30 * (R - 1 / 6)) (by linarith) (hm _ le_rfl) (by linarith) (by linarith)
    linarith
  · exact hm R (by linarith)
  · have h := lerp_lt (a := modelPhi 5 y * y + modelG 5) (b := discPhi (1 / 4) y * y + y) (c := 0)
      (t := R - 5) (hm _ (by norm_num)) (hd _ (by norm_num)) (by linarith) (by linarith)
    linarith
  · exact hd _ (by nlinarith)
  · exact hd _ (by nlinarith)

/-- Near the fibre over `(0, -1, 0)` the second coordinate of the combing is negative. -/
theorem combing_one_neg {p : Space} (hp : (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ≤ -(19 / 20)) :
    combing p 1 < 0 := by
  have hR := radius_mem p
  have hs := mem_sphere_zero_iff_norm.1 p.1.2
  have h := sum_sq_of_norm hs
  refine mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 (combVec_ne_zero ⟨hR.1.le, hR.2⟩ hs))) ?_
  exact profile_cap hR.1.le hR.2 (by linarith [sq_nonneg ((p.1 : EuclideanSpace ℝ (Fin 3)) 2)]) hp

/-- The new combing before normalisation. -/
def radialVec (p : Space) : EuclideanSpace ℝ (Fin 3) :=
  (1 - cap (19 / 20) (24 / 25) ((p.1 : EuclideanSpace ℝ (Fin 3)) 1)) • combing p +
    cap (19 / 20) (24 / 25) ((p.1 : EuclideanSpace ℝ (Fin 3)) 1) • (p.1 : EuclideanSpace ℝ (Fin 3))

/-- The combing which is radial near the fibre over `(0, -1, 0)`. -/
def radial (p : Space) : EuclideanSpace ℝ (Fin 3) := ‖radialVec p‖⁻¹ • radialVec p

variable {p : Space}

theorem radialVec_of_ge (hp : -(19 / 20) ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 1) :
    radialVec p = combing p := by
  rw [radialVec, cap_of_ge (by norm_num) hp, sub_zero, one_smul, zero_smul, add_zero]

theorem radialVec_one_neg (hp : (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ≤ -(19 / 20)) :
    radialVec p 1 < 0 := by
  obtain ⟨h0, h1⟩ := cap_mem_Icc (19 / 20) (24 / 25) ((p.1 : EuclideanSpace ℝ (Fin 3)) 1)
  have h2 := combing_one_neg hp
  have h := lerp_lt (c := 0) h2 (show (p.1 : EuclideanSpace ℝ (Fin 3)) 1 < 0 by linarith) h0 h1
  refine lt_of_eq_of_lt ?_ h
  simp only [radialVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem radialVec_ne_zero (p : Space) : radialVec p ≠ 0 := by
  rcases le_total (-(19 / 20)) ((p.1 : EuclideanSpace ℝ (Fin 3)) 1) with h | h
  · rw [radialVec_of_ge h, ← norm_pos_iff, norm_combing]
    exact one_pos
  · intro h0
    have := radialVec_one_neg h
    rw [h0] at this
    exact lt_irrefl _ this

/-- The new combing is a unit vector. -/
theorem norm_radial (p : Space) : ‖radial p‖ = 1 := norm_smul_inv_norm (radialVec_ne_zero p)

/-- Far from the fibre the combing is the old one. -/
theorem radial_of_ge (hp : -(19 / 20) ≤ (p.1 : EuclideanSpace ℝ (Fin 3)) 1) :
    radial p = combing p := by
  rw [radial, radialVec_of_ge hp, norm_combing, inv_one, one_smul]

/-- Near the fibre the combing has the radial direction. -/
theorem radial_of_le (hp : (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ≤ -(24 / 25)) :
    radial p = p.1 := by
  rw [radial, radialVec, cap_of_le (by norm_num) hp, sub_self, zero_smul, one_smul, zero_add,
    mem_sphere_zero_iff_norm.1 p.1.2, inv_one, one_smul]

/-- Where the combing is changed its second coordinate is negative. -/
theorem radial_one_neg (hp : (p.1 : EuclideanSpace ℝ (Fin 3)) 1 ≤ -(19 / 20)) : radial p 1 < 0 :=
  mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 (radialVec_ne_zero p))) (radialVec_one_neg hp)

/-- The new combing does not take the value `(0, 1, 0)`. -/
theorem radial_one_lt (p : Space) : radial p 1 < 1 := by
  rcases le_total (-(19 / 20)) ((p.1 : EuclideanSpace ℝ (Fin 3)) 1) with h | h
  · rw [radial_of_ge h]
    exact combing_one_lt p
  · linarith [radial_one_neg h]

/-- The new combing is continuous. -/
theorem continuous_radial : Continuous radial := by
  have h1 : Continuous fun p : Space => (p.1 : EuclideanSpace ℝ (Fin 3)) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : Space =>
      cap (19 / 20) (24 / 25) ((p.1 : EuclideanSpace ℝ (Fin 3)) 1) :=
    (continuous_cap _ _).comp ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp h1)
  have h3 : Continuous radialVec :=
    ((continuous_const.sub h2).smul continuous_combing).add (h2.smul h1)
  exact (h3.norm.inv₀ fun p => norm_ne_zero_iff.2 (radialVec_ne_zero p)).smul h3

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
