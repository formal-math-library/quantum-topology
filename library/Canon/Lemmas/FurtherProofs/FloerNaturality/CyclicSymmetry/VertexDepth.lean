/-
The ends of the triangle under the automorphism that permutes its vertices.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Family
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnModel
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationFamily

/-!
# The ends of the triangle under its automorphism

Each vertex of the triangle is turned to `-i` by a factor, and in the half plane it is then the
point at infinity.  The automorphism that permutes the vertices is there a dilation followed by a
translation.  So it carries the end at a vertex almost to that at the next one, and the coordinate
of the strip to a moved one.

## Main definitions

* `FurtherProofs.FloerNaturality.vertexTurn`: the factors.
* `FurtherProofs.FloerNaturality.vertexMove`: the translations.
* `FurtherProofs.FloerNaturality.vertexDepth`: how far a point lies in the end at a vertex.

## Main results

* `FurtherProofs.FloerNaturality.halfPlanePoint_vertexTurn_vertexShiftFun`: the automorphism in
  the half plane.
* `FurtherProofs.FloerNaturality.eq_of_lt_vertexDepth`: the ends are apart.
* `FurtherProofs.FloerNaturality.lt_vertexDepth_vertexShiftFun`: an end is carried to the next.
* `FurtherProofs.FloerNaturality.vertexCoordinate_vertexShiftFun`: the coordinate.
-/

open Complex Filter Set FloerAnalysis HeegaardFloer
open FloerAnalysis.StripDisc (halfPlanePoint_ne_zero)
open scoped Topology Real ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The factor that turns to `-i` the vertex of index `k` among `-i`, `-1`, `i`. -/
def vertexTurn : Fin 3 → ℂ := ![1, I, -1]

/-- The translation in the half plane at the vertex of index `k` by which the automorphism of the
triangle differs there from a dilation. -/
def vertexMove : Fin 3 → ℝ := ![-(1 / 2), -1, 1]

/-- How far the point `z` lies in the end at the vertex of index `k`. -/
def vertexDepth (k : Fin 3) (z : ℂ) : ℝ := -stripTime (vertexTurn k * z)

variable {k : Fin 3} {z : ℂ} {T : ℝ}

theorem norm_vertexTurn (k : Fin 3) : ‖vertexTurn k‖ = 1 := by
  fin_cases k <;> simp [vertexTurn]

theorem abs_vertexMove_le (k : Fin 3) : |vertexMove k| ≤ 1 := by
  fin_cases k <;> norm_num [vertexMove]

/-- A point of the triangle without vertices is turned to one of the disc without `-i`. -/
theorem vertexTurn_mul (k : Fin 3) (hz : z ∈ puncturedTriangle) :
    ‖vertexTurn k * z‖ ≤ 1 ∧ vertexTurn k * z ≠ -I := by
  refine ⟨by simpa [norm_vertexTurn] using hz.1, fun h => hz.2 ?_⟩
  fin_cases k <;> simp only [vertexTurn, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  · exact Or.inl (by simpa using h)
  · exact Or.inr (Or.inl (by linear_combination (-I) * h + (z + 1) * I_mul_I))
  · exact Or.inr (Or.inr (mem_singleton_iff.2 (by linear_combination -h)))

/-- **The automorphism in the half plane.**  With the vertices turned to `-i` it is a dilation
followed by a translation. -/
theorem halfPlanePoint_vertexTurn_vertexShiftFun (k : Fin 3) (hz : z ∈ puncturedTriangle) :
    ∃ c : ℝ, 1 / 2 ≤ c ∧
      halfPlanePoint (vertexTurn (k - 1) * vertexShiftFun z) + vertexMove (k - 1) =
        c * halfPlanePoint (vertexTurn k * z) := by
  have hn := mem_closedBall_zero_iff.1 hz.1
  have h₁ : z ≠ -I := fun h => hz.2 (Or.inl h)
  have h₂ : z ≠ -1 := fun h => hz.2 (Or.inr (Or.inl h))
  have h₃ : z ≠ I := fun h => hz.2 (Or.inr (Or.inr h))
  obtain ⟨hρ₁, hρ⟩ := halfPlanePoint_vertexShiftFun hn h₁ h₂
  have hz' := vertexShiftFun_mem_puncturedTriangle hz
  have hρ₂ : vertexShiftFun z ≠ -1 := fun h => hz'.2 (Or.inr (Or.inl h))
  have hρ₃ : vertexShiftFun z ≠ I := fun h => hz'.2 (Or.inr (Or.inr h))
  have h0 : halfPlanePoint z ≠ 0 := halfPlanePoint_ne_zero h₃ h₁
  have h1 : 1 - halfPlanePoint z ≠ 0 := fun h => by
    have := halfPlanePoint_ne_zero hρ₃ hρ₁
    rw [hρ, h] at this
    simp at this
  fin_cases k
  · refine ⟨1, by norm_num, ?_⟩
    show halfPlanePoint (-1 * vertexShiftFun z) + ((1 : ℝ) : ℂ) = (1 : ℝ) * halfPlanePoint (1 * z)
    rw [neg_one_mul, halfPlanePoint_neg hρ₁ hρ₃, hρ, one_mul]
    push_cast
    field_simp
    ring
  · refine ⟨1 / 2, le_rfl, ?_⟩
    show halfPlanePoint (1 * vertexShiftFun z) + ((-(1 / 2) : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) * halfPlanePoint (I * z)
    rw [one_mul, (halfPlanePoint_I_mul h₁ h₂).2, hρ]
    push_cast
    field_simp
    ring
  · refine ⟨2, by norm_num, ?_⟩
    show halfPlanePoint (I * vertexShiftFun z) + ((-1 : ℝ) : ℂ) =
      ((2 : ℝ) : ℂ) * halfPlanePoint (-1 * z)
    rw [neg_one_mul, (halfPlanePoint_I_mul hρ₁ hρ₂).2, hρ, halfPlanePoint_neg h₁ h₃]
    have h2 : 1 - 1 / (1 - halfPlanePoint z) ≠ 0 := by
      rw [one_sub_div h1]
      exact div_ne_zero (by simpa using h0) h1
    push_cast
    rw [div_add' _ _ _ h2, div_eq_iff h2]
    field_simp
    ring

/-- The depth is the logarithm of the modulus in the half plane. -/
theorem norm_halfPlanePoint_vertexTurn (h : 0 < vertexDepth k z) :
    ‖halfPlanePoint (vertexTurn k * z)‖ = Real.exp (π * vertexDepth k z) := by
  have he : π * vertexDepth k z = Real.log ‖halfPlanePoint (vertexTurn k * z)‖ := by
    rw [vertexDepth, stripTime, halfPlanePoint]
    field_simp
  rw [he, Real.exp_log]
  refine (norm_nonneg _).lt_of_ne' fun h0 => ?_
  rw [h0, Real.log_zero] at he
  exact (mul_pos Real.pi_pos h).ne' he

/-- The depth of a point of the strip. -/
theorem vertexDepth_inv_mul_stripMap (k : Fin 3) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    vertexDepth k ((vertexTurn k)⁻¹ * stripMap w) = -w.im := by
  have h0 : vertexTurn k ≠ 0 := norm_pos_iff.1 (by rw [norm_vertexTurn]; exact one_pos)
  have h := halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2)
  rw [vertexDepth, mul_inv_cancel_left₀ h0, stripTime, ← halfPlanePoint, h, Complex.norm_exp,
    Real.log_exp]
  have : (π * I * w).re = -(π * w.im) := by simp
  rw [this]
  field_simp

/-- The vertices themselves have no depth. -/
theorem vertexDepth_eq_zero (k : Fin 3) (hz : z ∈ ({-I, -1, I} : Set ℂ)) :
    vertexDepth k z = 0 := by
  have h1 : ‖(1 : ℂ) + I‖ = ‖(1 : ℂ) - I‖ := by
    rw [← Complex.norm_conj (1 + I)]
    simp [sub_eq_add_neg]
  have h2 : ‖(1 : ℂ) - I‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by simpa using congrArg Complex.re h
  rcases hz with rfl | rfl | rfl <;> fin_cases k <;>
    simp [vertexDepth, vertexTurn, stripTime, h1, h2, ← sub_eq_add_neg]

/-- A point lies in the end at the vertex of index `k` when its depth there is large. -/
theorem lt_vertexDepth_iff (hz : z ∈ puncturedTriangle) (hT : 0 ≤ T) :
    T < vertexDepth k z ↔ vertexTurn k * z ∈ incomingEnd T := by
  have h₁ := (vertexTurn_mul k hz).2
  by_cases h₂ : vertexTurn k * z = I
  · rw [vertexDepth, h₂]
    constructor <;> intro h
    · simp [stripTime] at h
      linarith
    · simp [incomingEnd] at h
      exact absurd h (not_lt.2 (by positivity))
  · rw [mem_incomingEnd_iff h₁ h₂, vertexDepth, lt_neg]

/-- An end is open in the triangle. -/
theorem eventually_lt_vertexDepth (hz : z ∈ puncturedTriangle) (hT : 0 ≤ T)
    (h : T < vertexDepth k z) : ∀ᶠ z' in 𝓝[puncturedTriangle] z, T < vertexDepth k z' := by
  have h1 : Real.exp (π * T) * ‖1 - I * (vertexTurn k * z)‖ < ‖1 + I * (vertexTurn k * z)‖ :=
    (lt_vertexDepth_iff hz hT).1 h
  have h2 : ∀ᶠ z' in 𝓝[puncturedTriangle] z,
      Real.exp (π * T) * ‖1 - I * (vertexTurn k * z')‖ < ‖1 + I * (vertexTurn k * z')‖ :=
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h1).filter_mono nhdsWithin_le_nhds
  filter_upwards [h2, self_mem_nhdsWithin] with z' h h' using (lt_vertexDepth_iff h' hT).2 h

/-- Near a point of small depth the depth stays below any larger bound. -/
theorem eventually_vertexDepth_le {R : ℝ} (hz : z ∈ puncturedTriangle) (hR : 0 ≤ R) (hRT : R < T)
    (h : vertexDepth k z ≤ R) : ∀ᶠ z' in 𝓝[puncturedTriangle] z, vertexDepth k z' ≤ T := by
  have h1 : ‖1 + I * (vertexTurn k * z)‖ ≤ Real.exp (π * R) * ‖1 - I * (vertexTurn k * z)‖ :=
    not_lt.1 fun h' => h.not_gt ((lt_vertexDepth_iff hz hR).2 h')
  have h2 : 0 < ‖1 - I * (vertexTurn k * z)‖ :=
    norm_pos_iff.2 (one_sub_I_mul_ne_zero (vertexTurn_mul k hz).2)
  have h3 : ‖1 + I * (vertexTurn k * z)‖ < Real.exp (π * T) * ‖1 - I * (vertexTurn k * z)‖ :=
    h1.trans_lt (by gcongr)
  have h4 : ∀ᶠ z' in 𝓝[puncturedTriangle] z,
      ‖1 + I * (vertexTurn k * z')‖ < Real.exp (π * T) * ‖1 - I * (vertexTurn k * z')‖ :=
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) h3).filter_mono nhdsWithin_le_nhds
  filter_upwards [h4, self_mem_nhdsWithin] with z' h h'
  exact not_lt.1 fun hlt => h.not_gt ((lt_vertexDepth_iff h' (hR.trans hRT.le)).1 hlt)

/-- **The ends are apart.** -/
theorem eq_of_lt_vertexDepth (hz : z ∈ puncturedTriangle) (hT : 1 ≤ T) {k' : Fin 3}
    (h : T < vertexDepth k z) (h' : T < vertexDepth k' z) : k = k' := by
  have key : ∀ k, T < vertexDepth k z → ‖z - ![-I, -1, I] k‖ ≤ 1 / 7 := fun k h => by
    have h1 := norm_add_I_le_of_mem_end hT ((lt_vertexDepth_iff hz (by linarith)).1 h)
    have h2 : vertexTurn k * z + I = vertexTurn k * (z - ![-I, -1, I] k) := by
      fin_cases k
      · simp [vertexTurn]
      · simp [vertexTurn, mul_add]
      · simp only [vertexTurn, Fin.reduceFinMk, Matrix.cons_val]
        ring
    rwa [h2, norm_mul, norm_vertexTurn, one_mul] at h1
  have hd : ∀ k k' : Fin 3, k ≠ k' →
      1 ≤ ‖(![-I, -1, I] : Fin 3 → ℂ) k - (![-I, -1, I] : Fin 3 → ℂ) k'‖ := fun k k' hne => by
    have hre : ∀ w : ℂ, 1 ≤ |w.re| → 1 ≤ ‖w‖ := fun w h => h.trans (abs_re_le_norm w)
    have him : ∀ w : ℂ, 1 ≤ |w.im| → 1 ≤ ‖w‖ := fun w h => h.trans (abs_im_le_norm w)
    fin_cases k <;> fin_cases k' <;> first | exact absurd rfl hne | skip
    · exact hre _ (by norm_num)
    · exact him _ (by norm_num)
    · exact hre _ (by norm_num)
    · exact hre _ (by norm_num)
    · exact him _ (by norm_num)
    · exact hre _ (by norm_num)
  by_contra hne
  have := norm_sub_le_norm_sub_add_norm_sub ((![-I, -1, I] : Fin 3 → ℂ) k) z
    ((![-I, -1, I] : Fin 3 → ℂ) k')
  rw [norm_sub_rev _ z] at this
  linarith [key k h, key k' h', hd k k' hne]

/-- **An end is carried to the next one.** -/
theorem lt_vertexDepth_vertexShiftFun (hz : z ∈ puncturedTriangle) (hT : 0 ≤ T)
    (h : T + 1 < vertexDepth k z) : T < vertexDepth (k - 1) (vertexShiftFun z) := by
  obtain ⟨c, hc, he⟩ := halfPlanePoint_vertexTurn_vertexShiftFun k hz
  set w := halfPlanePoint (vertexTurn (k - 1) * vertexShiftFun z) with hw
  have h1 := congrArg norm he
  rw [norm_mul, norm_halfPlanePoint_vertexTurn (by linarith), norm_real,
    Real.norm_of_nonneg (by linarith)] at h1
  have h2 : ‖w + vertexMove (k - 1)‖ ≤ ‖w‖ + 1 := (norm_add_le _ _).trans (by
    gcongr
    rw [norm_real]
    exact abs_vertexMove_le _)
  have h3 : Real.exp (π * T) * Real.exp π < Real.exp (π * vertexDepth k z) := by
    rw [← Real.exp_add]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h4 : (4 : ℝ) ≤ Real.exp π := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
  have h5 : 1 ≤ Real.exp (π * T) := Real.one_le_exp (by positivity)
  have h6 : Real.exp (π * T) < ‖w‖ := by
    have := Real.exp_pos (π * vertexDepth k z)
    nlinarith
  have h7 : vertexDepth (k - 1) (vertexShiftFun z) = Real.log ‖w‖ / π := by
    rw [vertexDepth, stripTime, hw, halfPlanePoint]
    ring
  rw [h7, lt_div_iff₀ Real.pi_pos, Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h6), mul_comm]
  exact h6

/-- **The coordinate** at the next vertex, moved, is that of the point. -/
theorem vertexCoordinate_vertexShiftFun (k : Fin 3) (hz : z ∈ puncturedTriangle) :
    vertexCoordinate (vertexMove (k - 1)) (vertexTurn (k - 1) * vertexShiftFun z) =
      stripCoordinate (vertexTurn k * z) := by
  obtain ⟨c, hc, he⟩ := halfPlanePoint_vertexTurn_vertexShiftFun k hz
  rw [← vertexCoordinate_zero, vertexCoordinate, vertexCoordinate, he, ofReal_zero, add_zero,
    arg_real_mul _ (by linarith)]

end FurtherProofs.FloerNaturality
