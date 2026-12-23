/-
The disc bounded by two arcs as the image of the round disc.
-/
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.Ladder

/-!
# A disc between two arcs

Two arcs with just their ends in common bound a cell, and the cell is the image of the round disc
by an injective map that carries the open upper half circle onto the inner points of the first arc
and the open lower half circle onto those of the second.

## Main results

* `Jordan.exists_disc_of_arcs`
-/

open Set Function Metric Complex
open scoped Real

namespace Jordan

/-- A half circle, by angles. -/
private theorem isArc_halfCircle {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    IsArc {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ ε * z.im} 1 (-1) := by
  have hpt : ∀ t : ℝ, (exp ((ε * (π * t) : ℝ) * I)).re = Real.cos (π * t) ∧
      (exp ((ε * (π * t) : ℝ) * I)).im = ε * Real.sin (π * t) := fun t => by
    rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    rcases hε with rfl | rfl <;> simp
  refine ⟨fun t => exp ((ε * (π * t) : ℝ) * I), by fun_prop, fun s hs t ht h => ?_, ?_,
    by simp, ?_⟩
  · have h' := congrArg re h
    simp only [(hpt _).1] at h'
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
      ⟨mul_nonneg Real.pi_pos.le hs.1, mul_le_of_le_one_right Real.pi_pos.le hs.2⟩
      ⟨mul_nonneg Real.pi_pos.le ht.1, mul_le_of_le_one_right Real.pi_pos.le ht.2⟩ h')
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨norm_exp_ofReal_mul_I _, ?_⟩
      rw [(hpt t).2, ← mul_assoc]
      rcases hε with rfl | rfl <;> simpa using Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le ht.1) (mul_le_of_le_one_right Real.pi_pos.le ht.2)
    · rintro ⟨hz, him⟩
      have hre := abs_le.1 ((abs_re_le_norm z).trans hz.le)
      refine ⟨Real.arccos z.re / π, ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, Complex.ext ?_ ?_⟩
      · rw [(hpt _).1, mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hre.1 hre.2]
      · rw [(hpt _).2, mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos]
        have hn : z.re * z.re + z.im * z.im = 1 := by
          have := Complex.sq_norm z
          rw [hz, normSq_apply] at this
          linarith
        rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
        rcases hε with rfl | rfl
        · rw [abs_of_nonneg (by linarith), one_mul]
        · rw [abs_of_nonpos (by linarith)]
          ring
  · refine Complex.ext ?_ ?_
    · rw [(hpt 1).1]
      simp
    · rw [(hpt 1).2]
      simp

/-- **The disc between two arcs.** -/
theorem exists_disc_of_arcs {P Q : Set ℂ} {a b : ℂ} (hP : IsArc P a b) (hQ : IsArc Q a b)
    (hPQ : P ∩ Q = {a, b}) :
    ∃ H : ℂ → ℂ, ContinuousOn H (closedBall 0 1) ∧ InjOn H (closedBall 0 1) ∧
      MapsTo H (closedBall 0 1) (cell (P ∪ Q)) ∧ MapsTo H (ball 0 1) (inside (P ∪ Q)) ∧
      (∀ z, ‖z‖ = 1 → 0 ≤ z.im → H z ∈ P) ∧ (∀ z, ‖z‖ = 1 → z.im ≤ 0 → H z ∈ Q) ∧
      ∀ z, ‖z‖ = 1 → z.im ≠ 0 → H z ∉ ({a, b} : Set ℂ) := by
  set U := {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ (1 : ℝ) * z.im}
  set V := {z : ℂ | ‖z‖ = 1 ∧ 0 ≤ (-1 : ℝ) * z.im}
  have hU : IsArc U 1 (-1) := isArc_halfCircle (Or.inl rfl)
  have hV : IsArc V 1 (-1) := isArc_halfCircle (Or.inr rfl)
  have hreal : ∀ z : ℂ, ‖z‖ = 1 → z.im = 0 → z = 1 ∨ z = -1 := fun z hz h0 => by
    have h1 : z.re * z.re = 1 := by
      have := Complex.sq_norm z
      rw [hz, normSq_apply, h0] at this
      linarith
    exact (mul_self_eq_one_iff.1 h1).imp (fun e => Complex.ext (by simp [e]) (by simp [h0]))
      fun e => Complex.ext (by simp [e]) (by simp [h0])
  have hUV : U ∩ V = {1, -1} := by
    ext z
    constructor
    · rintro ⟨⟨hz, h1⟩, -, h2⟩
      exact hreal z hz (by linarith)
    · rintro (rfl | rfl) <;> simp [U, V]
  have hsphere : U ∪ V = sphere 0 1 := by
    ext z
    constructor
    · rintro (h | h) <;> exact mem_sphere_zero_iff_norm.2 h.1
    · intro hz
      rcases le_total 0 z.im with h | h
      · exact Or.inl ⟨mem_sphere_zero_iff_norm.1 hz, by linarith⟩
      · exact Or.inr ⟨mem_sphere_zero_iff_norm.1 hz, by linarith⟩
  obtain ⟨h₀, hc, hi, himg, ha, hb⟩ := hU.exists_map hP
  obtain ⟨H, hHc, hHi, hHimg, hHU, hHV, -⟩ := exists_homeomorph_cell_of_crosscuts_of_arc
    (ι := Empty) ∅ hU hV hUV hP hQ hPQ hc hi himg ha hb Empty.elim Empty.elim Empty.elim
    Empty.elim Empty.elim (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have hcell : cell (U ∪ V) = closedBall 0 1 := by
    rw [hsphere, cell, inside_sphere one_pos, ball_union_sphere]
  rw [hcell] at hHc hHi hHimg
  have hup : ∀ z, ‖z‖ = 1 → 0 ≤ z.im → H z ∈ P := fun z hz h => by
    rw [hHU (show z ∈ U from ⟨hz, by linarith⟩), ← himg]
    exact mem_image_of_mem _ ⟨hz, by linarith⟩
  refine ⟨H, hHc, hHi, fun z hz => hHimg ▸ mem_image_of_mem H hz, fun z hz => ?_, hup,
    fun z hz h => hHV ▸ mem_image_of_mem H (show z ∈ V from ⟨hz, by linarith⟩),
    fun z hz h0 hab => ?_⟩
  · refine (hHimg.le (mem_image_of_mem H (ball_subset_closedBall hz))).resolve_right fun hJ => ?_
    obtain ⟨w, hw, hwz⟩ : H z ∈ H '' (U ∪ V) := by
      rwa [image_union, hHU.image_eq, himg, hHV]
    have hw' : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 (hsphere.le hw)
    rw [hHi (mem_closedBall_zero_iff.2 hw'.le) (ball_subset_closedBall hz) hwz] at hw'
    exact (mem_ball_zero_iff.1 hz).ne hw'
  · have hend : ∀ w, ‖w‖ = 1 → w.im = 0 → H z = H w → False := fun w hw hw0 e => h0 <| by
      rw [hHi (mem_closedBall_zero_iff.2 hz.le) (mem_closedBall_zero_iff.2 hw.le) e, hw0]
    rcases hab with e | e
    · exact hend 1 (by simp) (by simp) (e.trans ((hHU hU.left_mem).trans ha).symm)
    · exact hend (-1) (by simp) (by simp) (e.trans ((hHU hU.right_mem).trans hb).symm)

end Jordan
