/-
Levels of the commuting class of a parabolic element of the plane.
-/
import Canon.Lemmas.Kleinian.Gluing.Cusp
import Canon.Lemmas.Kleinian.Gluing.Short.Generators

/-!
# Levels of a class of commuting parabolic elements

An element without fixed points whose displacement has infimum zero is parabolic.  The elements
commuting with it are translations in the coordinates in which it is one, so the points that all
of them move at least `δ` and one of them exactly `δ` form a horocycle or are none.

## Main results

* `Kleinian.Gluing.sqrt_le_sinh_half_dist`: a hyperbolic element moves every point.
* `Kleinian.Gluing.isPreconnected_levelSet`: such a level is connected.
-/

open Matrix UpperHalfPlane Set
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- The least displacement of an element with positive discriminant is positive. -/
theorem sqrt_le_sinh_half_dist (A : SL(2, ℝ)) (z : ℍ) :
    √((A 0 0 + A 1 1) ^ 2 - 4) / 4 ≤ Real.sinh (dist z (A • z) / 2) := by
  rcases le_or_gt ((A 0 0 + A 1 1) ^ 2 - 4) 0 with hD | hD
  · rw [Real.sqrt_eq_zero_of_nonpos hD, zero_div]
    exact Real.sinh_nonneg_iff.2 (by positivity)
  have hy := z.im_pos
  set e := √((A 0 0 + A 1 1) ^ 2 - 4) / 2 with he
  have he0 : 0 < e := by positivity
  have hee : e ^ 2 = ((A 0 0 + A 1 1) ^ 2 - 4) / 4 := by
    rw [he, div_pow, Real.sq_sqrt hD.le]; norm_num
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have h := A.det_coe; rwa [det_fin_two] at h
  have hgoal : e * z.im ≤ ‖fixQuadratic A z‖ := by
    rcases eq_or_ne (A 1 0) 0 with hc | hc
    · have h2 : |A 1 1 - A 0 0| * z.im ≤ ‖fixQuadratic A z‖ := by
        have h := Complex.abs_im_le_norm (fixQuadratic A z)
        simpa [fixQuadratic, hc, abs_mul, abs_of_pos hy] using h
      refine le_trans ?_ h2
      gcongr
      rw [← abs_of_pos he0]
      refine sq_le_sq.1 ?_
      rw [hee]
      rw [hc, mul_zero, sub_zero] at hdet
      nlinarith
    set w : ℂ := (A 1 0 : ℂ) * z + ((A 1 1 - A 0 0) / 2 : ℝ)
    have hw : (A 1 0 : ℂ) * fixQuadratic A z = (w - e) * (w + e) := by
      have heC : (e : ℂ) ^ 2 = (((A 0 0 : ℂ) + A 1 1) ^ 2 - 4) / 4 := by exact_mod_cast hee
      have hdetC : (A 0 0 : ℂ) * A 1 1 - A 0 1 * A 1 0 = 1 := by exact_mod_cast hdet
      simp only [w, fixQuadratic]
      push_cast
      linear_combination heC + hdetC
    have hc0 : 0 < |A 1 0| := abs_pos.2 hc
    have h2 : |A 1 0| * ‖fixQuadratic A z‖ = ‖w - e‖ * ‖w + e‖ := by
      rw [← norm_mul, ← hw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hi1 : |A 1 0| * z.im ≤ ‖w - e‖ := by
      have h := Complex.abs_im_le_norm (w - e)
      simpa [w, abs_mul, abs_of_pos hy] using h
    have hi2 : |A 1 0| * z.im ≤ ‖w + e‖ := by
      have h := Complex.abs_im_le_norm (w + e)
      simpa [w, abs_mul, abs_of_pos hy] using h
    have hr : e ≤ ‖w - e‖ ∨ e ≤ ‖w + e‖ := by
      rcases le_or_gt 0 w.re with h | h
      · exact Or.inr (le_trans (by simp; linarith) (Complex.re_le_norm (w + e)))
      · refine Or.inl (le_trans ?_ (Complex.abs_re_le_norm (w - e)))
        rw [Complex.sub_re, Complex.ofReal_re, abs_of_neg (by linarith)]
        linarith
    refine le_of_mul_le_mul_left ?_ hc0
    rw [h2]
    rcases hr with h | h
    · calc |A 1 0| * (e * z.im) = e * (|A 1 0| * z.im) := by ring
        _ ≤ ‖w - e‖ * ‖w + e‖ := mul_le_mul h hi2 (by positivity) (norm_nonneg _)
    · calc |A 1 0| * (e * z.im) = (|A 1 0| * z.im) * e := by ring
        _ ≤ ‖w - e‖ * ‖w + e‖ := mul_le_mul hi1 h he0.le (norm_nonneg _)
  rw [sinh_half_dist_smul_eq, le_div_iff₀ (by positivity)]
  calc √((A 0 0 + A 1 1) ^ 2 - 4) / 4 * (2 * z.im) = e * z.im := by rw [he]; ring
    _ ≤ _ := hgoal

variable {G : Type*} [Group G] [MulAction G ℍ]

/-- An element without fixed points of arbitrarily small displacement is parabolic. -/
theorem trace_sq_eq_four {g : G} {A : SL(2, ℝ)} (hA : ∀ τ : ℍ, g • τ = A • τ)
    (hfix : ∀ τ : ℍ, g • τ ≠ τ) (hinf : ∀ c > 0, ∃ τ : ℍ, dist τ (g • τ) < c) :
    (A 0 0 + A 1 1) ^ 2 = 4 := by
  rcases lt_trichotomy ((A 0 0 + A 1 1) ^ 2) 4 with h | h | h
  · have hell : (A : GL (Fin 2) ℝ).IsElliptic := by
      show ((A : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).discr < 0
      rw [discr_coe]; linarith
    obtain ⟨τ, hτ, -⟩ := (existsUnique_smul_eq_self_iff A).2 hell
    exact absurd ((hA τ).trans hτ) (hfix τ)
  · exact h
  · obtain ⟨τ, hτ⟩ := hinf (2 * Real.arsinh (√((A 0 0 + A 1 1) ^ 2 - 4) / 4))
      (mul_pos two_pos (Real.arsinh_pos_iff.2 (div_pos (Real.sqrt_pos.2 (by linarith))
        four_pos)))
    have h1 := (sqrt_le_sinh_half_dist A τ).trans_lt (Real.sinh_lt_sinh.2
      (show dist τ (A • τ) / 2 < Real.arsinh (√((A 0 0 + A 1 1) ^ 2 - 4) / 4) by
        rw [← hA]; linarith))
    rw [Real.sinh_arsinh] at h1
    exact absurd h1 (lt_irrefl _)

/-- A map commuting with a translation is a translation. -/
theorem eq_zero_and_eq_of_commute {B N : SL(2, ℝ)} (hN : N 1 0 = 0) (hNe : N 0 0 = N 1 1)
    (hb : N 0 1 ≠ 0) (ha : N 0 0 ≠ 0) (h : ∀ w : ℍ, B • N • w = N • B • w) :
    B 1 0 = 0 ∧ B 0 0 = B 1 1 := by
  have key : ∀ w : ℍ, (N * B) • w = (B * N) • w := fun w => by
    rw [mul_smul, mul_smul, h]
  -- the two products differ by an element fixing every point, so by a sign
  have hone : ∀ w : ℍ, ((B * N)⁻¹ * (N * B)) • w = w := fun w => by
    rw [mul_smul, key, inv_smul_smul]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, (N * B).val = σ • (B * N).val := by
    set P := (B * N)⁻¹ * (N * B) with hP
    have hq : ∀ w : ℍ, fixQuadratic P w = 0 := fun w =>
      (smul_eq_self_iff_fixQuadratic P w).1 (hone w)
    have h1 := hq UpperHalfPlane.I
    have h2 := hq ⟨⟨1, 1⟩, one_pos⟩
    simp [fixQuadratic, Complex.ext_iff] at h1 h2
    obtain ⟨h1r, h1i⟩ := h1
    obtain ⟨h2r, h2i⟩ := h2
    have hc : P 1 0 = 0 := by linarith
    have hbP : P 0 1 = 0 := by linarith
    have had : P 0 0 = P 1 1 := by linarith
    refine ⟨P 0 0, ?_⟩
    have he : N * B = B * N * P := by rw [hP, mul_inv_cancel_left]
    rw [he, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hbP, ← had, mul_comm]
  have e10 := congrFun (congrFun hσ 1) 0
  have e00 := congrFun (congrFun hσ 0) 0
  have e01 := congrFun (congrFun hσ 0) 1
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, smul_eq_mul, hN, ← hNe, zero_mul, zero_add, mul_zero, add_zero]
    at e10 e00 e01
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    have h := B.det_coe; rwa [det_fin_two] at h
  have hc : B 1 0 = 0 := by
    by_contra hc
    have hσ1 : σ = 1 := by
      have : σ * (B 1 0 * N 0 0) = 1 * (B 1 0 * N 0 0) := by linarith
      exact mul_right_cancel₀ (mul_ne_zero hc ha) this
    rw [hσ1, one_mul] at e00
    have : N 0 1 * B 1 0 = 0 := by linarith
    exact hc ((mul_eq_zero.1 this).resolve_left hb)
  refine ⟨hc, ?_⟩
  rw [hc, mul_zero, sub_zero] at hdet
  have hB0 : B 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  rw [hc, mul_zero, add_zero] at e00
  have hσ1 : σ = 1 := by
    have : σ * (B 0 0 * N 0 0) = 1 * (B 0 0 * N 0 0) := by linarith
    exact mul_right_cancel₀ (mul_ne_zero hB0 ha) this
  rw [hσ1, one_mul] at e01
  have : N 0 1 * B 0 0 = N 0 1 * B 1 1 := by linarith
  exact mul_left_cancel₀ hb this

/-- **The levels of a class of commuting parabolic elements are connected.** -/
theorem isPreconnected_levelSet (hG : ∀ h : G, ∃ A : SL(2, ℝ), ∀ τ : ℍ, h • τ = A • τ)
    {g : G} (hfix : ∀ τ : ℍ, g • τ ≠ τ) (hinf : ∀ c > 0, ∃ τ : ℍ, dist τ (g • τ) < c)
    {δ : ℝ} (hδ : 0 < δ) : IsPreconnected (levelSet δ g : Set ℍ) := by
  set S : Set ℍ := levelSet δ g
  rcases S.eq_empty_or_nonempty with hS | ⟨τ₀, hτ₀⟩
  · rw [hS]; exact isPreconnected_empty
  choose A hA using hG
  have ht := trace_sq_eq_four (hA g) hfix hinf
  obtain ⟨M, hM⟩ := exists_conj_apply_one_zero_eq_zero ht
  set N := M⁻¹ * A g * M with hN
  have hNt : (N 0 0 + N 1 1) ^ 2 = 4 := by
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have h := M.det_coe; rwa [det_fin_two] at h
    have e : N 0 0 + N 1 1 = A g 0 0 + A g 1 1 := by
      simp only [hN, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one]
      linear_combination (A g 0 0 + A g 1 1) * hd
    rw [e]; exact ht
  have hNn : ∀ w : ℍ, N • w ≠ w := fun w h => hfix (M • w) (by
    rw [hA]; rwa [hN, mul_smul, mul_smul, inv_smul_eq_iff] at h)
  obtain ⟨hNe, hNa⟩ := apply_eq_of_trace_sq hM hNt
  have hb : N 0 1 ≠ 0 := apply_zero_one_ne_zero hM hNt
    (fun h => hNn UpperHalfPlane.I (by rw [h, one_smul]))
    (fun h => hNn UpperHalfPlane.I (by rw [h, sl_neg_smul, one_smul]))
  have ha : N 0 0 ≠ 0 := fun h => by simp [h] at hNa
  -- the commuting elements translate in the coordinates `M`
  have hcomm : ∀ h : G, Commute h g → ∃ b : ℝ, ∀ w : ℍ,
      Real.sinh (dist (M • w) (h • M • w) / 2) = b / (2 * w.im) := by
    intro h hh
    set B := M⁻¹ * A h * M with hB
    obtain ⟨hc, he⟩ := eq_zero_and_eq_of_commute (B := B) hM hNe hb ha fun w => by
      have e := congrArg (fun k : G => k • M • w) hh.eq
      rw [mul_smul, mul_smul] at e
      simp only [hA] at e
      simp only [hB, hN, mul_smul, smul_inv_smul, e]
    refine ⟨|B 0 1|, fun w => ?_⟩
    rw [hA, show A h • M • w = M • B • w by rw [hB, mul_smul, mul_smul, smul_inv_smul], dist_smul]
    exact sinh_half_dist_smul_of_eq_zero hc he w
  choose b hb' using hcomm
  set s := Real.sinh (δ / 2)
  -- membership depends on the height only
  have hle : ∀ (h : G) (hh : Commute h g) (w : ℍ),
      (δ ≤ dist (M • w) (h • M • w) ↔ s ≤ b h hh / (2 * w.im)) ∧
        (dist (M • w) (h • M • w) = δ ↔ b h hh / (2 * w.im) = s) := fun h hh w => by
    rw [← hb' h hh w]
    refine ⟨?_, fun e => by rw [e], fun e => by linarith [Real.sinh_injective e]⟩
    rw [Real.sinh_le_sinh]
    constructor <;> intro e <;> linarith
  set w₀ := M⁻¹ • τ₀ with hw₀
  have hM0 : M • w₀ = τ₀ := smul_inv_smul M τ₀
  obtain ⟨hall, h₀, h₀g, h₀d⟩ := hτ₀
  have hne : ∀ (h : G) (τ : ℍ), dist τ (h • τ) = δ → h ≠ 1 := fun h τ hd he => by
    rw [he, one_smul, dist_self] at hd; linarith
  have h₀1 := hne h₀ τ₀ h₀d
  have hs : 0 < s := Real.sinh_pos_iff.2 (by linarith)
  have hY := w₀.im_pos
  have hline : S = (fun x : ℝ => M • (⟨⟨x, w₀.im⟩, hY⟩ : ℍ)) '' univ := by
    ext τ
    constructor
    · rintro ⟨hall', h, hg, hd⟩
      have h1 := hne h τ hd
      refine ⟨(M⁻¹ • τ).re, mem_univ _, ?_⟩
      set w := M⁻¹ • τ
      have hM' : M • w = τ := smul_inv_smul M τ
      suffices him : w₀.im = w.im by
        rw [← hM']
        exact congrArg (M • ·) (UpperHalfPlane.ext (Complex.ext rfl him))
      rw [← hM', (hle h hg w).2, div_eq_iff (by have := w.im_pos; positivity)] at hd
      rw [← hM0, (hle h₀ h₀g w₀).2, div_eq_iff (by positivity)] at h₀d
      have h2 := hall h h1 hg
      have h3 := hall' h₀ h₀1 h₀g
      rw [← hM0, (hle h hg w₀).1, le_div_iff₀ (by positivity)] at h2
      rw [← hM', (hle h₀ h₀g w).1, le_div_iff₀ (by have := w.im_pos; positivity)] at h3
      nlinarith
    · rintro ⟨x, -, rfl⟩
      refine ⟨fun h h1 hg => ?_, h₀, h₀g, ?_⟩
      · rw [(hle h hg _).1]
        have h2 := hall h h1 hg
        rw [← hM0, (hle h hg w₀).1] at h2
        exact h2
      · rw [(hle h₀ h₀g _).2]
        rw [← hM0, (hle h₀ h₀g w₀).2] at h₀d
        exact h₀d
  rw [hline]
  refine isPreconnected_univ.image _ (Continuous.continuousOn ?_)
  refine (continuous_const_smul M).comp ?_
  exact continuous_induced_rng.2
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))

end Kleinian.Gluing

end
