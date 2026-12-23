/-
The word length of a geometrically finite group against the displacement of the base point.
-/
import Canon.Lemmas.Hyperbolic.GeodesicLine
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Kleinian.GeometricallyFinite.Walls
import Canon.Lemmas.Kleinian.Jordan.SmallSegments
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Growth of geometrically finite groups

Let a discrete group have every point between two orbit points of the base point near the orbit or
moved little by a parabolic element at one of finitely many bounded parabolic points with
virtually cyclic stabilisers.  Then the word length of an element is at most a multiple of the
exponential of half the distance by which it moves the base point, so its square is at most a
multiple of the sum of the squared entries: cutting a segment near its middle, or at the two ends
of the thin part containing the middle, reduces this to the linear estimate along one horosphere.

## Main results

* `Kleinian.Jordan.eq_of_dist_smul_lt`: two parabolic elements moving one point little have one
  fixed point.
* `Kleinian.Jordan.exists_sq_dist_le_entriesNormSq`: the growth.
-/

open Filter Topology Set Matrix Complex Metric
open Kleinian.Uniformisation Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Jordan

/-- Two points of hyperbolic space are the ends of a geodesic segment. -/
theorem exists_geodesic (p q : UpperHalfSpace) :
    ∃ f : ℝ → UpperHalfSpace, Isometry f ∧ f 0 = p ∧ f (dist p q) = q := by
  obtain ⟨g, ⟨p₀, hp₀, hp⟩, q₀, hq₀, hq⟩ := Geodesic.exists_image_axis_mem_mem p q
  rw [← Geodesic.range_axisPoint] at hp₀ hq₀
  obtain ⟨a, rfl⟩ := hp₀
  obtain ⟨b, rfl⟩ := hq₀
  subst hp hq
  rw [dist_smul, Geodesic.dist_axisPoint]
  rcases le_total a b with h | h
  · refine ⟨fun s => g • Geodesic.axisPoint (a + s), Isometry.of_dist_eq fun s s' => ?_,
      by simp, ?_⟩
    · rw [dist_smul, Geodesic.dist_axisPoint, add_sub_add_left_eq_sub, Real.dist_eq]
    · simp [abs_of_nonpos (sub_nonpos.2 h)]
  · refine ⟨fun s => g • Geodesic.axisPoint (a - s), Isometry.of_dist_eq fun s s' => ?_,
      by simp, ?_⟩
    · rw [dist_smul, Geodesic.dist_axisPoint, sub_sub_sub_cancel_left, abs_sub_comm, Real.dist_eq]
    · simp [abs_of_nonneg (sub_nonneg.2 h)]

/-- The lower left entry in a frame bounds the displacement by a parabolic matrix from below. -/
theorem normSq_mul_sq_le_of_trace {M : SL(2, ℂ)}
    (htr : (M 0 0 + M 1 1) ^ 2 = 4) (q : UpperHalfSpace) :
    normSq (M 1 0) * q.t ^ 2 ≤ 2 * (Real.cosh (dist q (M • q)) - 1) := by
  set F := rescale q.z q.t q.t_pos
  have hF : F • basePoint = q := rescale_smul_basePoint _ _ _
  have e : dist q (M • q) = dist basePoint ((F⁻¹ * M * F) • basePoint) := by
    conv_lhs => rw [← hF]
    rw [mul_smul, mul_smul, ← dist_smul F⁻¹, inv_smul_smul]
  set N := F⁻¹ * M * F
  have hs : (Real.sqrt q.t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 q.t_pos).ne'
  have hs2 : (Real.sqrt q.t : ℂ) * Real.sqrt q.t = q.t := by
    exact_mod_cast Real.mul_self_sqrt q.t_pos.le
  have hFe : F 0 0 = (Real.sqrt q.t : ℂ) ∧ F 0 1 = q.z / Real.sqrt q.t ∧ F 1 0 = 0 ∧
      F 1 1 = (Real.sqrt q.t : ℂ)⁻¹ := ⟨rfl, rfl, rfl, rfl⟩
  have h10 : N 1 0 = M 1 0 * q.t := by
    simp only [N, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, hFe.1, hFe.2.1, hFe.2.2.1, hFe.2.2.2]
    linear_combination M 1 0 * hs2
  have htrN : N 0 0 + N 1 1 = M 0 0 + M 1 1 := by
    simp only [N, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, hFe.1, hFe.2.1, hFe.2.2.1, hFe.2.2.2]
    field_simp
    ring
  have hdiag : 2 ≤ normSq (N 0 0) + normSq (N 1 1) := by
    rw [← htrN] at htr
    have h := congrArg normSq htr
    rw [map_pow] at h
    have h4 : normSq (4 : ℂ) = 16 := by norm_num
    rw [h4] at h
    have h' : normSq (N 0 0 + N 1 1) = 4 := by nlinarith [normSq_nonneg (N 0 0 + N 1 1)]
    simp only [normSq_apply, add_re, add_im] at h' ⊢
    nlinarith [sq_nonneg ((N 0 0).re - (N 1 1).re), sq_nonneg ((N 0 0).im - (N 1 1).im)]
  have hsum := normSq_entries_eq N
  rw [← e, h10, map_mul, normSq_ofReal] at hsum
  nlinarith [normSq_nonneg (N 0 1)]

/-- The hyperbolic cosine of a number below `1 / 2` is below `3 / 2`. -/
theorem cosh_lt_of_lt {d : ℝ} (h0 : 0 ≤ d) (h : d < 1 / 2) : Real.cosh d < 3 / 2 := by
  have h1 : Real.cosh d ≤ Real.cosh (1 / 2) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg h0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact h.le
  have h2 := Real.cosh_le_exp_half_sq (1 / 2)
  have h3 : Real.exp ((1 / 2) ^ 2 / 2) ≤ 1 / (1 - (1 / 2) ^ 2 / 2) :=
    Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  norm_num at h2 h3
  linarith

/-- **Two parabolic elements of a discrete group that move a point little have the same fixed
point.** -/
theorem eq_of_dist_smul_lt {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ] {σ σ' : SL(2, ℂ)}
    (hσ : σ ∈ Γ) (hσ' : σ' ∈ Γ) (hpar : (σ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hpar' : (σ' : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic) {x x' : OnePoint ℂ}
    (hx : moebiusAtInfinity σ x = x) (hx' : moebiusAtInfinity σ' x' = x') {p : UpperHalfSpace}
    (hp : dist p (σ • p) < 1 / 2) (hp' : dist p (σ' • p) < 1 / 2) : x' = x := by
  have hlt : ∀ {d : ℝ}, 0 ≤ d → d < 1 / 2 → Real.cosh d - 1 < 1 / 2 := fun {d} h0 h => by
    linarith [cosh_lt_of_lt h0 h]
  obtain ⟨G, rfl⟩ := exists_moebiusAtInfinity_infty_eq x
  obtain ⟨G', rfl⟩ := exists_moebiusAtInfinity_infty_eq x'
  change moebiusAtInfinity σ (moebiusAtInfinity G ∞) = moebiusAtInfinity G ∞ at hx
  change moebiusAtInfinity σ' (moebiusAtInfinity G' ∞) = moebiusAtInfinity G' ∞ at hx'
  change moebiusAtInfinity G' ∞ = moebiusAtInfinity G ∞
  obtain ⟨hA0, hA1, -⟩ := parabolic_coordinates hpar hx
  obtain ⟨hB0, hB1, -⟩ := parabolic_coordinates hpar' hx'
  set A := G⁻¹ * σ * G with hA
  set B := G⁻¹ * σ' * G with hB
  have htrace : ∀ {M N : SL(2, ℂ)}, (N⁻¹ * M * N).val.trace = M.val.trace := fun {M N} => by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  have hdiagA : A 1 1 = A 0 0 := by
    have h := diag_mul_eq_one_of_lower_left_eq_zero A hA0
    linear_combination A 0 0 * h - A 1 1 * hA1
  have htrB : (B 0 0 + B 1 1) ^ 2 = 4 := by
    set B' := G'⁻¹ * σ' * G'
    have h := diag_mul_eq_one_of_lower_left_eq_zero B' hB0
    have e : B 0 0 + B 1 1 = B' 0 0 + B' 1 1 := by
      rw [← Matrix.trace_fin_two, ← Matrix.trace_fin_two]
      exact htrace.trans htrace.symm
    rw [e]
    linear_combination 2 * h + hB1 + (B' 1 1 ^ 2) * (-1) * hB1 +
      (B' 0 0 * B' 1 1 + 1) * h
  set q := G⁻¹ • p with hq
  have hdA : dist p (σ • p) = dist q (A • q) := by
    rw [hA, hq, ← dist_smul G⁻¹ p]
    simp [mul_smul]
  have hdB : dist p (σ' • p) = dist q (B • q) := by
    rw [hB, hq, ← dist_smul G⁻¹ p]
    simp [mul_smul]
  have h1 : normSq (A 0 1) ≤ 2 * (Real.cosh (dist q (A • q)) - 1) * q.t ^ 2 := by
    have h := cosh_dist_parabolic_smul hpar hx p
    rw [← hA, ← hq, hdA, map_mul, show normSq (A 0 0) = 1 by
      have h' := congrArg normSq hA1
      rw [map_pow, map_one] at h'
      exact (sq_eq_one_iff.1 h').resolve_right (by linarith [normSq_nonneg (A 0 0)]), one_mul] at h
    have := q.t_pos
    rw [h, add_sub_cancel_left, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact le_of_eq (by ring)
  have h2 := normSq_mul_sq_le_of_trace htrB q
  have hsmall : normSq (A 0 1 * B 1 0) < 1 := by
    have a1 := hlt dist_nonneg (hdA ▸ hp)
    have a2 := hlt dist_nonneg (hdB ▸ hp')
    have a3 := Real.one_le_cosh (dist q (A • q))
    have a4 := Real.one_le_cosh (dist q (B • q))
    rw [map_mul]
    calc normSq (A 0 1) * normSq (B 1 0)
        ≤ 2 * (Real.cosh (dist q (A • q)) - 1) * q.t ^ 2 * normSq (B 1 0) :=
          mul_le_mul_of_nonneg_right h1 (normSq_nonneg _)
      _ ≤ 2 * (Real.cosh (dist q (A • q)) - 1) * (2 * (Real.cosh (dist q (B • q)) - 1)) := by
          rw [mul_assoc (2 * _), mul_comm (q.t ^ 2)]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ < 1 := by nlinarith
  have hc : (σ * σ' * σ⁻¹ * σ'⁻¹ : SL(2, ℂ)).val.trace = 2 + (A 0 1 * B 1 0) ^ 2 := by
    rw [← htrace (N := G) (M := σ * σ' * σ⁻¹ * σ'⁻¹),
      show G⁻¹ * (σ * σ' * σ⁻¹ * σ'⁻¹) * G = A * B * A⁻¹ * B⁻¹ by rw [hA, hB]; group,
      Matrix.trace_fin_two]
    have hd : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact B.det_coe
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hA0, hdiagA]
    linear_combination 2 * A 0 0 ^ 2 * hd + 2 * hA1
  have htrσ : σ.val.trace ^ 2 = 4 := by
    rw [← htrace (N := G) (M := σ), ← hA, Matrix.trace_fin_two, hdiagA]
    linear_combination 4 * hA1
  have hz : (A 0 1 * B 1 0) ^ 2 = 0 := by
    rcases jorgensen_inequality hσ hσ' (by
      rw [htrσ, hc, sub_self, norm_zero, zero_add, add_sub_cancel_left, norm_pow,
        ← normSq_eq_norm_sq]
      exact hsmall) with h | h
    · linear_combination h - hc
    · linear_combination h - hc + htrσ
  have hfix : moebiusAtInfinity σ' (moebiusAtInfinity G ∞) = moebiusAtInfinity G ∞ := by
    have hv := (parabolic_coordinates hpar hx).2.2
    have hB10 : B 1 0 = 0 := by
      rcases mul_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hz) with h | h
      · exact absurd (show A 0 0 * A 0 1 = 0 by rw [h, mul_zero]) hv
      · exact h
    rw [← moebiusAtInfinity_infty_iff] at hB10
    have e : moebiusAtInfinity σ' (moebiusAtInfinity G ∞) =
        moebiusAtInfinity G (moebiusAtInfinity B ∞) := by
      rw [← moebiusAtInfinity_mul, ← moebiusAtInfinity_mul]
      congr 1
      rw [hB]
      group
    rw [e, hB10]
  exact (((isParabolic_and_fixed_iff σ' _).1 ⟨hpar', hx'⟩).2 _).1 hfix |>.symm

/-- The powers of a parabolic element in coordinates with its fixed point at `∞`. -/
theorem parabolic_zpow_smul {g τ : SL(2, ℂ)} (hpar : (τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity τ (moebiusAtInfinity g ∞) = moebiusAtInfinity g ∞)
    (n : ℤ) (p : UpperHalfSpace) :
    (g⁻¹ • τ ^ n • p).z = (g⁻¹ • p).z + n * ((g⁻¹ * τ * g) 0 0 * (g⁻¹ * τ * g) 0 1) ∧
      (g⁻¹ • τ ^ n • p).t = (g⁻¹ • p).t := by
  obtain ⟨h0, h1, -⟩ := parabolic_coordinates hpar hfix
  set A := g⁻¹ * τ * g with hA
  have hn1 : normSq (A 0 0) = 1 := by
    have := congrArg normSq h1
    rw [map_pow, map_one] at this
    exact (sq_eq_one_iff.1 this).resolve_right (by linarith [normSq_nonneg (A 0 0)])
  have step : ∀ q : UpperHalfSpace, (g⁻¹ • τ • q).z = (g⁻¹ • q).z + A 0 0 * A 0 1 ∧
      (g⁻¹ • τ • q).t = (g⁻¹ • q).t := fun q => by
    have e : g⁻¹ • τ • q = A • g⁻¹ • q := by simp [hA, mul_smul]
    rw [e, smul_z_of_lower_left_eq_zero A h0, smul_t_of_lower_left_eq_zero A h0, h1, one_mul, hn1,
      one_mul]
    exact ⟨rfl, rfl⟩
  induction n with
  | zero => simp
  | succ i ih =>
    rw [add_comm (i : ℤ) 1, _root_.zpow_one_add, mul_smul, (step _).1, (step _).2, ih.1, ih.2]
    push_cast
    exact ⟨by ring, rfl⟩
  | pred i ih =>
    have h := step (τ ^ (-(i : ℤ) - 1) • p)
    rw [← mul_smul τ, ← _root_.zpow_one_add, show 1 + (-(i : ℤ) - 1) = -i by ring] at h
    rw [ih.1, ih.2] at h
    push_cast at h ⊢
    exact ⟨by linear_combination -h.1, h.2.symm⟩

/-- A point moved little by a parabolic element is high in its coordinates, as are the points
near it, if the element moves the base point far. -/
theorem le_t_of_dist_smul_lt {g σ : SL(2, ℂ)}
    (hpar : (σ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity σ (moebiusAtInfinity g ∞) = moebiusAtInfinity g ∞) {η C : ℝ}
    (hη : 0 < η) (hlow : η ≤ dist basePoint (σ • basePoint)) {w p : UpperHalfSpace}
    (hw : dist w (σ • w) < 1 / 2) (hp : dist p w ≤ C) :
    (g⁻¹ • basePoint).t * Real.sqrt (2 * (Real.cosh η - 1)) / (4 * Real.cosh C) ≤
      (g⁻¹ • p).t := by
  have e1 := cosh_dist_parabolic_smul hpar hfix w
  have e2 := cosh_dist_parabolic_smul hpar hfix basePoint
  set v := (g⁻¹ * σ * g) 0 0 * (g⁻¹ * σ * g) 0 1
  have hlow' : Real.cosh η ≤ Real.cosh (dist basePoint (σ • basePoint)) := by
    rwa [Real.cosh_le_cosh, abs_of_pos hη, abs_of_nonneg dist_nonneg]
  have hup := cosh_lt_of_lt dist_nonneg hw
  rw [e1] at hup
  rw [e2] at hlow'
  have hch : 1 < Real.cosh η := Real.one_lt_cosh.2 hη.ne'
  have h' := cosh_dist_mul_two_t (g⁻¹ • p) (g⁻¹ • w)
  rw [dist_smul] at h'
  set tb := (g⁻¹ • basePoint).t
  set tw := (g⁻¹ • w).t
  set tp := (g⁻¹ • p).t
  have htb : 0 < tb := (g⁻¹ • basePoint).t_pos
  have htw : 0 < tw := (g⁻¹ • w).t_pos
  have htp : 0 < tp := (g⁻¹ • p).t_pos
  have n1 : (Real.cosh η - 1) * (2 * tb ^ 2) ≤ normSq v := by
    rw [← le_div_iff₀ (by positivity)]
    linarith
  have n2 : normSq v ≤ 1 * (2 * tw ^ 2) := by
    rw [← div_le_iff₀ (by positivity)]
    linarith
  have hwt : tb * Real.sqrt (2 * (Real.cosh η - 1)) ≤ 2 * tw := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by linarith), mul_pow]
    nlinarith
  have hc : Real.cosh (dist p w) ≤ Real.cosh C := by
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
      abs_of_nonneg (dist_nonneg.trans hp)]
    exact hp
  have htr : tw ≤ 2 * Real.cosh C * tp := by
    refine le_of_mul_le_mul_right ?_ htw
    nlinarith [mul_le_mul_of_nonneg_right hc (mul_nonneg htp.le htw.le),
      normSq_nonneg ((g⁻¹ • p).z - (g⁻¹ • w).z), sq_nonneg tp]
  rw [div_le_iff₀ (mul_pos four_pos (Real.cosh_pos C))]
  linarith

/-- The middle and the two sides of a cut segment together. -/
theorem le_mul_of_split {κ κ' A M x y z D : ℝ}
    (hD : D ≤ M * (κ * x) + A * (κ' * y) + M * (κ * z)) (hx : 1 ≤ x) (hz : 1 ≤ z) (hκ : 0 ≤ κ)
    (hy : 4 * κ ≤ y) (hM : 0 ≤ M) (hA : 2 * A * κ' ≤ M) : D ≤ M * (x * y * z) := by
  have hy0 : 0 ≤ y := by linarith
  have h1 : M * (κ * x) ≤ M * (x * y * z) / 4 := by
    have : 4 * κ * x ≤ y * x * z :=
      (mul_le_mul_of_nonneg_right hy (by linarith)).trans
        (le_mul_of_one_le_right (mul_nonneg hy0 (by linarith)) hz)
    linarith [mul_le_mul_of_nonneg_left this hM]
  have h3 : M * (κ * z) ≤ M * (x * y * z) / 4 := by
    have : 4 * κ * z ≤ y * z * x :=
      (mul_le_mul_of_nonneg_right hy (by linarith)).trans
        (le_mul_of_one_le_right (mul_nonneg hy0 (by linarith)) hx)
    linarith [mul_le_mul_of_nonneg_left this hM]
  have h2 : A * (κ' * y) ≤ M * (x * y * z) / 2 := by
    have : y ≤ x * y * z :=
      (le_mul_of_one_le_left hy0 hx).trans
        (le_mul_of_one_le_right (mul_nonneg (by linarith) hy0) hz)
    linarith [mul_le_mul_of_nonneg_right hA hy0, mul_le_mul_of_nonneg_left this hM]
  linarith

variable {H : Type*} [Group H] {D : H → H → ℕ}

/-- **The linear estimate along one horosphere**: two orbit points high in the coordinates of a
bounded parabolic point with virtually cyclic stabiliser have word distance at most a multiple of
the exponential of half their distance. -/
theorem exists_dist_le_exp_of_high (hD : IsWordDistance D) (ρ : H →* SL(2, ℂ))
    [DiscreteTopology ρ.range] (hker : {h | ρ h = 1}.Finite) {Λ : Set (OnePoint ℂ)}
    (hinv : ∀ h, ∀ y ∈ Λ, moebiusAtInfinity (ρ h) y ∈ Λ) {c : UpperHalfSpace} (hc : c ∈ chords Λ)
    {G : SL(2, ℂ)} {τ : H}
    (hbp : IsBoundedParabolicPoint ρ.range Λ (moebiusAtInfinity G ∞))
    (hpar : (ρ τ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic)
    (hfix : moebiusAtInfinity (ρ τ) (moebiusAtInfinity G ∞) = moebiusAtInfinity G ∞) {R : Set H}
    (hR : R.Finite) (hstab : ∀ k, moebiusAtInfinity (ρ k) (moebiusAtInfinity G ∞) =
      moebiusAtInfinity G ∞ → ∃ n : ℤ, ∃ r ∈ R, k = τ ^ n * r) {T₁ : ℝ} (hT₁ : 0 < T₁) :
    ∃ A, 0 < A ∧ ∀ k₁ k₂ : H, T₁ ≤ (G⁻¹ • ρ k₁ • basePoint).t → T₁ ≤ (G⁻¹ • ρ k₂ • basePoint).t →
      (D k₁ k₂ : ℝ) ≤ A * Real.exp (dist (ρ k₁ • basePoint) (ρ k₂ • basePoint) / 2) := by
  obtain ⟨η₀, hη₀, -, hη₀le⟩ := exists_pos_le_dist_smul ρ.range 0
  set v := (G⁻¹ * ρ τ * G) 0 0 * (G⁻¹ * ρ τ * G) 0 1
  have hv : 0 < normSq v := normSq_pos.2 (parabolic_coordinates hpar hfix).2.2
  have hch : 1 < Real.cosh η₀ := Real.one_lt_cosh.2 hη₀.ne'
  set T := Real.sqrt (normSq v / (2 * (Real.cosh η₀ - 1)))
  have hT : 0 < T := Real.sqrt_pos.2 (div_pos hv (by linarith))
  -- orbit points are never high
  have htop : ∀ k, (G⁻¹ • ρ k • basePoint).t ≤ T := fun k => by
    have hmem : (ρ k)⁻¹ * ρ τ * ρ k ∈ ρ.range := ⟨k⁻¹ * τ * k, by simp⟩
    have h := hη₀le _ hmem ((isParabolic_conj_iff' (ρ k) (ρ τ)).2 hpar)
      ⟨moebiusAtInfinity (ρ k)⁻¹ (moebiusAtInfinity G ∞), by
        rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_apply_inv, hfix]⟩
      basePoint (by rw [dist_self])
    rw [mul_smul, mul_smul, ← dist_smul (ρ k), smul_inv_smul] at h
    have hc' : Real.cosh η₀ ≤ 1 + normSq v / (2 * (G⁻¹ • ρ k • basePoint).t ^ 2) :=
      cosh_dist_parabolic_smul hpar hfix (ρ k • basePoint) ▸
        Real.cosh_le_cosh.2 (by rwa [abs_of_pos hη₀, abs_of_nonneg dist_nonneg])
    have ht := (G⁻¹ • ρ k • basePoint).t_pos
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by linarith)]
    have h3 : Real.cosh η₀ - 1 ≤ normSq v / (2 * (G⁻¹ • ρ k • basePoint).t ^ 2) := by linarith
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  obtain ⟨-, K, hK, hxK, hcov⟩ := hbp
  obtain ⟨M, hM⟩ := ((OnePoint.isClosed_iff_of_notMem (s := moebiusAtInfinity G ⁻¹' K) hxK).1
    (hK.isClosed.preimage (OnePoint.continuous_gl_smul _))).2.isBounded.exists_norm_le
  set W := 2 * T * Real.cosh (dist basePoint c)
  set Z := M + 2 * W + ‖v‖
  set b := G⁻¹ • basePoint
  set B := Real.arcosh (((‖b.z‖ + Z) ^ 2 + b.t ^ 2 + T ^ 2) / (2 * b.t * T₁) + 1)
  obtain ⟨g₀, hg₀, hg₀0, hg₀inf⟩ := exists_smul_basePoint_of_mem_chords hc
  have hFfin : {h | dist basePoint (ρ h • basePoint) ≤ B}.Finite := by
    have h1 := finite_dist_basePoint_le ρ.range B
    refine ((h1.subset (fun γ hγ => hγ)).preimage' fun γ hγ => ?_).subset
      (fun h hh => (show ρ h ∈ {γ | γ ∈ ρ.range ∧ dist basePoint (γ • basePoint) ≤ B} from
        ⟨⟨h, rfl⟩, hh⟩))
    obtain ⟨⟨h₀, rfl⟩, -⟩ := hγ
    refine (hker.image (h₀ * ·)).subset fun h hh => ⟨h₀⁻¹ * h, ?_, mul_inv_cancel_left _ _⟩
    simp only [mem_preimage, mem_singleton_iff] at hh
    simp [hh]
  set F := Set.image2 (fun r h => r * h) R {h | dist basePoint (ρ h • basePoint) ≤ B}
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℕ, D 1 1 ≤ L ∧ ∀ f ∈ F, D 1 f ≤ L := by
    obtain ⟨L, hL⟩ := (((hR.image2 _ hFfin).insert 1).image (D 1)).bddAbove
    exact ⟨L, hL (mem_image_of_mem _ (mem_insert _ _)),
      fun f hf => hL (mem_image_of_mem _ (mem_insert_of_mem _ hf))⟩
  obtain ⟨Zf, hZf⟩ : ∃ Zf, ∀ f ∈ F, ‖(G⁻¹ • ρ f • basePoint).z‖ ≤ Zf := by
    obtain ⟨Zf, hZf⟩ :=
      ((hR.image2 _ hFfin).image fun f => ‖(G⁻¹ • ρ f • basePoint).z‖).bddAbove
    exact ⟨Zf, fun f hf => hZf (mem_image_of_mem _ hf)⟩
  have key : ∀ k, T₁ ≤ (G⁻¹ • ρ k • basePoint).t → ∃ n : ℤ, ∃ f ∈ F, k = τ ^ n * f := by
    intro k hk
    set r := G⁻¹ • ρ k • basePoint
    set r' := G⁻¹ • ρ k • c with hr'
    have hd : dist r r' = dist basePoint c := by simp only [r, r', dist_smul]
    have hch' := cosh_dist_mul_two_t r r'
    rw [hd] at hch'
    have hrT := htop k
    have hr := r.t_pos
    have hr'0 := r'.t_pos
    have ht' : r'.t ≤ W := by
      have : r'.t ^ 2 ≤ Real.cosh (dist basePoint c) * (2 * r.t * r'.t) := by
        rw [hch']
        linarith [normSq_nonneg (r.z - r'.z), sq_nonneg r.t]
      refine le_of_mul_le_mul_right ?_ hr'0
      calc r'.t * r'.t ≤ Real.cosh (dist basePoint c) * (2 * r.t * r'.t) := by rwa [← pow_two]
        _ ≤ Real.cosh (dist basePoint c) * (2 * T * r'.t) := by gcongr
        _ = _ := by ring
    have hzz : ‖r.z - r'.z‖ ≤ W := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [← normSq_eq_norm_sq]
      calc normSq (r.z - r'.z) ≤ Real.cosh (dist basePoint c) * (2 * r.t * r'.t) := by
            rw [hch']; linarith [sq_nonneg r.t, sq_nonneg r'.t]
        _ ≤ Real.cosh (dist basePoint c) * (2 * T * W) := by gcongr
        _ = _ := by ring
    obtain ⟨w, hwnear, hwend⟩ := exists_end_near (G⁻¹ * ρ k * g₀)
    rw [mul_smul, mul_smul, hg₀, ← hr'] at hwnear
    have hy : moebiusAtInfinity G (w : OnePoint ℂ) ∈ Λ := by
      rcases hwend with e | e <;>
        rw [← e, ← moebiusAtInfinity_mul, show G * (G⁻¹ * ρ k * g₀) = ρ k * g₀ by group,
          moebiusAtInfinity_mul]
      exacts [hinv _ _ hg₀0, hinv _ _ hg₀inf]
    have hyx : moebiusAtInfinity G (w : OnePoint ℂ) ≠ moebiusAtInfinity G ∞ := fun e =>
      OnePoint.coe_ne_infty w (MulAction.injective (SpecialLinearGroup.toGL G) e)
    obtain ⟨δ, ⟨p, rfl⟩, hfx, hmemK⟩ := hcov _ hy hyx
    set d := G⁻¹ * ρ p * G with hd_def
    have hd0 : d 1 0 = 0 := by
      rw [← moebiusAtInfinity_infty_iff, hd_def, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
        hfx, moebiusAtInfinity_inv_apply]
    have hd1 : ‖d 0 0‖ = 1 :=
      norm_apply_zero_zero_eq_one (Γ := ρ.range) ⟨τ, rfl⟩ ⟨p, rfl⟩ hpar hfix hfx
    have hdw : ‖d 0 0 ^ 2 * w + d 0 0 * d 0 1‖ ≤ M := by
      refine hM _ ?_
      show moebiusAtInfinity G (_ : OnePoint ℂ) ∈ K
      rw [← moebiusAtInfinity_coe_of_upper hd0, ← moebiusAtInfinity_mul, hd_def,
        show G * (G⁻¹ * ρ p * G) = ρ p * G by group, moebiusAtInfinity_mul]
      exact hmemK
    have hdr : ‖(d • r).z‖ ≤ Z := by
      have e : (d • r).z = d 0 0 ^ 2 * ((r.z - r'.z) + (r'.z - w)) +
          (d 0 0 ^ 2 * w + d 0 0 * d 0 1) := by
        rw [smul_z_of_lower_left_eq_zero d hd0]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_pow, hd1, one_pow, one_mul]
      have := norm_add_le (r.z - r'.z) (r'.z - w)
      have := norm_nonneg v
      linarith [hwnear.trans ht']
    have hdt : (d • r).t = r.t := by
      rw [smul_t_of_lower_left_eq_zero d hd0, normSq_eq_norm_sq, hd1, one_pow, one_mul]
    have hpk : dist basePoint (ρ (p * k) • basePoint) ≤ B := by
      have e : dist basePoint (ρ (p * k) • basePoint) = dist b (d • r) := by
        rw [← dist_smul G⁻¹]
        simp [b, r, d, mul_smul, map_mul]
      rw [e, ← Real.arcosh_cosh (dist_nonneg (x := b) (y := d • r))]
      have hb := b.t_pos
      refine (Real.arcosh_le_arcosh (Real.cosh_pos _) (by positivity)).2 ?_
      have h' := cosh_dist_mul_two_t b (d • r)
      rw [hdt] at h'
      rw [eq_div_of_mul_eq (by positivity) h', normSq_eq_norm_sq]
      refine le_trans (div_le_div₀ (by positivity) ?_ (by positivity) ?_)
        (le_add_of_nonneg_right zero_le_one)
      · gcongr
        exact (norm_sub_le _ _).trans (add_le_add le_rfl hdr)
      · gcongr
    obtain ⟨n, r₀, hr₀, hp⟩ := hstab p⁻¹ (by
      rw [map_inv, ← hfx, moebiusAtInfinity_inv_apply, hfx])
    refine ⟨n, r₀ * (p * k), ⟨r₀, hr₀, p * k, hpk, rfl⟩, ?_⟩
    rw [← mul_assoc, ← hp, inv_mul_cancel_left]
  set N := D 1 τ
  have hpow : ∀ n : ℤ, D 1 (τ ^ n) ≤ n.natAbs * N + L := by
    have hinvD : ∀ g, D 1 g⁻¹ = D 1 g := fun g => by
      rw [← hD.mul_left g, mul_one, mul_inv_cancel, hD.symm]
    have hnat : ∀ n : ℕ, D 1 (τ ^ n) ≤ n * N + L := fun n => by
      induction n with
      | zero => simpa using hL1
      | succ n ih =>
        refine (hD.triangle 1 (τ ^ n) _).trans ?_
        have e : D (τ ^ n) (τ ^ (n + 1)) = N := by
          rw [pow_succ]
          simpa using hD.mul_left (τ ^ n) 1 τ
        rw [e, add_mul, one_mul]
        omega
    intro n
    have e : τ ^ n = τ ^ n.natAbs ∨ τ ^ n = (τ ^ n.natAbs)⁻¹ := by
      rcases Int.natAbs_eq n with e | e
      · left; rw [← zpow_natCast, ← e]
      · right; rw [← zpow_natCast, ← _root_.zpow_neg, ← e]
    rcases e with e | e <;> rw [e]
    · exact hnat _
    · rw [hinvD]; exact hnat _
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 (normSq_pos.1 hv)
  refine ⟨N * ((2 * T + 2 * |Zf|) / ‖v‖) + 3 * L + 1, by positivity, fun k₁ k₂ hk₁ hk₂ => ?_⟩
  obtain ⟨n₁, f₁, hf₁, rfl⟩ := key k₁ hk₁
  obtain ⟨n₂, f₂, hf₂, rfl⟩ := key k₂ hk₂
  set d := dist (ρ (τ ^ n₁ * f₁) • basePoint) (ρ (τ ^ n₂ * f₂) • basePoint) with hddef
  set E := Real.exp (d / 2)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hword : D (τ ^ n₁ * f₁) (τ ^ n₂ * f₂) ≤ (n₂ - n₁).natAbs * N + 3 * L := by
    have h1 := hD.triangle (τ ^ n₁ * f₁) (τ ^ n₁) (τ ^ n₂ * f₂)
    have h2 := hD.triangle (τ ^ n₁) (τ ^ n₂) (τ ^ n₂ * f₂)
    have e1 : D (τ ^ n₁ * f₁) (τ ^ n₁) = D 1 f₁ := by
      rw [hD.symm, ← hD.mul_left (τ ^ n₁) 1 f₁, mul_one]
    have e2 : D (τ ^ n₂) (τ ^ n₂ * f₂) = D 1 f₂ := by rw [← hD.mul_left (τ ^ n₂) 1 f₂, mul_one]
    have e3 : D (τ ^ n₁) (τ ^ n₂) = D 1 (τ ^ (n₂ - n₁)) := by
      rw [← hD.mul_left (τ ^ n₁) 1, mul_one, ← _root_.zpow_add]
      congr 2
      ring
    have := hpow (n₂ - n₁)
    have := hL f₁ hf₁
    have := hL f₂ hf₂
    omega
  have hdist : ((n₂ - n₁).natAbs : ℝ) * ‖v‖ ≤ (2 * T + 2 * |Zf|) * E := by
    have hsplit : ∀ (n : ℤ) (f : H), f ∈ F →
        ‖(G⁻¹ • ρ (τ ^ n * f) • basePoint).z - n * v‖ ≤ |Zf| := fun n f hf => by
      rw [map_mul, map_zpow, mul_smul, (parabolic_zpow_smul hpar hfix n _).1, add_sub_cancel_right]
      exact (hZf f hf).trans (le_abs_self _)
    set z₁ := (G⁻¹ • ρ (τ ^ n₁ * f₁) • basePoint).z
    set z₂ := (G⁻¹ • ρ (τ ^ n₂ * f₂) • basePoint).z
    have hz : ‖z₁ - z₂‖ ≤ 2 * T * E := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have h' := cosh_dist_mul_two_t (G⁻¹ • ρ (τ ^ n₁ * f₁) • basePoint)
        (G⁻¹ • ρ (τ ^ n₂ * f₂) • basePoint)
      rw [dist_smul] at h'
      have hcosh : Real.cosh d ≤ E ^ 2 := by
        rw [← Real.exp_nat_mul, Real.cosh_eq]
        have : Real.exp (-d) ≤ Real.exp d :=
          Real.exp_le_exp.2 (by linarith [dist_nonneg.trans_eq hddef.symm])
        rw [show ((2 : ℕ) : ℝ) * (d / 2) = d by push_cast; ring]
        linarith
      rw [← normSq_eq_norm_sq]
      calc normSq (z₁ - z₂) ≤ Real.cosh d * (2 * _ * _) := by
            rw [hddef, h']; linarith [sq_nonneg (G⁻¹ • ρ (τ ^ n₁ * f₁) • basePoint).t,
              sq_nonneg (G⁻¹ • ρ (τ ^ n₂ * f₂) • basePoint).t]
        _ ≤ E ^ 2 * (2 * T * T) := by
            have := (G⁻¹ • ρ (τ ^ n₁ * f₁) • basePoint).t_pos
            have := (G⁻¹ • ρ (τ ^ n₂ * f₂) • basePoint).t_pos
            gcongr <;> exact htop _
        _ ≤ _ := by nlinarith [sq_nonneg (T * E)]
    have h1 := hsplit n₁ f₁ hf₁
    have h2 := hsplit n₂ f₂ hf₂
    have e : ((n₂ : ℂ) - n₁) * v = (z₂ - z₁) - (z₂ - n₂ * v) + (z₁ - n₁ * v) := by ring
    have h3 : ‖((n₂ : ℂ) - n₁) * v‖ ≤ 2 * T * E + |Zf| + |Zf| := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ h2)) h1)
      rwa [norm_sub_rev]
    rw [norm_mul, show ‖((n₂ : ℂ) - n₁)‖ = ((n₂ - n₁).natAbs : ℝ) by
      rw [← Int.cast_sub, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]] at h3
    refine h3.trans ?_
    nlinarith [abs_nonneg Zf]
  have hn : ((n₂ - n₁).natAbs : ℝ) ≤ (2 * T + 2 * |Zf|) / ‖v‖ * E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hv']
    exact hdist
  have hword' : (D (τ ^ n₁ * f₁) (τ ^ n₂ * f₂) : ℝ) ≤
      ((n₂ - n₁).natAbs : ℝ) * N + 3 * L := by exact_mod_cast hword
  nlinarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (α := ℝ) L)]

/-- **Growth**: if the points between orbit points of the base point are near the orbit or thin at
finitely many bounded parabolic points with virtually cyclic stabilisers, the square of the word
length is bounded by a multiple of the squared entries. -/
theorem exists_sq_dist_le_entriesNormSq (hD : IsWordDistance D) (ρ : H →* SL(2, ℂ))
    [DiscreteTopology ρ.range] (hker : {h | ρ h = 1}.Finite) {Λ X : Set (OnePoint ℂ)}
    (hinv : ∀ h, ∀ y ∈ Λ, moebiusAtInfinity (ρ h) y ∈ Λ) (hchord : (chords Λ).Nonempty)
    (hX : X.Finite) {τ : OnePoint ℂ → H}
    (hτ : ∀ x ∈ X, (ρ (τ x) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (ρ (τ x)) x = x ∧ IsBoundedParabolicPoint ρ.range Λ x ∧
      ∃ R : Set H, R.Finite ∧
        ∀ k, moebiusAtInfinity (ρ k) x = x → ∃ n : ℤ, ∃ r ∈ R, k = τ x ^ n * r)
    (hhull : ∀ η > 0, ∃ C, ∀ (h : H) (p : UpperHalfSpace),
      dist basePoint p + dist p (ρ h • basePoint) = dist basePoint (ρ h • basePoint) →
        (∃ k, dist (ρ k • basePoint) p ≤ C) ∨
          ∃ x ∈ X, ∃ k, dist p ((ρ k * ρ (τ x) * (ρ k)⁻¹) • p) < η) :
    ∃ C > 0, ∀ h, (D 1 h : ℝ) ^ 2 ≤ C * entriesNormSq (ρ h) := by
  obtain ⟨c, hc⟩ := hchord
  obtain ⟨C₀, hC₀⟩ := hhull (1 / 2) (by norm_num)
  set C := max C₀ 0
  obtain ⟨η₀, hη₀, -, hη₀le⟩ := exists_pos_le_dist_smul ρ.range 0
  have hch : 1 < Real.cosh η₀ := Real.one_lt_cosh.2 hη₀.ne'
  choose! G hG using fun x (_ : x ∈ X) => exists_moebiusAtInfinity_infty_eq x
  -- heights of thin points from below
  set T₁ : OnePoint ℂ → ℝ := fun x =>
    ((G x)⁻¹ • basePoint).t * Real.sqrt (2 * (Real.cosh η₀ - 1)) /
      (4 * Real.cosh (C + 2)) with hT₁
  have hT₁pos : ∀ x, 0 < T₁ x := fun x => by
    have := ((G x)⁻¹ • basePoint).t_pos
    have : 0 < Real.sqrt (2 * (Real.cosh η₀ - 1)) := Real.sqrt_pos.2 (by linarith)
    positivity
  have hhigh : ∀ x : OnePoint ℂ, ∃ A, 0 < A ∧ (x ∈ X → ∀ k₁ k₂ : H,
      T₁ x ≤ ((G x)⁻¹ • ρ k₁ • basePoint).t → T₁ x ≤ ((G x)⁻¹ • ρ k₂ • basePoint).t →
      (D k₁ k₂ : ℝ) ≤ A * Real.exp (dist (ρ k₁ • basePoint) (ρ k₂ • basePoint) / 2)) := fun x => by
    by_cases hx : x ∈ X
    · obtain ⟨hpar, hfix, hbp, R, hR, hstab⟩ := hτ x hx
      have e : moebiusAtInfinity (G x) ∞ = x := hG x hx
      obtain ⟨A, hA, h⟩ := exists_dist_le_exp_of_high hD ρ hker hinv hc (G := G x) (τ := τ x)
        (by rwa [e]) hpar (by rwa [e]) hR (by rwa [e]) (hT₁pos x)
      exact ⟨A, hA, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose A hApos hA using hhigh
  set A' := ∑ x ∈ hX.toFinset, A x + 1
  have hA' : ∀ x ∈ X, A x ≤ A' := fun x hx =>
    (Finset.single_le_sum (fun y _ => (hApos y).le) (hX.mem_toFinset.2 hx)).trans
      (le_add_of_nonneg_right zero_le_one)
  set κ := Real.exp ((C + 1) / 2)
  set κ' := Real.exp (C + 1)
  set L := 2 * Real.log (4 * κ) + C + 4
  set C₁ := C + L + 1
  have hκ : 1 ≤ κ := Real.one_le_exp (by positivity)
  have hlog : 0 ≤ Real.log (4 * κ) := Real.log_nonneg (by linarith)
  have hC0 : 0 ≤ C := le_max_right _ _
  set d₀ := 4 * (Real.log 2 + C₁ / 2) + 2 * C₁ + 4
  have hsmallfin : {h | dist basePoint (ρ h • basePoint) ≤ d₀}.Finite := by
    refine ((finite_dist_basePoint_le ρ.range d₀).preimage' fun γ hγ => ?_).subset
      (fun h hh => (show ρ h ∈ {γ | γ ∈ ρ.range ∧ dist basePoint (γ • basePoint) ≤ d₀} from
        ⟨⟨h, rfl⟩, hh⟩))
    obtain ⟨⟨h₀, rfl⟩, -⟩ := hγ
    refine (hker.image (h₀ * ·)).subset fun h hh => ⟨h₀⁻¹ * h, ?_, mul_inv_cancel_left _ _⟩
    simp only [mem_preimage, mem_singleton_iff] at hh
    simp [hh]
  obtain ⟨L₀, hL₀⟩ := (hsmallfin.image (D 1)).bddAbove
  set Amax := (L₀ : ℝ) + 2 * A' * κ' + 1
  have hA'1 : 1 ≤ A' := le_add_of_nonneg_left (Finset.sum_nonneg fun x _ => (hApos x).le)
  have hmax : 0 < Amax := by positivity
  have htranslate : ∀ k l : H, D k l = D 1 (k⁻¹ * l) ∧ dist (ρ k • basePoint) (ρ l • basePoint) =
      dist basePoint (ρ (k⁻¹ * l) • basePoint) := fun k l => by
    constructor
    · rw [← hD.mul_left k 1, mul_one, mul_inv_cancel_left]
    · rw [map_mul, map_inv, mul_smul, ← dist_smul (ρ k) basePoint, smul_inv_smul]
  have main : ∀ n : ℕ, ∀ h, dist basePoint (ρ h • basePoint) ≤ n →
      (D 1 h : ℝ) ≤ Amax * Real.exp (dist basePoint (ρ h • basePoint) / 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
    intro h hn
    set d := dist basePoint (ρ h • basePoint) with hd
    by_cases hsmall : d ≤ d₀
    · have h1 : (D 1 h : ℝ) ≤ L₀ := Nat.cast_le.2 (hL₀ (mem_image_of_mem _ hsmall))
      refine h1.trans ((le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by positivity : 0 ≤ d / 2))).trans (mul_le_mul_of_nonneg_right ?_
          (Real.exp_pos _).le))
      nlinarith [Real.exp_pos (C + 1)]
    rw [not_le] at hsmall
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hd₀ : d₀ = 4 * (Real.log 2 + C₁ / 2) + 2 * C₁ + 4 := rfl
    have hC₁ : C₁ = C + L + 1 := rfl
    have hLdef : L = 2 * Real.log (4 * κ) + C + 4 := rfl
    have hC₁0 : 0 ≤ C₁ := by linarith
    -- the inductive hypothesis for shorter pairs
    have hrec : ∀ k l, dist (ρ k • basePoint) (ρ l • basePoint) ≤ d - 1 →
        (D k l : ℝ) ≤ Amax * Real.exp (dist (ρ k • basePoint) (ρ l • basePoint) / 2) := by
      intro k l hkl
      rw [(htranslate k l).1, (htranslate k l).2]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp only [Nat.cast_zero] at hn
        linarith [show 0 ≤ dist (ρ k • basePoint) (ρ l • basePoint) from dist_nonneg]
      refine ih (n - 1) (by omega) _ ?_
      rw [← (htranslate k l).2, Nat.cast_sub hn0]
      push_cast
      linarith
    obtain ⟨f, hf, hf0, hf1⟩ := exists_geodesic basePoint (ρ h • basePoint)
    rw [← hd] at hf1
    have hfd : ∀ s t, dist (f s) (f t) = |s - t| := fun s t => by rw [hf.dist_eq, Real.dist_eq]
    have hone : ∀ k, dist basePoint (ρ k • basePoint) = dist (ρ 1 • basePoint) (ρ k • basePoint) :=
      fun k => by rw [map_one, one_smul]
    have hbd : ∀ (k : H) (s : ℝ), 0 ≤ s → s ≤ d → ∀ r, dist (ρ k • basePoint) (f s) ≤ r →
        dist (ρ 1 • basePoint) (ρ k • basePoint) ≤ s + r ∧
          dist (ρ k • basePoint) (ρ h • basePoint) ≤ d - s + r := by
      intro k s hs hs' r hr
      constructor
      · have := dist_triangle basePoint (f s) (ρ k • basePoint)
        rw [show dist basePoint (f s) = s by rw [← hf0, hfd, zero_sub, abs_neg, abs_of_nonneg hs],
          dist_comm (f s)] at this
        rw [← hone]
        linarith
      · have := dist_triangle (ρ k • basePoint) (f s) (ρ h • basePoint)
        rw [show dist (f s) (ρ h • basePoint) = d - s by
          rw [← hf1, hfd, abs_of_nonpos (by linarith), neg_sub]] at this
        linarith
    have hcut : ∀ k l : H, (D 1 h : ℝ) ≤ D 1 k + D k l + D l h := fun k l => by
      exact_mod_cast (hD.triangle 1 l h).trans (add_le_add (hD.triangle 1 k l) le_rfl)
    by_cases hmid : ∃ k, dist (ρ k • basePoint) (f (d / 2)) ≤ C₁
    · obtain ⟨k, hk⟩ := hmid
      obtain ⟨b1, b2⟩ := hbd k (d / 2) (by linarith) (by linarith) C₁ hk
      have r1 := hrec 1 k (b1.trans (by linarith))
      have r2 := hrec k h (b2.trans (by linarith))
      have h1 : (D 1 h : ℝ) ≤ D 1 k + D k h := by exact_mod_cast hD.triangle 1 k h
      have hexp : ∀ x, x ≤ d / 2 + C₁ → 2 * Real.exp (x / 2) ≤ Real.exp (d / 2) := fun x hx => by
        have e : 2 * Real.exp (x / 2) = Real.exp (Real.log 2 + x / 2) := by
          rw [Real.exp_add, Real.exp_log two_pos]
        exact e.trans_le (Real.exp_le_exp.2 (by linarith))
      have e1 := hexp _ (by linarith [b1] :
        dist (ρ 1 • basePoint) (ρ k • basePoint) ≤ d / 2 + C₁)
      have e2 := hexp _ (by linarith [b2] :
        dist (ρ k • basePoint) (ρ h • basePoint) ≤ d / 2 + C₁)
      nlinarith [mul_le_mul_of_nonneg_left e1 hmax.le, mul_le_mul_of_nonneg_left e2 hmax.le]
    push Not at hmid
    -- the thin interval containing the middle
    set near : ℝ → Prop := fun s => ∃ k, dist (ρ k • basePoint) (f s) ≤ C with hnear
    set S₁ := {s | s ∈ Icc 0 (d / 2) ∧ near s}
    set S₂ := {s | s ∈ Icc (d / 2) d ∧ near s}
    have hd0' : 0 ≤ d := dist_nonneg
    have hS₁ : S₁.Nonempty := ⟨0, ⟨le_rfl, by linarith⟩, 1,
      by simpa [hf0] using hC0⟩
    have hS₂ : S₂.Nonempty := ⟨d, ⟨by linarith, le_rfl⟩, h, by simpa [hf1] using hC0⟩
    set a := sSup S₁
    set b := sInf S₂
    have hS₁b : BddAbove S₁ := ⟨d / 2, fun s hs => hs.1.2⟩
    have hS₂b : BddBelow S₂ := ⟨d / 2, fun s hs => hs.1.1⟩
    have ha0 : 0 ≤ a := le_csSup_of_le hS₁b hS₁.some_mem hS₁.some_mem.1.1
    have hbd' : b ≤ d := csInf_le_of_le hS₂b hS₂.some_mem hS₂.some_mem.1.2
    obtain ⟨a', ha', haa'⟩ := exists_lt_of_lt_csSup hS₁ (show a - 1 < a by linarith)
    obtain ⟨b', hb', hbb'⟩ := exists_lt_of_csInf_lt hS₂ (show b < b + 1 by linarith)
    obtain ⟨⟨ha'0, ha'1⟩, k, hk⟩ := ha'
    obtain ⟨⟨hb'0, hb'1⟩, l, hl⟩ := hb'
    have haa : a' ≤ a := le_csSup hS₁b ⟨⟨ha'0, ha'1⟩, k, hk⟩
    have hbb : b ≤ b' := csInf_le hS₂b ⟨⟨hb'0, hb'1⟩, l, hl⟩
    -- the middle is deep
    have hdeep : ∀ s, near s → L + 1 < |d / 2 - s| := fun s ⟨k, hk⟩ => by
      have := dist_triangle (ρ k • basePoint) (f s) (f (d / 2))
      rw [hfd, abs_sub_comm] at this
      have := hmid k
      linarith
    have hdeep1 : ∀ s ∈ S₁, s ≤ d / 2 - (L + 1) := fun s hs => by
      have := hdeep s hs.2
      rw [abs_of_nonneg (by linarith [hs.1.2])] at this
      linarith
    have hdeep2 : ∀ s ∈ S₂, d / 2 + (L + 1) ≤ s := fun s hs => by
      have := hdeep s hs.2
      rw [abs_of_nonpos (by linarith [hs.1.1])] at this
      linarith
    have hab1 : a ≤ d / 2 - (L + 1) := csSup_le hS₁ hdeep1
    have hab2 : d / 2 + (L + 1) ≤ b := le_csInf hS₂ hdeep2
    have hL4 : C + 4 ≤ L := by linarith
    have hthin : ∀ s ∈ Ioo a b,
        ∃ x ∈ X, ∃ k, dist (f s) ((ρ k * ρ (τ x) * (ρ k)⁻¹) • f s) < 1 / 2 :=
      fun s hs => by
      have hs0 : 0 ≤ s := ha0.trans hs.1.le
      have hsd : s ≤ d := hs.2.le.trans hbd'
      rcases hC₀ h (f s) (by
        rw [← hf1, ← hf0, hfd, hfd, hfd, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hs0,
          abs_of_nonpos (by linarith), abs_of_nonneg (hs0.trans hsd)]
        ring) with ⟨k, hk⟩ | h'
      · exfalso
        have hn : near s := ⟨k, hk.trans (le_max_left _ _)⟩
        rcases le_total s (d / 2) with hle | hle
        · exact not_lt.2 (le_csSup hS₁b ⟨⟨hs0, hle⟩, hn⟩) hs.1
        · exact not_lt.2 (csInf_le hS₂b ⟨⟨hle, hsd⟩, hn⟩) hs.2
      · exact h'
    -- one fixed point on the whole interval
    choose x hxX m hm using fun s : Ioo a b => hthin s s.2
    have hpar : ∀ y ∈ X, ∀ j : H,
        ((ρ j * ρ (τ y) * (ρ j)⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
        moebiusAtInfinity (ρ j * ρ (τ y) * (ρ j)⁻¹) (moebiusAtInfinity (ρ j) y) =
          moebiusAtInfinity (ρ j) y := fun y hy j => by
      refine ⟨?_, ?_⟩
      · have := (isParabolic_conj_iff' (ρ j)⁻¹ (ρ (τ y))).2 (hτ y hy).1
        rwa [inv_inv] at this
      · rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
          (hτ y hy).2.1]
    have hmemΓ : ∀ (y : OnePoint ℂ) (j : H), ρ j * ρ (τ y) * (ρ j)⁻¹ ∈ ρ.range :=
      fun y j => ⟨j * τ y * j⁻¹, by simp⟩
    set y : Ioo a b → OnePoint ℂ := fun s => moebiusAtInfinity (ρ (m s)) (x s)
    have hconst : IsLocallyConstant y := by
      refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun s => ?_
      have hcont : Continuous fun t : Ioo a b =>
          dist (f t) ((ρ (m s) * ρ (τ (x s)) * (ρ (m s))⁻¹) • f t) :=
        (hf.continuous.comp continuous_subtype_val).dist
          ((isometry_smul UpperHalfSpace _).continuous.comp
            (hf.continuous.comp continuous_subtype_val))
      filter_upwards [hcont.tendsto s |>.eventually (eventually_lt_nhds (hm s))] with t ht
      exact eq_of_dist_smul_lt (hmemΓ _ _) (hmemΓ _ _) (hpar _ (hxX s) _).1 (hpar _ (hxX t) _).1
        (hpar _ (hxX s) _).2 (hpar _ (hxX t) _).2 ht (hm t)
    have hmidmem : d / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    have : PreconnectedSpace (Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
    set x₀ := x ⟨d / 2, hmidmem⟩
    set j := m ⟨d / 2, hmidmem⟩
    have hsame : ∀ s, y s = moebiusAtInfinity (ρ j) x₀ :=
      fun s => hconst.apply_eq_of_preconnectedSpace s ⟨d / 2, hmidmem⟩
    -- orbit points near the ends are high
    set u := (G x₀)⁻¹
    have hx₀ : x₀ ∈ X := hxX _
    have hGx : moebiusAtInfinity (G x₀) ∞ = x₀ := hG _ hx₀
    have hheight : ∀ (s : Ioo a b) (q : H), dist (ρ q • basePoint) (f s) ≤ C + 2 →
        T₁ x₀ ≤ (u • ρ (j⁻¹ * q) • basePoint).t := by
      intro s q hq
      set σ := (ρ j)⁻¹ * (ρ (m s) * ρ (τ (x s)) * (ρ (m s))⁻¹) * ρ j with hσ
      have hσmem : σ ∈ ρ.range := ⟨j⁻¹ * (m s * τ (x s) * (m s)⁻¹) * j, by simp [hσ]⟩
      have hσpar : (σ : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic :=
        (isParabolic_conj_iff' _ _).2 (hpar _ (hxX s) _).1
      have hσfix : moebiusAtInfinity σ (moebiusAtInfinity (G x₀) ∞) =
          moebiusAtInfinity (G x₀) ∞ := by
        have e := (hpar _ (hxX s) (m s)).2
        rw [show moebiusAtInfinity (ρ (m s)) (x s) = _ from hsame s] at e
        rw [hGx, hσ, moebiusAtInfinity_mul, moebiusAtInfinity_mul, e, moebiusAtInfinity_inv_apply]
      refine le_t_of_dist_smul_lt hσpar hσfix hη₀
        (hη₀le σ hσmem hσpar ⟨_, hσfix⟩ basePoint (by rw [dist_self]))
        (w := (ρ j)⁻¹ • f s) ?_ ?_
      · rw [hσ, mul_smul, mul_smul, dist_smul, smul_inv_smul]
        exact hm s
      · rw [map_mul, map_inv, mul_smul, dist_smul]
        exact hq
    set sA : Ioo a b := ⟨a + 1 / 2, by constructor <;> linarith⟩
    set sB : Ioo a b := ⟨b - 1 / 2, by constructor <;> linarith⟩
    have hkA : dist (ρ k • basePoint) (f sA) ≤ C + 2 := by
      have := dist_triangle (ρ k • basePoint) (f a') (f (a + 1 / 2))
      rw [hfd, abs_of_nonpos (by linarith)] at this
      show dist _ (f (a + 1 / 2)) ≤ _
      linarith
    have hlB : dist (ρ l • basePoint) (f sB) ≤ C + 2 := by
      have := dist_triangle (ρ l • basePoint) (f b') (f (b - 1 / 2))
      rw [hfd, abs_of_nonneg (by linarith)] at this
      show dist _ (f (b - 1 / 2)) ≤ _
      linarith
    have hmidle := hA x₀ hx₀ (j⁻¹ * k) (j⁻¹ * l) (hheight sA k hkA) (hheight sB l hlB)
    have edj : dist (ρ (j⁻¹ * k) • basePoint) (ρ (j⁻¹ * l) • basePoint) =
        dist (ρ k • basePoint) (ρ l • basePoint) := by
      rw [map_mul, map_mul, mul_smul, mul_smul, dist_smul]
    rw [hD.mul_left, edj] at hmidle
    obtain ⟨b1, -⟩ := hbd k a' ha'0 (by linarith) C hk
    obtain ⟨-, b3⟩ := hbd l b' (by linarith) hb'1 C hl
    have r1 := hrec 1 k (b1.trans (by linarith))
    have r3 := hrec l h (b3.trans (by linarith))
    have b2 : dist (ρ k • basePoint) (ρ l • basePoint) ≤ b - a + (2 * C + 2) := by
      have := dist_triangle4 (ρ k • basePoint) (f a') (f b') (ρ l • basePoint)
      rw [hfd, abs_of_nonpos (by linarith), dist_comm (f b')] at this
      linarith
    set ea := Real.exp (a / 2)
    set eb := Real.exp ((b - a) / 2)
    set ec := Real.exp ((d - b) / 2)
    have e1 : Real.exp (dist (ρ 1 • basePoint) (ρ k • basePoint) / 2) ≤ κ * ea := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e3 : Real.exp (dist (ρ l • basePoint) (ρ h • basePoint) / 2) ≤ κ * ec := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp (dist (ρ k • basePoint) (ρ l • basePoint) / 2) ≤ κ' * eb := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hea : 1 ≤ ea := Real.one_le_exp (by positivity)
    have hec : 1 ≤ ec := Real.one_le_exp (by linarith)
    have heb : 4 * κ ≤ eb := by
      rw [← Real.exp_log (by positivity : 0 < 4 * κ)]
      exact Real.exp_le_exp.2 (by linarith)
    have hprod : Real.exp (d / 2) = ea * eb * ec := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hw2 : (D k l : ℝ) ≤ A' * (κ' * eb) :=
      hmidle.trans (mul_le_mul (hA' x₀ hx₀) e2 (Real.exp_pos _).le (by linarith))
    rw [hprod]
    have t1 : (D 1 k : ℝ) ≤ Amax * (κ * ea) := r1.trans (mul_le_mul_of_nonneg_left e1 hmax.le)
    have t3 : (D l h : ℝ) ≤ Amax * (κ * ec) := r3.trans (mul_le_mul_of_nonneg_left e3 hmax.le)
    have hAA : 2 * A' * κ' ≤ Amax := by
      have : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg _
      linarith
    exact le_mul_of_split (by linarith [hcut k l]) hea hec (by linarith) heb hmax.le hAA
  refine ⟨Amax ^ 2, by positivity, fun h => ?_⟩
  have h1 := main ⌈dist basePoint (ρ h • basePoint)⌉₊ h (Nat.le_ceil _)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [entriesNormSq, normSq_entries_eq, Real.cosh_eq,
    show ((2 : ℕ) : ℝ) * (dist basePoint (ρ h • basePoint) / 2) =
      dist basePoint (ρ h • basePoint) by push_cast; ring]
  linarith [Real.exp_pos (-dist basePoint (ρ h • basePoint))]

end Kleinian.Jordan
