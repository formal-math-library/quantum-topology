/-
Local geodesics of hyperbolic 3-space, and geodesics that approach the vertical line.
-/
import Canon.Lemmas.Hyperbolic.GeodesicUnique

/-!
# Local geodesics of hyperbolic 3-space

A map of an interval that preserves distances below a fixed scale is the restriction of a geodesic
line.  An image of the vertical line over `0` that approaches it upwards is a vertical line at the
same heights.

## Main results

* `Hyperbolic.Geodesic.exists_isometry_eqOn_of_local`: local geodesics are geodesics.
* `Hyperbolic.Geodesic.exists_smul_eq_axisPoint`: every geodesic line is carried to the vertical
  line, with its parameter.
* `Hyperbolic.Geodesic.smul_axisPoint_of_tendsto`: the geodesics asymptotic to the vertical line.
-/

open ComplexConjugate Matrix Filter Set
open scoped Topology

noncomputable section

namespace Hyperbolic.Geodesic

open UpperHalfSpace

/-- **A local geodesic is a geodesic**: if `q` preserves the distances below `η` of the parameters
in an interval, it agrees there with a geodesic line. -/
theorem exists_isometry_eqOn_of_local {J : Set ℝ} (hJ : J.OrdConnected) {q : ℝ → UpperHalfSpace}
    {η : ℝ} (hη : 0 < η)
    (h : ∀ u ∈ J, ∀ v ∈ J, |u - v| < η → dist (q u) (q v) = |u - v|) :
    ∃ γ : ℝ → UpperHalfSpace, Isometry γ ∧ EqOn q γ J := by
  by_cases hsub : J.Subsingleton
  · rcases J.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · obtain ⟨γ, hγ, -, -⟩ := exists_isometry_geodesic (q 0) (q 0)
      exact ⟨γ, hγ, eqOn_empty _ _⟩
    obtain ⟨γ, hγ, h0, -⟩ := exists_isometry_geodesic (q u₀) (q u₀)
    refine ⟨fun u => γ (u - u₀), Isometry.of_dist_eq fun a b => ?_, fun u hu => ?_⟩
    · rw [hγ.dist_eq, dist_sub_right]
    · simp [hsub hu hu₀, h0]
  obtain ⟨u₀, hu₀, u₂, hu₂, hlt⟩ : ∃ a ∈ J, ∃ b ∈ J, a < b := by
    rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨a, ha, b, hb, hne⟩ := hsub
    rcases hne.lt_or_gt with hab | hab
    exacts [⟨a, ha, b, hb, hab⟩, ⟨b, hb, a, ha, hab⟩]
  set u₁ := min u₂ (u₀ + η / 3)
  have hu₁lt : u₀ < u₁ := lt_min hlt (by linarith)
  have hu₁le : u₁ ≤ u₀ + η / 3 := min_le_right _ _
  have hu₁ : u₁ ∈ J := hJ.out hu₀ hu₂ ⟨hu₁lt.le, min_le_left _ _⟩
  obtain ⟨γ₀, hγ₀, h0, h1⟩ := exists_isometry_geodesic (q u₀) (q u₁)
  rw [h u₀ hu₀ u₁ hu₁ (by rw [abs_sub_lt_iff]; constructor <;> linarith), abs_sub_comm,
    abs_of_pos (sub_pos.2 hu₁lt)] at h1
  set γ := fun u => γ₀ (u - u₀)
  have hγ : Isometry γ := Isometry.of_dist_eq fun a b => by
    simp only [γ]; rw [hγ₀.dist_eq, dist_sub_right]
  have e0 : q u₀ = γ u₀ := by simp [γ, h0]
  have e1 : q u₁ = γ u₁ := h1.symm
  refine ⟨γ, hγ, ?_⟩
  -- a point is fixed by two nearby points where the maps agree
  have step : ∀ {w w' u : ℝ}, w ∈ J → w' ∈ J → u ∈ J → w ≠ w' → |u - w| < η → |u - w'| < η →
      q w = γ w → q w' = γ w' → q u = γ u := fun {w w' u} hw hw' hu hne h₁ h₂ ew ew' => by
    refine eq_of_dist_eq_of_isometry hγ hne ?_ ?_
    · rw [← ew, h u hu w hw h₁, ew, hγ.dist_eq, Real.dist_eq]
    · rw [← ew', h u hu w' hw' h₂, ew', hγ.dist_eq, Real.dist_eq]
  suffices key : ∀ n : ℕ, ∀ u ∈ J, |u - u₀| ≤ ((n : ℝ) + 1) * (η / 3) → q u = γ u by
    intro u hu
    obtain ⟨n, hn⟩ := exists_nat_ge (|u - u₀| / (η / 3))
    refine key n u hu ?_
    rw [div_le_iff₀ (by positivity)] at hn
    linarith
  intro n
  induction n with
  | zero =>
    intro u hu hle
    rw [Nat.cast_zero, zero_add, one_mul, abs_le] at hle
    exact step hu₀ hu₁ hu hu₁lt.ne (by rw [abs_sub_lt_iff]; constructor <;> linarith)
      (by rw [abs_sub_lt_iff]; constructor <;> linarith) e0 e1
  | succ n ih =>
    intro u hu hle
    rcases le_or_gt |u - u₀| (((n : ℝ) + 1) * (η / 3)) with hcase | hcase
    · exact ih u hu hcase
    set d := u - u₀ with hd
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd0 : d ≠ 0 := by
      intro e
      rw [e, abs_zero] at hcase
      nlinarith
    have mem : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → u₀ + θ * d ∈ J := fun θ hθ hθ1 => by
      rcases le_total 0 d with hd' | hd'
      · refine hJ.out hu₀ hu ⟨by nlinarith, ?_⟩
        nlinarith [mul_le_of_le_one_left hd' hθ1]
      · refine hJ.out hu hu₀ ⟨?_, by nlinarith⟩
        nlinarith [mul_le_mul_of_nonpos_right hθ1 hd']
    push_cast at hle
    have good : ∀ θ : ℝ, 0 ≤ θ → θ ≤ ((n : ℝ) + 1) / (n + 2) → ((n : ℝ) + 1 / 2) / (n + 2) ≤ θ →
        q (u₀ + θ * d) = γ (u₀ + θ * d) ∧ |u - (u₀ + θ * d)| < η := fun θ hθ0 hθ hθ' => by
      rw [le_div_iff₀ (by positivity)] at hθ
      rw [div_le_iff₀ (by positivity)] at hθ'
      have h1 : θ ≤ 1 := by nlinarith
      refine ⟨ih _ (mem θ hθ0 h1) ?_, ?_⟩
      · rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hθ0]
        nlinarith [abs_nonneg d]
      · rw [show u - (u₀ + θ * d) = (1 - θ) * d by rw [hd]; ring, abs_mul,
          abs_of_nonneg (by linarith : 0 ≤ 1 - θ)]
        nlinarith [abs_nonneg d]
    obtain ⟨g1, l1⟩ := good (((n : ℝ) + 1) / (n + 2)) (by positivity) le_rfl
      (div_le_div_of_nonneg_right (by linarith) (by positivity))
    obtain ⟨g2, l2⟩ := good (((n : ℝ) + 1 / 2) / (n + 2)) (by positivity)
      (div_le_div_of_nonneg_right (by linarith) (by positivity)) le_rfl
    refine step (mem _ (by positivity) ?_) (mem _ (by positivity) ?_) hu ?_ l1 l2 g1 g2
    · rw [div_le_one (by positivity)]; linarith
    · rw [div_le_one (by positivity)]; linarith
    · intro e
      have := mul_right_cancel₀ hd0 (add_left_cancel e)
      rw [div_left_inj' (by positivity)] at this
      linarith

/-- A diagonal matrix moves the vertical line along itself. -/
theorem exists_smul_axisPoint_add (c : ℝ) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, ∀ u, g • axisPoint u = axisPoint (u + c) := by
  obtain ⟨g, hg⟩ : ∃ g : SpecialLinearGroup (Fin 2) ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.exp (c / 2) : ℂ), 0; 0, (Real.exp (-(c / 2)) : ℂ)] :=
    ⟨⟨_, by rw [det_fin_two_of, ← Complex.ofReal_mul, ← Real.exp_add]; simp⟩, rfl⟩
  refine ⟨g, fun u => UpperHalfSpace.ext ?_ ?_⟩
  · rw [smul_z_of_lower_left_eq_zero g (by rw [hg]; simp), hg]
    simp [axisPoint]
  · rw [smul_t_of_lower_left_eq_zero g (by rw [hg]; simp), hg]
    simp only [axisPoint, mk_t, of_apply, cons_val', cons_val_one, cons_val_fin_one,
      Complex.normSq_ofReal]
    rw [← Real.exp_add, ← Real.exp_sub]
    ring_nf

/-- A half turn reverses the vertical line. -/
theorem exists_smul_axisPoint_neg :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, ∀ u, g • axisPoint u = axisPoint (-u) := by
  obtain ⟨g, hg⟩ : ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      (g : Matrix (Fin 2) (Fin 2) ℂ) = !![0, Complex.I; Complex.I, 0] :=
    ⟨⟨_, by rw [det_fin_two_of]; simp⟩, rfl⟩
  refine ⟨g, fun u => UpperHalfSpace.ext ?_ ?_⟩
  · rw [smul_z_of_z_eq_zero g (by rfl : (axisPoint u).z = 0), hg]
    simp [axisPoint]
  · rw [smul_t_of_z_eq_zero g (by rfl : (axisPoint u).z = 0), hg]
    simp [axisPoint, Real.exp_neg, sq]

/-- Every geodesic line is the vertical line moved by an isometry. -/
theorem exists_smul_eq_axisPoint {γ : ℝ → UpperHalfSpace} (hγ : Isometry γ) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, ∀ u, g • γ u = axisPoint u := by
  obtain ⟨g, hg⟩ := exists_range_eq_image_axis_of_isometry hγ
  have hmem : ∀ u, ∃ s, γ u = g • axisPoint s := fun u => by
    have h : γ u ∈ (fun p : UpperHalfSpace => g • p) '' {p | p.z = 0} := hg ▸ mem_range_self u
    rw [← range_axisPoint] at h
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := h
    exact ⟨s, hs.symm⟩
  obtain ⟨α, hα⟩ := hmem 0
  obtain ⟨β, hβ⟩ := hmem 1
  have h1 := hγ.dist_eq 0 1
  rw [hα, hβ, dist_smul, dist_axisPoint, Real.dist_eq, zero_sub, abs_neg, abs_one] at h1
  set δ : ℝ → UpperHalfSpace := fun u => g • axisPoint (α + (β - α) * u)
  have hδ : Isometry δ := Isometry.of_dist_eq fun a b => by
    simp only [δ]
    rw [dist_smul, dist_axisPoint, show α + (β - α) * a - (α + (β - α) * b) = (β - α) * (a - b) by
      ring, abs_mul, abs_sub_comm β α, h1, one_mul, Real.dist_eq]
  have e0 : γ 0 = δ 0 := by simp [δ, hα]
  have e1 : γ 1 = δ 1 := by simp [δ, hβ]
  have heq : ∀ u, γ u = δ u := fun u => eq_of_dist_eq_of_isometry hδ (zero_ne_one' ℝ)
    (by rw [← e0, hγ.dist_eq, e0, hδ.dist_eq]) (by rw [← e1, hγ.dist_eq, e1, hδ.dist_eq])
  rcases (abs_eq zero_le_one).1 h1 with hσ | hσ
  · obtain ⟨k, hk⟩ := exists_smul_axisPoint_add (-α)
    obtain ⟨j, hj⟩ := exists_smul_axisPoint_neg
    refine ⟨j * k * g⁻¹, fun u => ?_⟩
    rw [heq, mul_smul, mul_smul]
    simp only [δ, inv_smul_smul, hk, hj]
    rw [show β - α = -1 by linarith]
    ring_nf
  · obtain ⟨k, hk⟩ := exists_smul_axisPoint_add (-α)
    refine ⟨k * g⁻¹, fun u => ?_⟩
    rw [heq, mul_smul]
    simp only [δ, inv_smul_smul, hk]
    rw [show β - α = 1 by linarith]
    ring_nf

/-- An image of the vertical line that approaches it upwards is vertical, at the same heights. -/
theorem smul_axisPoint_of_tendsto (g : SpecialLinearGroup (Fin 2) ℂ)
    (h : Tendsto (fun u => dist (g • axisPoint u) (axisPoint u)) atTop (𝓝 0)) :
    ∃ z : ℂ, ∀ u, g • axisPoint u = mk z (Real.exp u) (Real.exp_pos u) := by
  have hlog : Tendsto (fun u => Real.log (Complex.normSq (g 1 1) +
      Complex.normSq (g 1 0) * Real.exp u ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun u => ?_) h
    refine le_trans (le_of_eq ?_) (abs_log_t_sub_log_t_le _ _)
    rw [smul_t_of_z_eq_zero g (by rfl : (axisPoint u).z = 0),
      show (axisPoint u).t = Real.exp u from rfl,
      Real.log_div (Real.exp_pos u).ne' (denom_pos g (Real.exp_pos u)).ne', Real.norm_eq_abs,
      sub_sub_cancel_left, abs_neg]
  have hc : g 1 0 = 0 := by
    by_contra hc
    have hpos := Complex.normSq_pos.mpr hc
    refine not_tendsto_atTop_of_tendsto_nhds hlog (Real.tendsto_log_atTop.comp ?_)
    refine tendsto_atTop_add_const_left atTop _ (Tendsto.const_mul_atTop hpos ?_)
    exact (tendsto_pow_atTop two_ne_zero).comp Real.tendsto_exp_atTop
  have hd : Complex.normSq (g 1 1) = 1 := by
    have h2 := hlog
    simp only [hc, map_zero, zero_mul, add_zero] at h2
    have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
    have hpos : 0 < Complex.normSq (g 1 1) := by
      have := denom_pos g one_pos
      simpa [hc] using this
    exact Real.eq_one_of_pos_of_log_eq_zero hpos h3.symm
  refine ⟨g 0 1 / g 1 1, fun u => UpperHalfSpace.ext ?_ ?_⟩
  · rw [smul_z_of_lower_left_eq_zero g hc]
    simp [axisPoint]
  · rw [smul_t_of_lower_left_eq_zero g hc, hd]
    simp [axisPoint]

end Hyperbolic.Geodesic
