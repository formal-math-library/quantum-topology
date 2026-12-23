/-
Thin rings along a closed curve are knots.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Jacobi.Ring.Curve

/-!
# Thin rings are knots

A thin ring runs several times along a closed curve and is displaced from it by a small multiple of
a field that keeps the laps apart.  When the multiple is small enough, the ring is a knot.

## Main result

* `Published3.Links.ThinRing.exists_link`: the ring is a knot for all small distances.
-/

noncomputable section

open Filter Jacobi.ThinRing Real Set
open scoped ContDiff Manifold Topology

namespace Published3.Links.ThinRing

/-- A number is a multiple of `2π`, up to some laps of the ring and a rest of at most half a lap. -/
theorem exists_eq_add_lap {n : ℕ} (hn : 0 < n) (x : ℝ) : ∃ (m j : ℤ) (δ : ℝ),
    |j| ≤ n ∧ |δ| ≤ π / n ∧ x = j * (2 * π / n) + δ + m * (2 * π) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc : 0 < 2 * π / n := by positivity
  set r := round (x / (2 * π / n)) with hr
  have h1 := Int.emod_nonneg r (Int.natCast_ne_zero.2 hn.ne')
  have h2 := Int.emod_lt_of_pos r (Int.natCast_pos.2 hn)
  refine ⟨r / n, r % n, x - r * (2 * π / n), abs_le.2 ⟨by omega, h2.le⟩, ?_, ?_⟩
  · have h := abs_sub_round (x / (2 * π / n))
    rw [← hr, show x / (2 * π / n) - r = (x - r * (2 * π / n)) / (2 * π / n) by field_simp,
      abs_div, abs_of_pos hc, div_le_iff₀ hc] at h
    exact h.trans_eq (by ring)
  · have h : ((n * (r / n) + r % n : ℤ) : ℝ) = r := congrArg _ (Int.mul_ediv_add_emod r n)
    push_cast at h
    rw [← h]
    field_simp
    ring

/-- **Thin rings are knots** for all small distances from their base. -/
theorem exists_link (R : RingData) : ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
    ∃ C : Knot.Link 𝓘(ℝ, Space) Space 1, C 0 = ringCurve R ε := by
  obtain ⟨a, ε₀, ha, hε₀, h⟩ := exists_step_lowerBound R
  have hn : (R.laps : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
  refine ⟨ε₀, hε₀, fun ε hε => ⟨.ofContDiff (fun _ => ringCurve R ε)
    (fun _ => contDiff_ringCurve R ε) (fun _ => periodic_ringCurve R ε) (fun _ t h0 => ?_)
    fun i j s t hst => ⟨Subsingleton.elim i j, ?_⟩, rfl⟩⟩
  · have hd := ((contDiff_ringCurve R ε).differentiable (by simp) t).hasDerivAt
    rw [h0, hasDerivAt_iff_isLittleO_nhds_zero] at hd
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), |x| ≤ π / R.laps := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (ε := π / R.laps)
        (div_pos pi_pos (Nat.cast_pos.2 R.laps_pos))] with x hx
      simpa using hx
    obtain ⟨x, ⟨hx1, hx2⟩, hx0⟩ := (((hd.def (half_pos ha)).and h2).filter_mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
    have h3 := h 0 t x ε (by simp) hx2 hε.1 hε.2
    rw [← ringCurve_sub, if_pos (dvd_zero _), Int.cast_zero, zero_mul, add_zero] at h3
    rw [smul_zero, sub_zero, norm_eq_abs] at hx1
    have h4 : 0 < |x| := abs_pos.2 hx0
    nlinarith
  · obtain ⟨m, j, δ, hj, hδ, e⟩ := exists_eq_add_lap R.laps_pos (s - t)
    have h3 := h j t δ ε hj hδ hε.1 hε.2
    have h4 : ringCurve R ε (t + j * (2 * π / R.laps) + δ) = ringCurve R ε s := by
      rw [← (periodic_ringCurve R ε).int_mul m]
      congr 1
      linear_combination -e
    rw [← ringCurve_sub, h4, hst, sub_self, norm_zero] at h3
    have h5 := nonpos_of_mul_nonpos_right h3 ha
    split_ifs at h5 with hd
    · obtain ⟨k, rfl⟩ := hd
      refine ⟨k + m, ?_⟩
      rw [e, abs_nonpos_iff.1 h5]
      push_cast
      field_simp
      ring
    · exact absurd ((le_max_right _ _).trans h5) hε.1.not_ge

end Published3.Links.ThinRing
