/-
A quasi-geodesic line lies near a line of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.Morse
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Bi-infinite quasi-geodesics

A bi-infinite quasi-geodesic sequence stays near a line, and an isometry takes it near the
vertical axis, running upwards.

* `Hyperbolic.HalfSpaceModel.IsQuasiLine`: the hypothesis on the sequence.
* `Hyperbolic.HalfSpaceModel.exists_nearLine_range`: it stays near a line.
* `Hyperbolic.HalfSpaceModel.exists_isometry_upwards`: an isometry takes it near the axis.
* `Hyperbolic.HalfSpaceModel.coarse_le_of_le`: an upward coarse line increases up to a constant.
-/

open Real Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- A sequence indexed by `ℤ` with steps at most `S` and distances at least `|i - j| / L - C`. -/
structure IsQuasiLine (S L C : ℝ) (q : ℤ → HalfSpaceModel n) : Prop where
  step : ∀ i, dist (q i) (q (i + 1)) ≤ S
  sep : ∀ i j, i ≤ j → ((j - i : ℤ) : ℝ) / L - C ≤ dist (q i) (q j)

theorem IsQuasiLine.map {S L C : ℝ} {q : ℤ → HalfSpaceModel n} (h : IsQuasiLine S L C q)
    (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) : IsQuasiLine S L C fun i => g (q i) :=
  ⟨fun i => by rw [IsometryEquiv.dist_eq]; exact h.step i,
    fun i j hij => by rw [IsometryEquiv.dist_eq]; exact h.sep i j hij⟩

/-- A finite piece of a line near a point `p` has an end within a bounded distance of `p`. -/
theorem norm_le_of_near_circle {D : ℝ} (hD : 0 ≤ D) {u v : EuclideanSpace ℝ (Fin n)}
    (huv : ‖u‖ ≤ ‖v‖) {p : HalfSpaceModel n} (h : rad u p * rad v p ≤ D * (p.height * ‖u - v‖)) :
    ‖u‖ ≤ max (2 * ‖horiz p‖) (8 * D * p.height) := by
  by_contra hc
  simp only [max_lt_iff, not_le] at hc
  obtain ⟨h1, h2⟩ := hc
  have hu : ‖u‖ / 2 ≤ rad u p := by
    have := norm_horiz_sub_le_rad u p
    have := norm_sub_norm_le u (horiz p)
    rw [norm_sub_rev] at this
    linarith
  have hv : ‖v‖ / 2 ≤ rad v p := by
    have := norm_horiz_sub_le_rad v p
    have := norm_sub_norm_le v (horiz p)
    rw [norm_sub_rev] at this
    linarith
  have hsub : ‖u - v‖ ≤ 2 * ‖v‖ := (norm_sub_le u v).trans (by linarith)
  have hvpos : 0 < ‖v‖ := by linarith [norm_nonneg (horiz p)]
  have h3 := mul_le_mul hu hv (by positivity) (rad_pos u p).le
  have h4 : D * (p.height * ‖u - v‖) ≤ D * (p.height * (2 * ‖v‖)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub (height_pos' p).le) hD
  nlinarith

theorem continuous_rad (p : HalfSpaceModel n) :
    Continuous fun u : EuclideanSpace ℝ (Fin n) => rad u p := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
  exact abs_rad_sub_rad_le u v p

/-- A bi-infinite quasi-geodesic sequence stays near a line. -/
theorem exists_nearLine_range (S L C : ℝ) (hL : 0 < L) :
    ∃ D, 1 ≤ D ∧ ∀ q : ℤ → HalfSpaceModel n, IsQuasiLine S L C q →
      NearLine D (Set.range q) := by
  obtain ⟨D, hD1, hD⟩ := exists_near_line_of_quasiGeodesic (n := n) S L C hL
  refine ⟨D, hD1, fun q hq => ?_⟩
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  have hN : ∀ N : ℕ, NearLine D (q '' Set.Icc (-(N : ℤ)) N) := fun N =>
    hD q _ _ (fun i _ _ => hq.step i) fun i j _ hij _ => hq.sep i j hij
  have hmem : ∀ (k : ℤ) (N : ℕ), k.natAbs ≤ N → q k ∈ q '' Set.Icc (-(N : ℤ)) N := fun k N h =>
    ⟨k, ⟨by omega, by omega⟩, rfl⟩
  by_cases hvert : ∃ᶠ N : ℕ in atTop,
      ∃ u : EuclideanSpace ℝ (Fin n), ∀ p ∈ q '' Set.Icc (-(N : ℤ)) N, rad u p ≤ D * p.height
  · -- infinitely many vertical lines
    obtain ⟨φ, hφ, hu⟩ := extraction_of_frequently_atTop hvert
    choose u hu using hu
    have hb : ∀ N, u N ∈ Metric.closedBall (horiz (q 0)) (D * (q 0).height) := fun N => by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact (norm_horiz_sub_le_rad _ _).trans (hu N _ (hmem 0 _ (by simp)))
    obtain ⟨u₀, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hb
    refine Or.inl ⟨u₀, ?_⟩
    rintro p ⟨k, rfl⟩
    refine le_of_tendsto (((continuous_rad (q k)).tendsto u₀).comp hlim) ?_
    filter_upwards [eventually_ge_atTop k.natAbs] with N hN'
    exact hu (ψ N) _ (hmem k _ (hN'.trans ((hψ.id_le N).trans (hφ.id_le (ψ N)))))
  · -- from some index on, half-circles, ordered by the norms of their ends
    rw [not_frequently] at hvert
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hvert
    have hcirc : ∀ N : ℕ, ∃ u v : EuclideanSpace ℝ (Fin n), u ≠ v ∧ ‖u‖ ≤ ‖v‖ ∧
        ∀ p ∈ q '' Set.Icc (-((N + N₀ : ℕ) : ℤ)) ((N + N₀ : ℕ) : ℤ),
          rad u p * rad v p ≤ D * (p.height * ‖u - v‖) := by
      intro N
      obtain ⟨u, hu⟩ | ⟨u, v, huv, h⟩ := hN (N + N₀)
      · exact absurd ⟨u, hu⟩ (hN₀ _ (by omega))
      rcases le_total ‖u‖ ‖v‖ with hle | hle
      · exact ⟨u, v, huv, hle, h⟩
      · exact ⟨v, u, huv.symm, hle, fun p hp => by rw [mul_comm, norm_sub_rev]; exact h p hp⟩
    choose u v huv hle hw using hcirc
    have hb : ∀ N, u N ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
        (max (2 * ‖horiz (q 0)‖) (8 * D * (q 0).height)) := fun N => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact norm_le_of_near_circle hD0 (hle N) (hw N _ (hmem 0 _ (by simp)))
    obtain ⟨u₀, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hb
    have hmemψ : ∀ (k : ℤ) (N : ℕ), k.natAbs ≤ N →
        q k ∈ q '' Set.Icc (-((ψ N + N₀ : ℕ) : ℤ)) ((ψ N + N₀ : ℕ) : ℤ) := fun k N h =>
      hmem k _ (by have := hψ.id_le N; simp only [id_eq] at this; omega)
    by_cases hv : ∃ R, ∃ᶠ N in atTop, v (ψ N) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · obtain ⟨R, hR⟩ := hv
      obtain ⟨v₀, -, χ, hχ, hlimv⟩ :=
        tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hR
      have hlimu := hlim.comp hχ.tendsto_atTop
      have key : ∀ k, rad u₀ (q k) * rad v₀ (q k) ≤ D * ((q k).height * ‖u₀ - v₀‖) := by
        intro k
        refine le_of_tendsto_of_tendsto
          ((((continuous_rad (q k)).tendsto u₀).comp hlimu).mul
            (((continuous_rad (q k)).tendsto v₀).comp hlimv))
          (((hlimu.sub hlimv).norm.const_mul _).const_mul D) ?_
        filter_upwards [eventually_ge_atTop k.natAbs] with N hN'
        exact hw _ _ (hmemψ k _ (hN'.trans (hχ.id_le N)))
      have hne : u₀ ≠ v₀ := fun h => by
        have := key 0
        rw [h, sub_self, norm_zero, mul_zero, mul_zero] at this
        exact absurd this (not_le.2 (mul_pos (rad_pos _ _) (rad_pos _ _)))
      refine Or.inr ⟨u₀, v₀, hne, ?_⟩
      rintro p ⟨k, rfl⟩
      exact key k
    · simp only [not_exists, not_frequently, Metric.mem_closedBall, dist_zero_right, not_le] at hv
      have hvtop : Tendsto (fun N => ‖v (ψ N)‖) atTop atTop :=
        tendsto_atTop.2 fun R => (hv R).mono fun N hN' => hN'.le
      have hsub : Tendsto (fun N => ‖u (ψ N) - v (ψ N)‖) atTop atTop := by
        refine tendsto_atTop_mono (fun N => ?_)
          (tendsto_atTop_add_const_right _ (-(max (2 * ‖horiz (q 0)‖) (8 * D * (q 0).height))) hvtop)
        have h1 := norm_sub_norm_le (v (ψ N)) (u (ψ N))
        rw [norm_sub_rev] at h1
        have h2 := hb (ψ N)
        rw [Metric.mem_closedBall, dist_zero_right] at h2
        linarith
      refine Or.inl ⟨u₀, ?_⟩
      rintro p ⟨k, rfl⟩
      have hr := ((continuous_rad (q k)).tendsto u₀).comp hlim
      have hlhs : Tendsto
          (fun N => rad (u (ψ N)) (q k) * (1 - rad (u (ψ N)) (q k) / ‖u (ψ N) - v (ψ N)‖))
          atTop (𝓝 (rad u₀ (q k) * (1 - 0))) :=
        hr.mul (tendsto_const_nhds.sub (hr.div_atTop hsub))
      rw [sub_zero, mul_one] at hlhs
      refine le_of_tendsto hlhs ?_
      filter_upwards [eventually_ge_atTop k.natAbs, hsub.eventually_gt_atTop 0] with N hN' hpos
      have h1 := hw (ψ N) _ (hmemψ k _ hN')
      have h2 := norm_sub_le_rad_add (u (ψ N)) (v (ψ N)) (q k)
      have hu0 := rad_pos (u (ψ N)) (q k)
      rw [one_sub_div hpos.ne', ← mul_div_assoc, div_le_iff₀ hpos]
      nlinarith

/-- The logarithmic position along the axis of a quasi-line near the axis is a coarse line. -/
theorem logNorm_coarse {S L C A : ℝ} {q : ℤ → HalfSpaceModel n} (hq : IsQuasiLine S L C q)
    (hA : 0 ≤ A) (hnear : ∀ i, axisCosh (q i) ≤ cosh A) :
    (∀ i, |logNorm (q i) - logNorm (q (i + 1))| ≤ √(2 * (cosh S - 1))) ∧
      ∀ i j, i ≤ j → ((j - i : ℤ) : ℝ) / L - (C + 2 * A) ≤ |logNorm (q i) - logNorm (q j)| := by
  refine ⟨fun i => (abs_logNorm_sub_le (hq.step i) one_pos (one_le_axisCosh _)
    (one_le_axisCosh _)).trans_eq (div_one _), fun i j hij => ?_⟩
  have h1 := hq.sep i j hij
  have h2 := dist_le_logNorm_add hA (hnear i) (hnear j)
  linarith

theorem axisCosh_inversion (p : HalfSpaceModel n) : axisCosh (inversion p) = axisCosh p := by
  have hp := norm_coe_pos p
  rw [axisCosh, axisCosh, height_inversion, inversion_apply_coe, norm_smul, norm_inv, norm_pow,
    norm_norm]
  field_simp

theorem logNorm_inversion (p : HalfSpaceModel n) : logNorm (inversion p) = -logNorm p := by
  have hp := norm_coe_pos p
  rw [logNorm, logNorm, inversion_apply_coe, norm_smul, norm_inv, norm_pow, norm_norm, ← log_inv]
  congr 1
  field_simp

theorem le_cosh_self (D : ℝ) : D ≤ cosh D := by
  have := sq_div_two_le_cosh_sub_one D
  nlinarith [sq_nonneg (D - 1)]

/-- An isometry takes a quasi-line near the vertical axis, with its end at `+∞` at the top. -/
theorem exists_isometry_upwards (S L C : ℝ) (hL : 0 < L) :
    ∃ A, 0 ≤ A ∧ ∀ q : ℤ → HalfSpaceModel n, IsQuasiLine S L C q →
      ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, (∀ i, axisCosh (g (q i)) ≤ cosh A) ∧
        Tendsto (fun i => logNorm (g (q i))) atTop atTop ∧
        Tendsto (fun i => logNorm (g (q i))) atBot atBot := by
  obtain ⟨D, hD1, hD⟩ := exists_nearLine_range (n := n) S L C hL
  refine ⟨D, zero_le_one.trans hD1, fun q hq => ?_⟩
  have hcD := le_cosh_self D
  obtain ⟨g, hg⟩ : ∃ g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      ∀ i, axisCosh (g (q i)) ≤ cosh D := by
    obtain ⟨u, hu⟩ | ⟨u, v, huv, h⟩ := hD q hq
    · refine ⟨horizTranslation (-u), fun i => ?_⟩
      rw [axisCosh_horizTranslation, div_le_iff₀ (height_pos' _)]
      exact (hu _ ⟨i, rfl⟩).trans (mul_le_mul_of_nonneg_right hcD (height_pos' _).le)
    · refine ⟨halfCircleToAxis u v, fun i => ?_⟩
      have huv' : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
      rw [axisCosh_halfCircleToAxis huv, div_le_iff₀ (mul_pos (height_pos' _) huv')]
      exact (h _ ⟨i, rfl⟩).trans
        (mul_le_mul_of_nonneg_right hcD (mul_pos (height_pos' _) huv').le)
  obtain ⟨h1, h2⟩ := logNorm_coarse (hq.map g) (zero_le_one.trans hD1) hg
  rcases ends_of_coarse_line hL h1 h2 with h | h
  · exact ⟨g, hg, h.1, h.2⟩
  · refine ⟨g.trans inversion, fun i => ?_, ?_, ?_⟩
    · rw [IsometryEquiv.trans_apply, axisCosh_inversion]
      exact hg i
    · simp only [IsometryEquiv.trans_apply, logNorm_inversion]
      exact tendsto_neg_atBot_atTop.comp h.1
    · simp only [IsometryEquiv.trans_apply, logNorm_inversion]
      exact tendsto_neg_atTop_atBot.comp h.2

/-- A coarse line that goes downwards at `-∞` increases up to a bounded error. -/
theorem coarse_le_of_le {x : ℤ → ℝ} {E L C : ℝ} (hL : 0 < L)
    (hstep : ∀ i, |x i - x (i + 1)| ≤ E)
    (hsep : ∀ i j, i ≤ j → ((j - i : ℤ) : ℝ) / L - C ≤ |x i - x j|)
    (hbot : Tendsto x atBot atBot) {i j : ℤ} (hij : i ≤ j) :
    x i ≤ x j + (L * (|C| + E) * E + E) := by
  have hE : 0 ≤ E := (abs_nonneg _).trans (hstep 0)
  by_contra hc
  push Not at hc
  have hij' : x j < x i := by
    have : 0 ≤ L * (|C| + E) * E + E := by positivity
    linarith
  classical
  obtain ⟨M, hM⟩ : ∃ M : ℕ, x (i - M) ≤ x j := by
    obtain ⟨T, hT⟩ := eventually_atBot.1 (hbot.eventually_le_atBot (x j))
    exact ⟨(i - T).toNat, hT _ (by omega)⟩
  have hex : ∃ M : ℕ, x (i - M) ≤ x j := ⟨M, hM⟩
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
    have := Nat.find_spec hex
    rw [h, Nat.cast_zero, sub_zero] at this
    linarith
  have h1 : x (i - (m + 1 : ℕ)) ≤ x j := hm ▸ Nat.find_spec hex
  have h2 : x j < x (i - m) := not_le.1 (Nat.find_min hex (by omega))
  have h3 := hstep (i - (m + 1 : ℕ))
  rw [show i - ((m + 1 : ℕ) : ℤ) + 1 = i - m by push_cast; ring] at h3
  set k := i - ((m + 1 : ℕ) : ℤ) with hk
  have h4 : |x k - x j| ≤ E := by
    rw [abs_le] at h3 ⊢
    constructor <;> linarith
  have h5 := hsep k j (by omega)
  have h6 : ((j - k : ℤ) : ℝ) ≤ L * (|C| + E) := by
    rw [div_sub' hL.ne', div_le_iff₀ hL] at h5
    nlinarith [le_abs_self C]
  have h7 : |x i - x k| ≤ (m + 1 : ℕ) * E := by
    have h8 := abs_sub_le_of_steps (x := x) (a := k) (m + 1) fun l _ _ => hstep l
    rw [show k + ((m + 1 : ℕ) : ℤ) = i by omega, abs_sub_comm] at h8
    exact h8
  have h9 : ((m + 1 : ℕ) : ℝ) * E ≤ L * (|C| + E) * E := by
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h6) hE
    have : ((m + 1 : ℕ) : ℤ) ≤ j - k := by omega
    exact_mod_cast this
  rw [abs_le] at h4 h7
  linarith

end Hyperbolic.HalfSpaceModel

end
