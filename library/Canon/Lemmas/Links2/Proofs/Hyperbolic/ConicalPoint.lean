import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.IdealVertex
import Canon.Lemmas.Kleinian.ConicalCriterion
import Canon.Published2.Hyperbolic.ConicalLimitPoint

/-!
# Conical points of a group of matrices

The proofs call a point `z` of the plane conical for a subgroup of `SL(2, ℂ)` when at arbitrarily
small scales an element of the group brings the map `w ↦ z + r * w` back to a bounded set of
matrices. These are the official conical limit points of the group of isometries of hyperbolic
3-space.

## Main results

* `Published2.Links.Hyperbolic.isConicalLimitPointWith` and
  `Published2.Links.Hyperbolic.isConicalWith`: the notions with a constant agree up to a change of
  the constant.
* `Published2.Links.Hyperbolic.isConical_iff`: the conical points.
-/

open Complex Filter Hyperbolic Kleinian Topology
open scoped MatrixGroups NNReal

namespace Published2.Links.Hyperbolic

/-- The points `(w, t)` of a geodesic ray that ends at the point `z` of the plane lie in the cone
`‖w - z‖ ≤ t` from some time on. -/
theorem eventually_normSq_sub_le {c : ℝ≥0 → UpperHalfSpace} (hc : Isometry c) {z : ℂ}
    (h : Tendsto c atTop (idealNhds (z : OnePoint ℂ))) :
    ∀ᶠ s in atTop, normSq ((c s).z - z) ≤ (c s).t ^ 2 := by
  have hd (a b : ℝ≥0) : dist (c a) (c b) = |(a : ℝ) - b| := by rw [hc.dist_eq, NNReal.dist_eq]
  have hpt := tendsto_idealNhds_coe_iff.1 h
  have ht : Tendsto (fun u => (c u).t) atTop (𝓝 0) := (continuous_snd.tendsto _).comp hpt
  have hlim (x : UpperHalfSpace) :
      Tendsto (fun u => (c u).t * (2 * Real.cosh (dist x (c u)))) atTop
        (𝓝 ((normSq (x.z - z) + x.t ^ 2) / x.t)) := by
    have hx := x.t_pos.ne'
    have hcont : Continuous fun q : ℂ × ℝ =>
        2 * q.2 + (normSq (x.z - q.1) + (x.t - q.2) ^ 2) / x.t := by fun_prop
    have := (hcont.tendsto (z, 0)).comp hpt
    simp only [mul_zero, sub_zero, zero_add] at this
    refine this.congr fun u => ?_
    have hu := (c u).t_pos.ne'
    rw [UpperHalfSpace.cosh_dist, Function.comp_apply]
    field_simp
  set P := (normSq ((c 0).z - z) + (c 0).t ^ 2) / (c 0).t
  have hP : 0 < P := div_pos (add_pos_of_nonneg_of_pos (normSq_nonneg _) (pow_pos (c 0).t_pos 2))
    (c 0).t_pos
  have hcosh (u : ℝ≥0) : 2 * Real.cosh (dist (c 0) (c u)) = Real.exp u + Real.exp (-u) := by
    rw [hd, NNReal.coe_zero, zero_sub, abs_neg, Real.cosh_abs, Real.cosh_eq]
    ring
  -- the distance from the line over `z` in terms of the height
  have hle (s : ℝ≥0) :
      (normSq ((c s).z - z) + (c s).t ^ 2) / (c s).t ≤ Real.exp (-s) * P := by
    refine (le_of_tendsto_of_tendsto (hlim (c s))
      (((hlim (c 0)).const_mul (Real.exp (-s))).add ht) ?_).trans_eq (add_zero _)
    filter_upwards [eventually_ge_atTop s] with u hu
    have hu' : (s : ℝ) ≤ u := hu
    have h1 : 2 * Real.cosh (dist (c s) (c u)) ≤
        Real.exp (-s) * (2 * Real.cosh (dist (c 0) (c u))) + 1 := by
      have h2 : Real.exp ((s : ℝ) - u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h3 := Real.exp_pos (-(s : ℝ) + -u)
      rw [hcosh, hd, Real.cosh_abs, Real.cosh_eq, mul_add, ← Real.exp_add, ← Real.exp_add, neg_sub,
        neg_add_eq_sub]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (c u).t_pos.le]
  -- the height in terms of the parameter
  have hexp : Tendsto (fun u : ℝ≥0 => (c u).t * Real.exp u) atTop (𝓝 P) := by
    have h1 (u : ℝ≥0) : Real.exp (-(u : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 u.2)
    have h2 := (hlim (c 0)).sub ht
    rw [sub_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 (hlim (c 0)) (fun u => ?_) fun u => ?_
    · have := mul_le_mul_of_nonneg_left (h1 u) (c u).t_pos.le
      simp only [hcosh, mul_add]
      linarith
    · have := mul_pos (c u).t_pos (Real.exp_pos (-(u : ℝ)))
      simp only [hcosh, mul_add]
      linarith
  filter_upwards [hexp.eventually (lt_mem_nhds (half_lt_self hP))] with s hs
  have hs0 := (c s).t_pos
  have h1 := (div_le_iff₀ hs0).1 (hle s)
  have h2 : Real.exp (-s) * P ≤ 2 * (c s).t := by
    have := mul_le_mul_of_nonneg_left hs.le (Real.exp_pos (-(s : ℝ))).le
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    linarith
  nlinarith

/-- **A point that is conical in the proofs with constant `C` is an official conical limit point
with constant `2 * C ^ 2`**, which bounds a distance instead of the entries of matrices. -/
theorem isConicalLimitPointWith {Γ : Subgroup SL(2, ℂ)} {C : ℝ} {z : ℂ} (h : IsConicalWith Γ C z) :
    Hyperbolic.IsConicalLimitPointWith (Γ.map moebius) (2 * C ^ 2) z := by
  refine ⟨fun s => UpperHalfSpace.mk z (Real.exp (-s)) (Real.exp_pos _), ?_, ?_, ?_⟩
  · refine Isometry.of_dist_eq fun a b => ?_
    rw [dist_mk_mk_of_z_eq, ← Real.exp_sub, Real.log_exp, NNReal.dist_eq]
    ring_nf
  · exact tendsto_idealNhds_coe_iff.2 (tendsto_const_nhds.prodMk_nhds
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)))
  · refine frequently_atTop.2 fun a => ?_
    obtain ⟨r, hr, hra, γ, hγ, hb⟩ := h (Real.exp (-a)) (Real.exp_pos _)
    have hlog : Real.log r < -a := (Real.log_lt_iff_lt_exp hr).2 hra
    have ha := a.2
    refine ⟨(-Real.log r).toNNReal, ?_, moebius γ⁻¹, Subgroup.mem_map_of_mem _ (inv_mem hγ), ?_⟩
    · exact NNReal.le_toNNReal_of_coe_le (by linarith)
    · change dist (UpperHalfSpace.mk z _ _) (γ⁻¹ • UpperHalfSpace.basePoint) ≤ _
      have e : UpperHalfSpace.mk z (Real.exp (-(-Real.log r).toNNReal)) (Real.exp_pos _) =
          rescale z r hr • UpperHalfSpace.basePoint := by
        rw [rescale_smul_basePoint]
        congr 1
        rw [Real.coe_toNNReal _ (by linarith), neg_neg, Real.exp_log hr]
      rw [e, ← dist_smul γ, smul_inv_smul, ← mul_smul, dist_comm]
      exact dist_le_of_norm_entry_le hb

/-- **An official conical limit point `z` in the plane with constant `C` is conical in the proofs
with constant `2 * cosh (C + 1)`.** -/
theorem isConicalWith {Γ : Subgroup SL(2, ℂ)} {C : ℝ} {z : ℂ}
    (h : Hyperbolic.IsConicalLimitPointWith (Γ.map moebius) C z) :
    IsConicalWith Γ (2 * Real.cosh (C + 1)) z := by
  obtain ⟨c, hc, hz, h⟩ := h
  intro ε hε
  have hsmall : ∀ᶠ s in atTop, (c s).t < ε :=
    ((continuous_snd.tendsto ((z, 0) : ℂ × ℝ)).comp
      (tendsto_idealNhds_coe_iff.1 hz)).eventually (gt_mem_nhds hε)
  obtain ⟨s, ⟨γ', ⟨γ, hγ, rfl⟩, hs⟩, hsε, hsz⟩ :=
    (h.and_eventually (hsmall.and (eventually_normSq_sub_le hc hz))).exists
  have ht := (c s).t_pos
  refine ⟨(c s).t, ht, hsε, γ⁻¹, inv_mem hγ, norm_entry_le_of_dist ?_⟩
  rw [mul_smul, rescale_smul_basePoint, ← dist_smul γ, smul_inv_smul]
  refine (dist_triangle _ (c s) _).trans (add_le_add ((dist_comm _ _).trans_le hs) ?_)
  have hd : dist (c s) (UpperHalfSpace.mk z (c s).t ht) / 2 ≤ 1 / 2 := by
    refine (Real.self_le_sinh_iff.2 (div_nonneg dist_nonneg two_pos.le)).trans ?_
    rw [UpperHalfSpace.sinh_half_dist, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, sub_self,
      zero_pow two_ne_zero, add_zero, Real.sqrt_mul_self ht.le,
      div_le_div_iff₀ (by positivity) two_pos, one_mul]
    have h1 := Real.sqrt_le_sqrt hsz
    rw [Real.sqrt_sq ht.le] at h1
    linarith
  linarith

/-- **The conical points of the proofs are the official conical limit points** in the plane of the
group of isometries that a subgroup of `SL(2, ℂ)` defines. -/
theorem isConical_iff (Γ : Subgroup SL(2, ℂ)) (z : ℂ) :
    IsConical Γ z ↔ Hyperbolic.IsConicalLimitPoint (Γ.map moebius) z :=
  ⟨fun ⟨_, h⟩ => ⟨_, isConicalLimitPointWith h⟩, fun ⟨_, h⟩ => ⟨_, isConicalWith h⟩⟩

end Published2.Links.Hyperbolic
