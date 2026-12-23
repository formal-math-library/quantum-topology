/-
Bounds for functions of the strip with one pole.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleStrip
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleBound
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Functions of the strip with one pole

Let functions of the closed disc have a simple pole at a point that corresponds to a point of a
compact part of the open strip.  If they are bounded on the boundary and holomorphic where they are
large, then at a given distance from the pole they are bounded, uniformly.  If the residue is not
small, they are large near the pole.

## Main definitions

* `SymplecticKhovanov.IsPoleMap R a g`: maps of the disc with a simple pole.

## Main results

* `SymplecticKhovanov.IsPoleMap.norm_stripMap_sub_mul_le`: the bound off the pole.
* `SymplecticKhovanov.IsPoleMap.pi_mul_norm_residue_le`: the residue is small near the edges.
* `SymplecticKhovanov.exists_le_norm_near_pole`: the bound near the pole.
-/

open Set Metric Filter HeegaardFloer
open scoped ComplexConjugate Topology Real

noncomputable section

namespace SymplecticKhovanov

/-- The distances from the points of a compact part of the open strip are not much smaller in the
disc. -/
theorem exists_le_dist_stripMap {Q : Set ℂ} (hQ : IsCompact Q)
    (hQs : ∀ a ∈ Q, a.re ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∀ a ∈ Q, ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
      c * min 1 (dist z a) ≤ dist (stripMap z) (stripMap a) := by
  have hc : IsCompact (stripMap '' Q) := hQ.image_of_continuousOn fun a ha =>
    (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero (hQs a ha).1.le
      (hQs a ha).2.le)).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hQr⟩ : ∃ r < 1, stripMap '' Q ⊆ ball 0 r := by
    refine exists_lt_subset_ball hc.isClosed ?_
    rintro _ ⟨a, ha, rfl⟩
    exact mem_ball_zero_iff.2 (norm_stripMap_lt (hQs a ha).1 (hQs a ha).2)
  set s := (1 + r) / 2 with hs
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) s).exists_bound_of_continuousOn
    ((differentiableOn_stripInv.deriv isOpen_ball).continuousOn.mono hsub)
  set c := min (max L 1)⁻¹ ((1 - r) / 2) with hc'
  have hc0 : 0 < c := lt_min (by positivity) (by linarith)
  refine ⟨c, hc0, fun a ha z hz => ?_⟩
  have har : ‖stripMap a‖ < r := mem_ball_zero_iff.1 (hQr (mem_image_of_mem _ ha))
  rcases le_or_gt ‖stripMap z‖ s with hzs | hzs
  · have h1 := (convex_closedBall (0 : ℂ) s).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => differentiableOn_stripInv.differentiableAt (isOpen_ball.mem_nhds (hsub hw)))
      (fun w hw => (hL w hw).trans (le_max_left L 1)) (mem_closedBall_zero_iff.2 (by linarith))
      (mem_closedBall_zero_iff.2 hzs) (x := stripMap a)
    rw [FloerAnalysis.stripInv_stripMap (Ioo_subset_Icc_self (hQs a ha)),
      FloerAnalysis.stripInv_stripMap hz, ← dist_eq_norm, ← dist_eq_norm] at h1
    calc c * min 1 (dist z a) ≤ (max L 1)⁻¹ * dist z a :=
          mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (by positivity)
      _ ≤ _ := by rwa [inv_mul_le_iff₀ (by positivity)]
  · calc c * min 1 (dist z a) ≤ (1 - r) / 2 * 1 :=
          mul_le_mul (min_le_right _ _) (min_le_left _ _) (by positivity) (by linarith)
      _ ≤ ‖stripMap z‖ - ‖stripMap a‖ := by linarith
      _ ≤ _ := dist_eq_norm (stripMap z) _ ▸ norm_sub_norm_le _ _

/-- The derivative of the map of the strip onto the disc. -/
theorem pi_mul_one_sub_normSq_stripMap {a : ℂ} (ha : a.re ∈ Icc (0 : ℝ) 1) :
    π * (1 - Complex.normSq (stripMap a)) = 2 * Real.sin (π * a.re) * ‖deriv stripMap a‖ := by
  have hE := exp_pi_I_mul_add_I_ne_zero ha.1 ha.2
  have hs : 1 - Complex.I * stripMap a =
      2 * Complex.I / (Complex.exp (π * Complex.I * a) + Complex.I) := by
    rw [stripMap, eq_div_iff hE, sub_mul, mul_assoc Complex.I, div_mul_cancel₀ _ hE]
    linear_combination (Complex.exp (π * Complex.I * a) - Complex.I) * Complex.I_mul_I
  have hn : ‖Complex.exp (π * Complex.I * a)‖ = Real.exp (-(π * a.im)) := by
    rw [Complex.norm_exp]
    simp
  rw [one_sub_normSq_stripMap hE, im_exp_pi_I_mul, hs, (hasDerivAt_stripMap hE).deriv, norm_div,
    norm_mul, norm_pow, hn, Complex.normSq_eq_norm_sq, norm_div]
  have h0 := norm_ne_zero_iff.2 hE
  simp only [norm_mul, Complex.norm_two, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  field_simp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The map `g` of the closed disc is bounded by `R` on the boundary and holomorphic where it is
larger, but for a simple pole at the point that corresponds to the point `a` of the strip. -/
structure IsPoleMap (R : ℝ) (a : ℂ) (g : ℂ → F) : Prop where
  re_mem : a.re ∈ Ioo (0 : ℝ) 1
  continuousOn : ContinuousOn g (closedBall 0 1 \ {stripMap a})
  norm_le : ∀ w, ‖w‖ = 1 → ‖g w‖ ≤ R
  differentiableAt : ∀ w ∈ ball (0 : ℂ) 1, w ≠ stripMap a → R < ‖g w‖ → DifferentiableAt ℂ g w
  exists_norm_mul_le : ∃ C, ∀ᶠ z in 𝓝[≠] a, ‖z - a‖ * ‖g (stripMap z)‖ ≤ C

namespace IsPoleMap

variable {R : ℝ} {a : ℂ} {g : ℂ → F} (h : IsPoleMap R a g)

include h

/-- **The bound off the pole.** -/
theorem norm_stripMap_sub_mul_le {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (hza : z ≠ a) :
    ‖stripMap z - stripMap a‖ * ‖g (stripMap z)‖ ≤ R * ‖1 - conj (stripMap a) * stripMap z‖ := by
  have ha := h.re_mem
  have hac := Ioo_subset_Icc_self ha
  have hab : stripMap a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_stripMap_lt ha.1 ha.2)
  have hpole : ∃ C, ∀ᶠ w in 𝓝[≠] stripMap a, ‖w - stripMap a‖ ^ 1 * ‖g w‖ ≤ C := by
    obtain ⟨C, hC⟩ := h.exists_norm_mul_le
    obtain ⟨L, hL, hL'⟩ := ((hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero hac.1
      hac.2)).isBigO_sub).exists_pos
    have h1 : Tendsto stripInv (𝓝 (stripMap a)) (𝓝 a) := by
      have h2 := (differentiableOn_stripInv.continuousOn.continuousAt
        (isOpen_ball.mem_nhds hab)).tendsto
      rwa [FloerAnalysis.stripInv_stripMap hac] at h2
    refine ⟨L * C, ?_⟩
    rw [eventually_nhdsWithin_iff] at hC ⊢
    filter_upwards [h1.eventually hC, h1.eventually hL'.bound, isOpen_ball.mem_nhds hab] with
      w hw hw' hwb hwa
    have h3 : stripMap (stripInv w) = w := stripMap_stripInv (mem_ball_zero_iff.1 hwb)
    have h4 : stripInv w ≠ a := fun h => hwa (by rw [mem_singleton_iff, ← h3, h])
    rw [h3] at hw hw'
    rw [pow_one]
    calc ‖w - stripMap a‖ * ‖g w‖ ≤ L * ‖stripInv w - a‖ * ‖g w‖ := by gcongr
      _ ≤ L * C := by
        rw [mul_assoc]
        gcongr
        exact hw h4
  simpa using norm_sub_pow_mul_norm_le (m := 1) (mem_ball_zero_iff.1 hab) h.continuousOn h.norm_le
    h.differentiableAt hpole (norm_stripMap_le hz.1 hz.2) fun h => hza (by
      rw [← FloerAnalysis.stripInv_stripMap hz, h, FloerAnalysis.stripInv_stripMap hac])

/-- **The residue is small near the edges** of the strip. -/
theorem pi_mul_norm_residue_le (ℓ : F →L[ℂ] ℂ) {r : ℂ}
    (hr : Tendsto (fun z => (z - a) * ℓ (g (stripMap z))) (𝓝[≠] a) (𝓝 r)) :
    π * ‖r‖ ≤ 2 * (‖ℓ‖ * R) * Real.sin (π * a.re) := by
  have hac := Ioo_subset_Icc_self h.re_mem
  have hE := exp_pi_I_mul_add_I_ne_zero hac.1 hac.2
  have hs := hasDerivAt_stripMap hE
  have hs0 : 0 < ‖deriv stripMap a‖ := by
    rw [hs.deriv]
    exact norm_pos_iff.2 (deriv_stripMap_ne_zero hE)
  have h1 : Tendsto (fun z => ‖slope stripMap a z‖ * ‖(z - a) * ℓ (g (stripMap z))‖) (𝓝[≠] a)
      (𝓝 (‖deriv stripMap a‖ * ‖r‖)) := by
    rw [hs.deriv]
    exact (hasDerivAt_iff_tendsto_slope.1 hs).norm.mul hr.norm
  have h2 : Tendsto (fun z => ‖ℓ‖ * (R * ‖1 - conj (stripMap a) * stripMap z‖)) (𝓝[≠] a)
      (𝓝 (‖ℓ‖ * (R * ‖1 - conj (stripMap a) * stripMap a‖))) :=
    ((((hs.continuousAt.tendsto.const_mul _).const_sub 1).norm.const_mul R).const_mul
      _).mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_Ioo.preimage
      Complex.continuous_re).mem_nhds h.re_mem), self_mem_nhdsWithin] with z hz hza
    have h4 : ‖z - a‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hza)
    calc ‖slope stripMap a z‖ * ‖(z - a) * ℓ (g (stripMap z))‖
        = ‖stripMap z - stripMap a‖ * ‖ℓ (g (stripMap z))‖ := by
          rw [slope_def_field, norm_div, norm_mul]
          field_simp
      _ ≤ ‖stripMap z - stripMap a‖ * (‖ℓ‖ * ‖g (stripMap z)‖) := by
          gcongr
          exact ℓ.le_opNorm _
      _ ≤ _ := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (h.norm_stripMap_sub_mul_le (Ioo_subset_Icc_self hz) hza)
            (norm_nonneg _))
  have h5 : (1 : ℂ) - conj (stripMap a) * stripMap a = (1 - Complex.normSq (stripMap a) : ℝ) := by
    rw [Complex.ofReal_sub, Complex.normSq_eq_conj_mul_self, Complex.ofReal_one]
  have h6 := pi_mul_one_sub_normSq_stripMap hac
  have h7 : 0 ≤ 1 - Complex.normSq (stripMap a) := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_stripMap_le hac.1 hac.2, norm_nonneg (stripMap a)]
  rw [h5, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h7] at h3
  refine le_of_mul_le_mul_left ?_ hs0
  calc ‖deriv stripMap a‖ * (π * ‖r‖) = π * (‖deriv stripMap a‖ * ‖r‖) := mul_left_comm _ _ _
    _ ≤ π * (‖ℓ‖ * (R * (1 - Complex.normSq (stripMap a)))) := by gcongr
    _ = _ := by linear_combination ‖ℓ‖ * R * h6

end IsPoleMap

/-- **The bound near the pole.** -/
theorem exists_le_norm_near_pole {ρ R δ : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R) (hδ : 0 < δ) {T : ℝ}
    (hT : 0 ≤ T) : ∃ ρ' ∈ Ioc 0 (ρ / 2), ∀ (c : ℂ → ℂ) (a r : ℂ),
      DifferentiableOn ℂ c (ball a ρ \ {a}) →
      Tendsto (fun z => (z - a) * c z) (𝓝[≠] a) (𝓝 r) →
      (∀ z, dist z a = ρ / 2 → ‖c z‖ ≤ R) → δ ≤ ‖r‖ → ∀ z, dist z a ≤ ρ' → z ≠ a → T ≤ ‖c z‖ := by
  refine ⟨min (ρ / 4) (δ / (2 * R + T + 1)), ⟨by positivity, (min_le_left _ _).trans (by linarith)⟩,
    fun c a r hc hr hcR hrδ z hz hza => ?_⟩
  set p : ℂ → ℂ := Function.update (fun z => (z - a) * c z) a r with hp
  have hpa : p a = r := Function.update_self _ _ _
  have hpz : ∀ z ≠ a, p z = (z - a) * c z := fun z hz => Function.update_of_ne hz _ _
  have hd : DifferentiableOn ℂ p (ball a ρ) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds a hρ)).1
      ⟨((differentiableOn_id.sub_const a).mul hc).congr fun z hz => hpz z hz.2, ?_⟩
    exact continuousAt_update_same.2 hr
  have hmax : ∀ z ∈ closedBall a (ρ / 2), ‖p z‖ ≤ ρ / 2 * R := by
    have h1 : closure (ball a (ρ / 2)) = closedBall a (ρ / 2) := closure_ball a (by positivity)
    rw [← h1]
    refine fun z hz => Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (DifferentiableOn.diffContOnCl ?_) (fun w hw => ?_) hz
    · rw [h1]
      exact hd.mono (closedBall_subset_ball (by linarith))
    · rw [frontier_ball a (by positivity : ρ / 2 ≠ 0)] at hw
      rw [hpz w (ne_of_mem_sphere hw (by positivity)), norm_mul, ← dist_eq_norm, mem_sphere.1 hw]
      exact mul_le_mul_of_nonneg_left (hcR w hw) (by positivity)
  have hza' : 0 < dist z a := dist_pos.2 hza
  have h1 : dist (p z) (p a) ≤ ρ * R / (ρ / 2) * dist z a := by
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball
      (hd.mono (ball_subset_ball (by linarith))) (fun w hw => ?_)
      (mem_ball.2 (hz.trans_lt ((min_le_left _ _).trans_lt (by linarith))))
    rw [mem_closedBall, dist_eq_norm]
    refine (norm_sub_le _ _).trans ((add_le_add (hmax w (ball_subset_closedBall hw))
      (hmax a (mem_closedBall_self (by positivity)))).trans_eq (by ring))
  have h2 : ρ * R / (ρ / 2) = 2 * R := by field_simp
  rw [h2, hpa, hpz z hza, dist_eq_norm] at h1
  have h3 : (2 * R + T + 1) * dist z a ≤ δ := by
    rw [← le_div_iff₀' (by positivity)]
    exact hz.trans (min_le_right _ _)
  have h4 : ‖r‖ - ‖(z - a) * c z‖ ≤ ‖(z - a) * c z - r‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  rw [norm_mul, ← dist_eq_norm] at h4
  refine le_of_mul_le_mul_left ?_ hza'
  nlinarith

end SymplecticKhovanov
