/-
The Riemann sphere as a closed disc with its boundary circle folded.
-/
import Canon.Lemmas.Links2.PolygonPresentation
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The Riemann sphere as a folded disc

The map `z ↦ ((1 + z) / (1 - z))²` makes the Riemann sphere the quotient of the closed unit disc in
which complex conjugate points of the boundary circle are identified.
-/

open Set Topology unitInterval

namespace Published2.PolygonPresentation

/-- The map `z ↦ ((1 + z) / (1 - z))²` of the closed disc onto the Riemann sphere, which folds the
boundary circle onto the negative real axis. -/
noncomputable def fold (z : Metric.closedBall (0 : ℂ) 1) : OnePoint ℂ :=
  if (z : ℂ) = 1 then OnePoint.infty else (((1 + z) / (1 - z)) ^ 2 : ℂ)

/-- Two points have the same image exactly when they are equal or inverse to each other. -/
theorem fold_eq_iff (z w : Metric.closedBall (0 : ℂ) 1) :
    fold z = fold w ↔ z = w ∨ (z * w : ℂ) = 1 := by
  obtain ⟨z, hz⟩ := z
  obtain ⟨w, hw⟩ := w
  simp only [fold, Subtype.mk.injEq]
  by_cases h1 : z = 1 <;> by_cases h2 : w = 1
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, h2]
  · rw [if_neg h1, if_neg h2, OnePoint.coe_eq_coe, sq_eq_sq_iff_eq_or_eq_neg, ← neg_div,
      div_eq_div_iff (sub_ne_zero.2 (Ne.symm h1)) (sub_ne_zero.2 (Ne.symm h2)),
      div_eq_div_iff (sub_ne_zero.2 (Ne.symm h1)) (sub_ne_zero.2 (Ne.symm h2))]
    refine or_congr ⟨fun h => ?_, fun h => h ▸ rfl⟩ ⟨fun h => ?_, fun h => ?_⟩
    · linear_combination h / 2
    · linear_combination -h / 2
    · linear_combination -2 * h

/-- The folding map is continuous. -/
theorem continuous_fold : Continuous fold := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have hv : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ) := continuous_subtype_val
  by_cases hz : (z : ℂ) = 1
  · have h1 : ContinuousAt
        (fun z : Metric.closedBall (0 : ℂ) 1 => ((1 - z) / (1 + z) : ℂ) ^ 2) z :=
      ((continuousAt_const.sub hv.continuousAt).div (continuousAt_const.add hv.continuousAt)
        (show 1 + (z : ℂ) ≠ 0 by rw [hz]; norm_num)).pow 2
    have h2 : ∀ᶠ y : Metric.closedBall (0 : ℂ) 1 in 𝓝 z, 1 + (y : ℂ) ≠ 0 :=
      (continuous_const.add hv).continuousAt.eventually_ne
        (show 1 + (z : ℂ) ≠ 0 by rw [hz]; norm_num)
    have h : Filter.Tendsto (fun z : Metric.closedBall (0 : ℂ) 1 => ((1 - z) / (1 + z) : ℂ) ^ 2)
        (𝓝[≠] z) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
        simpa [hz] using h2
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with y hy hy'
        have hy1 : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 fun h => hy (Subtype.ext (h.symm.trans hz.symm))
        exact pow_ne_zero 2 (div_ne_zero hy1 hy')
    have h3 : Filter.Tendsto (fun z : Metric.closedBall (0 : ℂ) 1 => ((1 + z) / (1 - z) : ℂ) ^ 2)
        (𝓝[≠] z) (Filter.coclosedCompact ℂ) := by
      rw [Filter.coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      refine (Filter.tendsto_inv₀_nhdsNE_zero.comp h).congr fun y => ?_
      rw [Function.comp_apply, ← inv_pow, inv_div]
    rw [continuousAt_iff_punctured_nhds, fold, if_pos hz]
    refine (OnePoint.tendsto_coe_infty.comp h3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (if_neg fun h => hy (Subtype.ext (h.trans hz.symm))).symm
  · have h1 : ContinuousAt
        (fun z : Metric.closedBall (0 : ℂ) 1 => ((1 + z) / (1 - z) : ℂ) ^ 2) z :=
      ((continuousAt_const.add hv.continuousAt).div (continuousAt_const.sub hv.continuousAt)
        (sub_ne_zero.2 (Ne.symm hz))).pow 2
    refine (OnePoint.continuous_coe.continuousAt.comp h1).congr ?_
    filter_upwards [hv.continuousAt.eventually_ne hz] with y hy
    exact (if_neg hy).symm

/-- The folding map is a quotient map. -/
theorem isQuotientMap_fold : IsQuotientMap fold := by
  refine continuous_fold.isClosedMap.isQuotientMap continuous_fold fun u => ?_
  induction u using OnePoint.rec with
  | infty => exact ⟨⟨1, by simp⟩, if_pos rfl⟩
  | coe u =>
    obtain ⟨c, hc, hcu⟩ : ∃ c : ℂ, 0 ≤ c.re ∧ c ^ 2 = u := by
      have hc := Complex.cpow_nat_inv_pow u two_ne_zero
      rcases le_total 0 (u ^ ((2 : ℕ)⁻¹ : ℂ)).re with h | h
      · exact ⟨_, h, hc⟩
      · exact ⟨-_, by simpa using h, (neg_sq _).trans hc⟩
    have h1 : c + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith
    have h2 : (c - 1) / (c + 1) ≠ 1 := fun h => by
      rw [div_eq_one_iff_eq h1] at h
      have := congrArg Complex.re h
      simp at this
      linarith
    refine ⟨⟨(c - 1) / (c + 1), ?_⟩, (if_neg h2).trans (congrArg _ ?_)⟩
    · rw [mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.2 h1),
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.one_re,
        Complex.one_im]
      nlinarith
    · rw [← hcu]
      congr 1
      field_simp
      ring

/-- The upper half circle is folded onto the lower one. -/
theorem edge_mul_edge_rev (k : Fin 2) (t : I) : (edge k t * edge k.rev (σ t) : ℂ) = 1 := by
  have h : 2 * Real.pi * ((k : ℕ) + t) / (2 : ℕ) +
      2 * Real.pi * ((k.rev : ℕ) + (1 - t)) / (2 : ℕ) = 2 * Real.pi := by
    have h1 : ((k : ℕ) : ℝ) + (k.rev : ℕ) = 1 := by
      exact_mod_cast (by rw [Fin.val_rev]; omega : (k : ℕ) + k.rev = 1)
    push_cast
    linear_combination Real.pi * h1
  have h2 := congrArg Circle.exp h
  rw [Circle.exp_add, Circle.exp_two_pi] at h2
  exact congrArg Subtype.val h2

/-- Corresponding points of the two half circles have the same image. -/
theorem fold_edge_rev (k : Fin 2) (t : I) : fold (edge k.rev (σ t)) = fold (edge k t) :=
  ((fold_eq_iff _ _).2 (Or.inr (edge_mul_edge_rev k t))).symm

/-- Exactly the corresponding points of the two half circles have the same image. -/
theorem fold_eq_iff_eqvGen (z w : Metric.closedBall (0 : ℂ) 1) :
    fold z = fold w ↔ Relation.EqvGen (GluedEdge Fin.rev fun _ : Fin 2 => false) z w := by
  constructor
  · intro h
    rcases (fold_eq_iff z w).1 h with rfl | h
    · exact .refl z
    have hz : ‖(z : ℂ)‖ = 1 := by
      have h3 := congrArg norm h
      rw [norm_mul, norm_one] at h3
      have h4 := mem_closedBall_zero_iff.1 z.2
      have h5 := mem_closedBall_zero_iff.1 w.2
      nlinarith [norm_nonneg (z : ℂ), norm_nonneg (w : ℂ)]
    obtain ⟨k, t, rfl⟩ := exists_edge_eq two_ne_zero hz
    refine .rel _ _ ⟨k, t, rfl, Subtype.ext
      (mul_left_cancel₀ ?_ (h.trans (edge_mul_edge_rev k t).symm))⟩
    exact norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)
  · refine fun h => (Setoid.ker fold).iseqv.eqvGen_iff.1 (h.mono ?_)
    rintro _ _ ⟨k, t, rfl, rfl⟩
    exact (fold_edge_rev k t).symm

/-- The sphere as one polygon with two sides, which are folded together. -/
noncomputable def digonSphere : PolygonPresentation (OnePoint ℂ) :=
  onePolygon (le_refl 2) (fun k => Fin.rev_rev k) (by decide) (fun _ => rfl) isQuotientMap_fold
    fold_eq_iff_eqvGen

/-- The folded polygon has two vertices, one edge and one face. -/
theorem eulerNumber_digonSphere : digonSphere.eulerNumber = 2 := by
  refine (eulerNumber_onePolygon (le_refl 2) (fun k => Fin.rev_rev k) (by decide) (fun _ => rfl)
    isQuotientMap_fold fold_eq_iff_eqvGen).trans ?_
  have e0 : (edge (0 : Fin 2) 0 : ℂ) = 1 := by simp [edge, sidePoint]
  have e1 : (edge (1 : Fin 2) 0 : ℂ) = -1 := by simp [edge, sidePoint]
  have f0 : fold (edge (0 : Fin 2) 0) = OnePoint.infty := if_pos e0
  have f1 : fold (edge (1 : Fin 2) 0) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [fold, e1]
    norm_num
  have h3 : (range fun k : Fin 2 => fold (edge k 0)) =
      {OnePoint.infty, ((0 : ℂ) : OnePoint ℂ)} := by
    ext x
    rw [mem_range, Fin.exists_fin_two, f0, f1]
    exact or_congr eq_comm eq_comm
  rw [h3, ncard_pair (OnePoint.infty_ne_coe _)]
  norm_num

end Published2.PolygonPresentation
