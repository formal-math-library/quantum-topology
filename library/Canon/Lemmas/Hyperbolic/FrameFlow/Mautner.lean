import Canon.Lemmas.Hyperbolic.FrameFlow.Average
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Fixed vectors of the horospherical group and the mean ergodic theorem

A vector fixed by all lower translations is fixed by the whole group. If no non-zero vector is
fixed, the heat averages of every vector tend to zero as the parameter grows.
-/

noncomputable section

open MeasureTheory Matrix Complex Filter
open scoped RealInnerProductSpace Topology

namespace Hyperbolic.FrameFlow.SmoothRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : SmoothRep E)

lemma rep_eq_self_of_inner_eq {g : G} {y : E} (h : ⟪S.rep g y, y⟫ = ⟪y, y⟫) : S.rep g y = y := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), inner_sub_sub_self]
  simp only [LinearIsometryEquiv.inner_map_map, h, real_inner_comm (S.rep g y) y]
  ring

/-- Mautner's phenomenon: a vector fixed by the lower translations is fixed by the group. -/
lemma rep_eq_self_of_lower_fixed {y : E} (hy : ∀ z, S.rep (lower z) y = y) (g : G) :
    S.rep g y = y := by
  have hinv : ∀ (z z' : ℂ) (k : G), ⟪S.rep (lower z * k * lower z') y, y⟫ = ⟪S.rep k y, y⟫ := by
    intro z z' k
    rw [rep_mul_apply, rep_mul_apply, hy, inner_rep_left, ← lower_neg, hy]
  have hdiag : ∀ t θ : ℝ, S.rep (flow t * rot θ) y = y := fun t θ => by
    refine S.rep_eq_self_of_inner_eq ?_
    set α : ℂ := cexp ((t : ℂ) / 2) * cexp (θ * I / 2) with hα
    have hα0 : α ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have hconj : ∀ β : ℂ, β ≠ 0 → lower ((α⁻¹ - 1) / (α * β)) * upper (α * β) *
        lower ((α - 1) / (α * β)) = flow t * rot θ * upper β := fun β hβ => by
      have h1 : cexp (-((t : ℂ) / 2)) * cexp (-((θ : ℂ) * I / 2)) = α⁻¹ := by
        rw [hα, Complex.exp_neg, Complex.exp_neg, mul_inv]
      ext i j
      simp only [SpecialLinearGroup.coe_mul, coe_lower, coe_upper, coe_flow, coe_rot, mul_fin_two,
        mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, ← hα, h1]
      fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
    have heq : ∀ β : ℂ, ⟪S.rep (flow t * rot θ * upper β) y, y⟫ = ⟪S.rep (upper (α * β)) y, y⟫ :=
      fun β => by
        rcases eq_or_ne β 0 with rfl | hβ
        · rw [mul_zero, upper_zero, mul_one]
          refine tendsto_nhds_unique
            (f := fun β : ℂ => ⟪S.rep (flow t * rot θ * upper β) y, y⟫) (l := 𝓝[≠] (0 : ℂ)) ?_ ?_
          · have hc : Continuous fun β : ℂ => ⟪S.rep (flow t * rot θ * upper β) y, y⟫ :=
              ((S.continuous_rep y).comp (continuous_const.mul continuous_upper)).inner
                continuous_const
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          · have hc : Continuous fun β : ℂ => ⟪S.rep (upper (α * β)) y, y⟫ :=
              ((S.continuous_rep y).comp (continuous_upper.comp (by fun_prop))).inner
                continuous_const
            have h := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).congr'
              (f₂ := fun β : ℂ => ⟪S.rep (flow t * rot θ * upper β) y, y⟫) (by
                filter_upwards [self_mem_nhdsWithin] with β hβ
                rw [← hconj β hβ, hinv])
            simpa using h
        · rw [← hconj β hβ, hinv]
    simpa using heq 0
  have hflow : ∀ t, S.rep (flow t) y = y := fun t => by simpa using hdiag t 0
  have hupper : ∀ w, S.rep (upper w) y = y := fun w => by
    refine S.rep_eq_self_of_inner_eq ?_
    have hconst : ∀ t : ℝ, ⟪S.rep (upper (Real.exp t * w)) y, y⟫ = ⟪S.rep (upper w) y, y⟫ := by
      intro t
      have hc : upper (Real.exp t * w) = flow t * upper w * flow (-t) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [mul_apply, Fin.sum_univ_two, ← Complex.exp_add, mul_right_comm _ w, neg_div]
      rw [hc, rep_mul_apply, rep_mul_apply, hflow, inner_rep_left, ← flow_neg, hflow]
    have hlim : Tendsto (fun t : ℝ => ⟪S.rep (upper (Real.exp t * w)) y, y⟫) atBot (𝓝 ⟪y, y⟫) := by
      have hc : Continuous fun r : ℝ => ⟪S.rep (upper (r * w)) y, y⟫ :=
        ((S.continuous_rep y).comp (continuous_upper.comp (by fun_prop))).inner continuous_const
      simpa [Function.comp_def] using (hc.tendsto 0).comp Real.tendsto_exp_atBot
    simp only [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have hcell : ∀ k : G, k.1 0 0 ≠ 0 → S.rep k y = y := fun k hk => by
    rw [eq_lower_mul_flow_mul_rot_mul_upper k hk, rep_mul_apply, rep_mul_apply, hupper, hdiag, hy]
  rcases eq_or_ne (g.1 0 0) 0 with h0 | h0
  · have hdet := g.2
    rw [det_fin_two, h0, zero_mul, zero_sub] at hdet
    have hk : (upper (-1) * g).1 0 0 ≠ 0 := by
      intro hh
      simp [mul_apply, Fin.sum_univ_two, h0] at hh
      simp [hh] at hdet
    have h := hcell _ hk
    rw [rep_mul_apply, upper_neg] at h
    rw [← S.rep_rep_inv_apply (upper 1) (S.rep g y), h, hupper]
  · exact hcell g h0

variable [CompleteSpace E]

/-- The mean ergodic theorem for the horospherical group. -/
lemma tendsto_norm_heat_atTop (hinv : ∀ x : E, (∀ g, S.rep g x = x) → x = 0) (x : E) :
    Tendsto (fun r => ‖S.heat r x‖) atTop (𝓝 0) := by
  let M : Submodule ℝ E :=
    { carrier := {a | Tendsto (fun r => ‖S.heat r a‖) atTop (𝓝 0)}
      add_mem' := fun {a b} ha hb => by
        refine squeeze_zero' (.of_forall fun r => norm_nonneg _) ?_ (by simpa using ha.add hb)
        filter_upwards [eventually_gt_atTop 0] with r hr
        rw [heat, S.horo_add (integrable_gauss hr)]
        exact norm_add_le _ _
      zero_mem' := by simp [heat, horo]
      smul_mem' := fun c a ha => by
        refine squeeze_zero' (.of_forall fun r => norm_nonneg _) ?_ (by simpa using ha.const_mul |c|)
        filter_upwards [eventually_gt_atTop 0] with r hr
        rw [heat, S.horo_smul (integrable_gauss hr), norm_smul, Real.norm_eq_abs]
        rfl }
  have hclosed : IsClosed (M : Set E) := isClosed_iff_frequently.2 fun a ha => by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨b, hb, hbM⟩ := (Metric.nhds_basis_ball.frequently_iff.1 ha) (ε / 2) (half_pos hε)
    filter_upwards [Metric.tendsto_nhds.1 hbM (ε / 2) (half_pos hε), eventually_gt_atTop 0]
      with r hr hr0
    simp only [dist_zero_right, Real.norm_eq_abs, abs_norm] at hr ⊢
    have h := S.norm_heat_le hr0 (a - b)
    rw [heat, S.horo_sub (integrable_gauss hr0)] at h
    have : ‖a - b‖ < ε / 2 := by rwa [Metric.mem_ball, dist_comm, dist_eq_norm] at hb
    show ‖S.horo (gauss r) a‖ < ε
    linarith [norm_le_norm_add_norm_sub' (S.horo (gauss r) a) (S.horo (gauss r) b),
      show ‖S.horo (gauss r) b‖ < ε / 2 from hr]
  have hmem : ∀ (z : ℂ) (a : E), S.rep (lower z) a - a ∈ M := fun z a => by
    have hlim : Tendsto (fun r : ℝ => (12 * ‖z‖ / √r + 4 * ‖z‖ ^ 2 / r) * ‖a‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => 12 * ‖z‖ / √r) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds Real.tendsto_sqrt_atTop
      have h2 : Tendsto (fun r : ℝ => 4 * ‖z‖ ^ 2 / r) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds tendsto_id
      simpa using (h1.add h2).mul_const ‖a‖
    refine squeeze_zero' (.of_forall fun r => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [heat, S.horo_sub (integrable_gauss hr)]
    refine (S.norm_heat_rep_lower_sub_le hr z a).trans_eq ?_
    congr 1
    rw [mul_add]
    congr 1
    · field_simp
      rw [Real.sq_sqrt hr.le]
    · ring
  have horth : Mᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun y hy => hinv y fun g => ?_
    refine S.rep_eq_self_of_lower_fixed (fun z => S.rep_eq_self_of_inner_eq ?_) g
    have h := Submodule.inner_right_of_mem_orthogonal (hmem z y) hy
    rwa [inner_sub_left, sub_eq_zero] at h
  have htop := Submodule.topologicalClosure_eq_top_iff.2 horth
  rw [hclosed.submodule_topologicalClosure_eq] at htop
  exact htop.ge (Submodule.mem_top : x ∈ ⊤)

end Hyperbolic.FrameFlow.SmoothRep
