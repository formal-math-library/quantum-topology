/-
Residues at moving poles depend continuously on the data.
-/
import Canon.Lemmas.GromovWitten.Functions.Basic
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Continuity of residues

Let `t a` be holomorphic functions on a disc, known to be continuous in `a` on an annulus only, and
let `z a` be a coordinate at a point `w a` of the disc.  The residue of `t a / z a ^ j` at `w a` is
a polynomial in finitely many derivatives of `t a` and `z a` at `w a` and in the inverse of the
first derivative of `z a`, so it is continuous in `a` if these derivatives of `z a` are.

## Main results

* `GromovWitten.continuousOn_residue_div_pow`: continuity of the residues.
* `GromovWitten.exists_polarPart_sub`: the polar parts in two coordinates which agree to an order
  differ by a holomorphic function.
-/

open Set Filter Topology Metric TopologicalRecursion
open scoped Nat

noncomputable section

namespace GromovWitten

variable {A : Type*} [TopologicalSpace A] {U : Set A} {w : A → ℂ}

/-- Holomorphic functions on a disc which converge on a circle converge inside it. -/
theorem tendstoUniformlyOn_ball_of_sphere {t : A → ℂ → ℂ} {ρ R : ℝ} (hρ : ρ < R)
    (ht : ∀ a ∈ U, DifferentiableOn ℂ (t a) (ball 0 R))
    (htc : ContinuousOn (fun q : A × ℂ => t q.1 q.2) (U ×ˢ sphere 0 ρ)) {a : A} (ha : a ∈ U) :
    TendstoUniformlyOn t (t a) (𝓝[U] a) (ball 0 ρ) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨v, hv, h⟩ := (isCompact_sphere (0 : ℂ) ρ).mem_uniformity_of_prod htc ha
    (Metric.dist_mem_uniformity (half_pos hε))
  filter_upwards [hv, self_mem_nhdsWithin] with b hb hbU x hx
  have hs : closure (ball (0 : ℂ) ρ) ⊆ ball 0 R :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ)
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ) isBounded_ball
    (f := fun ζ => t a ζ - t b ζ) (C := ε / 2)
    (((ht a ha).sub (ht b hbU)).mono hs).diffContOnCl (fun ζ hζ => ?_) (subset_closure hx)
  · rw [dist_eq_norm]
    exact h1.trans_lt (half_lt_self hε)
  · have := h b hb ζ (frontier_ball_subset_sphere hζ)
    rw [← dist_eq_norm, dist_comm]
    exact le_of_lt this

/-- The derivatives at moving points of holomorphic functions which are continuous in the parameter
on a circle are continuous. -/
theorem continuousOn_iteratedDeriv_of_sphere {t : A → ℂ → ℂ} {ρ R : ℝ} (hρ : ρ < R)
    (ht : ∀ a ∈ U, DifferentiableOn ℂ (t a) (ball 0 R))
    (htc : ContinuousOn (fun q : A × ℂ => t q.1 q.2) (U ×ˢ sphere 0 ρ))
    (hw : ContinuousOn w U) (hwρ : ∀ a ∈ U, w a ∈ ball (0 : ℂ) ρ) (m : ℕ) :
    ContinuousOn (fun a => iteratedDeriv m (t a) (w a)) U := by
  have hd : ∀ m, ∀ a ∈ U, DifferentiableOn ℂ (iteratedDeriv m (t a)) (ball 0 ρ) := fun m a ha => by
    rw [iteratedDeriv_eq_iterate]
    exact (((ht a ha).mono (ball_subset_ball hρ.le)).analyticOnNhd isOpen_ball
      |>.iterated_deriv m).differentiableOn
  intro a ha
  have h : ∀ m, TendstoLocallyUniformlyOn (fun b => iteratedDeriv m (t b))
      (iteratedDeriv m (t a)) (𝓝[U] a) (ball 0 ρ) := by
    intro m
    induction m with
    | zero =>
      simpa using (tendstoUniformlyOn_ball_of_sphere hρ ht htc ha).tendstoLocallyUniformlyOn
    | succ m ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (eventually_mem_nhdsWithin.mono (hd m)) isOpen_ball
  exact (h m).tendsto_comp ((hd m a ha).continuousOn (w a) (hwρ a ha)) (hwρ a ha)
    (tendsto_nhdsWithin_iff.2 ⟨hw a ha, eventually_mem_nhdsWithin.mono hwρ⟩)

/-- The derivatives of products are continuous. -/
theorem continuousOn_iteratedDeriv_mul {f g : A → ℂ → ℂ} {k : ℕ}
    (hf : ∀ a ∈ U, AnalyticAt ℂ (f a) (w a)) (hg : ∀ a ∈ U, AnalyticAt ℂ (g a) (w a))
    (hfc : ∀ m ≤ k, ContinuousOn (fun a => iteratedDeriv m (f a) (w a)) U)
    (hgc : ∀ m ≤ k, ContinuousOn (fun a => iteratedDeriv m (g a) (w a)) U) {m : ℕ} (hm : m ≤ k) :
    ContinuousOn (fun a => iteratedDeriv m (f a * g a) (w a)) U := by
  refine ContinuousOn.congr (f := fun a => ∑ i ∈ Finset.range (m + 1),
    m.choose i * iteratedDeriv i (f a) (w a) * iteratedDeriv (m - i) (g a) (w a)) ?_
      fun a ha => iteratedDeriv_mul (hf a ha).contDiffAt (hg a ha).contDiffAt
  refine continuousOn_finsetSum _ fun i hi => ?_
  exact (continuousOn_const.mul (hfc i ((Finset.mem_range_succ_iff.1 hi).trans hm))).mul
    (hgc (m - i) ((Nat.sub_le m i).trans hm))

/-- The derivatives of inverses are continuous. -/
theorem continuousOn_iteratedDeriv_inv {f : A → ℂ → ℂ} {k : ℕ}
    (hf : ∀ a ∈ U, AnalyticAt ℂ (f a) (w a)) (hf0 : ∀ a ∈ U, f a (w a) ≠ 0)
    (hfc : ∀ m ≤ k, ContinuousOn (fun a => iteratedDeriv m (f a) (w a)) U) {m : ℕ} (hm : m ≤ k) :
    ContinuousOn (fun a => iteratedDeriv m (f a)⁻¹ (w a)) U := by
  have hf1 : ContinuousOn (fun a => f a (w a)) U := by simpa using hfc 0 (Nat.zero_le k)
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simp only [iteratedDeriv_zero, Pi.inv_apply]
      exact hf1.inv₀ hf0
    · refine ContinuousOn.congr (f := fun a => -(f a (w a))⁻¹ * ∑ i ∈ Finset.range (m + 1),
        (m + 1).choose (i + 1) * iteratedDeriv (i + 1) (f a) (w a) *
          iteratedDeriv (m - i) (f a)⁻¹ (w a)) ?_ fun a ha => ?_
      · refine (hf1.inv₀ hf0).neg.mul (continuousOn_finsetSum _ fun i hi => ?_)
        have := Finset.mem_range_succ_iff.1 hi
        exact (continuousOn_const.mul (hfc (i + 1) (by omega))).mul
          (ih (m - i) (by omega) (by omega))
      · have h1 := iteratedDeriv_mul (n := m + 1) (hf a ha).contDiffAt
          ((hf a ha).inv (hf0 a ha)).contDiffAt
        have h2 : f a * (f a)⁻¹ =ᶠ[𝓝 (w a)] fun _ => (1 : ℂ) := by
          filter_upwards [(hf a ha).continuousAt.eventually_ne (hf0 a ha)] with ζ hζ
          exact mul_inv_cancel₀ hζ
        rw [(h2.iteratedDeriv (m + 1)).eq_of_nhds, iteratedDeriv_const, if_neg (by omega),
          Finset.sum_range_succ'] at h1
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
          Nat.add_sub_add_right] at h1
        have h3 := hf0 a ha
        field_simp
        linear_combination -h1

/-- The derivatives of powers are continuous. -/
theorem continuousOn_iteratedDeriv_pow {f : A → ℂ → ℂ} {k : ℕ}
    (hf : ∀ a ∈ U, AnalyticAt ℂ (f a) (w a))
    (hfc : ∀ m ≤ k, ContinuousOn (fun a => iteratedDeriv m (f a) (w a)) U) (j : ℕ) :
    ∀ m ≤ k, ContinuousOn (fun a => iteratedDeriv m (f a ^ j) (w a)) U := by
  induction j with
  | zero =>
    intro m _
    simp only [pow_zero, Pi.one_def, iteratedDeriv_const]
    exact continuousOn_const
  | succ j ih =>
    intro m hm
    simp only [pow_succ]
    exact continuousOn_iteratedDeriv_mul (fun a ha => (hf a ha).pow j) hf ih hfc hm

/-- The derivatives of a difference quotient at its point. -/
theorem iteratedDeriv_dslope {f : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (m : ℕ) :
    iteratedDeriv m (dslope f c) c = iteratedDeriv (m + 1) f c / (m + 1) := by
  have hd : AnalyticAt ℂ (dslope f c) c := by
    obtain ⟨s, hs⟩ := hf
    exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
  have h1 := residue_div_pow hd m
  have h2 := residue_div_pow (hf.sub (analyticAt_const (v := f c))) (m + 1)
  have h3 : residue (fun ζ => dslope f c ζ / (ζ - c) ^ (m + 1)) c =
      residue (fun ζ => (f - fun _ : ℂ => f c) ζ / (ζ - c) ^ (m + 1 + 1)) c := by
    refine residue_congr ?_
    filter_upwards [self_mem_nhdsWithin] with ζ (hζ : ζ ≠ c)
    have := sub_ne_zero.2 hζ
    rw [dslope_of_ne _ hζ, slope_def_field, Pi.sub_apply, pow_succ' _ (m + 1)]
    field_simp
  rw [h1, h2, iteratedDeriv_sub hf.contDiffAt contDiffAt_const, iteratedDeriv_const,
    if_neg (by omega), sub_zero, Nat.factorial_succ] at h3
  have hm : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
  have hm' : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  push_cast at h3
  field_simp at h3 ⊢
  linear_combination h3

/-- **Continuity of residues** at poles given by coordinates: the functions `t a` are known to be
continuous in `a` on an annulus only, the coordinates `z a` near their zeros `w a`. -/
theorem continuousOn_residue_div_pow {t z : A → ℂ → ℂ} {r R : ℝ} (j : ℕ) (hrR : r < R)
    (ht : ∀ a ∈ U, DifferentiableOn ℂ (t a) (ball 0 R))
    (htc : ContinuousOn (fun q : A × ℂ => t q.1 q.2) (U ×ˢ {ζ | r < ‖ζ‖ ∧ ‖ζ‖ < R}))
    (hw : ContinuousOn w U) (hwr : ∀ a ∈ U, ‖w a‖ ≤ r)
    (hz : ∀ a ∈ U, AnalyticAt ℂ (z a) (w a) ∧ z a (w a) = 0 ∧ deriv (z a) (w a) ≠ 0)
    (hzc : ∀ m ≤ j, ContinuousOn (fun a => iteratedDeriv m (z a) (w a)) U) :
    ContinuousOn (fun a => residue (fun ζ => t a ζ / z a ζ ^ j) (w a)) U := by
  have hρR : (r + R) / 2 < R := by linarith
  have hrρ : r < (r + R) / 2 := by linarith
  have hwρ : ∀ a ∈ U, w a ∈ ball (0 : ℂ) ((r + R) / 2) := fun a ha =>
    mem_ball_zero_iff.2 ((hwr a ha).trans_lt hrρ)
  have hta : ∀ a ∈ U, AnalyticAt ℂ (t a) (w a) := fun a ha =>
    (ht a ha).analyticAt (isOpen_ball.mem_nhds (ball_subset_ball hρR.le (hwρ a ha)))
  rcases j with _ | j
  · refine continuousOn_const (c := (0 : ℂ)) |>.congr fun a ha => ?_
    simpa using residue_eq_zero_of_analyticAt (hta a ha)
  set u : A → ℂ → ℂ := fun a => dslope (z a) (w a)
  have hu : ∀ a ∈ U, AnalyticAt ℂ (u a) (w a) := fun a ha => by
    obtain ⟨s, hs⟩ := (hz a ha).1
    exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
  have hu0 : ∀ a ∈ U, u a (w a) ≠ 0 := fun a ha => by
    simpa only [u, dslope_same] using (hz a ha).2.2
  have huc : ∀ m ≤ j, ContinuousOn (fun a => iteratedDeriv m (u a) (w a)) U := fun m hm =>
    ((hzc (m + 1) (by omega)).div_const _).congr fun a ha => iteratedDeriv_dslope (hz a ha).1 m
  have hv : ∀ a ∈ U, AnalyticAt ℂ (u a)⁻¹ (w a) := fun a ha => (hu a ha).inv (hu0 a ha)
  have hvc := continuousOn_iteratedDeriv_pow hv
    (fun m hm => continuousOn_iteratedDeriv_inv hu hu0 huc hm) (j + 1)
  have htc' := continuousOn_iteratedDeriv_of_sphere hρR ht (htc.mono (prod_mono_right fun ζ hζ =>
    ⟨(mem_sphere_zero_iff_norm.1 hζ).symm ▸ hrρ, (mem_sphere_zero_iff_norm.1 hζ).symm ▸ hρR⟩))
    hw hwρ
  have hp := fun a ha => (hv a ha).pow (j + 1)
  refine ((continuousOn_iteratedDeriv_mul (k := j) hta hp (fun m _ => htc' m) hvc le_rfl).div_const
    (j ! : ℂ)).congr fun a ha => ?_
  refine Eq.trans (residue_congr ?_) (residue_div_pow ((hta a ha).mul (hp a ha)) j)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((hu a ha).continuousAt.eventually_ne (hu0 a ha))] with ζ (hζ : ζ ≠ w a) hζ'
  have h1 : z a ζ = (ζ - w a) * u a ζ := by
    simpa [(hz a ha).2.1] using (sub_smul_dslope (z a) (w a) ζ).symm
  rw [h1, mul_pow, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, inv_pow]
  have h2 : (ζ - w a) ^ (j + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hζ)
  have h3 : u a ζ ^ (j + 1) ≠ 0 := pow_ne_zero _ hζ'
  field_simp

/-- A coordinate divided by the standard one. -/
private theorem exists_eq_sub_mul {z : ℂ → ℂ} {a : ℂ} (hz : AnalyticAt ℂ z a) (hz0 : z a = 0)
    (hz1 : deriv z a ≠ 0) : ∃ p : ℂ → ℂ, AnalyticAt ℂ p a ∧ p a ≠ 0 ∧ ∀ ζ, z ζ = (ζ - a) * p ζ := by
  refine ⟨dslope z a, ?_, by rwa [dslope_same], fun ζ => ?_⟩
  · obtain ⟨s, hs⟩ := hz
    exact ⟨_, hs.has_fpower_series_dslope_fslope⟩
  · simpa [hz0] using (sub_smul_dslope z a ζ).symm

/-- **Change of the coordinate**: if two coordinates agree to the order `m`, then the polar parts of
a polynomial of degree at most `m` in them differ by a holomorphic function. -/
theorem exists_polarPart_sub {Q : Polynomial ℂ} {m : ℕ} (hQ : Q.natDegree ≤ m) (u : ℂ)
    {z z' : ℂ → ℂ} {a : ℂ} (hz : AnalyticAt ℂ z a) (hz0 : z a = 0) (hz1 : deriv z a ≠ 0)
    (hz' : AnalyticAt ℂ z' a) (h : ∀ k ≤ m, iteratedDeriv k z' a = iteratedDeriv k z a) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧
      ∀ᶠ ζ in 𝓝[≠] a, polarPart Q u z' ζ = polarPart Q u z ζ + H ζ := by
  rcases m with _ | m
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.1 (Nat.le_zero.1 hQ)
    exact ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun ζ => by simp [polarPart]⟩
  have hz0' : z' a = 0 := by simpa [hz0] using h 0 (Nat.zero_le _)
  have hz1' : deriv z' a ≠ 0 := by
    have := h 1 (by omega)
    rw [iteratedDeriv_one, iteratedDeriv_one] at this
    rwa [this]
  obtain ⟨p, hp, hpa, hzp⟩ := exists_eq_sub_mul hz hz0 hz1
  obtain ⟨p', hp', hpa', hzp'⟩ := exists_eq_sub_mul hz' hz0' hz1'
  obtain ⟨d, hd, hdz⟩ := (natCast_le_analyticOrderAt (hz'.sub hz) (n := m + 2)).1
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hz'.sub hz)).2 fun i hi => by
      rw [iteratedDeriv_sub hz'.contDiffAt hz.contDiffAt, h i (by omega), sub_self])
  have hne : ∀ᶠ ζ in 𝓝[≠] a, ζ - a ≠ 0 ∧ p ζ ≠ 0 ∧ p' ζ ≠ 0 ∧
      z' ζ - z ζ = (ζ - a) ^ (m + 2) * d ζ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hp.continuousAt.eventually_ne hpa),
      nhdsWithin_le_nhds (hp'.continuousAt.eventually_ne hpa'), nhdsWithin_le_nhds hdz]
      with ζ (h1 : ζ ≠ a) h2 h3 h4
    exact ⟨sub_ne_zero.2 h1, h2, h3, h4⟩
  -- the inverse powers, with the order to which they agree
  have key : ∀ j ≤ m + 1, ∃ H : ℂ → ℂ, AnalyticAt ℂ H a ∧
      ∀ᶠ ζ in 𝓝[≠] a, (z' ζ)⁻¹ ^ j = (z ζ)⁻¹ ^ j + (ζ - a) ^ (m + 1 - j) * H ζ := by
    intro j hj
    induction j with
    | zero => exact ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun ζ => by simp⟩
    | succ j ih =>
      obtain ⟨H, hH, he⟩ := ih (by omega)
      refine ⟨fun ζ => (p' ζ)⁻¹ * H ζ - d ζ * (p ζ)⁻¹ * (p' ζ)⁻¹ * (p ζ)⁻¹ ^ j, ?_, ?_⟩
      · have h1 := hp.fun_inv hpa
        have h2 := hp'.fun_inv hpa'
        fun_prop
      · filter_upwards [he, hne] with ζ h1 ⟨h2, h3, h4, h5⟩
        obtain ⟨l, rfl⟩ : ∃ l, m = j + l := ⟨m - j, by omega⟩
        rw [show j + l + 1 - j = l + 1 by omega] at h1
        rw [show j + l + 1 - (j + 1) = l by omega, pow_succ, h1]
        rw [hzp, hzp'] at h5 ⊢
        have h6 : p' ζ = p ζ + (ζ - a) ^ (j + l + 1) * d ζ :=
          mul_left_cancel₀ h2 (by linear_combination h5)
        simp only [mul_inv, mul_pow, inv_pow]
        field_simp
        rw [h6]
        ring
  choose! H hH he using key
  refine ⟨fun ζ => ∑ j ∈ Finset.range (m + 2), Q.coeff j * u ^ j * ((ζ - a) ^ (m + 1 - j) * H j ζ),
    Finset.analyticAt_fun_sum _ fun j hj => ?_, ?_⟩
  · have := hH j (Finset.mem_range_succ_iff.1 hj)
    fun_prop
  · filter_upwards [(Finset.eventually_all (Finset.range (m + 2))).2 fun j hj =>
      he j (Finset.mem_range_succ_iff.1 hj)] with ζ hζ
    rw [polarPart, polarPart, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_pow, hζ j hj]
    ring

end GromovWitten
