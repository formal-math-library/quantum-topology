/-
The linearised anti-self-duality operator of the zero connection over the positive times above
one point of the 3-sphere.
-/
import Canon.Lemmas.InstantonFloer.PointCylinder
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The half-line over one point

Over the point `1` at the times `t > 0`, for the product metric and no perturbation, the operator
of the zero connection is `(γ, b) ↦ (γ′, b′ - 2 b)`.  For `c ≥ 0` a decaying right-hand side has
exactly one decaying solution of `f′ - c f = g` there, found by integration, so the operator is a
bijection of the decaying sections onto the decaying right-hand sides.
-/

open scoped Quaternion ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

namespace SingularInstanton

namespace PointHalfLine

open PointCylinder

variable {I : Set ℝ} {c a δ C : ℝ} {g : ℝ → ℍ[ℝ]}

/-- On an open interval the equation `f′ - c f = g` is solved by
`exp (c t) (K + ∫ exp (-c s) g s)`, which is smooth there and imaginary if `K` and `g` are. -/
theorem hasDerivAt_odeSolution (hI : IsOpen I) (hI' : I.OrdConnected) (ha : a ∈ I)
    (hg : ContDiffOn ℝ ∞ g I) (hg' : ∀ s, (g s).re = 0) {K : ℍ[ℝ]} (hK : K.re = 0) (c : ℝ) :
    let f := fun t => Real.exp (c * t) • (K + ∫ s in a..t, Real.exp (-c * s) • g s)
    ContDiffOn ℝ ∞ f I ∧ (∀ t ∈ I, HasDerivAt f (c • f t + g t) t) ∧ ∀ t ∈ I, (f t).re = 0 := by
  intro f
  have hh : ContDiffOn ℝ ∞ (fun s => Real.exp (-c * s) • g s) I :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.smul hg
  have hint : ∀ t ∈ I, IntervalIntegrable (fun s => Real.exp (-c * s) • g s) volume a t :=
    fun t ht => (hh.continuousOn.mono (hI'.uIcc_subset ha ht)).intervalIntegrable
  have hF : ∀ t ∈ I, HasDerivAt (fun t => K + ∫ s in a..t, Real.exp (-c * s) • g s)
      (Real.exp (-c * t) • g t) t := fun t ht =>
    (intervalIntegral.integral_hasDerivAt_right (hint t ht)
      (hh.continuousOn.stronglyMeasurableAtFilter hI t ht)
      (hh.continuousOn.continuousAt (hI.mem_nhds ht))).const_add K
  refine ⟨?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.smul ?_
    rw [contDiffOn_infty_iff_deriv_of_isOpen hI]
    exact ⟨fun t ht => (hF t ht).differentiableAt.differentiableWithinAt,
      hh.congr fun t ht => (hF t ht).deriv⟩
  · have h := (((hasDerivAt_id t).const_mul c).exp).smul (hF t ht)
    simp only [id, mul_one, smul_smul, ← Real.exp_add] at h
    rw [show c * t + -c * t = 0 by ring, Real.exp_zero, one_smul] at h
    refine h.congr_deriv ?_
    simp only [f, smul_smul]
    module
  · let L : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    show L (f t) = 0
    simp only [f, map_smul, map_add]
    rw [← L.intervalIntegral_comp_comm (hint t ht), show L K = 0 from hK]
    simp [show ∀ s, L (g s) = 0 from hg']

/-- On the half-line a decaying right-hand side has a decaying solution of `f′ - c f = g`. -/
theorem exists_solution_halfLine (hc : 0 ≤ c) (hδ : 0 < δ) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (hg' : ∀ s, (g s).re = 0) (hb : ∀ s ∈ Ioi (0 : ℝ), ‖g s‖ ≤ C * Real.exp (-δ * s)) :
    ∃ f, ContDiffOn ℝ ∞ f (Ioi 0) ∧ (∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (c • f t + g t) t) ∧
      (∀ t ∈ Ioi (0 : ℝ), (f t).re = 0) ∧
      ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ C / (c + δ) * Real.exp (-δ * t) := by
  let h := fun s => Real.exp (-c * s) • g s
  have hbh : ∀ s ∈ Ioi (0 : ℝ), ‖h s‖ ≤ C * Real.exp (-(c + δ) * s) := by
    intro s hs
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, show -(c + δ) * s = -c * s + -δ * s by ring,
      Real.exp_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hb s hs) (Real.exp_pos _).le
  have hE : ∀ t : ℝ, IntegrableOn (fun s => C * Real.exp (-(c + δ) * s)) (Ioi t) := fun t =>
    (integrableOn_exp_mul_Ioi (a := -(c + δ)) (by linarith) t).const_mul C
  have hi : ∀ t : ℝ, 0 ≤ t → IntegrableOn h (Ioi t) := fun t ht => by
    refine (hE t).mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      hbh s (mem_Ioi.2 (ht.trans_lt hs)))
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
      (hg.continuousOn.mono (Ioi_subset_Ioi ht))).aestronglyMeasurable measurableSet_Ioi
  let K : ℍ[ℝ] := -∫ s in Ioi (1 : ℝ), h s
  have hK : K.re = 0 := by
    let L : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    show L K = 0
    simp only [K, map_neg]
    rw [← L.integral_comp_comm (hi 1 zero_le_one)]
    simp [h, show ∀ s, L (g s) = 0 from hg']
  obtain ⟨h1, h2, h3⟩ :=
    hasDerivAt_odeSolution isOpen_Ioi ordConnected_Ioi (mem_Ioi.2 one_pos) hg hg' hK c
  refine ⟨_, h1, h2, h3, fun t ht => ?_⟩
  have hsum : K + ∫ s in (1 : ℝ)..t, h s = -∫ s in Ioi t, h s := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hi 1 zero_le_one) (hi t (le_of_lt ht))]
    simp only [K]
    abel
  have hle : ‖∫ s in Ioi t, h s‖ ≤ ∫ s in Ioi t, C * Real.exp (-(c + δ) * s) :=
    norm_integral_le_of_norm_le (hE t) (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      hbh s (mem_Ioi.2 ((mem_Ioi.1 ht).trans hs)))
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)] at hle
  show ‖Real.exp (c * t) • (K + ∫ s in (1 : ℝ)..t, h s)‖ ≤ _
  rw [hsum, norm_smul, norm_neg, Real.norm_eq_abs, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq ?_
  rw [show -δ * t = c * t + -(c + δ) * t by ring, Real.exp_add, neg_div_neg_eq]
  ring

/-- On the half-line a decaying solution of `f′ = c f` is zero, for `c ≥ 0`. -/
theorem eq_zero_of_halfLine (hc : 0 ≤ c) (hδ : 0 < δ) {f : ℝ → ℍ[ℝ]}
    (hf : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (c • f t) t)
    (hb : ∀ t ∈ Ioi (0 : ℝ), ‖f t‖ ≤ C * Real.exp (-δ * t)) {t : ℝ} (ht : 0 < t) : f t = 0 := by
  let F := fun s => Real.exp (-c * s) • f s
  have hF : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt F 0 s := fun s hs => by
    refine (((hasDerivAt_id s).const_mul (-c)).exp.smul (hf s hs)).congr_deriv ?_
    simp only [id, mul_one, smul_smul, ← add_smul]
    rw [show Real.exp (-c * s) * c + Real.exp (-c * s) * -c = 0 by ring, zero_smul]
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => C * Real.exp (-δ * s)) ?_ ?_
    · filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
      rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      refine le_trans ?_ (hb s hs)
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.2 (by nlinarith [mem_Ioi.1 hs]))
    · rw [← mul_zero C]
      exact (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul C
  have hconst : ∀ s ∈ Ioi (0 : ℝ), F t = F s := fun s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr => (hF r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hF r hr).deriv) ht hs
  have h0 : F t = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioi_mem_atTop (0 : ℝ)) fun s hs => hconst s hs)) hlim
  exact (smul_eq_zero.1 h0).resolve_left (Real.exp_pos _).ne'

/-- The function part of the operator of the zero connection on a section supported over the
point is the derivative in the time. -/
theorem cobordismOperator_point_fst {W : ℝ → Set ℍ[ℝ]} {u : PairPath}
    (hu : ∀ t x, x ≠ 1 → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0) {t : ℝ} (ht : 1 ∈ W t) :
    (cobordismOperator W (fun _ _ => 1) 0 0 u t).1 1 = deriv (fun s => (u s).1 1) t := by
  have hf : ∀ k, frameDeriv k (raise (fun _ _ => 1) u k.succ t) (1 : ℍ[ℝ]) = 0 := fun k =>
    frameDeriv_eq_zero_of_singleton k fun x hx => by simp [raise, (hu t x hx).1, (hu t x hx).2]
  have hr : (fun s => raise (fun _ _ => 1) u 0 s (1 : ℍ[ℝ])) = fun s => (u s).1 1 :=
    funext fun s => by simp [raise, (Fin.succ_ne_zero _).symm]
  simp [cobordismOperator, restrict, ht, divergence, hf, hr, Ring.lie_def]

/-- For the round product metric the operator of the zero connection carries zero to zero, for
every perturbation. -/
theorem cobordismOperator_zero_eq (W : ℝ → Set ℍ[ℝ]) (P : ℝ → Form → Form) :
    cobordismOperator W (fun _ _ => 1) P 0 0 = 0 := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    refine Set.indicator_apply_eq_zero.2 fun _ => ?_ <;>
    simp [divergence, raise, selfDualPart_round, electric, covDeriv, covCurl, frameDeriv,
      Ring.lie_def]

/-- The zero connection solves the equations over any family of subsets of the slices, for the
product metric, a perturbation that vanishes at zero and the zero model, between the limit `β₁`
and zero, when only times `t > 0` occur or `β₁` is zero. -/
theorem isCobordismInstanton_zero (W : ℝ → Set ℍ[ℝ]) (P : ℝ → Form → Form)
    (hP : ∀ t, ∀ x ∈ W t, ∀ k, P t 0 k x = 0) {β₁ : Form}
    (hβ : ∀ t ≤ 0, W t = ∅ ∨ β₁ = 0) :
    IsCobordismInstanton W (fun _ _ => 1) P 0 0 0 β₁ 0 0 := by
  refine ⟨?_, fun t k x hx => ?_⟩
  · have he : (fun t => restrict (W t) ((0 : PairPath) t - reference 0 0 0 β₁ 0 t)) = 0 := by
      funext t
      by_cases ht : 0 < t
      · refine Prod.ext ?_ (funext fun a => ?_) <;>
          simp [restrict, reference, Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht.le)]
      · rcases hβ t (not_lt.1 ht) with h | h <;> refine Prod.ext ?_ (funext fun a => ?_) <;>
          funext x <;> simp [restrict, reference, h]
    rw [he]
    refine ⟨⟨contDiffOn_const, fun a => contDiffOn_const, fun t x => by simp⟩,
      ⟨1, one_pos, 0, fun t x _ => by simp [formNorm]⟩, ?_⟩
    rw [cobordismOperator_zero_eq]
    exact ⟨⟨contDiffOn_const, fun a => contDiffOn_const, fun t x => by simp⟩, 1, one_pos, 0,
      fun t x _ => by simp [selfDualNorm]⟩
  · have h := hP t x hx k
    simpa [selfDualPart_round, curvatureElectric, curvatureForm, covDeriv, frameDeriv] using h

/-- A component of a smooth section over the point, as a function of the time. -/
theorem contDiffOn_component {u : PairPath}
    (hu : IsSmoothSection (fun t => {x | x = 1 ∧ t ∈ I}) u) :
    ContDiffOn ℝ ∞ (fun t => (u t).1 1) I ∧ ∀ a, ContDiffOn ℝ ∞ (fun t => (u t).2 a 1) I := by
  have hline : ContDiff ℝ ∞ fun s : ℝ => (s, (1 : ℍ[ℝ])) := contDiff_id.prodMk contDiff_const
  have h : ∀ (F : ℝ × ℍ[ℝ] → ℍ[ℝ]),
      ContDiffOn ℝ ∞ F {p | ‖p.2‖⁻¹ • p.2 ∈ {x : ℍ[ℝ] | x = 1 ∧ p.1 ∈ I}} →
        ContDiffOn ℝ ∞ (fun t => F (t, 1)) I := fun F hF =>
    hF.comp hline.contDiffOn fun t ht => ⟨by simp, ht⟩
  exact ⟨by simpa using h _ hu.1, fun a => by simpa using h _ (hu.2.1 a)⟩

/-- Over the point the norm of a 1-form bounds its components and is at most their sum. -/
theorem formNorm_bounds (u : PairPath) (t : ℝ) :
    ‖(u t).1 1‖ ≤ formNorm (fun _ _ => 1) u t 1 ∧
      (∀ a, ‖(u t).2 a 1‖ ≤ formNorm (fun _ _ => 1) u t 1) ∧
      formNorm (fun _ _ => 1) u t 1 ≤ ‖(u t).1 1‖ + ∑ a : Fin 3, ‖(u t).2 a 1‖ := by
  have h1 : formNorm (fun _ _ => 1) u t 1 =
      Real.sqrt (‖(u t).1 1‖ ^ 2 + ∑ k : Fin 3, ‖(u t).2 k 1‖ ^ 2) := by
    simp [formNorm, Matrix.one_apply, (Fin.succ_ne_zero _).symm, Finset.sum_ite_eq, Fin.succ_inj]
  rw [h1]
  refine ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)), fun a =>
    Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  · exact le_trans (Finset.single_le_sum (f := fun k => ‖(u t).2 k 1‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ a)) (le_add_of_nonneg_left (sq_nonneg _))
  · simp only [Fin.sum_univ_three]
    nlinarith [norm_nonneg ((u t).1 1), norm_nonneg ((u t).2 0 1), norm_nonneg ((u t).2 1 1),
      norm_nonneg ((u t).2 2 1)]

/-- Over the point the norm of a right-hand side bounds its components. -/
theorem le_selfDualNorm (w : PairPath) (t : ℝ) :
    ‖(w t).1 1‖ ≤ selfDualNorm (fun _ _ => 1) w t 1 ∧
      ∀ a, ‖(w t).2 a 1‖ ≤ selfDualNorm (fun _ _ => 1) w t 1 := by
  have h1 : selfDualNorm (fun _ _ => 1) w t 1 =
      Real.sqrt (‖(w t).1 1‖ ^ 2 + 2 * ∑ k : Fin 3, ‖(w t).2 k 1‖ ^ 2) := by
    simp [selfDualNorm, Matrix.one_apply, Finset.sum_ite_eq, Fin.succ_inj]
  rw [h1]
  refine ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity)), fun a =>
    Real.le_sqrt_of_sq_le ?_⟩
  have := Finset.single_le_sum (f := fun k => ‖(w t).2 k 1‖ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ a)
  nlinarith [sq_nonneg ‖(w t).1 1‖, sq_nonneg ‖(w t).2 a 1‖]

/-- Over the point on the times of an open set `I`, the operator is onto when the two ordinary
differential equations have decaying solutions. -/
theorem exists_preimage (hI : IsOpen I) {w : PairPath}
    (hw : w ∈ cobordismTargets (fun t => {x | x = 1 ∧ t ∈ I}) fun _ _ => 1)
    (hsolve : ∀ (c : ℝ) (g : ℝ → ℍ[ℝ]) (C δ : ℝ), 0 ≤ c → 0 < δ → ContDiffOn ℝ ∞ g I →
      (∀ s, (g s).re = 0) → (∀ s ∈ I, ‖g s‖ ≤ C * Real.exp (-δ * |s|)) →
      ∃ (f : ℝ → ℍ[ℝ]) (C' δ' : ℝ), 0 < δ' ∧ ContDiffOn ℝ ∞ f I ∧
        (∀ t ∈ I, HasDerivAt f (c • f t + g t) t) ∧ (∀ t ∈ I, (f t).re = 0) ∧
        ∀ t ∈ I, ‖f t‖ ≤ C' * Real.exp (-δ' * |t|)) :
    ∃ u ∈ cobordismSections (fun t => {x | x = 1 ∧ t ∈ I}) (fun _ _ => 1) 0 0,
      cobordismOperator (fun t => {x | x = 1 ∧ t ∈ I}) (fun _ _ => 1) 0 0 u = w := by
  classical
  let W : ℝ → Set ℍ[ℝ] := fun t => {x | x = 1 ∧ t ∈ I}
  obtain ⟨δ, hδ, C, hC⟩ := hw.2
  have hwb : ∀ s ∈ I, selfDualNorm (fun _ _ => 1) w s 1 ≤ C * Real.exp (-δ * |s|) := fun s hs =>
    hC s 1 ⟨rfl, hs⟩
  obtain ⟨hw1, hw2⟩ := contDiffOn_component hw.1
  obtain ⟨f, Cf, δf, hδf, hf, hfd, hfr, hfb⟩ := hsolve 0 (fun s => (w s).1 1) C δ le_rfl hδ hw1
    (fun s => (hw.1.2.2 s 1).1) fun s hs => (le_selfDualNorm w s).1.trans (hwb s hs)
  choose b Cb δb hδb hb hbd hbr hbb using fun a => hsolve 2 (fun s => (w s).2 a 1) C δ
    (by norm_num) hδ (hw2 a) (fun s => ((hw.1.2.2 s 1).2.2 a).1)
    fun s hs => ((le_selfDualNorm w s).2 a).trans (hwb s hs)
  let u : PairPath := fun t =>
    (fun x => if x = 1 ∧ t ∈ I then f t else 0, fun a x => if x = 1 ∧ t ∈ I then b a t else 0)
  have hsupp : ∀ t x, x ≠ 1 → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0 := fun t x hx =>
    ⟨if_neg fun h => hx h.1, fun a => if_neg fun h => hx h.1⟩
  have hop : cobordismOperator W (fun _ _ => 1) 0 0 u = w := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      by_cases hx : x ∈ W t
    · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ I := hx
      have he : (fun s => (u s).1 1) =ᶠ[𝓝 t] f := by
        filter_upwards [hI.mem_nhds ht] with s hs
        simp [u, hs]
      rw [cobordismOperator_point_fst (W := W) hsupp ⟨rfl, ht⟩, he.deriv_eq, (hfd t ht).deriv]
      simp
    · exact (Set.indicator_of_notMem hx _).trans ((hw.1.2.2 t x).2.1 hx).symm
    · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ I := hx
      have he : (fun s => (u s).2 a 1) =ᶠ[𝓝 t] b a := by
        filter_upwards [hI.mem_nhds ht] with s hs
        simp [u, hs]
      rw [cobordismOperator_point_snd (W := W) hsupp ⟨rfl, ht⟩, he.deriv_eq, (hbd a t ht).deriv]
      simp [u, ht]
    · exact (Set.indicator_of_notMem hx _).trans (((hw.1.2.2 t x).2.2 a).2 hx).symm
  refine ⟨u, ⟨⟨?_, fun a => ?_, fun t x => ⟨?_, fun hx => if_neg hx, fun a => ⟨?_, fun hx =>
    if_neg hx⟩⟩⟩, ?_, by rw [hop]; exact hw⟩, hop⟩
  · exact (hf.comp contDiff_fst.contDiffOn fun p hp => hp.2).congr fun p hp => if_pos hp
  · exact ((hb a).comp contDiff_fst.contDiffOn fun p hp => hp.2).congr fun p hp => if_pos hp
  · simp only [u]
    split_ifs with h
    exacts [hfr t h.2, rfl]
  · simp only [u]
    split_ifs with h
    exacts [hbr a t h.2, rfl]
  · obtain ⟨δ₀, hδ₀, hle, hlea⟩ : ∃ d > 0, d ≤ δf ∧ ∀ a, d ≤ δb a :=
      ⟨min δf (min (δb 0) (min (δb 1) (δb 2))), by simp [hδf, hδb], min_le_left _ _,
        fun a => by fin_cases a <;> simp⟩
    refine ⟨δ₀, hδ₀, |Cf| + ∑ a : Fin 3, |Cb a|, fun t x hx => ?_⟩
    obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ I := hx
    have hm : ∀ (K d : ℝ), δ₀ ≤ d →
        K * Real.exp (-d * |t|) ≤ |K| * Real.exp (-δ₀ * |t|) := fun K d hd =>
      mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
        (Real.exp_pos _).le (abs_nonneg _)
    refine (formNorm_bounds u t).2.2.trans ?_
    rw [add_mul, Finset.sum_mul]
    refine add_le_add ?_ (Finset.sum_le_sum fun a _ => ?_)
    · simpa [u, ht] using (hfb t ht).trans (hm _ _ hle)
    · simpa [u, ht] using (hbb a t ht).trans (hm _ _ (hlea a))

/-- On the half-line over the point the operator of the zero connection is a bijection of the
decaying sections onto the decaying right-hand sides. -/
theorem existsUnique_preimage_halfLine {w : PairPath}
    (hw : w ∈ cobordismTargets (fun t => {x | x = 1 ∧ t ∈ Ioi (0 : ℝ)}) fun _ _ => 1) :
    ∃! u, u ∈ cobordismSections (fun t => {x | x = 1 ∧ t ∈ Ioi (0 : ℝ)}) (fun _ _ => 1) 0 0 ∧
      cobordismOperator (fun t => {x | x = 1 ∧ t ∈ Ioi (0 : ℝ)}) (fun _ _ => 1) 0 0 u = w := by
  let W : ℝ → Set ℍ[ℝ] := fun t => {x | x = 1 ∧ t ∈ Ioi (0 : ℝ)}
  obtain ⟨u, hu, he⟩ := exists_preimage isOpen_Ioi hw fun c g C δ hc hδ hg hg' hb => by
    obtain ⟨f, h1, h2, h3, h4⟩ := exists_solution_halfLine hc hδ hg hg'
      fun s hs => by simpa [abs_of_pos (mem_Ioi.1 hs)] using hb s hs
    exact ⟨f, C / (c + δ), δ, hδ, h1, h2, h3, fun t ht => by
      simpa [abs_of_pos (mem_Ioi.1 ht)] using h4 t ht⟩
  refine ⟨u, ⟨hu, he⟩, fun v hv => ?_⟩
  have hs : ∀ z ∈ cobordismSections W (fun _ _ => 1) 0 0,
      ∀ t x, x ≠ 1 → (z t).1 x = 0 ∧ ∀ a, (z t).2 a x = 0 := fun z hz t x hx =>
    ⟨(hz.1.2.2 t x).2.1 fun h => hx h.1, fun a => ((hz.1.2.2 t x).2.2 a).2 fun h => hx h.1⟩
  have hd : ∀ z : ℝ → ℍ[ℝ], ContDiffOn ℝ ∞ z (Ioi 0) → ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt z (deriv z t) t := fun z hz t ht =>
    ((hz.differentiableOn (by norm_num) t ht).differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
  obtain ⟨δ₁, hδ₁, C₁, hC₁⟩ := hu.2.1
  obtain ⟨δ₂, hδ₂, C₂, hC₂⟩ := hv.1.2.1
  have key : ∀ (c : ℝ) (y z g : ℝ → ℍ[ℝ]), 0 ≤ c → ContDiffOn ℝ ∞ y (Ioi 0) →
      ContDiffOn ℝ ∞ z (Ioi 0) → (∀ t ∈ Ioi (0 : ℝ), deriv y t - c • y t = g t) →
      (∀ t ∈ Ioi (0 : ℝ), deriv z t - c • z t = g t) →
      (∀ t ∈ Ioi (0 : ℝ), ‖y t‖ ≤ C₂ * Real.exp (-δ₂ * |t|)) →
      (∀ t ∈ Ioi (0 : ℝ), ‖z t‖ ≤ C₁ * Real.exp (-δ₁ * |t|)) →
      ∀ t ∈ Ioi (0 : ℝ), y t = z t := by
    intro c y z g hc hy hz ey ez by' bz t ht
    refine sub_eq_zero.1 (eq_zero_of_halfLine (f := fun s => y s - z s) hc (lt_min hδ₂ hδ₁)
      (C := |C₂| + |C₁|) (fun s hs => ?_) (fun s hs => ?_) ht)
    · refine ((hd y hy s hs).sub (hd z hz s hs)).congr_deriv ?_
      rw [sub_eq_iff_eq_add.1 (ey s hs), sub_eq_iff_eq_add.1 (ez s hs), smul_sub]
      abel
    · have hm : ∀ (K d : ℝ), min δ₂ δ₁ ≤ d →
          K * Real.exp (-d * |s|) ≤ |K| * Real.exp (-min δ₂ δ₁ * s) := fun K d hd => by
        rw [abs_of_pos (mem_Ioi.1 hs)]
        exact mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 (by nlinarith [mem_Ioi.1 hs]))
          (Real.exp_pos _).le (abs_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add ((by' s hs).trans (hm _ _ (min_le_left _ _)))
        ((bz s hs).trans (hm _ _ (min_le_right _ _)))
  obtain ⟨hu1, hu2⟩ := contDiffOn_component hu.1
  obtain ⟨hv1, hv2⟩ := contDiffOn_component hv.1.1
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    by_cases hx : x ∈ W t
  · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
    refine key 0 _ _ (fun s => (w s).1 1) le_rfl hv1 hu1 (fun s hs' => ?_) (fun s hs' => ?_)
      (fun s hs' => (formNorm_bounds v s).1.trans (hC₂ s 1 ⟨rfl, hs'⟩))
      (fun s hs' => (formNorm_bounds u s).1.trans (hC₁ s 1 ⟨rfl, hs'⟩)) t ht
    · rw [zero_smul, sub_zero, ← cobordismOperator_point_fst (W := W) (hs v hv.1) ⟨rfl, hs'⟩,
        hv.2]
    · rw [zero_smul, sub_zero, ← cobordismOperator_point_fst (W := W) (hs u hu) ⟨rfl, hs'⟩, he]
  · rw [(hv.1.1.2.2 t x).2.1 hx, (hu.1.2.2 t x).2.1 hx]
  · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
    refine key 2 _ _ (fun s => (w s).2 a 1) (by norm_num) (hv2 a) (hu2 a) (fun s hs' => ?_)
      (fun s hs' => ?_)
      (fun s hs' => ((formNorm_bounds v s).2.1 a).trans (hC₂ s 1 ⟨rfl, hs'⟩))
      (fun s hs' => ((formNorm_bounds u s).2.1 a).trans (hC₁ s 1 ⟨rfl, hs'⟩)) t ht
    · rw [← cobordismOperator_point_snd (W := W) (hs v hv.1) ⟨rfl, hs'⟩, hv.2]
    · rw [← cobordismOperator_point_snd (W := W) (hs u hu) ⟨rfl, hs'⟩, he]
  · rw [((hv.1.1.2.2 t x).2.2 a).2 hx, ((hu.1.2.2 t x).2.2 a).2 hx]

/-- On the half-line over the point the 1-form `exp (-c t) i` in the first direction is, for
`c > 0`, a decaying section, and the operator of the zero connection with a perturbation of
derivative `l` at zero multiplies it by `l - c - 2`. -/
theorem expSection_mem (c l : ℝ) (hc : 0 < c) (P : ℝ → Form → Form)
    (hP : ∀ t (b : Form) k, deriv (fun s : ℝ => P t (s • b) k 1) 0 = l • b k 1) :
    let W : ℝ → Set ℍ[ℝ] := fun t => {x | x = 1 ∧ t ∈ Ioi (0 : ℝ)}
    let u : PairPath := fun t =>
      restrict (W t) (0, fun k _ => if k = 0 then Real.exp (-c * t) • imUnit 0 else 0)
    u ∈ cobordismSections W (fun _ _ => 1) P 0 ∧
      cobordismOperator W (fun _ _ => 1) P 0 u = (l - c - 2) • u ∧ u ≠ 0 := by
  intro W u
  have hsupp : ∀ t x, x ≠ 1 → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0 := fun t x hx =>
    ⟨Set.indicator_of_notMem (fun h => hx h.1) _, fun a =>
      Set.indicator_of_notMem (fun h => hx h.1) _⟩
  have hfst : ∀ t x, (u t).1 x = 0 := fun t x => by simp [u, restrict]
  have hsnd : ∀ t k x, x ∈ W t →
      (u t).2 k x = if k = 0 then Real.exp (-c * t) • imUnit 0 else 0 := fun t k x hx =>
    Set.indicator_of_mem hx _
  have hexp : ∀ t, HasDerivAt (fun r : ℝ => Real.exp (-c * r)) (Real.exp (-c * t) * -c) t :=
    fun t => by simpa using ((hasDerivAt_id t).const_mul (-c)).exp
  have hop : cobordismOperator W (fun _ _ => 1) P 0 u = (l - c - 2) • u := by
    funext t
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      by_cases hx : x ∈ W t
    · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
      show (cobordismOperator W (fun _ _ => 1) 0 0 u t).1 1 = _
      rw [cobordismOperator_point_fst (W := W) hsupp ⟨rfl, ht⟩]
      simp [hfst]
    · rw [show (cobordismOperator W (fun _ _ => 1) P 0 u t).1 x = 0 from
        Set.indicator_of_notMem hx _]
      simp [hfst]
    · obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
      have h0 := cobordismOperator_point_snd (W := W) hsupp ⟨rfl, ht⟩ a
      simp only [cobordismOperator, restrict, Pi.zero_apply, deriv_const, add_zero, Prod.snd_zero,
        zero_add] at h0 ⊢
      rw [Set.indicator_of_mem (show (1 : ℍ[ℝ]) ∈ W t from ⟨rfl, ht⟩)] at h0 ⊢
      rw [h0, hP]
      have he : (fun r => (u r).2 a 1) =ᶠ[𝓝 t]
          fun r => if a = 0 then Real.exp (-c * r) • imUnit 0 else 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr using hsnd r a 1 ⟨rfl, hr⟩
      rw [he.deriv_eq, show ((l - c - 2) • u) t = (l - c - 2) • u t from rfl, Prod.smul_snd,
        Pi.smul_apply, Pi.smul_apply, hsnd t a 1 ⟨rfl, ht⟩]
      by_cases ha : a = 0
      · simp only [ha, if_true]
        rw [((hexp t).smul_const (imUnit 0)).deriv]
        module
      · simp [ha]
    · rw [show (cobordismOperator W (fun _ _ => 1) P 0 u t).2 a x = 0 from
        Set.indicator_of_notMem hx _]
      show 0 = (l - c - 2) • (u t).2 a x
      rw [show (u t).2 a x = 0 from Set.indicator_of_notMem hx _, smul_zero]
  have hsmooth : ∀ r : ℝ, IsSmoothSection W (r • u) := by
    intro r
    have hz : ∀ t x a, x ∉ W t → (u t).2 a x = 0 := fun t x a hx =>
      Set.indicator_of_notMem hx _
    refine ⟨(contDiffOn_const (c := (0 : ℍ[ℝ]))).congr fun p _ => by simp [hfst], fun a => ?_,
      fun t x => ⟨by simp [hfst], fun _ => by simp [hfst], fun a => ⟨?_, fun hx => by
        simp [hz t x a hx]⟩⟩⟩
    · refine ContDiffOn.congr (f := fun p : ℝ × ℍ[ℝ] =>
        r • if a = 0 then Real.exp (-c * p.1) • imUnit 0 else 0) ?_ fun p hp => ?_
      · by_cases ha : a = 0
        · simp only [ha, if_true]
          exact (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul
            contDiff_const).const_smul r).contDiffOn
        · simp only [ha, if_false]
          exact contDiffOn_const
      · show r • (u p.1).2 a _ = _
        rw [hsnd p.1 a _ hp]
    · by_cases hx : x ∈ W t
      · show (r • (u t).2 a x).re = 0
        rw [hsnd t a x hx]
        split_ifs <;> simp [re_imUnit]
      · simp [hz t x a hx]
  have hn : ∀ (r : ℝ) t, t ∈ Ioi (0 : ℝ) → ∀ a, ‖((r • u) t).2 a 1‖ ≤ |r| * Real.exp (-c * t) := by
    intro r t ht a
    show ‖r • (u t).2 a 1‖ ≤ _
    rw [hsnd t a 1 ⟨rfl, ht⟩, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, norm_imUnit, mul_one]
    · simpa using (Real.exp_pos (-c * t)).le
  refine ⟨⟨by simpa using hsmooth 1, ⟨c, hc, 3, ?_⟩, ?_⟩, hop, fun h => ?_⟩
  · intro t x hx
    obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
    refine (formNorm_bounds u t).2.2.trans ?_
    rw [hfst, norm_zero, zero_add, abs_of_pos (mem_Ioi.1 ht)]
    refine (Finset.sum_le_sum fun a _ => ((hn 1 t ht a).trans_eq' (by simp))).trans ?_
    simp
  · rw [hop]
    refine ⟨hsmooth _, c, hc, 4 * |l - c - 2|, fun t x hx => ?_⟩
    obtain ⟨rfl, ht⟩ : x = 1 ∧ t ∈ Ioi (0 : ℝ) := hx
    rw [abs_of_pos (mem_Ioi.1 ht)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hs := fun a => hn (l - c - 2) t ht a
    have h0 : ((l - c - 2) • u) t = (l - c - 2) • u t := rfl
    rw [h0] at hs ⊢
    simp only [Prod.smul_fst, Pi.smul_apply, hfst, smul_zero, norm_zero, inv_one,
      Matrix.one_apply, Fin.succ_inj, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, div_one, real_inner_self_eq_norm_sq, Fin.sum_univ_three]
    nlinarith [hs 0, hs 1, hs 2, norm_nonneg (((l - c - 2) • u t).2 0 1),
      norm_nonneg (((l - c - 2) • u t).2 1 1), norm_nonneg (((l - c - 2) • u t).2 2 1)]
  · have h1 : (u 1).2 0 1 = 0 := by rw [h]; rfl
    rw [hsnd 1 0 1 ⟨rfl, mem_Ioi.2 one_pos⟩, if_pos rfl, smul_eq_zero] at h1
    exact (h1.resolve_left (Real.exp_pos _).ne') |> (fun e => by
      simpa [imUnit] using congrArg (fun q : ℍ[ℝ] => q.imI) e)

end PointHalfLine

end SingularInstanton
