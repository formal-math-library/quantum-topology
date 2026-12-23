/-
The cylinder over one point of the 3-sphere, where the linearised anti-self-duality operator of
the zero connection is an ordinary differential operator.
-/
import Canon.InstantonFloer.CobordismOperator
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The line over one point

For the family of one-point subsets `{1}` of the slices of `ℝ × S³`, the product metric and no
perturbation, the operator of the zero connection is `(γ, b) ↦ (γ′, b′ - 2 b)`.  The zero
connection solves the equations and its operator has no decaying kernel and is not onto.
-/

open scoped Quaternion ContDiff Topology
open Metric

noncomputable section

namespace SingularInstanton

namespace PointCylinder

/-- Twice the self-dual part of `dt ∧ E + β` for the product with the round sphere has the
electric part `E + β`. -/
theorem selfDualPart_round (E β : ℝ → Form) (t : ℝ) (k : Fin 3) (x : ℍ[ℝ]) :
    selfDualPart (fun _ _ => 1) E β t k x = E t k x + β t k x := by
  rw [selfDualPart, starElectric, Matrix.det_one, Real.sqrt_one, one_smul, inv_one]
  fin_cases k <;> simp [Fin.sum_univ_succ, Matrix.one_apply]

/-- A function on the line that is zero near `0`, except perhaps at `0`, has derivative `0`
there. -/
theorem deriv_eq_zero_of_eventually {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ → F} (hh : ∀ᶠ s in 𝓝[≠] 0, h s = 0) : deriv h 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ h 0
  · have hlim : Filter.Tendsto h (𝓝[≠] 0) (𝓝 (h 0)) :=
      hd.continuousAt.continuousWithinAt.tendsto
    have h0 : h 0 = 0 := tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr' (hh.mono fun s hs => hs.symm))
    have he : h =ᶠ[𝓝 0] fun _ => (0 : F) := by
      filter_upwards [eventually_nhdsWithin_iff.1 hh] with s hs
      by_cases hs0 : s = 0
      · rw [hs0, h0]
      · exact hs hs0
    rw [he.deriv_eq, deriv_const]
  · exact deriv_zero_of_not_differentiableAt hd

/-- A function on the sphere that vanishes away from the point `1` has frame derivatives `0`
there. -/
theorem frameDeriv_eq_zero_of_singleton {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : Fin 3) {g : ℍ[ℝ] → F} (hg : ∀ x, x ≠ 1 → g x = 0) : frameDeriv a g 1 = 0 := by
  refine deriv_eq_zero_of_eventually ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.2 one_pos)
    one_pos)] with s hs hs'
  refine hg _ fun h => ?_
  rw [one_mul] at h
  have hsin : Real.sin s = 0 := by
    fin_cases a
    · have := congrArg (fun q : ℍ[ℝ] => q.imI) h
      change Real.cos s * 0 + Real.sin s * 1 = 0 at this
      linarith
    · have := congrArg (fun q : ℍ[ℝ] => q.imJ) h
      change Real.cos s * 0 + Real.sin s * 1 = 0 at this
      linarith
    · have := congrArg (fun q : ℍ[ℝ] => q.imK) h
      change Real.cos s * 0 + Real.sin s * 1 = 0 at this
      linarith
  exact hs ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hs'.1, Real.two_le_pi])
    (by linarith [hs'.2, Real.two_le_pi])).1 hsin)

/-- The linearised operator at the zero connection over the line over the point `1`, for the
product metric and no perturbation, is `d/dt` at that point, minus `2 b` on the 1-form. -/
theorem cobordismOperator_point {u : PairPath}
    (hu : ∀ t x, x ≠ 1 → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0) (t : ℝ) :
    (cobordismOperator (fun _ => {1}) (fun _ _ => 1) 0 0 u t).1 1 =
      deriv (fun s => (u s).1 1) t := by
  have hf : ∀ k, frameDeriv k (raise (fun _ _ => 1) u k.succ t) (1 : ℍ[ℝ]) = 0 := fun k =>
    frameDeriv_eq_zero_of_singleton k fun x hx => by simp [raise, (hu t x hx).1, (hu t x hx).2]
  have hr : (fun s => raise (fun _ _ => 1) u 0 s (1 : ℍ[ℝ])) = fun s => (u s).1 1 :=
    funext fun s => by simp [raise, (Fin.succ_ne_zero _).symm]
  simp [cobordismOperator, restrict, divergence, hf, hr, Ring.lie_def]

/-- On a section supported over the point the 1-form part of the operator of the zero connection
is `b′ - 2 b`: the derivative in the time and the curl, which on the left-invariant forms is
`-2`. -/
theorem cobordismOperator_point_snd {W : ℝ → Set ℍ[ℝ]} {u : PairPath}
    (hu : ∀ t x, x ≠ 1 → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0) {t : ℝ} (ht : 1 ∈ W t)
    (k : Fin 3) :
    (cobordismOperator W (fun _ _ => 1) 0 0 u t).2 k 1 =
      deriv (fun s => (u s).2 k 1) t - (2 : ℝ) • (u t).2 k 1 := by
  have h1 : ∀ a, frameDeriv a (u t).1 (1 : ℍ[ℝ]) = 0 := fun a =>
    frameDeriv_eq_zero_of_singleton a fun x hx => (hu t x hx).1
  have h2 : ∀ a b, frameDeriv a ((u t).2 b) (1 : ℍ[ℝ]) = 0 := fun a b =>
    frameDeriv_eq_zero_of_singleton a fun x hx => (hu t x hx).2 b
  simp [cobordismOperator, restrict, ht, selfDualPart_round, electric,
    covDeriv, covCurl, h1, h2, Ring.lie_def, sub_eq_add_neg]

/-- For the product with the round sphere the operator of the zero connection carries the zero
section to zero, over any family of subsets of the slices. -/
theorem cobordismOperator_zero_round (W : ℝ → Set ℍ[ℝ]) :
    cobordismOperator W (fun _ _ => 1) 0 0 0 = 0 := by
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    refine Set.indicator_apply_eq_zero.2 fun _ => ?_ <;>
    simp [divergence, raise, selfDualPart_round, electric, covDeriv, covCurl,
      frameDeriv, Ring.lie_def]

/-- The zero connection solves the equations on the line over the point, and its linearised
operator has no kernel among the decaying sections. -/
theorem isCobordismInstanton_and_kernel :
    IsCobordismInstanton (fun _ => {(1 : ℍ[ℝ])}) (fun _ _ => 1) 0 0 0 0 0 0 0 ∧
      ∀ u ∈ cobordismSections (fun _ => {(1 : ℍ[ℝ])}) (fun _ _ => 1) 0 0,
        cobordismOperator (fun _ => {(1 : ℍ[ℝ])}) (fun _ _ => 1) 0 0 u = 0 → u = 0 := by
  refine ⟨⟨?_, fun t k x _ => ?_⟩, fun u hu hz => ?_⟩
  · have he : (fun t => restrict {(1 : ℍ[ℝ])}
        ((0 : PairPath) t - reference 0 0 0 0 0 t)) = 0 := by
      funext t
      refine Prod.ext ?_ (funext fun a => ?_) <;> simp [restrict, reference]
    have hop := cobordismOperator_zero_round fun _ => {(1 : ℍ[ℝ])}
    rw [he]
    refine ⟨⟨contDiffOn_const, fun a => contDiffOn_const, fun t x => by simp⟩, ⟨1, one_pos, 0, fun t x _ => ?_⟩, ?_⟩
    · simp [formNorm]
    · rw [hop]
      refine ⟨⟨contDiffOn_const, fun a => contDiffOn_const, fun t x => by simp⟩, 1, one_pos, 0,
        fun t x _ => ?_⟩
      simp [selfDualNorm]
  · simp [selfDualPart_round, curvatureElectric, curvatureForm, covDeriv,
      frameDeriv]
  obtain ⟨hus, hud, -⟩ := hu
  have hsupp : ∀ t x, x ≠ 1 → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0 := fun t x hx =>
    ⟨(hus.2.2 t x).2.1 hx, fun a => ((hus.2.2 t x).2.2 a).2 hx⟩
  have hline : ContDiff ℝ ∞ fun s : ℝ => (s, (1 : ℍ[ℝ])) := contDiff_id.prodMk contDiff_const
  have hd1 : Differentiable ℝ fun t => (u t).1 (1 : ℍ[ℝ]) := by
    have hc := hus.1.comp hline.contDiffOn (s := Set.univ) fun s _ => by simp
    simp only [Function.comp_def, norm_one, inv_one, one_smul, contDiffOn_univ] at hc
    exact hc.differentiable (by norm_num)
  have hd2 : ∀ k, Differentiable ℝ fun t => (u t).2 k (1 : ℍ[ℝ]) := fun k => by
    have hc := (hus.2.1 k).comp hline.contDiffOn (s := Set.univ) fun s _ => by simp
    simp only [Function.comp_def, norm_one, inv_one, one_smul, contDiffOn_univ] at hc
    exact hc.differentiable (by norm_num)
  obtain ⟨δ, hδ, C, hC⟩ := hud
  have hnorm : ∀ t, ‖(u t).1 1‖ ≤ C * Real.exp (-δ * |t|) ∧
      ∀ k, ‖(u t).2 k 1‖ ≤ C * Real.exp (-δ * |t|) := by
    intro t
    have h1 : formNorm (fun _ _ => 1) u t 1 =
        Real.sqrt (‖(u t).1 1‖ ^ 2 + ∑ k : Fin 3, ‖(u t).2 k 1‖ ^ 2) := by
      simp [formNorm, Matrix.one_apply, (Fin.succ_ne_zero _).symm, Finset.sum_ite_eq, Fin.succ_inj]
    have h2 := hC t 1 rfl
    rw [h1] at h2
    refine ⟨le_trans (Real.le_sqrt_of_sq_le ?_) h2, fun k => le_trans (Real.le_sqrt_of_sq_le ?_) h2⟩
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _)
    · exact le_trans (Finset.single_le_sum (f := fun k => ‖(u t).2 k 1‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ k)) (le_add_of_nonneg_left (sq_nonneg _))
  have htop : ∀ {F : ℝ → ℍ[ℝ]}, (∀ t, ‖F t‖ ≤ C * Real.exp (-δ * |t|)) →
      Filter.Tendsto F Filter.atTop (𝓝 0) := by
    intro F hF
    refine squeeze_zero_norm hF ?_
    rw [← mul_zero C]
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
    exact Filter.tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ)
  have hz1 : ∀ t, (u t).1 (1 : ℍ[ℝ]) = 0 := by
    intro t
    have hconst := is_const_of_deriv_eq_zero hd1 fun s => by
      rw [← cobordismOperator_point hsupp s, hz]
      rfl
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun s => hconst t s)
      (htop fun s => (hnorm s).1)
  have hz2 : ∀ t k, (u t).2 k (1 : ℍ[ℝ]) = 0 := by
    intro t k
    let F : ℝ → ℍ[ℝ] := fun s => Real.exp (-2 * s) • (u s).2 k 1
    have hF : ∀ s, HasDerivAt F 0 s := by
      intro s
      have h2 : deriv (fun r => (u r).2 k (1 : ℍ[ℝ])) s = (2 : ℝ) • (u s).2 k 1 := by
        have h := cobordismOperator_point_snd (W := fun _ => {(1 : ℍ[ℝ])}) hsupp (t := s) rfl k
        rw [hz] at h
        exact sub_eq_zero.1 h.symm
      have h3 : HasDerivAt (fun r : ℝ => Real.exp (-2 * r)) (Real.exp (-2 * s) * -2) s := by
        simpa using ((hasDerivAt_id s).const_mul (-2)).exp
      have h4 := h3.smul (hd2 k s).hasDerivAt
      rw [h2, smul_smul, ← add_smul] at h4
      rwa [show Real.exp (-2 * s) * 2 + Real.exp (-2 * s) * -2 = 0 by ring, zero_smul] at h4
    have hconst := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
      fun s => (hF s).deriv
    have hlim : Filter.Tendsto F Filter.atTop (𝓝 0) := by
      have he : Filter.Tendsto (fun s : ℝ => Real.exp (-2 * s)) Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
      simpa [F] using he.smul (htop fun s => (hnorm s).2 k)
    have h0 : F t = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun s => hconst t s) hlim
    exact (smul_eq_zero.1 h0).resolve_left (Real.exp_pos _).ne'
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · by_cases hx : x = 1
    · rw [hx, hz1]; rfl
    · exact (hsupp t x hx).1
  · by_cases hx : x = 1
    · rw [hx, hz2]; rfl
    · exact (hsupp t x hx).2 a

/-- The operator of the zero connection on the line over the point is not onto: a bump in the
function part is no derivative of a decaying function. -/
theorem exists_target_forall_ne :
    ∃ w ∈ cobordismTargets (fun _ => {(1 : ℍ[ℝ])}) (fun _ _ => 1),
      ∀ u ∈ cobordismSections (fun _ => {(1 : ℍ[ℝ])}) (fun _ _ => 1) 0 0,
        cobordismOperator (fun _ => {(1 : ℍ[ℝ])}) (fun _ _ => 1) 0 0 u ≠ w := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  classical
  let w : PairPath := fun t => (fun x => if x = 1 then b t • imUnit 0 else 0, 0)
  have hw : w ∈ cobordismTargets (fun _ => {(1 : ℍ[ℝ])}) (fun _ _ => 1) := by
    refine ⟨⟨?_, fun a => contDiffOn_const, fun t x => ⟨?_, ?_, fun a => ⟨rfl, fun _ => rfl⟩⟩⟩,
      1, one_pos, Real.exp 2 * ‖imUnit 0‖, fun t x hx => ?_⟩
    · refine ((b.contDiff.comp contDiff_fst).smul (contDiff_const (c := imUnit 0))).contDiffOn.congr
        fun p hp => ?_
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hp
      simp [w, hp]
    · simp only [w]
      split_ifs
      · show b t * 0 = 0
        ring
      · rfl
    · intro hx
      exact if_neg hx
    · obtain rfl : x = 1 := hx
      simp only [w, selfDualNorm, if_pos, Pi.zero_apply, inner_zero_left, mul_zero,
        Finset.sum_const_zero, zero_div, add_zero]
      rw [Real.sqrt_sq (norm_nonneg _), norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      by_cases ht : |t| < 2
      · have h1 : 1 ≤ Real.exp 2 * Real.exp (-1 * |t|) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by linarith)
        calc b t * ‖imUnit 0‖ ≤ 1 * ‖imUnit 0‖ :=
              mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)
          _ ≤ (Real.exp 2 * Real.exp (-1 * |t|)) * ‖imUnit 0‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ = _ := by ring
      · rw [b.zero_of_le_dist (by simpa [Real.dist_eq] using not_lt.1 ht)]
        simp only [zero_mul]
        positivity
  refine ⟨w, hw, fun u ⟨hus, hud, _⟩ hu => ?_⟩
  have hsupp : ∀ t x, x ≠ 1 → (u t).1 x = 0 ∧ ∀ a, (u t).2 a x = 0 := fun t x hx =>
    ⟨(hus.2.2 t x).2.1 hx, fun a => ((hus.2.2 t x).2.2 a).2 hx⟩
  let F : ℝ → ℝ := fun t => ((u t).1 1).imI
  have hdiff : Differentiable ℝ fun t => (u t).1 (1 : ℍ[ℝ]) := by
    intro t
    have hline : ContDiff ℝ ∞ fun s : ℝ => (s, (1 : ℍ[ℝ])) := contDiff_id.prodMk contDiff_const
    have hc := hus.1.comp hline.contDiffOn (s := Set.univ) fun s _ => by simp
    simp only [Function.comp_def, norm_one, inv_one, one_smul, contDiffOn_univ] at hc
    exact (hc.differentiable (by norm_num)).differentiableAt
  let L : ℍ[ℝ] →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q => q.imI, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hF : ∀ t, HasDerivAt F (b t) t := by
    intro t
    have h1 := L.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt
    have h2 : deriv (fun s => (u s).1 (1 : ℍ[ℝ])) t = b t • imUnit 0 := by
      rw [← cobordismOperator_point hsupp t, hu]
      simp [w]
    rw [h2] at h1
    change HasDerivAt F (b t * 1) t at h1
    rwa [mul_one] at h1
  have hmono : Monotone F :=
    monotone_of_deriv_nonneg (fun t => (hF t).differentiableAt) fun t => by
      rw [(hF t).deriv]
      exact b.nonneg
  obtain ⟨δ, hδ, C, hC⟩ := hud
  have hbound : ∀ t, |F t| ≤ C * Real.exp (-δ * |t|) := by
    intro t
    refine le_trans ?_ (hC t 1 rfl)
    have h1 : formNorm (fun _ _ => 1) u t 1 =
        Real.sqrt (‖(u t).1 1‖ ^ 2 + ∑ k : Fin 3, ‖(u t).2 k 1‖ ^ 2) := by
      simp [formNorm, Matrix.one_apply, (Fin.succ_ne_zero _).symm,
        Finset.sum_ite_eq, Fin.succ_inj]
    rw [h1]
    refine (Real.abs_le_sqrt ?_)
    have h2 : ((u t).1 1).imI ^ 2 ≤ ‖(u t).1 1‖ ^ 2 := by
      rw [← Quaternion.normSq_eq_norm_mul_self ((u t).1 1) |>.trans (sq _).symm,
        Quaternion.normSq_def']
      nlinarith [sq_nonneg ((u t).1 1).re, sq_nonneg ((u t).1 1).imJ, sq_nonneg ((u t).1 1).imK]
    have h3 : 0 ≤ ∑ k : Fin 3, ‖(u t).2 k 1‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    exact le_trans h2 (le_add_of_nonneg_right h3)
  have hlim : ∀ {l : Filter ℝ}, Filter.Tendsto (fun t : ℝ => |t|) l Filter.atTop →
      Filter.Tendsto F l (𝓝 0) := by
    intro l hl
    refine squeeze_zero_norm hbound ?_
    rw [← mul_zero C]
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
    exact hl.const_mul_atTop_of_neg (neg_lt_zero.2 hδ)
  have hzero : ∀ t, F t = 0 := fun t => le_antisymm
    (hmono.ge_of_tendsto (hlim Filter.tendsto_abs_atTop_atTop) t)
    (hmono.le_of_tendsto (hlim Filter.tendsto_abs_atBot_atTop) t)
  have hb0 : b 0 = 0 := by
    rw [← (hF 0).deriv, show F = fun _ => (0 : ℝ) from funext hzero, deriv_const]
  rw [b.one_of_mem_closedBall (by simp [b])] at hb0
  exact one_ne_zero hb0

end PointCylinder

end SingularInstanton
