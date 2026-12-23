/-
Paths of smooth vectors which converge at both ends, and the solutions along them.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Decay
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.SmoothTerm

/-!
# Converging paths

Let `p` be a path of smooth vectors of a solvable operator `T` which is bounded with all derivatives
in every order and converges at both ends, and let the operators `K w` depend smoothly on `w`.  The
solutions of `v' = T v - K(p t) v` whose means stay bounded decay exponentially in every order, if
the operators at the ends have no kernel.

## Main definition

* `FurtherProofs.MonopoleKnot.IsConvergingPath hT x y p`: bounded paths from `x` to `y`.

## Main results

* `FurtherProofs.MonopoleKnot.isBddFieldPath_of_flow`: flow lines are bounded.
* `FurtherProofs.MonopoleKnot.IsConvergingPath.exists_mem_weightedPaths`: solutions decay.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

universe v

/-- A continuous path with limits at both ends stays in a compact set. -/
theorem exists_isCompact_of_tendsto {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    {x y : X} (hx : Tendsto f atBot (𝓝 x)) (hy : Tendsto f atTop (𝓝 y)) :
    ∃ L, IsCompact L ∧ ∀ t, f t ∈ L := by
  have h1 : Tendsto (fun t : ℝ => f |t|) (cocompact ℝ) (𝓝 y) :=
    hy.comp (tendsto_norm_cocompact_atTop (E := ℝ))
  have h2 : Tendsto (fun t : ℝ => f (-|t|)) (cocompact ℝ) (𝓝 x) :=
    hx.comp (tendsto_neg_atTop_atBot.comp (tendsto_norm_cocompact_atTop (E := ℝ)))
  refine ⟨_, (h1.isCompact_insert_range_of_cocompact (hf.comp continuous_abs)).union
    (h2.isCompact_insert_range_of_cocompact (hf.comp continuous_abs.neg)), fun t => ?_⟩
  rcases le_total 0 t with ht | ht
  · exact Or.inl (Or.inr ⟨t, by simp [abs_of_nonneg ht]⟩)
  · exact Or.inr (Or.inr ⟨t, by simp [abs_of_nonpos ht]⟩)

/-- The derivative of a converging path with bounded second derivative tends to zero. -/
theorem tendsto_deriv_of_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f f' f'' : ℝ → X} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    {M : ℝ} (hM : ∀ t, ‖f'' t‖ ≤ M) {x : X} (hx : Tendsto f atTop (𝓝 x)) :
    Tendsto f' atTop (𝓝 0) := by
  have hlip : ∀ s t, ‖f' t - f' s‖ ≤ M * |t - s| := fun s t =>
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (hf' r).hasDerivWithinAt) (fun r _ => hM r) (mem_univ s) (mem_univ t)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine (Metric.tendsto_nhds).2 fun ε hε => ?_
  set h := ε / (2 * (M + 1)) with hh
  have h0 : 0 < h := by positivity
  have h1 : Tendsto (fun t => ‖f (t + h) - f t‖) atTop (𝓝 0) := by
    simpa using ((hx.comp (tendsto_atTop_add_const_right _ h tendsto_id)).sub hx).norm
  filter_upwards [h1.eventually_lt_const (show 0 < h * (ε / 2) by positivity)] with t ht
  have h2 := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => f (t + s) - s • f' t) (f' := fun s => f' (t + s) - f' t) (C := M * h)
    (fun s _ => (((hf (t + s)).comp_const_add t s).sub
      (((hasDerivAt_id s).smul_const (f' t)).congr_deriv (one_smul _ _))).hasDerivWithinAt)
    (fun s hs => (hlip t (t + s)).trans (mul_le_mul_of_nonneg_left (by
      rw [add_sub_cancel_left, abs_of_nonneg hs.1]
      exact hs.2) hM0)) (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le)
  simp only [add_zero, zero_smul, sub_zero, Real.norm_of_nonneg h0.le] at h2
  have h3 : h * ‖f' t‖ ≤ ‖f (t + h) - f t‖ + M * h * h := by
    have h4 := norm_le_insert (f (t + h) - f t) (h • f' t)
    rw [norm_smul, Real.norm_of_nonneg h0.le, sub_right_comm] at h4
    linarith
  have h4 : M * h ≤ ε / 2 := by
    rw [hh, ← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [dist_zero_right]
  nlinarith

/-- The path `p` of smooth vectors is bounded with all derivatives in every order and tends in every
order to `x` early and to `y` late. -/
structure IsConvergingPath {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
    (hT : SolvableOperator T) (x y : S) (p : ℝ → S) : Prop where
  isBddFieldPath : IsBddFieldPath hT p
  tendsto_atBot (n : ℕ) : Tendsto (fun t => hT.embed n (p t)) atBot (𝓝 (hT.embed n x))
  tendsto_atTop (n : ℕ) : Tendsto (fun t => hT.embed n (p t)) atTop (𝓝 (hT.embed n y))

variable {S : Type v} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {K : S → End ℝ S} (hK : IsSmoothTerm hT K) {p w : ℝ → S}

include hK in
/-- **Flow lines are bounded with all derivatives**: a path in compact sets of every order, whose
bounded derivative solves a linear equation along the path. -/
theorem isBddFieldPath_of_flow
    (hp : ∀ n t, HasDerivAt (fun s => hT.embed n (p s)) (hT.embed n (w t)) t)
    (hw : ∀ n t, HasDerivAt (fun s => hT.embed n (w s)) (hT.embed n (T (w t) - K (p t) (w t))) t)
    (hc : ∀ n, ∃ L, IsCompact L ∧ ∀ t, hT.embed n (p t) ∈ L)
    (hb : ∀ n, ∃ C, ∀ t, ‖hT.embed n (w t)‖ ≤ C) : IsBddFieldPath hT p ∧ IsBddFieldPath hT w := by
  have hpb : ∀ n, ∃ C, ∀ t, ‖hT.embed n (p t)‖ ≤ C := fun n => by
    obtain ⟨L, hL, h⟩ := hc n
    obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn continuousOn_id
    exact ⟨C, fun t => hC _ (h t)⟩
  have key : ∀ j n, 2 ≤ n → IsBddSmooth j (fun t => hT.embed n (p t)) ∧
      IsBddSmooth j fun t => hT.embed n (w t) := fun j => by
    induction j with
    | zero => exact fun n _ =>
        ⟨⟨continuous_iff_continuousAt.2 fun t => (hp n t).continuousAt, hpb n⟩,
          ⟨continuous_iff_continuousAt.2 fun t => (hw n t).continuousAt, hb n⟩⟩
    | succ j ih =>
      refine fun n hn => ⟨⟨hpb n, _, hp n, (ih n hn).2⟩, ⟨hb n, _, hw n, ?_⟩⟩
      obtain ⟨Λ, hΛc, hΛ⟩ := hK.exists_lift n hn
      obtain ⟨L, hL, hLp⟩ := hc n
      have h1 := isBddSmooth_comp (ih n hn).1 hΛc fun k => by
        obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
          (hΛc.continuous_iteratedFDeriv (m := k) (mod_cast le_top)).continuousOn
        exact ⟨C, fun t => hC _ (hLp t)⟩
      have h2 := ((ih (n + 1) (by omega)).2.map
        (SolvableOperator.scaleMap (hT.isScaleBounded_self n))).sub (h1.clmApply (ih n hn).2)
      simpa only [SolvableOperator.scaleMap_embed, hΛ, ← map_sub] using h2
  have hlow : ∀ {q : ℝ → S} {j : ℕ} (n : ℕ), IsBddSmooth j (fun t => hT.embed (n + 2) (q t)) →
      IsBddSmooth j fun t => hT.embed n (q t) := fun n h => by
    have h1 := h.map (SolvableOperator.scaleMap
      (SolvableOperator.isScaleBounded_id (hT := hT) (show n ≤ n + 2 by omega)))
    simpa only [SolvableOperator.scaleMap_embed, LinearMap.id_apply] using h1
  exact ⟨fun n j => hlow n (key j (n + 2) (by omega)).1,
    fun n j => hlow n (key j (n + 2) (by omega)).2⟩

/-- A bounded path run backwards. -/
theorem isBddSmooth_comp_neg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u : ℝ → X}
    {j : ℕ} (hu : IsBddSmooth j u) : IsBddSmooth j fun t => u (-t) := by
  induction j generalizing u with
  | zero =>
    obtain ⟨h1, C, hC⟩ := hu
    exact ⟨h1.comp continuous_neg, C, fun t => hC (-t)⟩
  | succ j ih =>
    obtain ⟨⟨C, hC⟩, u', hd, hu'⟩ := hu
    refine ⟨⟨C, fun t => hC (-t)⟩, fun t => (-ContinuousLinearMap.id ℝ X) (u' (-t)), fun t => ?_,
      (ih hu').map _⟩
    exact ((hd (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)

namespace IsConvergingPath

variable {x y : S} (h : IsConvergingPath hT x y p)

include h

/-- The path run backwards. -/
theorem comp_neg : IsConvergingPath hT y x fun t => p (-t) where
  isBddFieldPath n j := isBddSmooth_comp_neg (h.isBddFieldPath n j)
  tendsto_atBot n := (h.tendsto_atTop n).comp tendsto_neg_atBot_atTop
  tendsto_atTop n := (h.tendsto_atBot n).comp tendsto_neg_atTop_atBot

/-- The path stays in a compact set of every order. -/
theorem exists_isCompact (n : ℕ) : ∃ L, IsCompact L ∧ ∀ t, hT.embed n (p t) ∈ L :=
  exists_isCompact_of_tendsto (h.isBddFieldPath n 0).continuous (h.tendsto_atBot n)
    (h.tendsto_atTop n)

include hK in
/-- The operators along the path change slowly at the end. -/
theorem eventually_norm_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in atTop, ∀ᶠ s in 𝓝 t, ∀ u,
    ‖K (p s) u - K (p t) u‖ ≤ ε * |s - t| * ‖u‖ := by
  obtain ⟨Λ, hΛc, hΛ⟩ := hK.exists_lift 2 le_rfl
  obtain ⟨-, p', hp', hb'⟩ := h.isBddFieldPath 2 2
  obtain ⟨-, p'', hp'', hb''⟩ := hb'
  obtain ⟨M, hM⟩ := hb''.exists_bound
  have h1 := tendsto_deriv_of_tendsto hp' hp'' hM (h.tendsto_atTop 2)
  have hd : ∀ t, HasDerivAt (fun s => Λ (hT.embed 2 (p s)))
      (fderiv ℝ Λ (hT.embed 2 (p t)) (p' t)) t := fun t =>
    (hΛc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hp' t)
  have h2 : Tendsto (fun t => ‖fderiv ℝ Λ (hT.embed 2 (p t)) (p' t)‖) atTop (𝓝 0) := by
    have h3 : Tendsto (fun t => fderiv ℝ Λ (hT.embed 2 (p t))) atTop (𝓝 (fderiv ℝ Λ _)) :=
      ((hΛc.continuous_fderiv (by simp)).tendsto _).comp (h.tendsto_atTop 2)
    simpa using (((isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.tendsto _).comp
      (h3.prodMk_nhds h1)).norm
  filter_upwards [h2.eventually_lt_const hε] with t ht
  have h3 := (hasDerivAt_iff_isLittleO.1 (hd t)).def (sub_pos.2 ht)
  filter_upwards [h3] with s hs u
  have h4 : ‖Λ (hT.embed 2 (p s)) - Λ (hT.embed 2 (p t))‖ ≤ ε * |s - t| := by
    have h5 := norm_le_insert' (Λ (hT.embed 2 (p s)) - Λ (hT.embed 2 (p t)))
      ((s - t) • fderiv ℝ Λ (hT.embed 2 (p t)) (p' t))
    rw [norm_smul, Real.norm_eq_abs] at h5
    rw [Real.norm_eq_abs] at hs
    nlinarith
  have h5 := ContinuousLinearMap.le_of_opNorm_le _
    ((hK.norm_extension_sub_le hΛ (p s) (p t)).trans h4) (u : Completion S)
  rwa [sub_apply, InstantonKnot.IsBoundedTerm.extension_coe,
    InstantonKnot.IsBoundedTerm.extension_coe, ← Completion.coe_sub, Completion.norm_coe,
    Completion.norm_coe] at h5

include hK in
/-- **Solutions decay at the late end**, if the operator there has no kernel. -/
theorem exists_norm_le_exp (hc : InstantonKnot.HasSmoothCore hT)
    (hinj : Function.Injective (T - K y)) {σ : ℝ} (hσ : |σ| = 1) {v : ℝ → S}
    (hv : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (v t))
    (hs : ∀ t, HasDerivAt (fun s => (v s : Completion S))
      ((σ • (T (v t) - K (p t) (v t)) : S) : Completion S) t) {C : ℝ}
    (hC : ∀ t, 0 ≤ t → ∫ s in t..t + 1, ‖v s‖ ^ 2 ≤ C) :
    ∃ δ > 0, ∃ A, ∀ t, 0 ≤ t → ‖v t‖ ≤ A * Real.exp (-δ * t) := by
  have hcoe : ∀ {f : ℝ → S} {f' : S} {t : ℝ},
      HasDerivAt (fun s => (f s : Completion S)) (f' : Completion S) t → HasDerivAt f f' t :=
    fun {f f' t} h => hasDerivAt_of_norm_le (L := LinearMap.id) (ι := toCompletion) (C := 1)
      (fun u => by simp [Completion.norm_coe]) h
  -- the derivative of the solution
  obtain ⟨q, hq⟩ := InstantonKnot.exists_derivative_of_contDiff hc hv
  have hqe : ∀ t, q t = σ • (T (v t) - K (p t) (v t)) := fun t =>
    Completion.coe_injective S ((hq 0 t).unique (hs t))
  have hqc : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (q t) := fun n => by
    rw [← funext fun t => (hq n t).deriv]
    exact (contDiff_infty_iff_deriv.1 (hv n)).2
  obtain ⟨q', hq'⟩ := InstantonKnot.exists_derivative_of_contDiff hc hqc
  -- the gap of the operator at the end
  have hreg : SolvableOperator (T - K y) := by
    rw [sub_eq_add_neg]
    exact (hK.isBoundedTerm y).neg.solvableOperator_add hc fun a b => by
      simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hK.isSymmetric y a b]
  obtain ⟨m, hm, hlow⟩ := hreg.toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  have hgap : ∀ u, m * ‖u‖ ≤ ‖(T - K y) u‖ := fun u => by
    have h1 := hlow u (by
      rw [zero_smul, sub_zero, LinearMap.ker_eq_bot.2 hinj, Submodule.bot_orthogonal_eq_top]
      trivial)
    rwa [zero_smul, sub_zero] at h1
  set D : ℝ → End ℝ S := fun t => σ • (T - K (p t)) with hDdef
  have hD : ∀ t, (D t).IsSymmetric := fun t a b => by
    simp only [D, LinearMap.smul_apply, LinearMap.sub_apply, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, inner_sub_right, hT.isSymmetric a b,
      hK.isSymmetric (p t) a b]
  have hDn : ∀ t u, ‖D t u‖ = ‖T u - K (p t) u‖ := fun t u => by
    rw [hDdef, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, hσ, one_mul, LinearMap.sub_apply]
  have hlim := tendsto_iff_norm_sub_tendsto_zero.1 (hK.tendsto_extension (h.tendsto_atTop 2))
  have hgap' : ∀ᶠ t in atTop, ∀ u, m / 2 * ‖u‖ ≤ ‖D t u‖ := by
    filter_upwards [hlim.eventually_le_const (half_pos hm)] with t ht u
    have h1 := ContinuousLinearMap.le_of_opNorm_le _ ht (u : Completion S)
    rw [sub_apply, InstantonKnot.IsBoundedTerm.extension_coe,
      InstantonKnot.IsBoundedTerm.extension_coe, ← Completion.coe_sub, Completion.norm_coe,
      Completion.norm_coe] at h1
    have h2 := norm_le_insert (T u - K (p t) u) ((T - K y) u)
    rw [LinearMap.sub_apply, sub_sub_sub_cancel_left, norm_sub_rev (K y u)] at h2
    have h3 := hgap u
    rw [LinearMap.sub_apply] at h3
    rw [hDn]
    linarith
  obtain ⟨A, hA⟩ := MonopoleKnot.exists_norm_le_exp hD (v := v) (fun t => hcoe (hs t))
    (fun t => by
      rw [show (fun s => D s (v s)) = q from funext fun s => (hqe s).symm]
      exact (hcoe (hq' 0 t)).differentiableAt) (half_pos hm) hgap' (fun ε hε => by
      filter_upwards [h.eventually_norm_sub_le hK hε] with t ht
      filter_upwards [ht] with s hs u
      rw [hDdef, LinearMap.smul_apply, LinearMap.smul_apply, ← smul_sub, norm_smul,
        Real.norm_eq_abs, hσ, one_mul, LinearMap.sub_apply, LinearMap.sub_apply,
        sub_sub_sub_cancel_left, norm_sub_rev]
      exact hs u) hC
  exact ⟨m / 2 / 2, by positivity, A, hA⟩

include hK in
/-- **Solutions along the path decay in every order** at both ends, if the operators there have no
kernel. -/
theorem exists_mem_weightedPaths (hc : InstantonKnot.HasSmoothCore hT)
    (hx : Function.Injective (T - K x)) (hy : Function.Injective (T - K y)) {v : ℝ → S}
    (hv : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (v t))
    (hs : InstantonKnot.SolvesPath T (fun t => K (p t)) 0 v) {C : ℝ}
    (hC : ∀ t, ∫ s in t..t + 1, ‖v s‖ ^ 2 ≤ C) :
    ∃ δ > 0, v ∈ InstantonKnot.weightedPaths hT (-δ) δ := by
  have hs' : ∀ t, HasDerivAt (fun s => (v s : Completion S))
      ((T (v t) - K (p t) (v t) : S) : Completion S) t := fun t => by simpa using hs t
  obtain ⟨δ, hδ, A, hA⟩ := h.exists_norm_le_exp hK hc hy (σ := 1) (by simp) hv
    (fun t => by simpa only [one_smul] using hs' t) fun t _ => hC t
  obtain ⟨δ', hδ', A', hA'⟩ := h.comp_neg.exists_norm_le_exp hK hc hx (σ := -1) (by simp)
    (v := fun t => v (-t)) (fun n => (hv n).comp contDiff_neg) (fun t => by
      refine ((hs' (-t)).scomp t (hasDerivAt_neg t)).congr_deriv ?_
      rw [neg_one_smul, neg_one_smul, Completion.coe_neg]) (C := C) fun t _ => by
        have h1 := hC (-(t + 1))
        rw [show -(t + 1) + 1 = -t by ring] at h1
        rwa [intervalIntegral.integral_comp_neg fun s => ‖v s‖ ^ 2]
  obtain ⟨B, hB, -⟩ := hK.exists_isOrderZero h.isBddFieldPath h.exists_isCompact
  have hvc := (hv 0).continuous
  have hw : (fun t => (v t : Completion S)) ∈
      weightedBounded (weightExponent (-min δ δ') (min δ δ')) := by
    refine mem_weightedBounded_weightExponent_iff.2 ⟨hvc, ⟨|A'|, fun t ht => ?_⟩,
      ⟨|A|, fun t ht => ?_⟩⟩
    · have h1 := hA' (-t) (neg_nonneg.2 ht)
      rw [neg_neg] at h1
      rw [Completion.norm_coe]
      refine h1.trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (abs_nonneg _))
      nlinarith [min_le_right δ δ']
    · rw [Completion.norm_coe]
      refine (hA t ht).trans (mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        (abs_nonneg _))
      nlinarith [min_le_left δ δ']
  obtain ⟨q, hq, -, hqv⟩ := hB.exists_mem_weightedPaths hc (f := 0) (zero_mem _) hw (by
    simpa using hB.isWeak hs)
  rw [show v = q from funext fun t => Completion.coe_injective S (hqv t).symm]
  exact ⟨_, lt_min hδ hδ', hq⟩

end IsConvergingPath

end FurtherProofs.MonopoleKnot
