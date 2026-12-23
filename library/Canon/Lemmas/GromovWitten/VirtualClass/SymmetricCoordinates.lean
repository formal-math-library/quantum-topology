/-
Coordinates at the marks of stable curves which do not depend on the labels.
-/
import Canon.Lemmas.GromovWitten.MarkCoordinates.Basic
import Canon.Lemmas.GromovWitten.VirtualClass.PolarRelabel

/-!
# Coordinates at the marks and their labels

The coordinates at the marks of the stable curves can be chosen such that they do not depend on the
labels of the marks: those of a curve with other labels are the same functions.  They are averages
over all permutations of the labels.

## Main results

* `GromovWitten.IsMarkCoordinates.tendsto_iteratedDeriv_div`: the Taylor coefficients in converging
  discs converge.
* `GromovWitten.exists_isMarkCoordinates_symmetric`: there are coordinates that do not depend on the
  labels.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface Asymptotics
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- Analytic functions whose difference has a zero of order larger than `N` have the same
derivatives up to order `N`. -/
theorem iteratedDeriv_eq_of_isBigO {f f' : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hf' : AnalyticAt ℂ f' 0)
    {N j : ℕ} (h : (fun z => f z - f' z) =O[𝓝 0] fun z => z ^ (N + 1)) (hj : j ≤ N) :
    iteratedDeriv j f 0 = iteratedDeriv j f' 0 := by
  have h1 := (isBigO_pow_succ_iff (hf.sub hf') N).1 h j hj
  rwa [iteratedDeriv_sub hf.contDiffAt hf'.contDiffAt, sub_eq_zero] at h1

/-- **The Taylor coefficients of a composite** are combinations of those of the powers of the inner
function. -/
theorem iteratedDeriv_comp_eq_sum {u f : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) {N j : ℕ} (hj : j ≤ N) : iteratedDeriv j (fun z => u (f z)) 0 =
      ∑ l ∈ Finset.range (N + 1),
        iteratedDeriv l u 0 / l.factorial * iteratedDeriv j (fun z => f z ^ l) 0 := by
  set T : ℂ → ℂ := fun w => ∑ l ∈ Finset.range (N + 1), iteratedDeriv l u 0 / l.factorial * w ^ l
  have hT : Differentiable ℂ T := by fun_prop
  have hTa (w : ℂ) : AnalyticAt ℂ T w := hT.analyticAt w
  have h1 : (fun w => u w - T w) =O[𝓝 0] fun w => w ^ (N + 1) := by
    refine (isBigO_pow_succ_iff (hu.sub (hTa 0)) N).2 fun m hm => ?_
    rw [iteratedDeriv_sub hu.contDiffAt (hTa 0).contDiffAt, sub_eq_zero,
      iteratedDeriv_fun_sum fun k _ => by fun_prop]
    simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    simp [Finset.sum_ite_eq, Nat.factorial_ne_zero, Nat.lt_succ_iff.2 hm]
  have h2 : (fun z => u (f z) - T (f z)) =O[𝓝 0] fun z => z ^ (N + 1) := by
    have h3 : Tendsto f (𝓝 0) (𝓝 0) := by
      simpa [h0] using hf.continuousAt.tendsto
    refine (h1.comp_tendsto h3).trans (IsBigO.pow ?_ _)
    simpa [h0] using hf.differentiableAt.isBigO_sub
  refine (iteratedDeriv_eq_of_isBigO (AnalyticAt.comp (by rwa [h0]) hf) ((hTa _).comp hf) h2
    hj).trans ?_
  refine (iteratedDeriv_fun_sum fun l _ => ?_).trans (Finset.sum_congr rfl fun l _ =>
    iteratedDeriv_const_mul_field _ _)
  exact (analyticAt_const.mul (hf.pow l)).contDiffAt

variable {g n : ℕ} {N j : ℕ} {z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}
  {C C' : StableNodalCurve g n} {i : Fin n} {ρ : ℝ}

namespace IsMarkCoordinates

/-- The coordinates are analytic in a disc round the mark. -/
theorem analyticAt (hz : IsMarkCoordinates N z) (hρ : 0 < ρ) {P : ℂ → C.carrier} (hP : IsDisc ρ P)
    (h0 : P 0 = C.mark i) : AnalyticAt ℂ (fun v => z C i (P v)) 0 := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  have h1 := (hP.mdifferentiableAt 0 (by simpa)).continuousAt.eventually
    (h0.symm ▸ hz.mdifferentiableAt C i)
  filter_upwards [h1, ball_mem_nhds 0 hρ] with v hv hv'
  exact mdifferentiableAt_iff_differentiableAt.1
    (hv.comp v (hP.mdifferentiableAt v (mem_ball_zero_iff.1 hv')))

/-- Isomorphisms respect the Taylor coefficients in a disc, divided by its velocity. -/
theorem iteratedDeriv_iso_div (hz : IsMarkCoordinates N z) {e : Biholomorph C.carrier C'.carrier}
    (he : IsNodalIso C C' e) (hρ : 0 < ρ) {P : ℂ → C.carrier} (hP : IsDisc ρ P)
    (h0 : P 0 = C.mark i) (hj : j ≤ N) :
    iteratedDeriv j (fun v => z C' i ((e.toEquiv ∘ P) v)) 0 / curveDeriv (e.toEquiv ∘ P) 0 1 =
      iteratedDeriv j (fun v => z C i (P v)) 0 / curveDeriv P 0 1 := by
  have hd := hP.mdifferentiableAt 0 (by simpa)
  have h1 : curveDeriv (e.toEquiv ∘ P) 0 1 = curveDeriv e.toEquiv (C.mark i) 1 *
      curveDeriv P 0 1 := by
    refine (curveDeriv_comp_at (f' := e.toEquiv) (e.mdifferentiable_toFun _) hd 1).trans ?_
    rw [h0, mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h2 : (fun v => z C' i ((e.toEquiv ∘ P) v) - curveDeriv e.toEquiv (C.mark i) 1 * z C i (P v))
      =O[𝓝 0] fun v => v ^ (N + 1) :=
    (isBigO_comp hd h0 (hz.isBigO_map he i)).congr (fun v => by rw [markDeriv_eq_mul]; rfl)
      fun v => by simp [chartAt_self_eq]
  have h3 : iteratedDeriv j (fun v => z C' i ((e.toEquiv ∘ P) v)) 0 =
      iteratedDeriv j (fun v => curveDeriv e.toEquiv (C.mark i) 1 * z C i (P v)) 0 :=
    iteratedDeriv_eq_of_isBigO (hz.analyticAt hρ (hP.comp_iso e)
      ((congrArg e.toEquiv h0).trans (he.2 i).symm))
      (analyticAt_const.mul (hz.analyticAt hρ hP h0)) h2 hj
  rw [h1, h3, iteratedDeriv_const_mul_field,
    mul_div_mul_left _ _ (curveDeriv_biholomorph_ne_zero e _ one_ne_zero)]

variable {F : CoverDiscs C} {hN : ∃ f P r, F.Normalises f P r}

/-- The disc round a mark in a model family. -/
theorem isDisc_familyPatch (a : Fin F.paramDim → ℂ) : IsDisc (1 / 8) (familyPatch F hN i a) :=
  ⟨isOpenEmbedding_familyPatch (by norm_num), fun _ hz =>
    mdifferentiableAt_familyPatch (hz.trans (by norm_num))⟩

/-- The Taylor coefficients in the frame of the tangent lines at the marks. -/
theorem markFrame_iteratedDeriv (a : Fin F.paramDim → ℂ) (f : (F.curveFamily hN a).carrier → ℂ) :
    markFrame F hN i a (iteratedDeriv j (fun ζ => f
      (discPoint F (F.familyParam a) (F.norm_familyParam_lt a) i ζ)) ((F.familyParam a).2.2 i)) =
      iteratedDeriv j (fun v => f (familyPatch F hN i a v)) 0 /
        curveDeriv (familyPatch F hN i a) 0 1 :=
  (markFrame_eq_div ..).trans (congrArg (· / _) (iteratedDeriv_comp_familyPatch F hN i a f j).symm)

/-- The Taylor coefficients in a disc, divided by its velocity, are given by those in the disc of a
model family. -/
theorem iteratedDeriv_div_eq_sum (hz : IsMarkCoordinates N z) {a : Fin F.paramDim → ℂ} (hρ : 0 < ρ)
    {P : ℂ → (F.curveFamily hN a).carrier} (hP : IsDisc ρ P)
    (h0 : P 0 = (F.curveFamily hN a).mark i) {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ v, ‖v‖ ≤ r → DifferentiableAt ℂ f v ∧ ‖f v‖ < 1 / 8 ∧ familyPatch F hN i a (f v) = P v)
    (hj : j ≤ N) :
    iteratedDeriv j (fun v => z _ i (P v)) 0 / curveDeriv P 0 1 =
      ∑ l ∈ Finset.range (N + 1),
        iteratedDeriv l (fun v => z _ i (familyPatch F hN i a v)) 0 /
          curveDeriv (familyPatch F hN i a) 0 1 / l.factorial *
            (iteratedDeriv j (fun v => f v ^ l) 0 / deriv f 0) := by
  have hM : IsDisc (1 / 8) (familyPatch F hN i a) := isDisc_familyPatch a
  obtain ⟨hf0, hfd⟩ := hM.deriv_eq_div (by norm_num) hr hf (h0.trans (familyPatch_zero ..).symm)
  have hfa : AnalyticAt ℂ f 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with v hv
    exact (hf v (mem_ball_zero_iff.1 hv).le).1
  have h1 : (fun v => z _ i (P v)) =ᶠ[𝓝 0] fun v => z _ i (familyPatch F hN i a (f v)) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with v hv
    rw [(hf v (mem_ball_zero_iff.1 hv).le).2.2]
  rw [h1.iteratedDeriv_eq, iteratedDeriv_comp_eq_sum (hz.analyticAt (by norm_num) hM
    (familyPatch_zero ..)) hfa hf0 hj, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hκ := hM.curveDeriv_ne_zero (by norm_num)
  have hv := hP.curveDeriv_ne_zero hρ
  rw [hfd]
  field_simp

/-- **The Taylor coefficients in converging discs**, divided by the velocities, converge. -/
theorem tendsto_iteratedDeriv_div (hz : IsMarkCoordinates N z) {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h) {P : ∀ k, ℂ → (D k).carrier}
    {Q : ℂ → C.carrier} (hP : IsDiscLimit h ρ P Q) (hP0 : ∀ᶠ k in atTop, P k 0 = (D k).mark i)
    (hQ0 : Q 0 = C.mark i) (hj : j ≤ N) :
    Tendsto (fun k => iteratedDeriv j (fun v => z (D k) i (P k v)) 0 / curveDeriv (P k) 0 1) atTop
      (𝓝 (iteratedDeriv j (fun v => z C i (Q v)) 0 / curveDeriv Q 0 1)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, E, F, hN, a, p, h', e, γ, hφ, rfl, H', he, hγ, hl, -⟩ := (H.comp hnψ).exists_model
  refine ⟨fun k => ψ (φ k), ?_⟩
  have hev := (hnψ.comp hφ).tendsto_atTop.eventually (hP0.and hP.isDisc)
  have HP := (hP.comp (hnψ.comp hφ)).comp_iso hγ hl
  have hc : ∀ᶠ k in atTop, ((e k).toEquiv ∘ P (ns (ψ (φ k)))) 0 =
      (F.curveFamily hN (p k)).mark i := hev.mono fun k hk =>
    (congrArg (e k).toEquiv hk.1).trans ((he k).2 i).symm
  have hc₀ : (γ.toEquiv ∘ Q) 0 = (F.curveFamily hN 0).mark i :=
    (congrArg γ.toEquiv hQ0).trans (hγ.2 i).symm
  obtain ⟨r, f, f₀, hr, -, hf, hf₀, hu⟩ := HP.exists_tendstoUniformlyOn H'.isNearLimit
    (H'.isDiscLimit i) (hc.mono fun k hk => hk.trans (familyPatch_zero ..).symm)
    (hc₀.trans (familyPatch_zero ..).symm)
  rw [← hz.iteratedDeriv_iso_div hγ hP.pos hP.isDisc_limit hQ0 hj,
    hz.iteratedDeriv_div_eq_sum hP.pos HP.isDisc_limit hc₀ hr hf₀ hj]
  have hlim (l m : ℕ) : Tendsto (fun k => iteratedDeriv m (fun v => f k v ^ l) 0) atTop
      (𝓝 (iteratedDeriv m (fun v => f₀ v ^ l) 0)) := by
    have h1 {x : ℂ} (hx : ‖x‖ < 1 / 8) : x ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (hx.le.trans (by norm_num))
    refine tendsto_iteratedDeriv isOpen_ball (((isCompact_closedBall (0 : ℂ)
      1).uniformContinuousOn_of_continuous (continuous_pow l).continuousOn
        |>.comp_tendstoUniformlyOn_eventually (hf.mono fun k hk v hv => h1 (hk v ?_).2.1)
          (fun v hv => h1 (hf₀ v ?_).2.1) (hu.mono ball_subset_closedBall)
            ).tendstoLocallyUniformlyOn)
      (hf.mono fun k hk v hv => ((hk v ?_).1.pow l).differentiableWithinAt) m (mem_ball_self hr)
    all_goals exact (mem_ball_zero_iff.1 hv).le
  have hd : Tendsto (fun k => deriv (f k) 0) atTop (𝓝 (deriv f₀ 0)) := by
    simpa [iteratedDeriv_one] using hlim 1 1
  have hd₀ : deriv f₀ 0 ≠ 0 := by
    have hM := (H'.isDiscLimit i).isDisc_limit
    rw [(hM.deriv_eq_div (by norm_num) hr hf₀ (hc₀.trans (familyPatch_zero ..).symm)).2]
    exact div_ne_zero (HP.isDisc_limit.curveDeriv_ne_zero hP.pos)
      (hM.curveDeriv_ne_zero (by norm_num))
  refine (tendsto_finsetSum (Finset.range (N + 1)) fun l hl => (Tendsto.div_const
    ((((hz.continuousOn F hN i l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))).congr fun a _ =>
      (markFrame_iteratedDeriv a _).symm).continuousAt
        ((isOpen_lt F.paramEquiv.continuous.norm continuous_const).mem_nhds ?_)).tendsto.comp
          H'.tendsto) _).mul ((hlim l j).div hd hd₀)).congr' ?_
  · simp
  · filter_upwards [hc, hf, hev, HP.isDisc] with k hk hfk hek hdk
    exact (hz.iteratedDeriv_div_eq_sum hP.pos hdk hk hr hfk hj).symm.trans
      (hz.iteratedDeriv_iso_div (he k) hP.pos hek.2 hek.1 hj)

end IsMarkCoordinates

/-- The coordinates of the curves with other labels of the marks. -/
theorem IsMarkCoordinates.relabelMarks (hz : IsMarkCoordinates N z) (σ : Equiv.Perm (Fin n)) :
    IsMarkCoordinates N fun C i => z (GromovWitten.relabelMarks σ C) (σ i) := by
  have hm (C : StableNodalCurve g n) (i : Fin n) :
      (GromovWitten.relabelMarks σ C).mark (σ i) = C.mark i :=
    congrArg C.mark (σ.symm_apply_apply i)
  refine ⟨fun C i => hm C i ▸ hz.mdifferentiableAt _ (σ i), fun C i => ?_, fun C i => ?_,
    fun {C C' e} he i => ?_, fun {C} F hN i j hj a ha => ?_⟩
  · exact (congrArg _ (hm C i).symm).trans (hz.apply_mark _ (σ i))
  · have h1 := hz.curveDeriv_mark (GromovWitten.relabelMarks σ C) (σ i)
    rwa [hm] at h1
  · have h1 := hz.isBigO_map (C := GromovWitten.relabelMarks σ C)
      (C' := GromovWitten.relabelMarks σ C') (e := e) he.relabelMarks (σ i)
    simp only [markDeriv_eq_mul] at h1 ⊢
    simp only [GromovWitten.relabelMarks, comp_apply, Equiv.symm_apply_apply] at h1 ⊢
    exact h1
  · refine ContinuousAt.continuousWithinAt (tendsto_of_seq_tendsto fun p hp => ?_)
    obtain ⟨h, H⟩ := exists_isModelLimit hN ha hp
    have key := hz.tendsto_iteratedDeriv_div (i := σ i) H.isNearLimit.relabelMarks
      ((H.isDiscLimit i).relabelMarks σ)
      (.of_forall fun k => (familyPatch_zero ..).trans (hm ..).symm)
      ((familyPatch_zero ..).trans (hm ..).symm) hj
    exact (key.congr fun k => (markFrame_iteratedDeriv (p k) _).symm).mono_right
      (congrArg 𝓝 (markFrame_iteratedDeriv a _).symm).le

/-- Averages of coordinates at the marks are such coordinates. -/
theorem IsMarkCoordinates.average {ι : Type} [Fintype ι] [Nonempty ι]
    {z : ι → ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ}
    (hz : ∀ k, IsMarkCoordinates N (z k)) :
    IsMarkCoordinates N fun C i => (Fintype.card ι : ℂ)⁻¹ • ∑ k, z k C i := by
  have h0 : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun C i => ?_, fun C i => ?_, fun C i => ?_, fun {C C' e} he i => ?_,
    fun {C} F hN i j hj => ?_⟩
  · exact (eventually_all.2 fun k => (hz k).mdifferentiableAt C i).mono fun y hy =>
      (MDifferentiableAt.sum fun k _ => hy k).const_smul _
  · simp [(hz _).apply_mark]
  · have h1 := ((HasMFDerivAt.sum (t := Finset.univ) fun k _ =>
      ((hz k).mdifferentiableAt C i).self_of_nhds.hasMFDerivAt).const_smul
        (Fintype.card ι : ℂ)⁻¹).mfderiv
    refine (congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) h1).trans ?_
    change ((Fintype.card ι : ℂ)⁻¹ • ∑ k, curveDeriv (z k C i) (C.mark i)) 1 = 1
    simp [(hz _).curveDeriv_mark, h0]
  · refine ((IsBigO.sum fun k (_ : k ∈ Finset.univ) => (hz k).isBigO_map he i).const_smul_left
      (Fintype.card ι : ℂ)⁻¹).congr_left fun y => ?_
    simp [markDeriv_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, mul_left_comm]
  · refine ((continuousOn_finsetSum Finset.univ fun k _ =>
      (hz k).continuousOn F hN i j hj).const_smul (Fintype.card ι : ℂ)⁻¹).congr fun a ha => ?_
    simp only [markFrame_iteratedDeriv, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      iteratedDeriv_const_mul_field]
    rw [iteratedDeriv_fun_sum fun k _ => ((hz k).analyticAt (by norm_num)
      (isDisc_familyPatch a) (familyPatch_zero ..)).contDiffAt, mul_div_assoc, Finset.sum_div]

/-- **There are coordinates at the marks which do not depend on the labels.** -/
theorem exists_isMarkCoordinates_symmetric (g n N : ℕ) :
    ∃ z : ∀ C : StableNodalCurve g n, Fin n → C.carrier → ℂ, IsMarkCoordinates (N + 1) z ∧
      ∀ (σ : Equiv.Perm (Fin n)) C i, z (relabelMarks σ C) (σ i) = z C i := by
  obtain ⟨z, hz⟩ := exists_isMarkCoordinates g n N
  refine ⟨_, .average fun σ => hz.relabelMarks σ, fun τ C i => ?_⟩
  exact congrArg _ (Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => rfl)

end GromovWitten
