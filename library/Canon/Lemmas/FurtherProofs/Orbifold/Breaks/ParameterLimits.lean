/-
Solutions for parameters which converge have limits before the times at which they are quiet.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Limit
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.LimitBefore
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.StretchedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.CalmMetrics
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.UniversalTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Charge
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.EndEnergy

/-!
# Limits for parameters which converge

Connections on a four-orbifold with cylindrical ends solve the equations of a family, for parameters
which converge, before times which tend to infinity.  Far out they have little energy before these
times.  Then they converge there to a solution for the limit of the parameters, up to bubbles.

## Main results

* `FurtherProofs.Orbifold.Family.IsAdapted.exists_limit`: limits of solutions which have
  little energy far out.
* `FurtherProofs.Orbifold.Family.IsAdapted.exists_isLimitBefore`: limits before times at
  which the connections are quiet.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ}

/-- The terms are local, with sets which do not depend on the parameters. -/
private theorem exists_term_eq (P : Family F Λ) {K : Set M} (hK : IsCompact K) :
    ∃ L, IsCompact L ∧ ∀ (l : Λ) (A B : M → FormSpace), F.IsConnection A → F.IsConnection B →
      EqOn A B L → ∀ x ∈ K, P.term l A x = P.term l B x := by
  obtain ⟨L, hL, h⟩ := P.exists_universal_term_eq (0 : PerturbationSpace F ℝ) (fun _ _ => ())
    (Empty.elim : Empty → Λ → ℝ) hK
  exact ⟨L, hL, fun l A B hA hB hAB x hx => by simpa using h (l, 0) A B hA hB hAB x hx⟩

/-- **The terms are bounded** for the parameters near each one. -/
theorem exists_norm_term_le (P : Family F Λ) (l₀ : Λ) : ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀,
    ∀ A : M → FormSpace, F.IsConnection A → ∀ x, ‖P.term l A x‖ ≤ C := by
  obtain ⟨C, hC⟩ := P.exists_norm_universal_term_le (0 : PerturbationSpace F ℝ) (fun _ _ => ())
    (b := (Empty.elim : Empty → Λ → ℝ)) (fun i => i.elim) (l₀, 0)
  refine ⟨C, ?_⟩
  have h1 : Tendsto (fun l : Λ => (l, (0 : Empty → ℝ))) (𝓝 l₀) (𝓝 (l₀, 0)) :=
    (Continuous.prodMk continuous_id continuous_const).tendsto l₀
  filter_upwards [h1.eventually hC] with l hl A hA x
  simpa using hl A hA x

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The equation where two connections agree. -/
private theorem equation_eq_of_eventuallyEq {G : T.Stretch} {A B : M → FormSpace} {x : M}
    (h : A =ᶠ[𝓝 x] B) : F.theory.equation G A x = F.theory.equation G B x := by
  have h1 : G.components A =ᶠ[𝓝 x] G.components B := h.mono fun y hy => by
    rw [← G.componentMap_apply, ← G.componentMap_apply, hy]
  refine congrArg (WithLp.toLp 2) (congrArg _ (funext fun i => ?_))
  simp only [QuaternionBundle.selfDualCurvature, QuaternionBundle.curvature_congr h1]

variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] {ι : Type*}
  {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {l₀ : Λ} {D : Set M} {b : ℝ≥0}

omit [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] in
/-- Connections which solve the equations of the family on larger and larger sets, for parameters
which converge, are approximate solutions.  On `D` it is enough that the left sides of the equations
are small. -/
private theorem isApproximateSolution_of_before {l : Filter ι} {B : ι → M → FormSpace}
    {Q : Perturbation (F.stretch (P.metric l₀))} (hQ : Q.toFun = (P.rebase l₀).term l₀)
    {𝓠 : Set (Perturbation (F.stretch (P.metric l₀)))} (hQ𝓠 : Q ∈ 𝓠) {a : ι → Λ}
    (ha : Tendsto a l (𝓝 l₀)) (hB : ∀ n, F.IsConnection (B n)) {τ : M → ℝ} (hτ : Continuous τ)
    (hcore : ∀ x, 0 < τ x → x ∉ P.core) (hDτ : ∀ x ∈ D, τ x ≤ 0)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x, (F.stretch (P.metric l₀)).endDensity τ ((P.metric l₀).components (B n)) x
        ∂(T.stretch (P.metric l₀)).volume ≤ C)
    (h : ∀ s, ∀ᶠ n in l, ∀ x ∉ D, τ x < s →
      F.theory.equation (P.metric (a n)) (B n) x + P.term (a n) (B n) x = 0)
    (h' : T.IsSmallOn b D l fun n =>
      F.theory.equation (P.metric (a n)) (B n) + P.term (a n) (B n)) :
    Q.IsApproximateSolution 𝓠 τ l fun n => (P.metric l₀).components (B n) := by
  refine P.isApproximateSolution_of_isSmallOn hQ ha hB hE ⟨0, fun s => ?_⟩ (b := b) fun x => ?_
  · filter_upwards [h s] with n hn
    exact ⟨Q, hQ𝓠, fun x hx hx' => (P.equation_components_of_notMem hQ (hB n) (hcore x hx) _).trans
      (hn x (fun h => (hDτ x h).not_gt hx) hx')⟩
  · refine ⟨{y | τ y < τ x + 1}, (isOpen_lt hτ continuous_const).mem_nhds (lt_add_one (τ x)),
      h'.of_eventually ((h (τ x + 1)).mono fun n hn y hy => ?_)⟩
    exact (em' (y ∈ D)).imp (fun hyD => hn y hyD hy) fun hyD => ⟨hyD, rfl⟩

variable [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {l : Ultrafilter ι} {C : Λ → (M → FormSpace) → Φ}

omit [T2Space M] [FiniteDimensional ℝ Λ] [SigmaCompactSpace M] in
/-- **The self-dual curvature is bounded** where the left side of the equation is, for the
parameters near each one. -/
theorem exists_sum_selfDualCurvature_le (P : Family F Λ) (l₀ : Λ) (b : ℝ≥0) :
    ∃ b' : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ A : M → FormSpace, F.IsConnection A → ∀ x,
      ‖(P.problem C).equation (l, A) x‖ ≤ b →
        ∑ i, ‖(F.stretch (P.metric l)).selfDualCurvature ((P.metric l).components A) i x‖ ^ 2 ≤
          b' := by
  obtain ⟨b', hb'⟩ := P.exists_norm_term_le l₀
  refine ⟨(b + b') ^ 2, hb'.mono fun l hl A hA x hx => ?_⟩
  have h1 : F.theory.equation (P.metric l) A x =
      (P.problem C).equation (l, A) x - P.term l A x := (add_sub_cancel_right _ _).symm
  have h2 : ∑ i, ‖(F.stretch (P.metric l)).selfDualCurvature ((P.metric l).components A) i x‖ ^ 2 =
      ‖F.theory.equation (P.metric l) A x‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  rw [h2, h1, NNReal.coe_pow, NNReal.coe_add]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hx (hl A hA x))) 2

omit [T2Space M] [FiniteDimensional ℝ Λ] [Finite κ] [SigmaCompactSpace M] [J.Boundaryless] in
/-- The energy for the limit of the metrics. -/
theorem exists_lintegral_le {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ x, R < W.time x → (P.metric l₀).toFun x = 1) (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    (hz : ∀ n, F.IsConnection (z n).2)
    (h0 : ∀ᶠ n in l, ∀ x, W.time x ≤ R → ‖(P.problem C).equation (z n) x‖ ≤ b) {S : ι → Set M}
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x in S n, F.endDensity W.time (z n).2 x ∂T.volume ≤ C) :
    ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x in S n, (F.stretch (P.metric l₀)).endDensity
      (W.stretch hR hG).time ((P.metric l₀).components (z n).2) x
        ∂(T.stretch (P.metric l₀)).volume ≤ C := by
  obtain ⟨C', hC⟩ := W.exists_lintegral_stretch_le P.isSmoothFamily_metric l₀ hR hG
  obtain ⟨b', hb'⟩ := P.exists_sum_selfDualCurvature_le (C := C) l₀ b
  obtain ⟨D, hD⟩ := hE
  refine ⟨C' * (D + b'), ?_⟩
  filter_upwards [hl.eventually hC, hl.eventually hb', hD, h0] with n h1 h2 h3 h4
  refine (h1 (z n).2 b' (hz n) (fun x hx => h2 _ (hz n) x (h4 x hx)) _).trans ?_
  push_cast
  gcongr

omit [FiniteDimensional ℝ Λ] [Finite κ] [SigmaCompactSpace M] in
/-- Solutions with respect to the limit of the metrics. -/
theorem isSolution_of_components {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ x, R < W.time x → (P.metric l₀).toFun x = 1)
    {Q : Perturbation (F.stretch (P.metric l₀))} (hQ : Q.toFun = (P.rebase l₀).term l₀)
    {B : M → FormSpace} {u : ∀ k, (N k).CriticalClass}
    (hB : (F.stretch (P.metric l₀)).theory.IsField ((P.metric l₀).components B))
    (hBs : (F.stretch (P.metric l₀)).IsSolution Q.toFun ((P.metric l₀).components B))
    (hBu : (P.metric l₀).components B ∈ (W.stretch hR hG).withLimits u)
    (hBi : Integrable ((F.stretch (P.metric l₀)).chargeDensity ((P.metric l₀).components B))
      (T.stretch (P.metric l₀)).volume) :
    F.theory.IsField B ∧ (P.problem C).equation (l₀, B) = 0 ∧ B ∈ W.withLimits u ∧
      Integrable (F.chargeDensity B) T.volume := by
  have hB' : F.IsConnection B := (F.isConnection_components (P.metric l₀)).1 hB.1
  exact ⟨(QuaternionBundle.isField_components P.isCompact_core fun _ => P.metric_eq_one l₀).1 hB,
    funext fun x => (P.equation_components hQ B x).symm.trans
      (congrFun (Perturbation.isSolution_iff.1 hBs).2 x),
    (W.mem_withLimits_stretch hR hG hB' u).1 hBu,
    (QuaternionBundle.integrable_chargeDensity_stretch (P.metric l₀) hB').1 hBi⟩

omit [T2Space M] [FiniteDimensional ℝ Λ] [Finite κ] [SigmaCompactSpace M] in
/-- Limits with respect to the limit of the metrics. -/
private theorem isLimitBefore_of_components [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {R : ℝ}
    (hR : 0 ≤ R) (hG : ∀ x, R < W.time x → (P.metric l₀).toFun x = 1)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (hz : ∀ n, F.IsConnection (z n).2)
    {B : M → FormSpace} {u : ∀ k, (N k).CriticalClass} {m : ℕ} (hB : F.theory.IsField B)
    (hBe : (P.problem C).equation (l₀, B) = 0) (hBu : B ∈ W.withLimits u)
    (hBi : Integrable (F.chargeDensity B) T.volume)
    (hBc : Tendsto (fun n => (Real.pi ^ 2)⁻¹ * ∫ x in {x | (W.stretch hR hG).time x ≤ t n - R},
      (F.stretch (P.metric l₀)).chargeDensity ((P.metric l₀).components (z n).2) x
        ∂(T.stretch (P.metric l₀)).volume) l
      (𝓝 ((F.stretch (P.metric l₀)).charge ((P.metric l₀).components B) + m / 4)))
    (hBn : ∀ δ > 0, ∃ S, ∀ᶠ n in l, ∀ k r, S ≤ ε k * r → ε k * r ≤ t n - R →
      (N k).IsNear δ (((W.stretch hR hG).toEnd k).slice ((P.metric l₀).components (z n).2) r) (u k))
    (hBm : m = 0 → ∀ δ > 0, ∀ᶠ n in l, ∃ A', (F.stretch (P.metric l₀)).theory.IsField A' ∧
      (∀ x, (W.stretch hR hG).time x ≤ t n - R → A' x = (P.metric l₀).components (z n).2 x) ∧
        ∃ g ∈ (F.stretch (P.metric l₀)).gaugeGroup, (T.stretch (P.metric l₀)).IsClose ∅
          ((F.stretch (P.metric l₀)).gaugeTransform g A') ((P.metric l₀).components B) δ) :
    W.IsLimitBefore (P.problem C) l z t (l₀, B) u m := by
  set G := P.metric l₀
  have hset (n : ι) : {x | (W.stretch hR hG).time x ≤ t n - R} = {x | W.time x ≤ t n} :=
    Set.ext fun x => sub_le_sub_iff_right R
  obtain ⟨c, hc, hcB⟩ := G.exists_isClose P.isCompact_core fun _ => P.metric_eq_one l₀
  refine {
    tendsto_fst := hl
    isField := hB
    equation_eq_zero := hBe
    mem_withLimits := hBu
    integrable := hBi
    tendsto_charge := ?_
    exists_isNear := fun {δ} hδ => W.exists_forall_isNear_of_stretch hR hG (hBn δ hδ)
    exists_isClose := fun {δ} hm hδ => ?_ }
  · rw [← QuaternionBundle.charge_stretch G hB.1]
    refine hBc.congr fun n => ?_
    rw [hset, QuaternionBundle.setIntegral_chargeDensity_stretch G (hz n)
      (measurableSet_le W.isEndSystem.contMDiff.continuous.measurable measurable_const)]
  · have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
    filter_upwards [hBm hm (δ / c) (ENNReal.div_pos hδ.ne' ENNReal.coe_ne_top)]
      with n ⟨A', hA', hAz, g, hg, hn⟩
    obtain ⟨A, rfl⟩ : ∃ A, A' = G.components A := ⟨_, (G.components_components_inv A').symm⟩
    refine ⟨A, (QuaternionBundle.isField_components P.isCompact_core fun _ =>
      P.metric_eq_one l₀).1 hA', fun x hx => ?_, g, hg, ?_⟩
    · rw [← G.components_inv A, ← G.inv.componentMap_apply, hAz x (sub_le_sub_right hx R),
        G.inv.componentMap_apply, G.components_inv]
    · rw [F.gaugeTransform_components G] at hn
      exact (hcB _ _ _ hn).mono subset_rfl (ENNReal.mul_div_cancel hc0 ENNReal.coe_ne_top).le

variable [∀ k, ConnectedSpace (N k).Slice] {ν : ℕ}

omit [FiniteDimensional ℝ Λ] [Finite κ] [∀ k, ConnectedSpace (N k).Slice] [SigmaCompactSpace M]
  [J.Boundaryless] in
/-- The ends for one of the metrics after the compact set `D`, and the term there as a
perturbation. -/
theorem IsAdapted.exists_perturbation (hP : P.IsAdapted W) (l₀ : Λ) (hD : IsCompact D) :
    ∃ (R : ℝ) (hR : 0 ≤ R) (hG : ∀ x, R < W.time x → (P.metric l₀).toFun x = 1)
      (Q : Perturbation (F.stretch (P.metric l₀))), (∀ x, R < W.time x → x ∉ P.core) ∧
        (∀ x ∈ D, W.time x ≤ R) ∧ Q.toFun = (P.rebase l₀).term l₀ ∧
          ∀ k, ((W.stretch hR hG).toEnd k).IsSliceTermAfter Q.toFun 0 := by
  obtain ⟨R₀, hR₀, hcore₀, h⟩ := hP.exists_isSliceTermAfter
  obtain ⟨R₁, hR₁⟩ := (hD.image W.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨Q, -, hQ, -⟩ := (P.rebase l₀).exists_perturbation l₀
  have hcore (x : M) (hx : max R₀ R₁ < W.time x) : x ∉ P.core := hcore₀ x (max_lt_iff.1 hx).1
  have hR : 0 ≤ max R₀ R₁ := le_max_of_le_left hR₀
  refine ⟨_, hR, fun x hx => P.metric_eq_one l₀ (hcore x hx), Q, hcore,
    fun x hx => (hR₁ (mem_image_of_mem _ hx)).trans (le_max_right _ _), hQ, fun k => ?_⟩
  have h0 : (W.toEnd k).IsSliceTermAfter (P.term l₀) (max R₀ R₁) := fun A hA t y ht =>
    h l₀ k A hA t y (max_lt_iff.1 ht).1
  have h1 := W.isSliceTermAfter_stretch hR (fun x hx => P.metric_eq_one l₀ (hcore x hx)) h0
  rw [sub_self, max_self] at h1
  rw [hQ]
  exact h1

omit [FiniteDimensional ℝ Λ] in
/-- **Solutions for parameters which converge** have a limit, up to bubbles, if they have little
energy far out.  On `D` it is enough that the left sides of the equations are small. -/
theorem IsAdapted.exists_limit (hM : (∀ x, F.IsCalmAt l (fun n => (z n).2) x) ∨
      HasIndexStep ν I M ∧ ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsAdapted W) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    (hz : ∀ n, F.IsConnection (z n).2) (hD : IsCompact D)
    (h0 : ∀ n, ∀ x ∉ D, (P.problem C).equation (z n) x = 0)
    (h0' : T.IsSmallOn b D l fun n => (P.problem C).equation (z n))
    {u : ∀ k, (N k).CriticalClass} (hu : ∀ n, (z n).2 ∈ W.withLimits u)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x, F.endDensity W.time (z n).2 x ∂T.volume ≤ C)
    (hq : ∀ δ > 0, ∃ R, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x},
      F.endDensity W.time (z n).2 x ∂T.volume ≤ ENNReal.ofReal δ) :
    ∃ (B : M → FormSpace) (m : ℕ), ν ∣ m ∧ F.theory.IsField B ∧
      (P.problem C).equation (l₀, B) = 0 ∧ B ∈ W.withLimits u ∧
      Integrable (F.chargeDensity B) T.volume ∧
      Tendsto (fun n => F.charge (z n).2) l (𝓝 (F.charge B + m / 4)) ∧
      (m = 0 → ∀ δ > 0, ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
        T.IsClose ∅ (F.gaugeTransform g (z n).2) B δ) := by
  set G := P.metric l₀
  obtain ⟨R, hR, hG, Q, hcore, hDR, hQ, hQs⟩ := hP.exists_perturbation l₀ hD
  set W₀ := W.stretch hR hG
  have hq' (δ : ℝ) (hδ : 0 < δ) : ∃ R', ∀ᶠ n in l, ∫⁻ x in {x | R' < W₀.time x},
      (F.stretch G).endDensity W₀.time (G.components (z n).2) x ∂(T.stretch G).volume ≤
        ENNReal.ofReal δ := by
    obtain ⟨C, hC0, hC⟩ := W.exists_lintegral_stretch_le_of_lt hR hG
    obtain ⟨S, hS⟩ := hq (δ / C) (by positivity)
    refine ⟨max S 0, hS.mono fun n hn => ?_⟩
    have h1 (x : M) (hx : max S 0 < W₀.time x) : R < W.time x ∧ S < W.time x := by
      have h1 : max S 0 < W.time x - R := hx
      constructor <;> linarith [le_max_left S 0, le_max_right S 0]
    refine (hC (z n).2 _ (hz n) (measurableSet_lt measurable_const
      W₀.isEndSystem.contMDiff.continuous.measurable) fun x hx => (h1 x hx).1).trans ?_
    refine (mul_le_mul' le_rfl ((lintegral_mono_set fun x hx => (h1 x hx).2).trans hn)).trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      mul_div_cancel₀ _ (by positivity)]
  have hE' : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x, (F.stretch G).endDensity W₀.time
      (G.components (z n).2) x ∂(T.stretch G).volume ≤ C := by
    simpa using exists_lintegral_le (S := fun _ => univ) (C := C) hR hG hl hz
      (h0'.norm_le.mono fun n hn x _ => by
        by_cases hx : x ∈ D
        · exact hn x hx
        · simp [h0 n x hx]) (by simpa using hE)
  have h : Q.IsApproximateSolution {Q | ∀ k, (W₀.toEnd k).IsSliceTermAfter Q.toFun 0} W₀.time l
      fun n => G.components (z n).2 := by
    refine isApproximateSolution_of_before hQ ?_ hl hz W₀.isEndSystem.contMDiff.continuous
      (fun x hx => hcore x (sub_pos.1 hx)) (fun x hx => sub_nonpos.2 (hDR x hx)) hE'
        (fun s => .of_forall fun n x hx _ => h0 n x hx) h0'
    exact hQs
  obtain ⟨B, m, hνm, hB, hBs, hBu, hBi, hBc, hBm⟩ := W₀.exists_limit_of_quiet (l := l) (u := u)
    (A := fun n => G.components (z n).2)
    (hM.imp (fun h x => (QuaternionBundle.isCalmAt_stretch_iff hz P.isCompact_core
        fun _ => P.metric_eq_one l₀).2 (h x)) fun hM =>
      ⟨hM.1, fun U hU hne => W.exists_time_stretch_pos hR hG hU (hM.2 U hU hne)⟩)
    (fun U hU hne => W.exists_time_stretch_pos hR hG (isClopenOnStrata hU) (hW U hU hne)) hN hQs
    (fun n => (F.isConnection_components G).2 (hz n))
    (.of_forall fun n => (W.mem_withLimits_stretch hR hG (hz n) u).2 (hu n))
    (.of_forall fun n x hx => (P.equation_components_of_notMem hQ (hz n)
      (hcore x (sub_pos.1 hx)) (z n).1).trans
        (h0 n x fun h => (hDR x h).not_gt (sub_pos.1 hx))) hq' h
  obtain ⟨B, rfl⟩ : ∃ B', B = G.components B' := ⟨_, (G.components_components_inv B).symm⟩
  obtain ⟨hB, hBe, hBu, hBi⟩ := isSolution_of_components (C := C) hR hG hQ hB hBs hBu hBi
  refine ⟨B, m, hνm, hB, hBe, hBu, hBi, ?_, fun hm δ hδ => ?_⟩
  · simpa only [G, QuaternionBundle.charge_stretch _ hB.1,
      QuaternionBundle.charge_stretch _ (hz _)] using hBc
  · obtain ⟨c, hc, hcB⟩ := G.exists_isClose P.isCompact_core fun _ => P.metric_eq_one l₀
    have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
    filter_upwards [hBm hm (δ / c) (ENNReal.div_pos hδ.ne' ENNReal.coe_ne_top)] with n ⟨g, hg, hn⟩
    rw [F.gaugeTransform_components G] at hn
    exact ⟨g, hg, (hcB _ _ _ hn).mono subset_rfl (ENNReal.mul_div_cancel hc0 ENNReal.coe_ne_top).le⟩

omit [FiniteDimensional ℝ Λ] [Finite κ] [∀ k, ConnectedSpace (N k).Slice] [J.Boundaryless]
  [SigmaCompactSpace M] in
/-- **Connections which agree with near solutions** before times which tend to infinity are
approximate solutions if their energy is bounded.  On `D` it is enough that the left sides of the
equations are small. -/
private theorem isApproximateSolution_of_forall_eq {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ x, R < W.time x → (P.metric l₀).toFun x = 1) (hcore : ∀ x, R < W.time x → x ∉ P.core)
    (hDR : ∀ x ∈ D, W.time x ≤ R) {Q : Perturbation (F.stretch (P.metric l₀))}
    (hQ : Q.toFun = (P.rebase l₀).term l₀)
    (hQs : ∀ k, ((W.stretch hR hG).toEnd k).IsSliceTermAfter Q.toFun 0)
    (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀)) (ht : Tendsto t l atTop)
    (hz : ∀ n, F.IsConnection (z n).2)
    (h0 : ∀ᶠ n in l, ∀ x ∉ D, W.time x < t n → (P.problem C).equation (z n) x = 0)
    (hD0 : T.IsSmallOn b D l fun n => (P.problem C).equation (z n)) {A' : ι → M → FormSpace}
    (hA' : ∀ n, (F.stretch (P.metric l₀)).IsConnection (A' n))
    (hA'z : ∀ n x, W.time x ≤ t n → A' n x = (P.metric l₀).components (z n).2 x)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l, ∫⁻ x, (F.stretch (P.metric l₀)).endDensity (W.stretch hR hG).time
      (A' n) x ∂(T.stretch (P.metric l₀)).volume ≤ C) :
    Q.IsApproximateSolution {Q | ∀ k, ((W.stretch hR hG).toEnd k).IsSliceTermAfter Q.toFun 0}
      (W.stretch hR hG).time l A' := by
  have hΦ := W.isEndSystem
  obtain ⟨B, rfl⟩ : ∃ B : ι → M → FormSpace, A' = fun n => (P.metric l₀).components (B n) :=
    ⟨fun n => (P.metric l₀).inv.components (A' n),
      funext fun n => ((P.metric l₀).components_components_inv _).symm⟩
  have hB (n : ι) : F.IsConnection (B n) := (F.isConnection_components _).1 (hA' n)
  have hBz (n : ι) (x : M) (hx : W.time x ≤ t n) : B n x = (z n).2 x := by
    have h1 : (P.metric l₀).components (B n) x = (P.metric l₀).components (z n).2 x := hA'z n x hx
    rw [← (P.metric l₀).components_inv (B n), ← (P.metric l₀).inv.componentMap_apply, h1,
      (P.metric l₀).inv.componentMap_apply, (P.metric l₀).components_inv]
  have hloc (s : ℝ) : ∀ᶠ n in l, ∀ x, W.time x - R < s →
      F.theory.equation (P.metric (z n).1) (B n) x + P.term (z n).1 (B n) x =
        (P.problem C).equation (z n) x := by
    obtain ⟨L, hL, h⟩ := P.exists_term_eq (hΦ.isCompact_le (s + R))
    obtain ⟨s', hs'⟩ := (hL.image hΦ.contMDiff.continuous).bddAbove
    filter_upwards [ht.eventually_gt_atTop (max (s + R) s')] with n hs x hx
    obtain ⟨hs, hss'⟩ := max_lt_iff.1 hs
    have hx : W.time x ≤ s + R := sub_le_iff_le_add.1 hx.le
    rw [h (z n).1 (B n) (z n).2 (hB n) (hz n)
      (fun y hy => hBz n y ((hs' (mem_image_of_mem _ hy)).trans hss'.le)) x hx,
      equation_eq_of_eventuallyEq ((hΦ.contMDiff.continuous.continuousAt.eventually_lt
        continuousAt_const (hx.trans_lt hs)).mono fun y hy => hBz n y hy.le)]
    rfl
  refine isApproximateSolution_of_before (b := b) hQ ?_ hl hB
    (W.stretch hR hG).isEndSystem.contMDiff.continuous (fun x hx => hcore x (sub_pos.1 hx))
      (fun x hx => sub_nonpos.2 (hDR x hx)) hE (fun s => ?_) ?_
  · exact hQs
  · filter_upwards [hloc s, h0, ht.eventually_ge_atTop (s + R)] with n h1 h2 h3 x hx hxs
    have h4 : W.time x - R < s := hxs
    exact (h1 x hxs).trans (h2 x hx (by linarith))
  · exact hD0.of_eventually ((hloc 1).mono fun n hn x hx =>
      .inr ⟨hx, hn x ((sub_nonpos.2 (hDR x hx)).trans_lt one_pos)⟩)

omit [FiniteDimensional ℝ Λ] in
/-- **Near solutions for parameters which converge** have a limit before quiet times, up to bubbles:
on `D` it is enough that the left sides of the equations are small. -/
theorem IsAdapted.exists_isLimitBefore_of_isSmallOn [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (hM : (∀ x, F.IsCalmAt l (fun n => (z n).2) x) ∨
      HasIndexStep ν I M ∧ ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hP : P.IsAdapted W) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    (ht : Tendsto t l atTop) (hz : ∀ n, F.IsConnection (z n).2) (hD : IsCompact D)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x ∉ D, W.time x < t n + r → (P.problem C).equation (z n) x = 0)
    (hD0 : T.IsSmallOn b D l fun n => (P.problem C).equation (z n))
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in {x | W.time x ≤ t n}, F.endDensity W.time (z n).2 x ∂T.volume ≤ C)
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (z n).2 x ∂T.volume ≤ ENNReal.ofReal δ) :
    ∃ u B m, ν ∣ m ∧ W.IsLimitBefore (P.problem C) l z t (l₀, B) u m := by
  have hΦ := W.isEndSystem
  set G := P.metric l₀
  obtain ⟨R, hR, hG, Q, hcore, hDR, hQ, hQs⟩ := hP.exists_perturbation l₀ hD
  set W₀ := W.stretch hR hG
  have hset (n : ι) : {x | W₀.time x ≤ t n - R} = {x | W.time x ≤ t n} :=
    Set.ext fun x => sub_le_sub_iff_right R
  have h0' (s : ℝ) : ∀ᶠ n in l, ∀ x, 0 < W₀.time x →
      W₀.time x < t n - R + s → Q.equation (G.components (z n).2) x = 0 := by
    filter_upwards [h0 s] with n hn x hx hx'
    have h1 : 0 < W.time x - R := hx
    have h2 : W.time x - R < t n - R + s := hx'
    exact (P.equation_components_of_notMem hQ (hz n) (hcore x (by linarith)) (z n).1).trans
      (hn x (fun h => (hDR x h).not_gt (by linarith)) (by linarith))
  obtain ⟨u, B, m, hνm, hB, hBs, hBu, hBi, hBc, hBn, hBm⟩ := W₀.exists_limit_before
    (A := fun n => G.components (z n).2) (t := fun n => t n - R)
    (hM.imp (fun h x => (QuaternionBundle.isCalmAt_stretch_iff hz P.isCompact_core
        fun _ => P.metric_eq_one l₀).2 (h x)) fun hM =>
      ⟨hM.1, fun U hU hne => W.exists_time_stretch_pos hR hG hU (hM.2 U hU hne)⟩)
    (fun U hU hne => W.exists_time_stretch_pos hR hG (isClopenOnStrata hU) (hW U hU hne))
    hN hQs (by simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-R) ht)
    (fun n => (F.isConnection_components G).2 (hz n)) h0'
    (by simpa only [hset] using exists_lintegral_le (C := C) hR hG hl hz (by
      filter_upwards [h0 1, hD0.norm_le, ht.eventually_ge_atTop R] with n h1 h2 h3 x hx
      by_cases hxD : x ∈ D
      · exact h2 x hxD
      · simp [h1 x hxD (by linarith)]) hE)
    (fun δ hδ => W.exists_forall_lintegral_stretch_le hR hG hz hq hδ)
    fun A' hA' hA'z hA'E => isApproximateSolution_of_forall_eq hR hG hcore hDR hQ hQs hl ht hz
      ((h0 0).mono fun n hn x hx hxt => hn x hx (by rwa [add_zero])) hD0 hA'
        (fun n x hx => hA'z n x (sub_le_sub_right hx R)) hA'E
  obtain ⟨B, rfl⟩ : ∃ B', B = G.components B' := ⟨_, (G.components_components_inv B).symm⟩
  obtain ⟨hB, hBe, hBu, hBi⟩ := isSolution_of_components (C := C) hR hG hQ hB hBs hBu hBi
  exact ⟨u, B, m, hνm, isLimitBefore_of_components hR hG hl hz hB hBe hBu hBi hBc hBn hBm⟩

omit [FiniteDimensional ℝ Λ] in
/-- **Solutions for parameters which converge** have a limit before quiet times, up to bubbles. -/
theorem IsAdapted.exists_isLimitBefore [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (hM : HasIndexStep ν I M) (hP : P.IsAdapted W)
    (hW : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    (ht : Tendsto t l atTop) (hz : ∀ n, F.IsConnection (z n).2)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, W.time x < t n + r → (P.problem C).equation (z n) x = 0)
    (hE : ∃ C : ℝ≥0, ∀ᶠ n in l,
      ∫⁻ x in {x | W.time x ≤ t n}, F.endDensity W.time (z n).2 x ∂T.volume ≤ C)
    (hq : ∀ δ > 0, ∃ R, ∀ r, ∀ᶠ n in l, ∫⁻ x in {x | R < W.time x ∧ W.time x < t n + r},
      F.endDensity W.time (z n).2 x ∂T.volume ≤ ENNReal.ofReal δ) :
    ∃ u B m, ν ∣ m ∧ W.IsLimitBefore (P.problem C) l z t (l₀, B) u m :=
  exists_isLimitBefore_of_isSmallOn (.inr ⟨hM, hW⟩) hP (fun U hU => hW U (isClopenOnStrata hU)) hN
    hl ht hz isCompact_empty (fun r => (h0 r).mono fun _ hn x _ => hn x)
    (MetricFrame.isSmallOn_of_forall (fun _ _ => .of_forall fun _ _ h => h.elim) one_pos) hE hq

end FurtherProofs.Orbifold.Family
