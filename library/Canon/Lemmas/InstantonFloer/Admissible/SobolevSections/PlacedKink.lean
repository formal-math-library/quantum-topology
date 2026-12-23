/-
Sections over the cylinder on a closed bifold with a kink near a free point.
-/
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.GaugeAnalysis.WebRegularChart
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.BundleValues
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.ChartNorms
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.Kink

/-!
# Sections with a kink on a closed bifold

A smooth function of the time and of a point of a chart, with compact support near a free point,
extends by zero to a section over the cylinder.  So for each linear form `ℓ` on `ℝ × ℝ³` which is
not zero there are sections which near a free point are a constant times `ℓ ^ k` for `ℓ > 0` and
zero elsewhere.  They lie in `L²_k`.

## Main results

* `InstantonFloer.Admissible.exists_kink_mem_sobolevSpace`: these sections.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb Analysis.SobolevKink

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {S : Set M}
  {A : BifoldAtlas 3 I M S} (P : BifoldBundle A) {i : A.Index} {x₀ : Coord 3}

/-- **Extension by zero** of functions with compact support near a free point. -/
theorem exists_extendByZero (hx₀ : A.IsRegularPoint i x₀) :
    ∃ V, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ A.domain i ∧
      ∃ (F : (Coord 3 → Fin 3 → End3) → FrameOneForm A) (θ : A.Index → Coord 3 → Coord 3),
        (∀ f, ∀ x ∈ V, F f i x = f x) ∧
        (∀ j, A.IsLift j i (A.domain j ∩ A.chart j ⁻¹' (A.chart i '' V)) (θ j)) ∧
        (∀ f g j x, (x ∈ A.domain j ∩ A.chart j ⁻¹' (A.chart i '' V) → f (θ j x) = g (θ j x)) →
          F f j x = F g j x) ∧
        ∀ K ⊆ V, IsCompact K →
          (∀ f, (∀ x ∉ K, f x = 0) → ∀ j x, A.chart j x ∉ A.chart i '' K → F f j x = 0) ∧
          ∀ f : ℝ × Coord 3 → Fin 3 → End3, ContDiff ℝ ∞ f → (∀ p μ, star (f p μ) = -f p μ) →
            (∀ p : ℝ × Coord 3, p.2 ∉ K → f p = 0) → (∃ R : ℝ, ∀ p, R < |p.1| → f p = 0) →
              (fun t => (0, F fun x => f (t, x))) ∈ testSections P := by
  obtain ⟨V, τ, hVo, hxV, hVreg, himo, hτ, hτs⟩ := GaugeAnalysis.exists_chartInverse A hx₀
  let O (j : A.Index) := A.domain j ∩ A.chart j ⁻¹' (A.chart i '' V)
  let θ (j : A.Index) (x : Coord 3) := τ (A.chart j x)
  have hVτ : ∀ m ∈ A.chart i '' V, τ m ∈ V ∧ A.chart i (τ m) = m := by
    rintro _ ⟨r, hr, rfl⟩
    rw [hτ r hr]
    exact ⟨hr, rfl⟩
  have hO (j : A.Index) : IsOpen (O j) :=
    (A.continuousOn_chart j).isOpen_inter_preimage (A.isOpen_domain j) himo
  have hlift (j : A.Index) : A.IsLift j i (O j) (θ j) := by
    refine ⟨hO j, inter_subset_left, fun y hy => (hVreg (hVτ _ hy.2).1).1, fun y hy => ?_,
      fun y hy => (hVτ _ hy.2).2⟩
    have hf : IsFree (A.axes j) y := (GaugeAnalysis.isRegularPoint_of_chart_eq (hVreg (hVτ _ hy.2).1)
      hy.1 (hVτ _ hy.2).2).2
    refine (contMDiffAt_iff_contDiffAt.1 ?_).contDiffWithinAt
    exact (hτs.contMDiffAt (himo.mem_nhds hy.2)).comp y (A.contMDiffAt_chart j y hy.1 hf)
  choose T hT hTe hTw using fun j => exists_eq_valueChange P (hlift j)
  classical
  let F (f : Coord 3 → Fin 3 → End3) : FrameOneForm A := fun j x =>
    if x ∈ O j then (valueChange (T j x) (jacobian (θ j) x) (0, f (θ j x))).2 else 0
  have hF0 {K : Set (Coord 3)} {f : Coord 3 → Fin 3 → End3} (hf : ∀ x ∉ K, f x = 0) {j : A.Index}
      {x : Coord 3} (hx : A.chart j x ∉ A.chart i '' K) : F f j x = 0 := by
    simp only [F]
    split_ifs with hxO
    · rw [hf _ fun hk => hx ⟨_, hk, (hVτ _ hxO.2).2⟩]
      exact congrArg Prod.snd (map_zero (valueChange (T j x) (jacobian (θ j) x)))
    · rfl
  refine ⟨V, hVo, hxV, fun r hr => (hVreg hr).1, F, θ, fun f x hx => ?_, hlift, fun f g j x h => ?_,
    fun K hKV hK => ⟨fun f hf j x hx => hF0 hf hx, fun f hf hs hK0 hR => ?_⟩⟩
  · have hc := mem_image_of_mem (A.chart i) hx
    have hxO : x ∈ O i := ⟨(hVreg hx).1, hc⟩
    have h1 : θ i =ᶠ[𝓝 x] id := eventually_of_mem (hVo.mem_nhds hx) hτ
    have h2 : T i x = 1 := by
      rw [hTe i x hxO (hVreg hx).2, show θ i x = x from hτ x hx, P.transition_self i x (hVreg hx)]
    simp only [F, if_pos hxO, h2, GaugeAnalysis.jacobian_congr_of_eventuallyEq h1,
      GaugeAnalysis.jacobian_id, show θ i x = x from hτ x hx, valueChange_apply]
    funext μ
    simp [Matrix.one_apply, ite_smul]
  · simp only [F]
    split_ifs with hx
    · rw [h hx]
    · rfl
  · have h0 : P.IsZeroForm 0 := (GaugeAnalysis.pairForms P).zero_mem.1
    have hF (t : ℝ) : P.IsOneForm (F fun x => f (t, x)) := by
      obtain ⟨ν, h1, h2, h3⟩ := GaugeAnalysis.exists_oneForm_of_chart P hVo hVreg himo hτ hτs
        (f := fun x => f (t, x)) (fun μ => ((contDiff_pi.1 hf μ).comp
          (contDiff_prodMk_right t)).contDiffOn) (fun x _ μ => hs (t, x) μ) hK hKV
            fun x _ hx => hK0 (t, x) hx
      have e : (F fun x => f (t, x)) = ν := by
        funext j x
        simp only [F]
        split_ifs with hx
        · have h4 := congrArg Prod.snd (hTw j (0, ν) h0 h1 x hx)
          have h5 : ν i (θ j x) = f (t, θ j x) := h2 _ (hVτ _ hx.2).1
          rw [← h5]
          exact h4.symm
        · by_cases hxj : x ∈ A.domain j
          · exact (h3 j x hxj fun hk => hx ⟨hxj, image_mono hKV hk⟩).symm
          · exact (h1.2.1 j x hxj).symm
      rw [e]
      exact h1
    have hKc : IsClosed (A.chart i '' K) := (hK.image_of_continuousOn
      ((A.continuousOn_chart i).mono fun r hr => (hVreg (hKV hr)).1)).isClosed
    refine ⟨fun t => ⟨h0, hF t⟩, fun j p hp => ContDiffAt.contDiffWithinAt ?_, ?_⟩
    · by_cases hx : p.2 ∈ O j
      · have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => valueChange (T j q.2)
            (jacobian (θ j) q.2) (0, f (q.1, θ j q.2))) (univ ×ˢ O j) :=
          ((contDiffOn_valueChange (hT j) (contDiffOn_jacobian (hlift j))).comp contDiffOn_snd
            fun q hq => hq.2).clm_apply (contDiffOn_const.prodMk (hf.comp_contDiffOn
              (contDiffOn_fst.prodMk ((hlift j).2.2.2.1.comp contDiffOn_snd fun q hq => hq.2))))
        have h2 := (isOpen_univ.prod (hO j)).mem_nhds ⟨mem_univ p.1, hx⟩
        refine (contDiffAt_const (c := (0 : End3))).prodMk (f := fun _ => 0)
          ((contDiff_snd.contDiffAt.comp p (h1.contDiffAt h2)).congr_of_eventuallyEq ?_)
        filter_upwards [h2] with q hq
        exact if_pos hq.2
      · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_univ.prod ((A.continuousOn_chart j).isOpen_inter_preimage
          (A.isOpen_domain j) hKc.isOpen_compl)).mem_nhds ⟨mem_univ p.1, hp.2, fun hk =>
            hx ⟨hp.2, image_mono hKV hk⟩⟩] with q hq
        exact Prod.ext rfl (hF0 (fun x hx => hK0 (q.1, x) hx) hq.2.2)
    · obtain ⟨R, hR⟩ := hR
      exact ⟨R, fun t ht => Prod.ext rfl (funext fun j => funext fun x =>
        hF0 (K := ∅) (fun x _ => hR (t, x) ht) (by simp))⟩

/-- **Kinks on closed bifolds**: near each free point there are sections in `L²_k` with kinks of the
order `k` along all hyperplanes. -/
theorem exists_kink_mem_sobolevSpace [CompactSpace M] (hx₀ : A.IsRegularPoint i x₀) (t₀ : ℝ)
    {ℓ : ℝ × Coord 3 →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (k : ℕ) {e : Fin 3 → End3}
    (he : ∀ μ, star (e μ) = -e μ) :
    ∃ u : ℝ → FramePair A, (∀ᶠ p in 𝓝 (t₀, x₀),
      valueAt u i p = kink k (ℓ (p - (t₀, x₀))) • ((0, e) : End3 × (Fin 3 → End3))) ∧
        (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P 0 k := by
  obtain ⟨V, hVo, hxV, hVi, F, θ, hF, hθ, hFθ, hFK⟩ := exists_extendByZero P hx₀
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hxV)
  obtain ⟨hF0, hFt⟩ := hFK _ hrV (isCompact_closedBall x₀ r)
  set p₀ : ℝ × Coord 3 := (t₀, x₀)
  let β : ContDiffBump p₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hβ {p : ℝ × Coord 3} (hp : p.2 ∉ Metric.closedBall x₀ r) : β p = 0 :=
    β.zero_of_le_dist (le_of_lt (lt_of_lt_of_le (not_le.1 hp) (le_max_right _ _)))
  have hβ' {p : ℝ × Coord 3} (hp : |t₀| + r < |p.1|) : β p = 0 := by
    refine β.zero_of_le_dist (le_trans ?_ (le_max_left _ _))
    show r ≤ |p.1 - t₀|
    linarith [abs_sub_abs_le_abs_sub p.1 t₀]
  let f (n : ℕ) (p : ℝ × Coord 3) : Fin 3 → End3 := (β p * smoothKink k n (ℓ (p - p₀))) • e
  let g (p : ℝ × Coord 3) : Fin 3 → End3 := (β p * kink k (ℓ (p - p₀))) • e
  let φ (n : ℕ) (t : ℝ) : FramePair A := (0, F fun x => f n (t, x))
  have hφ (n : ℕ) : φ n ∈ testSections P := by
    refine hFt (f n) ?_ (fun p μ => ?_) (fun p hp => ?_) ⟨|t₀| + r, fun p hp => ?_⟩
    · exact (β.contDiff.mul ((contDiff_smoothKink k n).comp
        (ℓ.contDiff.comp (contDiff_id.sub contDiff_const)))).smul contDiff_const
    · show star ((β p * smoothKink k n (ℓ (p - p₀))) • e μ) = -((β p * _) • e μ)
      rw [star_smul, star_trivial, he, smul_neg]
    · simp only [f, hβ hp, zero_mul, zero_smul]
    · simp only [f, hβ' hp, zero_mul, zero_smul]
  refine ⟨fun t => (0, F fun x => g (t, x)), ?_, _, φ, rfl, hφ,
    tendsToIn_iff.2 ⟨fun j => ?_, fun j C hC hCj => ?_⟩⟩
  · filter_upwards [β.eventuallyEq_one, (continuous_snd.tendsto p₀).eventually (hVo.mem_nhds hxV)]
      with p h1 h2
    refine Prod.ext (smul_zero _).symm ((hF _ _ h2).trans ?_)
    show (β p * kink k (ℓ (p - p₀))) • e = kink k (ℓ (p - p₀)) • e
    rw [h1, Pi.one_apply, one_mul]
  · have h1 : ∀ᵐ q : ℝ × Coord 3, ℓ (q - p₀) ≠ 0 :=
      (measurePreserving_sub_right ((volume : Measure ℝ).prod (volume : Measure (Coord 3)))
        p₀).quasiMeasurePreserving.ae (ae_ne_zero _ hℓ)
    filter_upwards [ae_comp_of_isLift (hθ j) h1] with p hp
    refine tendsto_const_nhds.congr' ?_
    by_cases hx : p.2 ∈ A.domain j ∩ A.chart j ⁻¹' (A.chart i '' V)
    · filter_upwards [eventually_smoothKink_eq k (hp hx).2] with n hn
      refine Prod.ext rfl (hFθ _ _ _ _ fun _ => ?_)
      show (β _ * kink k _) • e = (β _ * smoothKink k n _) • e
      rw [hn.self_of_nhds]
    · exact .of_forall fun n => Prod.ext rfl (hFθ _ _ _ _ fun h => absurd h hx)
  · obtain ⟨c, hc, h⟩ := exists_normSq_le_sum P (s := {i}) (B := fun _ => Metric.closedBall x₀ r)
      (fun l hl => Finset.mem_singleton.1 hl ▸ ⟨isCompact_closedBall x₀ r, hrV.trans hVi⟩) hC hCj
        0 k
    let χ (q : ℝ × Coord 3) : End3 × (Fin 3 → End3) := β (q + p₀) • (0, e)
    have hχ : ContDiff ℝ ∞ χ :=
      (β.contDiff.comp (contDiff_id.add contDiff_const)).smul contDiff_const
    have hχc : HasCompactSupport χ :=
      (β.hasCompactSupport.comp_homeomorph (Homeomorph.addRight p₀)).smul_right
    have hD := tendsto_finsetSum (Finset.range (k + 1)) fun l hl => tendsto_lintegral_smoothKink
      ((volume : Measure ℝ).prod (volume : Measure (Coord 3))) hℓ
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)) hχ isClosed_univ (by rwa [univ_inter])
    have hD' := ENNReal.Tendsto.const_mul hD (.inr hc)
    rw [Finset.sum_const_zero, mul_zero] at hD'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hD' (fun _ => zero_le)
      fun n => (h (φ n.1 - φ n.2) (fun t => (GaugeAnalysis.pairForms P).sub_mem ((hφ n.1).1 t)
        ((hφ n.2).1 t)) (fun l => ((hφ n.1).2.1 l).sub ((hφ n.2).2.1 l)) fun t x hx hxK => ?_).trans
          (mul_le_mul_right ?_ c)
    · have hx' : A.chart j x ∉ A.chart i '' Metric.closedBall x₀ r := by simpa using hxK
      have h0 (m : ℕ) : F (fun x => f m (t, x)) j x = 0 :=
        hF0 _ (fun y hy => by simp only [f, hβ (p := (t, y)) hy, zero_mul, zero_smul]) j x hx'
      refine Prod.ext (sub_zero _) ?_
      show F (fun x => f n.1 (t, x)) j x - F (fun x => f n.2 (t, x)) j x = 0
      rw [h0, h0, sub_zero]
    · rw [Finset.sum_singleton]
      refine Finset.sum_le_sum fun l _ => ?_
      let h' (q : ℝ × Coord 3) := (smoothKink k n.1 (ℓ q) - smoothKink k n.2 (ℓ q)) • χ q
      rw [Measure.restrict_univ]
      refine le_trans ?_ (lintegral_sub_right_eq_self (μ := (volume : Measure ℝ).prod
        (volume : Measure (Coord 3))) (fun q => ‖iteratedFDeriv ℝ l h' q‖ₑ ^ 2) p₀).le
      refine (setLIntegral_mono' (MeasurableSet.univ.prod measurableSet_closedBall)
        fun p hp => ?_).trans (setLIntegral_le_lintegral _ _)
      have e1 : (fun q : ℝ × Coord 3 => Real.exp (0 * q.1) • valueAt (φ n.1 - φ n.2) i q) =ᶠ[𝓝 p]
          fun q => h' (q - p₀) := by
        filter_upwards [(isOpen_univ.prod hVo).mem_nhds ⟨mem_univ p.1, hrV hp.2⟩] with q hq
        have e2 : valueAt (φ n.1 - φ n.2) i q = (0, f n.1 q - f n.2 q) :=
          Prod.ext (sub_zero _) (congrArg₂ (· - ·) (hF _ _ hq.2) (hF _ _ hq.2))
        rw [e2, zero_mul, Real.exp_zero, one_smul]
        simp only [h', χ, f, sub_add_cancel, Prod.smul_mk, smul_zero, smul_smul, ← sub_smul,
          ← mul_sub, mul_comm]
      rw [(e1.iteratedFDeriv ℝ l).self_of_nhds, iteratedFDeriv_comp_sub]

end InstantonFloer.Admissible
