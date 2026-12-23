/-
Sections over the cylinder with a kink along a hypersurface lie in `L²_k` and not in `L²_{k+1}`.
-/
import Canon.Lemmas.Analysis.SobolevKink
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.SquareIntegrable
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Sections with a kink

Let `ℓ` be a linear form on `ℝ × ℝ³` which is not zero.  A section over the cylinder on a bifold
whose values near a point of a chart are a constant times `ℓ ^ k` for `ℓ > 0` and zero elsewhere has
no square integrable derivatives of order `k + 1`.  So derivatives in all directions and of all
orders count.

## Main results

* `InstantonFloer.Admissible.mk_notMem_sobolevSpace_of_kink`: this fact.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb Analysis.SobolevKink

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {ε : ℝ} {k : ℕ}

/-- Smooth sections that tend to a section in `exp (-ε t) L²_k` have bounded norms. -/
theorem TendsToIn.exists_eventually_le {φ : ℕ → ℝ → FramePair A} {u : ℝ → FramePair A}
    (h : TendsToIn ε k φ u) (hφ : ∀ n, φ n ∈ testSections P) {i : A.Index} {C : Set (Coord 3)}
    (hC : IsCompact C) (hCA : C ⊆ A.domain i) : ∃ B : ENNReal, B ≠ ⊤ ∧ ∀ᶠ n in atTop,
      ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ k
        (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (φ n) i q) p‖ₑ ^ 2 ≤ B := by
  obtain ⟨⟨N₁, N₂⟩, hN⟩ := eventually_atTop.1
    ((h.tendsto_normSq hC hCA).eventually_lt_const zero_lt_one)
  set N := max N₁ N₂
  let f (n : ℕ) (q : ℝ × Coord 3) := Real.exp (ε * q.1) • valueAt (φ n) i q
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (f n) (univ ×ˢ A.domain i) :=
    ContDiffOn.smul (f := fun q : ℝ × Coord 3 => Real.exp (ε * q.1)) (by fun_prop) ((hφ n).2.1 i)
  have ho := isOpen_univ.prod (A.isOpen_domain i) (X := ℝ)
  have hk : (k : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  refine ⟨4 * (1 + ∫⁻ p in univ ×ˢ C, ‖iteratedFDeriv ℝ k (f N) p‖ₑ ^ 2), ENNReal.mul_ne_top
    (by norm_num) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      (lintegral_iteratedFDeriv_lt_top (hφ N) ε hC hCA k).ne⟩), ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have h2 := (lintegral_iteratedFDeriv_le_normSq ε le_rfl i C (φ n - φ N)).trans
    (hN (n, N) ⟨(le_max_left _ _).trans hn, le_max_right _ _⟩).le
  have hm : AEMeasurable (fun p => ‖iteratedFDeriv ℝ k (f N) p‖ₑ ^ 2)
      (volume.restrict ((univ : Set ℝ) ×ˢ C)) :=
    ((ENNReal.continuous_pow 2).comp_continuousOn (continuous_enorm.comp_continuousOn
      ((ContinuousOn.continuousOn_iteratedFDeriv (hf N) ho hk).mono
        (prod_mono_right hCA)))).aemeasurable (MeasurableSet.univ.prod hC.measurableSet)
  refine le_trans (setLIntegral_mono' (MeasurableSet.univ.prod hC.measurableSet) fun p hp => ?_)
    ((lintegral_const_mul' 4 (fun p => ‖iteratedFDeriv ℝ k (fun q : ℝ × Coord 3 =>
      Real.exp (ε * q.1) • valueAt (φ n - φ N) i q) p‖ₑ ^ 2 + ‖iteratedFDeriv ℝ k (f N) p‖ₑ ^ 2)
        (by norm_num)).trans_le ?_)
  · have hp' := ho.mem_nhds (prod_mono_right hCA hp)
    have e0 : (fun q : ℝ × Coord 3 => Real.exp (ε * q.1) • valueAt (φ n - φ N) i q) = f n - f N :=
      funext fun q => smul_sub (Real.exp (ε * q.1)) (valueAt (φ n) i q) (valueAt (φ N) i q)
    have e : iteratedFDeriv ℝ k (f n) p =
        iteratedFDeriv ℝ k (f n - f N) p + iteratedFDeriv ℝ k (f N) p := by
      rw [iteratedFDeriv_sub_apply (((hf n).contDiffAt hp').of_le hk)
        (((hf N).contDiffAt hp').of_le hk), sub_add_cancel]
    rw [e0]
    show ‖iteratedFDeriv ℝ k (f n) p‖ₑ ^ 2 ≤ _
    rw [e]
    exact (pow_le_pow_left' (enorm_add_le _ _) 2).trans (add_sq_le _ _)
  · rw [lintegral_add_right' _ hm]
    exact mul_le_mul_right (add_le_add_left h2 _) 4

/-- **Sections with a kink of order `k`** are not in `L²_{k+1}`. -/
theorem mk_notMem_sobolevSpace_of_kink {u : ℝ → FramePair A} {i : A.Index} {p₀ : ℝ × Coord 3}
    (hp₀ : p₀.2 ∈ A.domain i) {ℓ : ℝ × Coord 3 →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {e : End3 × (Fin 3 → End3)} (he : e ≠ 0)
    (hu : ∀ᶠ p in 𝓝 p₀, valueAt u i p = kink k (ℓ (p - p₀)) • e) :
    (Submodule.Quotient.mk u : SectionClass A) ∉ sobolevSpace P 0 (k + 1) := by
  rintro ⟨v, φ, hv, hφ, h⟩
  have ho := isOpen_univ.prod (A.isOpen_domain i) (X := ℝ)
  obtain ⟨r, hr, hrA⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((A.isOpen_domain i).mem_nhds hp₀)
  let β : ContDiffBump p₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hβ : tsupport β ⊆ univ ×ˢ A.domain i := by
    rw [β.tsupport_eq]
    exact fun p hp => ⟨mem_univ _, hrA (Metric.mem_closedBall.2
      ((le_max_right _ _).trans (Metric.mem_closedBall.1 hp)))⟩
  obtain ⟨B, hB, hn⟩ := h.exists_eventually_le hφ (isCompact_closedBall p₀.2 r) hrA
  have hf (n : ℕ) : ContDiff ℝ ∞ fun p => β p • valueAt (φ n) i p := by
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p ∈ tsupport β
    · exact β.contDiffAt.smul (((hφ n).2.1 i).contDiffAt (ho.mem_nhds (hβ hp)))
    · refine (contDiffAt_const (c := (0 : End3 × (Fin 3 → End3)))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
      rw [hq, Pi.zero_apply, zero_smul]
  have hlim : ∀ᵐ p : ℝ × Coord 3, Tendsto (fun n => β p • valueAt (φ n) i p) atTop
      (𝓝 (β p • valueAt u i p)) := by
    filter_upwards [h.1 i, (Submodule.Quotient.eq _).1 hv i] with p h h'
    rw [show valueAt u i p = valueAt v i p from (sub_eq_zero.1 h').symm]
    exact h.const_smul _
  have hs : MeasurePreserving (fun p : ℝ × Coord 3 => p + p₀) volume volume :=
    measurePreserving_add_right ((volume : Measure ℝ).prod (volume : Measure (Coord 3))) p₀
  refine false_of_tendsto (k := k) ((volume : Measure ℝ).prod (volume : Measure (Coord 3))) hℓ he
    (f := fun n p => β (p + p₀) • valueAt (φ n) i (p + p₀))
    (fun n => (hf n).comp (contDiff_id.add contDiff_const))
    (g := fun p => β (p + p₀) • valueAt u i (p + p₀)) (hs.quasiMeasurePreserving.ae hlim) ?_ hB
    (T := Metric.ball 0 (r / 2)) (Metric.ball_mem_nhds _ (half_pos hr)) ?_
  · have h0 : Tendsto (fun p : ℝ × Coord 3 => p + p₀) (𝓝 0) (𝓝 p₀) := by
      simpa using (continuous_add_const p₀).tendsto (0 : ℝ × Coord 3)
    filter_upwards [h0.eventually hu, h0.eventually β.eventuallyEq_one] with p h1 h2
    rw [h1, h2, Pi.one_apply, one_smul, add_sub_cancel_right]
  · filter_upwards [hn] with n hn
    let F (p : ℝ × Coord 3) := β p • valueAt (φ n) i p
    have h1 : Metric.ball p₀ (r / 2) ⊆ univ ×ˢ Metric.closedBall p₀.2 r := fun p hp =>
      ⟨mem_univ _, Metric.mem_closedBall.2 (((le_max_right _ _).trans
        (Metric.mem_ball.1 hp).le).trans (half_le_self hr.le))⟩
    have h2 : (fun p : ℝ × Coord 3 => p + p₀) ⁻¹' Metric.ball p₀ (r / 2) =
        Metric.ball 0 (r / 2) := by
      ext p
      simp [dist_eq_norm]
    calc ∫⁻ p in Metric.ball 0 (r / 2), ‖iteratedFDeriv ℝ (k + 1) (fun p => F (p + p₀)) p‖ₑ ^ 2
        = ∫⁻ p in Metric.ball 0 (r / 2), ‖iteratedFDeriv ℝ (k + 1) F (p + p₀)‖ₑ ^ 2 :=
          lintegral_congr fun p => by rw [iteratedFDeriv_comp_add_right]
      _ = ∫⁻ p in Metric.ball p₀ (r / 2), ‖iteratedFDeriv ℝ (k + 1) F p‖ₑ ^ 2 := by
          rw [← h2]
          exact hs.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight p₀)
            (fun q => ‖iteratedFDeriv ℝ (k + 1) F q‖ₑ ^ 2) _
      _ = ∫⁻ p in Metric.ball p₀ (r / 2), ‖iteratedFDeriv ℝ (k + 1)
            (fun q : ℝ × Coord 3 => Real.exp (0 * q.1) • valueAt (φ n) i q) p‖ₑ ^ 2 := by
          refine setLIntegral_congr_fun measurableSet_ball fun p hp => ?_
          have h3 : F =ᶠ[𝓝 p] fun q => Real.exp (0 * q.1) • valueAt (φ n) i q := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
            simp only [F]
            rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hq), zero_mul,
              Real.exp_zero]
          exact congrArg (fun a => ‖a‖ₑ ^ 2) (h3.iteratedFDeriv ℝ (k + 1)).self_of_nhds
      _ ≤ B := (lintegral_mono_set h1).trans hn

end InstantonFloer.Admissible
