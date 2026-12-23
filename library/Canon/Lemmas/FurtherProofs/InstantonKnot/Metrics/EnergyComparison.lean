/-
Energy and volume for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family

/-!
# Energy and volume for the metrics of a family

On a compact set the metrics of a smooth family which are near one of them have about the same
volume, and the densities of the energy of a connection for them are multiples of each other.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.eventually_energyDensity_le`: the
  energy.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.eventually_volume_le`: the volume.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **The energies for the metrics of a family** are multiples of each other. -/
theorem IsSmoothFamily.eventually_energyDensity_le {T : MetricFrame I M 4} {G : P → T.Stretch}
    (hG : IsSmoothFamily G) (F : QuaternionBundle T) {K : Set M} (hK : IsCompact K) (s₀ : P) :
    ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, ∀ A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ], F.forms.IsSmoothAt A x →
      (F.stretch (G s)).energyDensity ((G s).components A) x ≤
        4 * (F.stretch (G s₀)).energyDensity ((G s₀).components A) x ∧
      (F.stretch (G s₀)).energyDensity ((G s₀).components A) x ≤
        4 * (F.stretch (G s)).energyDensity ((G s).components A) x := by
  filter_upwards [hG.eventually_norm_curvature_sub_le F hK s₀ (by norm_num : (0 : ℝ) < 1 / 5)]
    with s hs x hx A hA
  set e := (F.stretch (G s₀)).energyDensity ((G s₀).components A) x with he
  have he0 : 0 ≤ e := (F.stretch (G s₀)).energyDensity_nonneg _ x
  have h1 (i j : Fin 4) :
      ‖(F.stretch (G s)).curvature ((G s).components A) i j x‖ ^ 2 ≤
        2 * ‖(F.stretch (G s₀)).curvature ((G s₀).components A) i j x‖ ^ 2 + 2 / 25 * e ∧
      ‖(F.stretch (G s₀)).curvature ((G s₀).components A) i j x‖ ^ 2 ≤
        2 * ‖(F.stretch (G s)).curvature ((G s).components A) i j x‖ ^ 2 + 2 / 25 * e := by
    have h2 := hs x hx A hA i j
    set a := (F.stretch (G s)).curvature ((G s).components A) i j x
    set b := (F.stretch (G s₀)).curvature ((G s₀).components A) i j x
    have h3 : ‖a - b‖ ^ 2 ≤ e / 25 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq ?_
      rw [mul_pow, Real.sq_sqrt he0]
      ring
    have h4 : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := norm_le_insert' a b
    have h5 : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := norm_le_insert a b
    constructor
    · nlinarith [pow_le_pow_left₀ (norm_nonneg _) h4 2, sq_nonneg (‖b‖ - ‖a - b‖)]
    · nlinarith [pow_le_pow_left₀ (norm_nonneg _) h5 2, sq_nonneg (‖a‖ - ‖a - b‖)]
  have h2 (i : Fin 3) := h1 0 i.succ
  have h3 (i : Fin 3) := h1 (i + 1).succ (i + 2).succ
  have h4 : e = ∑ i : Fin 3, (‖(F.stretch (G s₀)).curvature ((G s₀).components A) 0 i.succ x‖ ^ 2 +
      ‖(F.stretch (G s₀)).curvature ((G s₀).components A) (i + 1).succ (i + 2).succ x‖ ^ 2) := rfl
  rw [QuaternionBundle.energyDensity]
  rw [Fin.sum_univ_three] at h4 ⊢
  constructor
  · linarith [(h2 0).1, (h2 1).1, (h2 2).1, (h3 0).1, (h3 1).1, (h3 2).1]
  · linarith [(h2 0).2, (h2 1).2, (h2 2).2, (h3 0).2, (h3 1).2, (h3 2).2]

/-- **The volumes for the metrics of a family** on a compact set. -/
theorem IsSmoothFamily.eventually_volume_le {n : ℕ} {T : MetricFrame I M n} {G : P → T.Stretch}
    (hG : IsSmoothFamily G) {K : Set M} (hK : IsCompact K) (s₀ : P) [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] : ∀ᶠ s in 𝓝 s₀, ∀ U ⊆ K, MeasurableSet U →
      (T.stretch (G s)).volume.restrict U ≤ (2 : ℝ≥0∞) • (T.stretch (G s₀)).volume.restrict U ∧
      (T.stretch (G s₀)).volume.restrict U ≤ (2 : ℝ≥0∞) • (T.stretch (G s)).volume.restrict U := by
  have h0 : Continuous fun A : Fin n → Fin n → ℝ => (Matrix.of A).det := continuous_id.matrix_det
  have h1 (x : M) : ContinuousAt (fun z : P × M => ((G z.1).toFun z.2).det) (s₀, x) := by
    set k := T.index x
    have h2 : ContinuousAt (fun (z : P × M) i j => (G z.1).turned k z.2 i j) (s₀, x) :=
      continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ((hG k i j).contMDiffAt
        (x := (s₀, x)) (prod_mem_nhds univ_mem
          ((T.isOpen_source k).mem_nhds (T.mem_source_index x)))).continuousAt
    exact (h0.continuousAt.comp h2).congr (.of_forall fun z => (G z.1).det_turned k z.2)
  have h2 : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, ((G s).toFun x).det ≤ 2 * ((G s₀).toFun x).det ∧
      ((G s₀).toFun x).det ≤ 2 * ((G s).toFun x).det := by
    refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
    have h3 : ContinuousAt (fun z : P × M => ((G s₀).toFun z.2).det) (s₀, x) :=
      ((G s₀).continuous_det.comp continuous_snd).continuousAt
    have h4 : ((G s₀).toFun x).det < 2 * ((G s₀).toFun x).det := by linarith [(G s₀).det_pos x]
    filter_upwards [(h1 x).eventually_lt (continuousAt_const.mul h3) h4,
      h3.eventually_lt (continuousAt_const.mul (h1 x)) h4] with z hz hz'
    exact ⟨hz.le, hz'.le⟩
  filter_upwards [h2] with s hs U hU hUm
  have h3 {G G' : T.Stretch} (h : ∀ x ∈ K, (G'.toFun x).det ≤ 2 * (G.toFun x).det) :
      (T.stretch G).volume.restrict U ≤ (2 : ℝ≥0∞) • (T.stretch G').volume.restrict U := by
    rw [G.volume_stretch, G'.volume_stretch, restrict_withDensity hUm, restrict_withDensity hUm,
      ← withDensity_smul' _ _ (by simp)]
    refine withDensity_mono ((ae_restrict_mem hUm).mono fun x hx => ?_)
    have h4 := G.det_pos x
    have h5 := G'.det_pos x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, inv_le_comm₀ h4 (by positivity), inv_div]
    linarith [h x (hU hx)]
  exact ⟨h3 fun x hx => (hs x hx).2, h3 fun x hx => (hs x hx).1⟩

end FurtherProofs.InstantonKnot.MetricFrame
