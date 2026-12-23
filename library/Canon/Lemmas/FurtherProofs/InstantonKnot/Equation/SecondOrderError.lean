/-
The error of a family of equations along a line, to second order.
-/
import Canon.Lemmas.Analysis.GaussLinking.JumpTaylor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equation.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilySpaces

/-!
# The error of the equation to second order

Let a solution of a family of equations be moved along a line in the kernel of the linearised
equation.  The square of the norm of the left side is at most a multiple of the fourth power of the
time.

## Main result

* `FurtherProofs.InstantonKnot.Family.exists_integral_equation_le`: the bound.
-/

open scoped ContDiff ENNReal NNReal Topology
open Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Taylor's formula along a line, for directions which approach a given one. -/
private theorem exists_norm_sub_smul_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : X → Y} (hS : ContDiff ℝ 2 S) {L : X →L[ℝ] Y}
    (hL : fderiv ℝ S 0 = L) (v : X) : ∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ v', ‖v' - v‖ ≤ h →
      ‖S (h • v') - S 0 - h • L v‖ ≤ K * h ^ 2 := by
  obtain ⟨K, δ, hK0, hδ, hK⟩ := GaussLinking.exists_norm_sub_fderiv_le_of_contDiff hS 0
  rw [hL] at hK
  refine ⟨K * (‖v‖ + 1) ^ 2 + ‖L‖, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds
    (show (0 : ℝ) < min 1 (δ / (‖v‖ + 1)) by positivity))] with h h0 hh v' hv
  have h0 : 0 < h := h0
  obtain ⟨h1, h2⟩ := lt_min_iff.1 (show h < _ from hh)
  rw [lt_div_iff₀ (by positivity)] at h2
  have h3 : ‖h • v'‖ ≤ h * (‖v‖ + 1) := by
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_le_norm_add_norm_sub' v' v]) h0.le
  have h4 := hK (h • v') (by rw [sub_zero]; linarith)
  rw [sub_zero] at h4
  have h5 : S (h • v') - S 0 - h • L v =
      (S (h • v') - S 0 - L (h • v')) + h • L (v' - v) := by
    rw [map_smul, map_sub, smul_sub]
    abel
  rw [h5, add_mul]
  refine (norm_add_le _ _).trans (add_le_add (h4.trans ?_) ?_)
  · rw [mul_assoc, ← mul_pow, mul_comm _ h]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) hK0
  · rw [norm_smul, Real.norm_of_nonneg h0.le, sq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) h0.le

/-- The further components of a one-form of class `L²`, for a smaller measure. -/
private theorem integral_sum_sq_le {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {C : ℝ≥0}
    (hν : ν ≤ (C : ℝ≥0∞) • μ) (D : Lp (ImaginaryForm 4) 2 μ) {e : X → FormSpace}
    (he : ∀ᵐ x ∂μ, ∀ i : Fin 3, toForm (D x) i.succ = e x i.succ) :
    Integrable (fun x => ∑ i : Fin 3, ‖e x i.succ‖ ^ 2) ν ∧
      ∫ x, ∑ i : Fin 3, ‖e x i.succ‖ ^ 2 ∂ν ≤ C * ‖D‖ ^ 2 := by
  have h1 : (fun x => ∑ i : Fin 3, ‖toForm (D x) i.succ‖ ^ 2) =ᵐ[μ]
      fun x => ∑ i : Fin 3, ‖e x i.succ‖ ^ 2 := by
    filter_upwards [he] with x hx
    simp only [hx]
  have h2 (x : X) : ∑ i : Fin 3, ‖toForm (D x) i.succ‖ ^ 2 ≤ ‖D x‖ ^ 2 := by
    rw [← toForm.norm_map (D x), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h3 : Integrable (fun x => ‖D x‖ ^ 2) μ := (Lp.memLp D).integrable_norm_pow two_ne_zero
  have h4 : Integrable (fun x => ∑ i : Fin 3, ‖toForm (D x) i.succ‖ ^ 2) μ := by
    refine h3.mono' ?_ (.of_forall fun x => ?_)
    · have h5 : Continuous fun a : ImaginaryForm 4 => ∑ i : Fin 3, ‖toForm a i.succ‖ ^ 2 := by
        have := toForm (n := 4).continuous
        fun_prop
      exact h5.comp_aestronglyMeasurable (Lp.aestronglyMeasurable D)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact h2 x
  have h5 := (h4.congr h1).smul_measure (c := (C : ℝ≥0∞)) ENNReal.coe_ne_top
  refine ⟨h5.mono_measure hν, (integral_mono_measure hν (.of_forall fun x => ?_) h5).trans ?_⟩
  · positivity
  · rw [integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, norm_sq_eq_integral (.refl _ _),
      ← integral_congr_ae h1]
    exact mul_le_mul_of_nonneg_left (integral_mono h4 h3 h2) C.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {A : M → FormSpace} {C : ℝ≥0}

omit [NormedSpace ℝ Φ] in
/-- The remainder along a line in the kernel of the linearised equation. -/
private theorem Problem.IsSliceMap.ae_toForm_eq {P : Problem F.theory Λ Φ}
    {z : Λ × (M → FormSpace)} {S : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hS : P.IsSliceMap z S) (hz : P.equation z = 0) {Q : Lp (ImaginaryForm 4) 2 T.volume}
    (hQ : ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm (Q x) i.succ = 0) (h : ℝ) (l : Λ)
    {J : F.imaginaryForms.jets} {w : M → ImaginaryForm 4} (hw : F.imaginaryForms.IsJet J.1 w) :
    ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm (((S (h • (l, J))).1 - (S 0).1 - h • Q :
      Lp (ImaginaryForm 4) 2 T.volume) x) i.succ =
        P.equation (z.1 + h • l, z.2 + h • fun y => toForm (w y)) x i.succ := by
  filter_upwards [(hS.apply_eq (h • l) (J := h • J) (hw.smul h)).1,
    (hS.apply_eq 0 (J := 0) (w := 0) .zero).1, hQ,
    Lp.coeFn_sub ((S (h • (l, J))).1 - (S 0).1) (h • Q),
    Lp.coeFn_sub (S (h • (l, J))).1 (S 0).1, Lp.coeFn_smul h Q] with x h2 h3 h4 h5 h6 h7 i
  have h8 : toForm ((S (h • (l, J))).1 x) i.succ =
      P.equation (z + (h • l, fun x => toForm ((h • w) x))) x i.succ :=
    (congrArg (fun a : FormSpace => a i.succ) h2).trans (add_zero _)
  have h9 : toForm ((S 0).1 x) i.succ =
      P.equation (z + (0, fun x => toForm ((0 : M → ImaginaryForm 4) x))) x i.succ :=
    (congrArg (fun a : FormSpace => a i.succ) h3).trans (add_zero _)
  have h10 : z + (h • l, fun x => toForm ((h • w) x)) =
      (z.1 + h • l, z.2 + h • fun y => toForm (w y)) :=
    Prod.ext rfl (congrArg (z.2 + ·) (funext fun x => map_smul toForm h (w x)))
  have h11 : z + (0, fun x => toForm ((0 : M → ImaginaryForm 4) x)) = z :=
    Prod.ext (add_zero _) (funext fun x => by simp)
  rw [h10] at h8
  rw [h11, hz] at h9
  rw [h5, Pi.sub_apply, h6, h7, Pi.sub_apply, Pi.smul_apply, map_sub, map_sub, map_smul,
    PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, h8, h9, h4]
  simp

/-- **The error of the equation to second order**, along a line in the kernel of the linearised
equation. -/
theorem Family.exists_integral_equation_le [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] [FiniteDimensional ℝ Λ] (P : Family F Λ)
    {c : Λ → (M → FormSpace) → Φ} (hc : F.theory.IsCondition c) {l₀ : Λ}
    (hz : (P.problem c).IsSolution (l₀, A)) (hC : F.imaginaryForms.IsEmbedded C)
    {L : Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ}
    (hL : (P.problem c).IsLinearization (l₀, A) L) {l : Λ} {J : F.imaginaryForms.jets}
    (hJ : ∀ᵐ x ∂T.volume, ∀ i : Fin 3, toForm ((L (l, J)).1 x) i.succ = 0) :
    ∃ K : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ (J' : F.imaginaryForms.jets) (w : M → ImaginaryForm 4),
      F.imaginaryForms.IsJet J'.1 w → ‖J' - J‖ ≤ h →
        Integrable (fun x => ∑ i : Fin 3, ‖(P.problem c).equation
          (l₀ + h • l, A + h • fun y => toForm (w y)) x i.succ‖ ^ 2)
            (T.stretch (P.metric (l₀ + h • l))).volume ∧
        ∫ x, ∑ i : Fin 3, ‖(P.problem c).equation
          (l₀ + h • l, A + h • fun y => toForm (w y)) x i.succ‖ ^ 2
            ∂(T.stretch (P.metric (l₀ + h • l))).volume ≤ K * h ^ 4 := by
  obtain ⟨S, hS, hS'⟩ := P.exists_isSliceMap hc (z := (l₀, A)) hz.isField
    (by rw [hz.equation_eq_zero]; exact MemLp.zero) hC
  obtain ⟨K, hK⟩ := exists_norm_sub_smul_le hS
    ((isLinearization hz.isField hS' (hS.differentiable (by simp) 0)).eq hL) (l, J)
  obtain ⟨C', -, hC'⟩ := MetricFrame.IsSmoothFamily.exists_volume_le P.isSmoothFamily_metric
    P.isCompact_core (fun s x hx => P.metric_eq_one s hx) l₀
  have h1 : Tendsto (fun h : ℝ => l₀ + h • l) (𝓝[>] 0) (𝓝 l₀) := by
    have h2 : Continuous fun h : ℝ => l₀ + h • l := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨C' * K ^ 2, ?_⟩
  filter_upwards [h1.eventually hC', hK] with h hν hh J' w hw hJ'
  have h2 := hh (l, J') (by simpa using hJ')
  have h3 := integral_sum_sq_le hν.1 _ (hS'.ae_toForm_eq hz.equation_eq_zero hJ h l hw)
  refine ⟨h3.1, h3.2.trans ?_⟩
  rw [mul_assoc, show K ^ 2 * h ^ 4 = (K * h ^ 2) ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_fst_le _).trans h2) 2) C'.2

end FurtherProofs.InstantonKnot
