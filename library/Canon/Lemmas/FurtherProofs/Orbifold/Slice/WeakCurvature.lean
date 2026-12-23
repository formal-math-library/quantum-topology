/-
The curvature of the transform of a connection by a weak gauge transformation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.Deformation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ValuesParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.DefectForm
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coulomb

/-!
# Curvature and weak gauge transformations

If a weak gauge transformation `u` carries `A₀` to `A + b`, the self-dual part of `d_A b + b ∧ b` is
`u⁻¹ Φ u - F_A`, with `Φ` the self-dual curvature of `A₀`.  The form `A₀` need not be smooth: it is
enough that it is a limit of smooth connections with convergent curvature.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.HasSelfDualCurvature F A Φ`: the self-dual curvature of
  a limit of smooth connections.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakGauge.isWeakSolution`: the curvature of the
  transform.
* `FurtherProofs.Orbifold.QuaternionBundle.isWeakSolution_covForm`: the self-dual part of `d_A d_A
  η`.
-/

open scoped Quaternion Topology ENNReal
open Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace ConvergesLocally formBracket selfDualForm selfDualPart)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (ae_mem_of_convergesInMean convergesInMean_piLp convergesInMean_top_bilin
  valueSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4}

/-- The self-dual form `Φ` is the self-dual curvature of `A`, a limit of smooth connections whose
curvatures converge to it. -/
def HasSelfDualCurvature (F : QuaternionBundle T) (A Φ : M → FormSpace) : Prop :=
  ∃ a : ℕ → M → FormSpace, (∀ m, F.IsConnection (a m)) ∧ ConvergesLocally 2 T.volume a A ∧
    ConvergesLocally 1 T.volume (fun m => selfDualForm (F.selfDualCurvature (a m))) Φ

variable {F : QuaternionBundle T} {A₀ A Φ b c : M → FormSpace} {u : M → ℍ[ℝ]}
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- The self-dual part of the deformation operator on smooth forms, in the weak form. -/
theorem isWeakSolution_selfDualPart (A : M → FormSpace) (hc : F.forms.IsSmooth c) :
    F.values.IsWeakSolution (fun k => selfDualPart ∘L valueSymbol ℍ[ℝ] k) c fun x =>
      selfDualPart (F.deformation A c x) - selfDualPart (formBracket (A x) (c x)) := by
  refine ((F.isParallel_selfDualPart.comp_symbol F.isParallelSymbol_valueSymbol).isWeakSolution
    hc).congr (ae_eq_refl _) (ae_of_all _ fun x => ?_)
  simp only [ContinuousLinearMap.comp_apply, ← map_sum, ← map_sub, deformation_eq,
    add_sub_cancel_right]

/-- **The curvature of the transform by a weak gauge transformation.** -/
theorem IsWeakGauge.isWeakSolution (hΦ : F.HasSelfDualCurvature A₀ Φ) (hA : F.IsConnection A)
    (hb0 : ∀ x i, (b x i).re = 0) (hu : F.IsWeakGauge A₀ (fun x => A x + b x) u) :
    F.values.IsWeakSolution (fun k => selfDualPart ∘L valueSymbol ℍ[ℝ] k) b fun x =>
      (WithLp.toLp 2 fun i => star (u x) * Φ x i * u x) - selfDualForm (F.selfDualCurvature A) x -
        (1 / 2 : ℝ) • formBracket (b x) (b x) - selfDualPart (formBracket (A x) (b x)) := by
  obtain ⟨a, ha, haA, haΦ⟩ := hΦ
  obtain ⟨w, hw, hw2, hwae, -, hwd⟩ :=
    hu.isLocalJet.exists_approx_bounded one_pos fun x => (hu.norm_eq_one x).le
  set μ := T.volume
  have hsu : ∀ x, star (u x) * u x = 1 := fun x => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu.norm_eq_one, mul_one,
      Quaternion.coe_one]
  have hwm : ∀ m (ν : Measure M), AEStronglyMeasurable (w m) ν := fun m ν =>
    (hw m).stronglyMeasurable.aestronglyMeasurable
  have hsm : ∀ m (ν : Measure M), AEStronglyMeasurable (fun x => star (w m x)) ν := fun m ν =>
    (isSmooth_star (hw m)).stronglyMeasurable.aestronglyMeasurable
  have hsae : ∀ᵐ x ∂μ, Tendsto (fun m => star (w m x)) atTop (𝓝 (star (u x))) := by
    filter_upwards [hwae] with x hx
    exact (PropertyP.conjugation.continuous.tendsto _).comp hx
  have hone : ‖(1 : ℍ[ℝ])‖ ≤ 2 * 1 := by rw [norm_one]; norm_num
  -- the defects of the approximations converge
  have h1 : ∀ i (K : Set M), IsCompact K → ConvergesInMean 2 (μ.restrict K)
      (fun m x => F.defect (a m) A (w m) x i) fun x => u x * b x i := fun i K hK => by
    have c1 := PropertyP.convergesInMean_mul_mul (ν := μ.restrict K) (p := 2) ENNReal.ofNat_ne_top
      (a := fun _ _ => 1) (b := w) (fun _ => aestronglyMeasurable_const) (fun m => hwm m _)
      (fun m x => ⟨hone, hw2 m x⟩) (ae_of_all _ fun _ => tendsto_const_nhds)
      (ae_restrict_of_ae hwae) ((haA K hK).clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i))
    have c2 := PropertyP.convergesInMean_mul_mul (ν := μ.restrict K) (p := 2) ENNReal.ofNat_ne_top
      (a := w) (b := fun _ _ => 1) (fun m => hwm m _) (fun _ => aestronglyMeasurable_const)
      (fun m x => ⟨hw2 m x, hone⟩) (ae_restrict_of_ae hwae)
      (ae_of_all _ fun _ => tendsto_const_nhds) (.const ((hA.1.memLp_restrict 2 hK).eval_piLp i))
    refine (((hwd i K hK).add c1).add (c2.clm (-ContinuousLinearMap.id ℝ ℍ[ℝ]))).congr
      (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simp [defect_apply, sub_eq_add_neg]
    · simp only [Pi.add_apply, _root_.neg_apply, ContinuousLinearMap.id_apply, PiLp.add_apply,
        PiLp.proj_apply]
      noncomm_ring
  set c : ℕ → M → FormSpace := fun m x =>
    WithLp.toLp 2 fun i => star (w m x) * F.defect (a m) A (w m) x i
  have hc : ∀ m, F.forms.IsSmooth (c m) := fun m =>
    F.isParallelPairing_mul.forms.isSmooth (isSmooth_star (hw m))
      (isSmooth_defect (ha m).1 hA.1 (hw m))
  have h2 : ∀ K : Set M, IsCompact K → ConvergesInMean 2 (μ.restrict K) c b := fun K hK =>
    convergesInMean_piLp fun i => by
      refine (PropertyP.convergesInMean_mul_mul (ν := μ.restrict K) (p := 2) ENNReal.ofNat_ne_top
        (a := fun m x => star (w m x)) (b := fun _ _ => 1) (fun m => hsm m _)
        (fun _ => aestronglyMeasurable_const)
        (fun m x => ⟨by rw [norm_star]; exact hw2 m x, hone⟩) (ae_restrict_of_ae hsae)
        (ae_of_all _ fun _ => tendsto_const_nhds) (h1 i K hK)).congr
        (fun m => ae_of_all _ fun x => mul_one _) (ae_of_all _ fun x => ?_)
      show star (u x) * (u x * b x i) * 1 = b x i
      rw [mul_one, ← mul_assoc, hsu, one_mul]
  refine MetricBundle.IsWeakSolution.of_convergesLocally
    (fun m => isWeakSolution_selfDualPart A (hc m)) (.of_two h2) fun K hK => ?_
  have : IsFiniteMeasure (μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  -- the quadratic terms
  have q1 : ∀ j k, ConvergesInMean 1 (μ.restrict K)
      (fun m x => star (F.defect (a m) A (w m) x j) * F.defect (a m) A (w m) x k)
      fun x => star (u x * b x j) * (u x * b x k) := fun j k =>
    PropertyP.convergesInMean_one_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      ((h1 j K hK).clm PropertyP.conjugation) (h1 k K hK)
  -- the curvatures
  have q2 : ∀ i : Fin 3, ConvergesInMean 1 (μ.restrict K)
      (fun m x => star (w m x) * F.selfDualCurvature (a m) i x * w m x)
      fun x => star (u x) * Φ x i.succ * u x := fun i =>
    PropertyP.convergesInMean_mul_mul ENNReal.one_ne_top (fun m => hsm m _) (fun m => hwm m _)
      (fun m x => ⟨by rw [norm_star]; exact hw2 m x, hw2 m x⟩) (ae_restrict_of_ae hsae)
      (ae_restrict_of_ae hwae)
      ((haΦ K hK).clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ))
  have q3 : ∀ i : Fin 3, ConvergesInMean 1 (μ.restrict K)
      (fun m x => star (w m x) * w m x * F.selfDualCurvature A i x * 1)
      fun x => star (u x) * u x * F.selfDualCurvature A i x * 1 := fun i =>
    PropertyP.convergesInMean_mul_mul ENNReal.one_ne_top (a := fun m x => star (w m x) * w m x)
      (b := fun _ _ => 1) (C := 4) (fun m => (hsm m _).mul (hwm m _))
      (fun _ => aestronglyMeasurable_const) (fun m x => ⟨by
        rw [norm_mul, norm_star]
        nlinarith [hw2 m x, norm_nonneg (w m x)], hone.trans (by norm_num)⟩) (by
        filter_upwards [ae_restrict_of_ae hsae, ae_restrict_of_ae hwae] with x hx hx'
        exact hx.mul hx') (ae_of_all _ fun _ => tendsto_const_nhds)
      (.const (((isSmooth_selfDualCurvature hA.1).memLp_restrict 1 hK).eval_piLp i.succ))
  have hneg : ∀ {v : ℕ → M → ℍ[ℝ]} {f : M → ℍ[ℝ]}, ConvergesInMean 1 (μ.restrict K) v f →
      ConvergesInMean 1 (μ.restrict K) (fun m x => -v m x) fun x => -f x := fun h =>
    h.clm (-ContinuousLinearMap.id ℝ ℍ[ℝ])
  have q4 : ∀ i : Fin 3, ConvergesInMean 1 (μ.restrict K)
      (fun m x => PropertyP.selfDual (fun j k => F.covExtDeriv A (c m) j k x) i) fun x =>
        star (u x) * Φ x i.succ * u x - F.selfDualCurvature A i x -
          PropertyP.selfDual (fun j k => ⁅b x j, b x k⁆) i := fun i => by
    refine ((((q1 0 i.succ).add (hneg (q1 i.succ 0))).add
      ((q1 (i + 1).succ (i + 2).succ).add (hneg (q1 (i + 2).succ (i + 1).succ)))).add
        ((q2 i).add (hneg (q3 i)))).congr (fun m => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · simp only [Pi.add_apply, PropertyP.selfDual, selfDualCurvature, c,
        covExtDeriv_star_mul_defect ((ha m).1.isDiffAt x) (hA.1.isDiffAt x) ((ha m).2 x) (hA.2 x)
          ((hw m).isSmoothAt x)]
      noncomm_ring
    · have h4 : ∀ j k, star (u x * b x j) * (u x * b x k) = -(b x j * b x k) := fun j k => by
        rw [star_mul, mul_assoc, ← mul_assoc (star (u x)), hsu, one_mul,
          Quaternion.star_eq_neg.2 (hb0 x j), neg_mul]
      simp only [Pi.add_apply, h4, hsu, PropertyP.selfDual, Ring.lie_def]
      noncomm_ring
  have hΦ0 : ∀ᵐ x ∂μ.restrict K, Φ x 0 = 0 :=
    ae_mem_of_convergesInMean one_ne_zero ((haΦ K hK).clm
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0)) isClosed_singleton fun _ _ => rfl
  have h5 : ConvergesInMean 1 (μ.restrict K) (fun m x => selfDualPart (F.deformation A (c m) x))
      fun x => (WithLp.toLp 2 fun i => star (u x) * Φ x i * u x) -
        selfDualForm (F.selfDualCurvature A) x - (1 / 2 : ℝ) • formBracket (b x) (b x) := by
    simp only [PropertyP.half_formBracket_self]
    refine convergesInMean_piLp (Fin.cases ?_ fun i => ?_)
    · refine (ConvergesInMean.const (V := ℍ[ℝ]) MemLp.zero).congr
        (fun m => ae_of_all _ fun x => rfl) (hΦ0.mono fun x hx => ?_)
      simp [hx, selfDualForm]
    · exact (q4 i).congr (fun m => ae_of_all _ fun x => rfl) (ae_of_all _ fun x => rfl)
  have h6 := convergesInMean_top_bilin
    ((ContinuousLinearMap.compL ℝ FormSpace FormSpace FormSpace selfDualPart) ∘L formBracket)
    (hA.1.memLp_restrict ∞ hK) (PropertyP.ConvergesLocally.of_two h2 K hK)
  refine (h5.add (h6.clm (-ContinuousLinearMap.id ℝ _))).congr (fun m => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · exact (sub_eq_add_neg _ _).symm
  · exact (sub_eq_add_neg _ _).symm

/-- Brackets with a bounded function preserve convergence. -/
private theorem convergesInMean_lie {X : Type*} [MeasurableSpace X] {ν : Measure X} {p : ℝ≥0∞}
    {q : X → ℍ[ℝ]} (hq : MemLp q ∞ ν) {w : ℕ → X → ℍ[ℝ]} {f : X → ℍ[ℝ]}
    (hw : ConvergesInMean p ν w f) :
    ConvergesInMean p ν (fun m x => ⁅q x, w m x⁆) fun x => ⁅q x, f x⁆ :=
  convergesInMean_top_bilin
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip) hq hw

omit [SigmaCompactSpace M] in
/-- **The self-dual part of `d_A d_A η`** is the bracket of the curvature and `η`. -/
theorem isWeakSolution_covForm (hA : F.forms.IsSmooth A) {η : M → ℍ[ℝ]} {ζ : M → FormSpace}
    (hη : F.IsLocalJet η fun x => WithLp.toLp 2 fun i => ζ x i - ⁅A x i, η x⁆) :
    F.values.IsWeakSolution (fun k => selfDualPart ∘L valueSymbol ℍ[ℝ] k) ζ fun x =>
      selfDualForm (fun i y => ⁅F.selfDualCurvature A i y, η y⁆) x -
        selfDualPart (formBracket (A x) (ζ x)) := by
  obtain ⟨w, hw, hwη, hdw⟩ := hη
  set μ := T.volume
  have hc : ∀ m, F.forms.IsSmooth (F.covForm A (w m)) := fun m => by
    have h : F.covForm A (w m) = F.defect A A (w m) := funext fun x => PiLp.ext fun i =>
      (add_sub_assoc _ _ _).symm
    exact h ▸ isSmooth_defect hA hA (hw m)
  have h1 : ∀ K : Set M, IsCompact K →
      ConvergesInMean 2 (μ.restrict K) (fun m => F.covForm A (w m)) ζ := fun K hK =>
    convergesInMean_piLp fun i => ((hdw i K hK).add (convergesInMean_lie
      ((hA.memLp_restrict ∞ hK).eval_piLp i) (hwη K hK))).congr (fun m => ae_of_all _ fun x => rfl)
        (ae_of_all _ fun x => sub_add_cancel _ _)
  refine MetricBundle.IsWeakSolution.of_convergesLocally
    (fun m => isWeakSolution_selfDualPart A (hc m)) (.of_two h1) fun K hK => ?_
  have h2 : ConvergesInMean 1 (μ.restrict K)
      (fun m x => selfDualPart (F.deformation A (F.covForm A (w m)) x))
      (selfDualForm fun i y => ⁅F.selfDualCurvature A i y, η y⁆) := by
    refine convergesInMean_piLp (Fin.cases (.const MemLp.zero) fun i => ?_)
    refine (convergesInMean_lie (((isSmooth_selfDualCurvature hA).memLp_restrict ∞ hK).eval_piLp
      i.succ) (PropertyP.ConvergesLocally.of_two hwη K hK)).congr (fun m => ae_of_all _ fun x => ?_)
        (ae_of_all _ fun x => rfl)
    exact (deformation_covForm (hA.isDiffAt x) ((hw m).isSmoothAt x) i).symm
  have h3 := convergesInMean_top_bilin
    ((ContinuousLinearMap.compL ℝ FormSpace FormSpace FormSpace selfDualPart) ∘L formBracket)
    (hA.memLp_restrict ∞ hK) (PropertyP.ConvergesLocally.of_two h1 K hK)
  refine (h2.add (h3.clm (-ContinuousLinearMap.id ℝ _))).congr (fun m => ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x => ?_)
  · exact (sub_eq_add_neg _ _).symm
  · exact (sub_eq_add_neg _ _).symm

end FurtherProofs.Orbifold.QuaternionBundle
