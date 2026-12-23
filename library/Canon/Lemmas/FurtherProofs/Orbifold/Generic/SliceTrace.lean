/-
Sections of class `L²_1` on the slices of a cylindrical end.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Kato
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Traces on slices

The values of a section of class `L²_1` on a slice of a cylindrical end are square integrable, and
their norm in `L²` of the slice is at most a multiple of the norm in `L²_1`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.lintegral_slice_le`: smooth sections.
* `FurtherProofs.Orbifold.QuaternionBundle.End.eLpNorm_slice_le`: one-forms of class `L²_1` over
  an orbifold with ends.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm norm_tailForm_le toForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

private theorem eLpNorm_two_sq {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} (f : X → V) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

/-- The value of a function at a time is at most the integral of the function and of its change over
a unit interval. -/
private theorem enorm_le_lintegral {f : ℝ → ℝ} {a b t : ℝ} (hab : b - a = 1) (ht : t ∈ Icc a b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ‖f t‖ₑ ≤ ∫⁻ s in Icc a b, (‖f s‖ₑ + ‖deriv f s‖ₑ) := by
  set D := ∫⁻ s in Icc a b, ‖deriv f s‖ₑ
  have hv : volume (Icc a b) = 1 := by rw [Real.volume_Icc, hab, ENNReal.ofReal_one]
  have h1 {r s : ℝ} (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (hrs : r ≤ s) : ‖f s - f r‖ₑ ≤ D :=
    (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hf.mono (Icc_subset_Icc hr.1 hs.2)) hrs).trans
      (lintegral_mono_set (Icc_subset_Icc hr.1 hs.2))
  have h2 (s : ℝ) (hs : s ∈ Icc a b) : ‖f t‖ₑ ≤ ‖f s‖ₑ + D := by
    have h3 : ‖f t - f s‖ₑ ≤ D := by
      rcases le_total s t with h | h
      · exact h1 hs ht h
      · rw [← neg_sub, enorm_neg]
        exact h1 ht hs h
    calc ‖f t‖ₑ = ‖f s + (f t - f s)‖ₑ := by rw [add_sub_cancel]
      _ ≤ ‖f s‖ₑ + ‖f t - f s‖ₑ := enorm_add_le _ _
      _ ≤ ‖f s‖ₑ + D := by gcongr
  calc ‖f t‖ₑ = ∫⁻ _ in Icc a b, ‖f t‖ₑ := by rw [setLIntegral_const, hv, mul_one]
    _ ≤ ∫⁻ s in Icc a b, (‖f s‖ₑ + D) := setLIntegral_mono' measurableSet_Icc h2
    _ = (∫⁻ s in Icc a b, ‖f s‖ₑ) + D := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const, hv, mul_one]
    _ = _ := (lintegral_add_left' (hf.continuousOn.aestronglyMeasurable
      measurableSet_Icc).enorm _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M (n + 1)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*} [TopologicalSpace N]
  [OrbifoldSpace J N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
  {S : MetricFrame J N n} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- **The trace on a slice** of a smooth section over a cylinder of unit length. -/
theorem MetricBundle.IsSmooth.lintegral_slice_le {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {w : M → V}
    (hw : F.IsSmooth w) (h : S.cylinder.IsIdentification T j) {a b t : ℝ} (hab : b - a = 1)
    (ht : t ∈ Icc a b) (hj : Icc a b ×ˢ univ ⊆ j.source) :
    ∫⁻ x, ‖w (j (t, x))‖ₑ ^ 2 ∂S.volume ≤
      2 * ∫⁻ y, (‖w y‖ₑ ^ 2 + ‖F.gradient w y‖ₑ ^ 2) ∂T.volume := by
  set g : M → ℝ := fun y => ‖w y‖ ^ 2
  set G : M → ℝ≥0∞ := fun y => ‖w y‖ₑ ^ 2 + ‖F.gradient w y‖ₑ ^ 2
  have hg : IsSmoothFunction I g := hw.contMDiff_norm_sq
  have hG : Measurable G := by
    have h1 := hw.stronglyMeasurable.enorm
    have h2 := hw.stronglyMeasurable_gradient.enorm
    exact (h1.pow_const 2).add (h2.pow_const 2)
  have h1 (s : ℝ) (hs : s ∈ Icc a b) (x : N) :
      IsSmoothFunctionAt (𝓘(ℝ, ℝ).prod J) (g ∘ j) (s, x) :=
    (h.isSmoothFunctionAt_comp_iff (hj ⟨hs, mem_univ x⟩)).2 (hg.isSmoothFunctionAt _)
  have h2 (x : N) : ContDiffOn ℝ 1 (fun s => g (j (s, x))) (Icc a b) := fun s hs => by
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => g (j (s, x))) s := by
      have h4 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ∞ (fun s : ℝ => (s, (lift x : Cover J N)))
        s := contMDiffAt_id.prodMk contMDiffAt_const
      have h5 : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × Cover J N => g (j (p.1, proj p.2))) (s, lift x) := h1 s hs x
      refine (ContMDiffAt.comp s h5 h4).congr_of_eventuallyEq (.of_forall fun s => ?_)
      exact congrArg (fun x => g (j (s, x))) (proj_lift x).symm
    exact (h3.contDiffAt.of_le (by simp)).contDiffWithinAt
  have h3 (x : N) (s : ℝ) (hs : s ∈ Icc a b) :
      ‖g (j (s, x))‖ₑ + ‖_root_.deriv (fun s => g (j (s, x))) s‖ₑ ≤ 2 * G (j (s, x)) := by
    have h4 : T.frameDeriv 0 g (j (s, x)) = _root_.deriv (fun s => g (j (s, x))) s :=
      (h.frameDeriv_comp (hj ⟨hs, mem_univ x⟩) 0
        (hg.isSmoothFunctionAt _).isDiffFunctionAt).symm.trans
          (S.frameDeriv_cylinder_zero (h1 s hs x).isDiffFunctionAt)
    have h5 := (hw.abs_frameDeriv_norm_sq_le (g := fun i y => ‖F.deriv i w y‖)
      (fun i y => (abs_real_inner_le_norm _ _).trans_eq (by rw [abs_norm])) 0 (j (s, x))).trans
        (mul_le_mul_of_nonneg_left ((abs_norm _).trans_le (PiLp.norm_apply_le
          (F.gradient w (j (s, x))) 0)) (by positivity))
    have h6 : ‖g (j (s, x))‖ + ‖T.frameDeriv 0 g (j (s, x))‖ ≤
        2 * (‖w (j (s, x))‖ ^ 2 + ‖F.gradient w (j (s, x))‖ ^ 2) := by
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
      nlinarith [two_mul_le_add_sq ‖w (j (s, x))‖ ‖F.gradient w (j (s, x))‖,
        sq_nonneg ‖F.gradient w (j (s, x))‖]
    rw [← h4]
    simp only [G, ← ofReal_norm]
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal h6).trans_eq
      (by rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat])
  calc ∫⁻ x, ‖w (j (t, x))‖ₑ ^ 2 ∂S.volume
      ≤ ∫⁻ x, (∫⁻ s in Icc a b, 2 * G (j (s, x))) ∂S.volume := lintegral_mono fun x => by
        refine Eq.trans_le ?_ ((enorm_le_lintegral hab ht (h2 x)).trans
          (setLIntegral_mono' measurableSet_Icc (h3 x)))
        simp [g]
    _ = ∫⁻ p in Icc a b ×ˢ univ, 2 * G (j p) ∂S.cylinder.volume := by
      have h4 := (hG.const_mul 2).comp_aemeasurable (h.aemeasurable.mono_set hj)
      rw [S.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ] at h4 ⊢
      exact (lintegral_prod_symm _ h4).symm
    _ ≤ ∫⁻ p in j.source, 2 * G (j p) ∂S.cylinder.volume := lintegral_mono_set hj
    _ = ∫⁻ y in j.target, 2 * G y ∂T.volume := h.lintegral_comp (hG.const_mul 2).aemeasurable
    _ ≤ ∫⁻ y, 2 * G y ∂T.volume := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ (by simp)

omit [I.Boundaryless] in
/-- The norm of a smooth section of class `L²_1`. -/
private theorem MetricBundle.IsJet.enorm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {F : MetricBundle T V} {K : MetricBundle.JetSpace T V} {w : M → V}
    (hK : F.IsJet K w) :
    ‖K‖ₑ ^ 2 = ∫⁻ y, ‖w y‖ₑ ^ 2 ∂T.volume + ∫⁻ y, ‖F.gradient w y‖ₑ ^ 2 ∂T.volume := by
  have h1 : ‖K‖ₑ ^ 2 = ‖K.fst‖ₑ ^ 2 + ‖K.snd‖ₑ ^ 2 := by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← WithLp.prod_norm_sq_eq_of_L2]
  rw [h1, Lp.enorm_def, Lp.enorm_def, eLpNorm_congr_ae hK.fst_ae_eq, eLpNorm_congr_ae hK.snd_ae_eq]
  exact congrArg₂ (· + ·) (eLpNorm_two_sq _) (eLpNorm_two_sq _)

/-- **The trace on a slice of an end** of a one-form of class `L²_1`. -/
theorem QuaternionBundle.End.eLpNorm_slice_le {T : MetricFrame I M 4} {F : QuaternionBundle T}
    (e : F.End J) {t : ℝ} (ht : 0 < e.toEnd.sign * t)
    {K : MetricBundle.JetSpace T (ImaginaryForm 4)} {w : M → ImaginaryForm 4}
    (hK : F.imaginaryForms.IsJet K w) :
    eLpNorm (e.slice (fun x => toForm (w x)) t) 2 e.toEnd.frame.volume ≤ 2 * ‖K‖ₑ := by
  have := secondCountableTopology_quotient J e.toEnd.Slice
  obtain ⟨a, ha, ht', hj⟩ : ∃ a, a + 1 - a = 1 ∧ t ∈ Icc a (a + 1) ∧
      Icc a (a + 1) ×ˢ univ ⊆ e.toEnd.map.source := by
    rcases mul_self_eq_one_iff.1 e.toEnd.sign_mul_self with h | h
    · refine ⟨t, by ring, ⟨le_rfl, by linarith⟩, fun p hp => (e.toEnd.mem_source_map p).2 ?_⟩
      rw [h, one_mul] at ht ⊢
      exact ht.trans_le hp.1.1
    · refine ⟨t - 1, by ring, ⟨by linarith, by linarith⟩,
        fun p hp => (e.toEnd.mem_source_map p).2 ?_⟩
      rw [h] at ht ⊢
      linarith [hp.1.2]
  have h1 := hK.isSmooth.lintegral_slice_le e.toEnd.isIdentification ha ht' hj
  have h2 (x : e.toEnd.Slice) : ‖e.slice (fun x => toForm (w x)) t x‖ₑ ≤
      ‖w (e.toEnd.map (t, x))‖ₑ :=
    enorm_le_iff_norm_le.2 ((norm_tailForm_le _).trans_eq (toForm.norm_map _))
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [eLpNorm_two_sq, mul_pow, hK.enorm_sq]
  refine (lintegral_mono fun x => pow_le_pow_left' (h2 x) 2).trans (h1.trans ?_)
  rw [lintegral_add_left (hK.isSmooth.stronglyMeasurable.enorm.pow_const 2)]
  gcongr
  norm_num

end FurtherProofs.Orbifold
