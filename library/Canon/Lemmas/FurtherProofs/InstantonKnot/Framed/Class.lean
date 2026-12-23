/-
Connections which differ by a square-integrable form.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.GaugeSequence

/-!
# Classes of connections with the same behaviour far out

Two connections are near each other if their difference is bounded and square-integrable.  On a
manifold with ends they then have the same limits.  Connections which become near after gauge
transformations form a class.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.IsNear A B`: the difference of the connections is
  bounded and in `L²`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.InClass A₀ A`: the connection `A` has a transform
  near `A₀`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isNear_gaugeTransform`: gauge transformations
  preserve nearness.
* `FurtherProofs.InstantonKnot.QuaternionBundle.InClass.of_isGaugeEquivalent`: they preserve the
  classes.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}

namespace MetricFrame

variable {V : Type*} [NormedAddCommGroup V] {A B C : M → V}

variable (T) in
/-- The difference of the sections is bounded and in `L²`. -/
structure IsNear (A B : M → V) : Prop where
  memLp_two : MemLp (fun x => A x - B x) 2 T.volume
  exists_norm_le : ∃ C : ℝ, ∀ x, ‖A x - B x‖ ≤ C

namespace IsNear

/-- The difference is in `L⁴`. -/
theorem memLp_four (h : T.IsNear A B) : MemLp (fun x => A x - B x) 4 T.volume := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have h1 : MemLp (fun x => ‖A x - B x‖ ^ (2 : ℝ≥0∞).toReal) 2 T.volume := by
    refine (h.memLp_two.norm.const_mul C).of_le
      (h.memLp_two.1.norm.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h2 := norm_nonneg (A x - B x)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, norm_norm, norm_mul, norm_norm, sq]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) h2
  have h2 : (4 / 2 : ℝ≥0∞) = 2 := by
    rw [eq_comm, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top]
    norm_num
  refine (memLp_norm_rpow_iff h.memLp_two.1 two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rwa [h2]

variable (T) in
theorem refl (A : M → V) : T.IsNear A A :=
  ⟨by simp, 0, by simp⟩

theorem symm (h : T.IsNear A B) : T.IsNear B A :=
  ⟨by simpa [Pi.neg_def] using h.memLp_two.neg, by simpa [norm_sub_rev] using h.exists_norm_le⟩

theorem trans (h : T.IsNear A B) (h' : T.IsNear B C) : T.IsNear A C := by
  obtain ⟨a, ha⟩ := h.exists_norm_le
  obtain ⟨b, hb⟩ := h'.exists_norm_le
  exact ⟨by simpa [Pi.add_def] using h.memLp_two.add h'.memLp_two, a + b, fun x =>
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (ha x) (hb x))⟩

end IsNear

end MetricFrame

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A B C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The difference of the transforms of two connections by a function of norm one is in the same
Lebesgue spaces as that of the connections. -/
theorem memLp_gaugeTransform_sub {p : ℝ≥0∞} {μ : Measure M} (h : MemLp (fun x => A x - B x) p μ)
    (hu : F.IsSmooth u) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    MemLp (fun x => F.gaugeTransform u A x - F.gaugeTransform u B x) p μ := by
  have h2 (x : M) : F.gaugeTransform u A x - F.gaugeTransform u B x =
      WithLp.toLp 2 fun i => (u x)⁻¹ * (A x - B x) i * u x := by
    ext i : 1
    rw [PiLp.sub_apply, gaugeTransform_apply, gaugeTransform_apply, add_sub_add_right_eq_sub,
      ← sub_mul, ← mul_sub]
    rfl
  refine h.of_le ?_ (h1.mono fun x hx => (norm_gaugeTransform_sub_gaugeTransform hx A B).le)
  simp only [h2]
  have hm := hu.stronglyMeasurable.aestronglyMeasurable (μ := μ)
  borelize ℍ[ℝ]
  exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable (aemeasurable_pi_iff.2 fun i =>
    ((hm.inv₀.mul ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable h.1)).mul
      hm).aemeasurable).aestronglyMeasurable

/-- **Gauge transformations preserve nearness.** -/
theorem isNear_gaugeTransform (h : T.IsNear A B) (hu : u ∈ F.gaugeGroup) :
    T.IsNear (F.gaugeTransform u A) (F.gaugeTransform u B) where
  memLp_two := memLp_gaugeTransform_sub h.memLp_two hu.1 (ae_of_all _ hu.2)
  exists_norm_le := h.exists_norm_le.imp fun _ hC x =>
    (norm_gaugeTransform_sub_gaugeTransform (hu.2 x) A B).trans_le (hC x)

variable (F) in
/-- The connection `A` is in the class of `A₀`: it has a transform near `A₀`. -/
def InClass (A₀ A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∃ u ∈ F.gaugeGroup, T.IsNear (F.gaugeTransform u A) A₀

namespace InClass

theorem of_isNear (h : T.IsNear A B) : F.InClass B A :=
  ⟨1, one_mem _, by rwa [gaugeTransform_one]⟩

/-- **Gauge transformations preserve the classes.** -/
theorem of_isGaugeEquivalent (h : F.InClass C A) (hAB : F.IsGaugeEquivalent A B) :
    F.InClass C B := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, rfl⟩ := hAB.symm
  exact ⟨v * u, mul_mem hv hu, by rwa [gaugeTransform_mul hv hu]⟩

theorem symm (h : F.InClass A B) : F.InClass B A := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, h1⟩ := IsGaugeEquivalent.symm ⟨u, hu, rfl⟩
  have h2 := (isNear_gaugeTransform h hv).symm
  rw [h1] at h2
  exact ⟨v, hv, h2⟩

theorem trans (h : F.InClass B A) (h' : F.InClass C B) : F.InClass C A := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, h'⟩ := h'
  have h1 := (isNear_gaugeTransform h hv).trans h'
  rw [← gaugeTransform_mul hu hv] at h1
  exact ⟨u * v, mul_mem hu hv, h1⟩

end InClass

end QuaternionBundle

end FurtherProofs.InstantonKnot
