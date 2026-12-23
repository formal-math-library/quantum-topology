/-
Classes of connections on a twisted framed four-manifold with the same limits on the ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Classes of connections

Two connections are near if their difference is bounded and in `L²`.  The class of a connection
consists of the connections with a gauge transform near it.  On manifolds with ends the connections
of one class have the same limits and the same charge, so solutions are counted in one class.

## Main definitions

* `FurtherProofs.PropertyP.toForm A`: the one-form `A` as a function to the space of values.
* `FurtherProofs.PropertyP.IsNear e A B`: the difference is bounded and in `L²`.
* `FurtherProofs.PropertyP.InClass e q A₀ A`: the form `A` is in the class of `A₀`.

## Main results

* `FurtherProofs.PropertyP.IsNear.gaugeTransform`: gauge transformations preserve nearness.
* `FurtherProofs.PropertyP.IsNear.memLp_four`: the difference is in `L⁴`.
* `FurtherProofs.PropertyP.InClass.of_isGaugeEquivalent`: they preserve the classes.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type*}

/-- A one-form as a function to the space of values of forms. -/
def toForm (A : Fin 4 → M → ℍ[ℝ]) (x : M) : FormSpace := WithLp.toLp 2 fun i => A i x

@[simp]
theorem toForm_apply (A : Fin 4 → M → ℍ[ℝ]) (x : M) (i : Fin 4) : toForm A x i = A i x := rfl

theorem toForm_sub (A B : Fin 4 → M → ℍ[ℝ]) : toForm (A - B) = toForm A - toForm B := rfl

theorem norm_toForm_sub_comm (A B : Fin 4 → M → ℍ[ℝ]) (x : M) :
    ‖toForm (A - B) x‖ = ‖toForm (B - A) x‖ := by
  rw [toForm_sub, toForm_sub, Pi.sub_apply, Pi.sub_apply, norm_sub_rev]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {A B C : Fin 4 → M → ℍ[ℝ]} {u : M → ℍ[ℝ]}

/-- The difference of the transforms of two forms. -/
theorem toForm_gaugeTransform_sub (x : M) :
    toForm (gaugeTransform e u A - gaugeTransform e u B) x =
      mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (u x)⁻¹ (u x)) (toForm (A - B) x) := by
  ext i : 1
  simp only [toForm_apply, Pi.sub_apply, gaugeTransform, mapForm_apply,
    ContinuousLinearMap.mulLeftRight_apply]
  noncomm_ring

/-- **Gauge transformations preserve distances.** -/
theorem norm_toForm_gaugeTransform_sub (hu : ∀ x, ‖u x‖ = 1) (x : M) :
    ‖toForm (gaugeTransform e u A - gaugeTransform e u B) x‖ = ‖toForm (A - B) x‖ := by
  rw [toForm_gaugeTransform_sub, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp [hu x]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M]

/-- The difference of the forms is bounded and in `L²`. -/
structure IsNear (e : Fin 4 → (x : M) → TangentSpace I x) (A B : Fin 4 → M → ℍ[ℝ]) : Prop where
  memLp_two : MemLp (toForm (A - B)) 2 (frameVolume e)
  exists_norm_le : ∃ C : ℝ, ∀ x, ‖toForm (A - B) x‖ ≤ C

namespace IsNear

/-- The difference is in `L⁴`. -/
theorem memLp_four (h : IsNear e A B) : MemLp (toForm (A - B)) 4 (frameVolume e) := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  have h1 : MemLp (fun x => ‖toForm (A - B) x‖ ^ (2 : ℝ≥0∞).toReal) 2 (frameVolume e) := by
    refine (h.memLp_two.norm.const_mul C).of_le
      (h.memLp_two.1.norm.aemeasurable.pow_const _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h2 := norm_nonneg (toForm (A - B) x)
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, norm_norm, norm_mul, norm_norm, sq]
    exact mul_le_mul_of_nonneg_right ((hC x).trans (le_abs_self C)) h2
  have h2 : (4 / 2 : ℝ≥0∞) = 2 := by
    rw [eq_comm, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top]
    norm_num
  refine (memLp_norm_rpow_iff h.memLp_two.1 two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rwa [h2]

theorem refl (A : Fin 4 → M → ℍ[ℝ]) : IsNear e A A := by
  have h : toForm (A - A) = 0 := by rw [toForm_sub, sub_self]
  exact ⟨h ▸ MemLp.zero, 0, fun x => by rw [h, Pi.zero_apply, norm_zero]⟩

theorem symm (h : IsNear e A B) : IsNear e B A := by
  have h1 : toForm (B - A) = -toForm (A - B) := by rw [toForm_sub, toForm_sub, neg_sub]
  exact ⟨h1 ▸ h.memLp_two.neg, by simpa [h1] using h.exists_norm_le⟩

theorem trans (h : IsNear e A B) (h' : IsNear e B C) : IsNear e A C := by
  have h1 : toForm (A - C) = toForm (A - B) + toForm (B - C) := by
    rw [toForm_sub, toForm_sub, toForm_sub, sub_add_sub_cancel]
  obtain ⟨a, ha⟩ := h.exists_norm_le
  obtain ⟨b, hb⟩ := h'.exists_norm_le
  exact ⟨h1 ▸ h.memLp_two.add h'.memLp_two, a + b, fun x => by
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

/-- **Gauge transformations preserve nearness.** -/
theorem gaugeTransform (h : IsNear e A B) (hu : u ∈ gaugeGroup I q) :
    IsNear e (gaugeTransform e u A) (gaugeTransform e u B) where
  memLp_two := memLp_piLp_iff.2 fun i => by
    have hui : Continuous fun x => (u x)⁻¹ := (inv_mem_gaugeGroup hu).1.continuous
    have hi : MemLp (fun x => A i x - B i x) 2 (frameVolume e) := memLp_piLp_iff.1 h.memLp_two i
    have h1 : ∀ x, toForm (FurtherProofs.PropertyP.gaugeTransform e u A -
        FurtherProofs.PropertyP.gaugeTransform e u B) x i = (u x)⁻¹ * (A i x - B i x) * u x :=
      fun x => congrArg (fun a : FormSpace => a i) (toForm_gaugeTransform_sub x)
    simp only [h1]
    exact hi.of_le ((hui.aestronglyMeasurable.mul hi.1).mul
      hu.1.continuous.aestronglyMeasurable) (ae_of_all _ fun x => by simp [hu.2.1 x])
  exists_norm_le := by
    obtain ⟨C, hC⟩ := h.exists_norm_le
    exact ⟨C, fun x => (norm_toForm_gaugeTransform_sub hu.2.1 x).trans_le (hC x)⟩

end IsNear

/-- The form `A` is in the class of `A₀`: it has a transform near `A₀`. -/
def InClass (e : Fin 4 → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) (A₀ A : Fin 4 → M → ℍ[ℝ]) :
    Prop :=
  ∃ u ∈ gaugeGroup I q, IsNear e (gaugeTransform e u A) A₀

namespace InClass

theorem of_isNear (h : IsNear e A B) : InClass e q B A :=
  ⟨1, (gaugeGroup I q).one_mem, by rwa [gaugeTransform_one]⟩

/-- **Gauge transformations preserve the classes.** -/
theorem of_isGaugeEquivalent (h : InClass e q C A) (hAB : IsGaugeEquivalent e q A B) :
    InClass e q C B := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, rfl⟩ := hAB.symm
  exact ⟨v * u, (gaugeGroup I q).mul_mem hv hu, by
    rwa [gaugeTransform_mul (hv.1.mdifferentiable (by simp)) (hu.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hv)]⟩

theorem symm (h : InClass e q A B) : InClass e q B A := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, h1⟩ := IsGaugeEquivalent.symm ⟨u, hu, rfl⟩
  have h2 := (h.gaugeTransform hv).symm
  rw [h1] at h2
  exact ⟨v, hv, h2⟩

theorem trans (h : InClass e q B A) (h' : InClass e q C B) : InClass e q C A := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨v, hv, h'⟩ := h'
  have h1 := ((h.gaugeTransform hv).trans h')
  rw [← gaugeTransform_mul (hu.1.mdifferentiable (by simp)) (hv.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hu)] at h1
  exact ⟨u * v, (gaugeGroup I q).mul_mem hu hv, h1⟩

end InClass

end FurtherProofs.PropertyP
