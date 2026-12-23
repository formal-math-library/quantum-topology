/-
Lower bounds for the adjoint of the linearised equation on identified parts of two manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slab

/-!
# Dual bounds and identifications

Let a part of one four-manifold be identified with a part of another one, and let the linearised
equations agree there.  Then a lower bound for the adjoint of one of them is one for the other.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.HasDualBound.of_isIdentification`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [BoundarylessManifold J N] [SigmaCompactSpace N] [MeasurableSpace N]
  [BorelSpace N]
  {T' : MetricFrame J N 4} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}

/-- The integral of a function which vanishes off the target of an identification. -/
private theorem MetricFrame.IsIdentification.integral_eq (h : T'.IsIdentification T j)
    {f : M → ℝ} {g : N → ℝ} (hf : AEStronglyMeasurable f T.volume) (hf0 : ∀ y ∉ j.target, f y = 0)
    (hg0 : ∀ x ∉ j.source, g x = 0) (hfg : ∀ᵐ x ∂T'.volume, x ∈ j.source → f (j x) = g x) :
    ∫ y, f y ∂T.volume = ∫ x, g x ∂T'.volume := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf0, ← h.integral_comp hf,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hg0]
  exact setIntegral_congr_ae j.open_source.measurableSet hfg

variable [T2Space M] [T2Space N] {P : Perturbation F} {P' : Perturbation F'} {A : M → FormSpace}
  {A' : N → FormSpace} {U : Set M} {U' : Set N} {c : ℝ≥0}

/-- **Dual bounds on identified parts** of two manifolds.  The cut-offs `ψ` carry test forms from
one manifold to the other. -/
theorem Perturbation.HasDualBound.of_isIdentification (h : P'.HasDualBound A' U' c)
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hA : F.IsConnection A)
    (hUj : U ⊆ j.target) (hU : ∀ x ∈ j.source, j x ∈ U → x ∈ U')
    (hψ : ∀ K : Set N, IsCompact K → K ⊆ j.source → MapsTo j K U → ∃ ψ : N → ℝ,
      ContMDiff J 𝓘(ℝ) ∞ ψ ∧ (∀ x, ψ x ∈ Icc 0 1) ∧ tsupport ψ ⊆ j.source ∧
        ∀ a a', F.IsConnection a → HasCompactSupport a → F'.IsConnection a' →
          HasCompactSupport a' → (∀ x ∈ j.source, a (j x) = ψ x • a' x) →
            ∀ᵐ x ∂T'.volume, x ∈ K → F.deformation A a (j x) + P.deriv A a (j x) =
              F'.deformation A' a' x + P'.deriv A' a' x) :
    P.HasDualBound A U c := by
  intro η q hη hη0 hηc hηU hq hηq
  have hηj : tsupport η ⊆ j.target := hηU.trans hUj
  -- the support of `η` on the other manifold
  set K : Set N := j.symm '' tsupport η
  have hK : IsCompact K := hηc.isCompact.image_of_continuousOn (j.continuousOn_symm.mono hηj)
  have hKj : K ⊆ j.source := image_subset_iff.2 fun x hx => j.map_target (hηj hx)
  have hKU : MapsTo j K U := by
    rintro _ ⟨x, hx, rfl⟩
    rw [j.right_inv (hηj hx)]
    exact hηU hx
  obtain ⟨hη', hη'0⟩ := hj.values.symm.isSmooth_indicator hη hηc.isCompact hηj
    fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨ψ, hψs, hψ1, hψj, hψP⟩ := hψ K hK hKj hKU
  -- the value of the adjoint on the other manifold
  have hq1 := hj.toIsIdentification.memLp_indicator_comp hq
  have hq2 (x : N) : ‖ψ x • j.source.indicator (q ∘ j) x‖ ≤ ‖j.source.indicator (q ∘ j) x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hψ1 x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hψ1 x).2
  have h1 := h (j.source.indicator (η ∘ j)) (fun x => ψ x • j.source.indicator (q ∘ j) x) hη'
    (re_indicator_eq_zero fun x => hη0 (j x)) (.intro hK hη'0)
    (fun x hx => have hx := closure_minimal (Function.support_subset_iff'.2 hη'0) hK.isClosed hx
      hU x (hKj hx) (hKU hx))
    (hq1.mono (hψs.continuous.aestronglyMeasurable.smul hq1.1) (ae_of_all _ hq2))
    fun a' ha' ha'c => ?_
  · rw [hj.toIsIdentification.eLpNorm_indicator_comp hη.stronglyMeasurable.aestronglyMeasurable,
      indicator_eq_self.2 ((subset_tsupport η).trans hηj)] at h1
    refine h1.trans (mul_le_mul_right ((eLpNorm_mono hq2).trans ?_) _)
    rw [hj.toIsIdentification.eLpNorm_indicator_comp hq.1]
    exact eLpNorm_indicator_le q
  -- the test form on the first manifold
  have hL : IsCompact (tsupport ψ ∩ tsupport a') := ha'c.isCompact.inter_left (isClosed_tsupport ψ)
  have hLj : tsupport ψ ∩ tsupport a' ⊆ j.source := inter_subset_left.trans hψj
  obtain ⟨ha, ha0⟩ := hj.forms.isSmooth_indicator (w := fun x => ψ x • a' x) (ha'.1.smul hψs) hL hLj
    fun x hx => by
      by_cases h : x ∈ tsupport ψ
      · rw [image_eq_zero_of_notMem_tsupport fun h' => hx ⟨h, h'⟩, smul_zero]
      · rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
  set a := j.target.indicator ((fun x => ψ x • a' x) ∘ j.symm) with haa
  have haj {x : N} (hx : x ∈ j.source) : a (j x) = ψ x • a' x := by
    rw [haa, indicator_of_mem (j.map_source hx), Function.comp_apply, j.left_inv hx]
  have hac : F.IsConnection a := ⟨ha, re_indicator_eq_zero fun x i => by
    rw [Function.comp_apply, PiLp.smul_apply, Quaternion.re_smul, ha'.2, smul_zero]⟩
  have ha1 : HasCompactSupport a :=
    .intro (hL.image_of_continuousOn (j.continuousOn.mono hLj)) ha0
  refine .trans (.trans (.symm ?_) (hηq a hac ha1)) ?_
  · refine hj.toIsIdentification.integral_eq ?_ (fun x hx => ?_) (fun x hx => ?_) ?_
    · exact ((MetricBundle.isSmooth_iff.2 fun x => QuaternionBundle.isSmoothAt_deformation
        (hA.1.isSmoothAt x) (ha.isSmoothAt x)).add
          (P.isSmooth_deriv hA hac)).stronglyMeasurable.aestronglyMeasurable.inner
            hη.stronglyMeasurable.aestronglyMeasurable
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hηj h), inner_zero_right]
    · rw [indicator_of_notMem hx, inner_zero_right]
    · filter_upwards [hψP a a' hac ha1 ha' ha'c fun x => haj] with x hx hxj
      rw [indicator_of_mem hxj, Function.comp_apply]
      by_cases hxη : j x ∈ tsupport η
      · rw [hx ⟨_, hxη, j.left_inv hxj⟩]
      · rw [image_eq_zero_of_notMem_tsupport hxη, inner_zero_right, inner_zero_right]
  · refine hj.toIsIdentification.integral_eq (ha.stronglyMeasurable.aestronglyMeasurable.inner
      hq.1) (fun x hx => ?_) (fun x hx => ?_) (ae_of_all _ fun x hx => ?_)
    · rw [haa, indicator_of_notMem hx, inner_zero_left]
    · rw [indicator_of_notMem hx, smul_zero, inner_zero_right]
    · rw [haj hx, indicator_of_mem hx, real_inner_smul_left, real_inner_smul_right]
      rfl

end FurtherProofs.InstantonKnot
