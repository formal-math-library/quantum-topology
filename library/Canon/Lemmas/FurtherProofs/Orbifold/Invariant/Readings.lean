/-
Sections and one-forms of invariant bundles in gauges.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Forms

/-!
# Invariant bundles in gauges

An invariant bundle on the manifold over an orbifold is a bundle over the orbifold.  In gauges of
the two bundles sections and one-forms are carried to each other by smooth linear maps.

## Main results

* `FurtherProofs.Orbifold.IsInvariant.exists_read_pullSection`: sections.
* `FurtherProofs.Orbifold.IsInvariant.exists_read_pullForm`: one-forms.
-/

open scoped Manifold ContDiff Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

/-- **One-forms in the gauges** of two bundles. -/
private theorem FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.exists_read_forms
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T T' : MetricFrame I M n}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph M M}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {B : M → Matrix (Fin n) (Fin n) ℝ} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : IsBundleMap F' F j U B b) (k : T.Index) (l : T'.Index) :
    ∃ L : M → (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ],
      (∀ x ∈ j.source, j x ∈ T.source k → x ∈ T'.source l → ContMDiffAt I 𝓘(ℝ,
        (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ]) ∞ L x) ∧
      ∀ (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M),
        L x (F.forms.read k a (j x)) =
          F'.forms.read l (fun y => formMap (B y) (U y).symm (a (j y))) x := by
  let V := PiLp 2 fun _ : Fin n => ℍ[ℝ]
  refine ⟨fun x => (F'.forms.turn l x : V →L[ℝ] V) ∘L formMap (B x) (U x).symm ∘L
    ((F.forms.turn k (j x)).symm : V →L[ℝ] V), fun x hx hk hl =>
      contMDiffAt_clm_of_apply fun e => ?_, fun a x => ?_⟩
  · have h1 : F.forms.IsSmoothAt (fun z => (F.forms.turn k z).symm e) (j x) :=
      (MetricBundle.isSmoothAt_iff hk).2 ((contMDiffAt_const (c := e)).congr_of_eventuallyEq
        (.of_forall fun z => (F.forms.turn k z).apply_symm_apply e))
    exact (MetricBundle.isSmoothAt_iff hl).1 (h.isSmoothAt_form hx h1)
  · simp [MetricBundle.read]

namespace FurtherProofs.Orbifold.IsInvariant

open OrbifoldSpace InvariantMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : InstantonKnot.MetricFrame I (Cover I X) n}
  {hT : ∀ m : Move I X, T.IsIsometry T (move m)} {F : InstantonKnot.QuaternionBundle T}
  {U : Move I X → Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : IsInvariant hT F.toMetricBundle U)
  (hmul : ∀ m y p q, U m y (p * q) = U m y p * U m y q) (k : (metricFrame hT).cover.Index)
  (l : T.Index)

/-- **Sections in gauges** of the two bundles. -/
theorem exists_read_pullSection : ∃ τ σ : Cover I X → ℍ[ℝ] →L[ℝ] ℍ[ℝ],
    ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ τ ((metricFrame hT).cover.source k ∩ T.source l) ∧
    ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ σ ((metricFrame hT).cover.source k ∩ T.source l) ∧
    ∀ f z, τ z ((hU.quaternionBundle hmul).cover.read k (f ∘ proj) z) =
        F.read l (pullSection U f) z ∧
      σ z (F.read l (pullSection U f) z) =
        (hU.quaternionBundle hmul).cover.read k (f ∘ proj) z := by
  have h := hU.isBundleMap hmul
  refine ⟨_, _, fun z hz => (h.isCovered l k z (mem_univ z) hz.2 hz.1).contMDiffWithinAt,
    fun z hz => (InstantonKnot.MetricBundle.IsCovered.symm h.isCovered h.contMDiffOn_symm k l z
      (mem_univ z) hz.1 hz.2).contMDiffWithinAt, fun f z => ⟨?_, ?_⟩⟩
  · exact congrArg (fun v => F.turn l z (U (base z) (lift (proj z)) v))
      (LinearIsometryEquiv.symm_apply_apply _ (f (proj z)))
  · exact (congrArg (fun v => (hU.quaternionBundle hmul).cover.turn k z
      ((U (base z) (lift (proj z))).symm v)) ((F.turn l z).symm_apply_apply _)).trans
        (congrArg _ ((U (base z) (lift (proj z))).symm_apply_apply (f (proj z))))

/-- **One-forms in gauges** of the two bundles. -/
theorem exists_read_pullForm :
    ∃ τ σ : Cover I X → (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ],
      ContMDiffOn I 𝓘(ℝ, (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ]) ∞ τ
        ((metricFrame hT).cover.source k ∩ T.source l) ∧
      ContMDiffOn I 𝓘(ℝ, (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ]) ∞ σ
        ((metricFrame hT).cover.source k ∩ T.source l) ∧
      ∀ a z, τ z ((hU.quaternionBundle hmul).forms.cover.read k (a ∘ proj) z) =
          F.forms.read l (pullForm hT U a) z ∧
        σ z (F.forms.read l (pullForm hT U a) z) =
          (hU.quaternionBundle hmul).forms.cover.read k (a ∘ proj) z := by
  have h := hU.isBundleMap hmul
  obtain ⟨σ, hσ, h1⟩ := h.exists_read_forms l k
  obtain ⟨τ, hτ, h2⟩ := (h.symm (isPositive_coverFrame hT)).exists_read_forms k l
  refine ⟨τ, σ, fun z hz => (hτ z (mem_univ z) hz.1 hz.2).contMDiffWithinAt,
    fun z hz => (hσ z (mem_univ z) hz.2 hz.1).contMDiffWithinAt, fun a z => ⟨?_, ?_⟩⟩
  · exact (h2 (a ∘ proj) z).trans (congrArg (F.forms.read l · z)
      (funext fun z => (pullForm_eq_formMap hT U a z).symm))
  · exact (h1 (pullForm hT U a) z).trans (congrArg
      ((hU.quaternionBundle hmul).forms.cover.read k · z)
        (funext fun z => formMap_pullForm hT U a z))

end FurtherProofs.Orbifold.IsInvariant
