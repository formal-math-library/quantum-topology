/-
Forms on the space of connections which come from the connections modulo gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SliceGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Sweep

/-!
# Basic forms

A form on the connections of a bundle is basic if it does not change under gauge transformations and
vanishes if one of the variations is a covariant derivative.  These are the forms which come from
the space of connections modulo gauge.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBasic F 𝒟 Ω`: basic forms.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBasic.wedge`: products of basic forms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBasic.comap_slice`: basic forms on the
  connections of a slice, as forms on the connections of a manifold.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBasic.sweep`: the forms which compare a closed
  basic form at two times.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k l : ℕ}

/-- The form `Ω` does not change under gauge transformations of the connections in `𝒟`, and it
vanishes if one of the variations is a covariant derivative. -/
structure IsBasic (F : QuaternionBundle T) (𝒟 : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]))
    (Ω : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k) : Prop where
  apply_gaugeTransform {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}
    {a : Fin k → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} : A ∈ 𝒟 → F.IsConnection A →
      u ∈ F.gaugeGroup → (∀ i, F.IsConnection (a i)) →
        Ω (F.gaugeTransform u A) (fun i => conjForm u (a i)) = Ω A a
  apply_eq_zero {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {ξ : M → ℍ[ℝ]}
    {a : Fin k → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {i : Fin k} : A ∈ 𝒟 → F.IsConnection A →
      F.IsSmooth ξ → (∀ x, (ξ x).re = 0) → a i = F.covForm A ξ → Ω A a = 0

variable {F : QuaternionBundle T} {𝒟 𝒟' : Set (M → PiLp 2 fun _ : Fin n => ℍ[ℝ])}
  {Ω Ω₁ : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
  {Ω' : SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) l}

namespace IsBasic

theorem mono (h : F.IsBasic 𝒟 Ω) (h' : 𝒟' ⊆ 𝒟) : F.IsBasic 𝒟' Ω where
  apply_gaugeTransform hA := h.apply_gaugeTransform (h' hA)
  apply_eq_zero hA := h.apply_eq_zero (h' hA)

theorem add (h : F.IsBasic 𝒟 Ω) (h₁ : F.IsBasic 𝒟 Ω₁) : F.IsBasic 𝒟 (Ω + Ω₁) where
  apply_gaugeTransform hA hA' hu ha := congrArg₂ (· + ·) (h.apply_gaugeTransform hA hA' hu ha)
    (h₁.apply_gaugeTransform hA hA' hu ha)
  apply_eq_zero hA hA' hξ hξ' ha := (congrArg₂ (· + ·) (h.apply_eq_zero hA hA' hξ hξ' ha)
    (h₁.apply_eq_zero hA hA' hξ hξ' ha)).trans (add_zero _)

theorem const_smul (h : F.IsBasic 𝒟 Ω) (c : ℝ) : F.IsBasic 𝒟 (c • Ω) where
  apply_gaugeTransform hA hA' hu ha := congrArg (c • ·) (h.apply_gaugeTransform hA hA' hu ha)
  apply_eq_zero hA hA' hξ hξ' ha := (congrArg (c • ·)
    (h.apply_eq_zero hA hA' hξ hξ' ha)).trans (smul_zero _)

theorem wedge (h : F.IsBasic 𝒟 Ω) (h' : F.IsBasic 𝒟 Ω') : F.IsBasic 𝒟 (Ω.wedge Ω') where
  apply_gaugeTransform hA hA' hu ha := by
    rw [SectionForm.wedge_apply, SectionForm.wedge_apply]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
    exact congrArg₂ (· * ·) (h.apply_gaugeTransform hA hA' hu fun i => ha _)
      (h'.apply_gaugeTransform hA hA' hu fun i => ha _)
  apply_eq_zero {A ξ a i} hA hA' hξ hξ' ha := by
    rw [SectionForm.wedge_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => ?_)
    rw [← σ.apply_symm_apply i] at ha
    refine mul_eq_zero_of_right _ ?_
    generalize σ.symm i = m at ha
    induction m using Fin.addCases with
    | left m => exact mul_eq_zero_of_left (h.apply_eq_zero hA hA' hξ hξ' ha) _
    | right m => exact mul_eq_zero_of_right _ (h'.apply_eq_zero hA hA' hξ hξ' ha)

theorem integral {X : Type*} [MeasurableSpace X]
    {Ω : X → SectionForm M (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k} (μ : Measure X)
    (h : ∀ x, F.IsBasic 𝒟 (Ω x)) : F.IsBasic 𝒟 (.integral μ Ω) where
  apply_gaugeTransform hA hA' hu ha := congrArg (linearIntegral μ)
    (funext fun x => (h x).apply_gaugeTransform hA hA' hu ha)
  apply_eq_zero hA hA' hξ hξ' ha := (congrArg (linearIntegral μ)
    (funext fun x => (h x).apply_eq_zero hA hA' hξ hξ' ha)).trans (map_zero _)

end IsBasic

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [BoundarylessManifold I' N] {n k : ℕ}
  {T : MetricFrame I M (n + 1)} {S : MetricFrame I' N n} {F : QuaternionBundle T}
  {G : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × N) M} {t s c : ℝ}
  {𝒟 : Set (N → PiLp 2 fun _ : Fin n => ℍ[ℝ])}

/-- Forms which see only one slice. -/
theorem IsBasic.comap_slice {Ω : SectionForm N (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
    (hΩ : G.IsBasic 𝒟 Ω) (h : G.cylinder.IsIdentification F.toMetricBundle j)
    (ht : ∀ y, (t, y) ∈ j.source) : F.IsBasic {A | sliceForm j t A ∈ 𝒟}
      (Ω.comap (sliceForm j t)) where
  apply_gaugeTransform {A u a} hA hA' hu ha := by
    have h1 := hΩ.apply_gaugeTransform hA (isConnection_slice h ht hA')
      (mem_gaugeGroup_slice h ht hu) fun i => isConnection_slice h ht (ha i)
    rw [← sliceForm_gaugeTransform h ht hu.1] at h1
    exact h1
  apply_eq_zero {A ξ a i} hA hA' hξ hξ' ha := hΩ.apply_eq_zero (i := i) hA
    (isConnection_slice h ht hA') (isSmooth_slice h ht hξ) (fun _ => hξ' _)
      ((congrArg _ ha).trans (sliceForm_covForm h ht hξ A))

/-- The forms which compare a closed form at two times. -/
theorem IsBasic.sweep [BoundarylessManifold I M] [T2Space M] [T2Space N]
    {Ω : SectionForm N (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)}
    (hΩ : G.IsBasic 𝒟 Ω) (h𝒟 : ∀ A ∈ 𝒟, ∀ u ∈ G.gaugeGroup, G.gaugeTransform u A ∈ 𝒟)
    (h : G.cylinder.IsIdentification F.toMetricBundle j)
    (hj : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y, (s + r * c, y) ∈ j.source) :
    F.IsBasic {A | ∀ r ∈ Icc (0 : ℝ) 1, sliceForm j (s + r * c) A ∈ 𝒟}
      (Ω.sweep j (tailForm n ℍ[ℝ]) s c) where
  apply_gaugeTransform {A u a} hA hA' hu ha := by
    refine linearIntegral_congr ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun r hr => ?_))
    have hr' := Ioc_subset_Icc_self hr
    have ht := hj r hr'
    set t := s + r * c
    have hAt := hA r hr'
    have h1 := isConnection_slice h ht hA'
    have hv := mem_gaugeGroup_slice h ht hu
    obtain ⟨ξ, hξ, hξ', h2⟩ := exists_velocity_gaugeTransform h ht hA' hu
    show (Ω (sliceForm j t (F.gaugeTransform u A))).curryLeft
        (c • velocity j t (F.gaugeTransform u A)) (fun i => sliceForm j t (conjForm u (a i))) =
      (Ω (sliceForm j t A)).curryLeft (c • velocity j t A) fun i => sliceForm j t (a i)
    have h3 := hΩ.apply_gaugeTransform (a := Matrix.vecCons (velocity j t A) fun i =>
      sliceForm j t (a i)) hAt h1 hv (Fin.cases (isConnection_velocity h ht hA') fun i =>
        isConnection_slice h ht (ha i))
    have h4 := hΩ.apply_eq_zero (i := 0) (a := Matrix.vecCons
      (G.covForm (G.gaugeTransform (fun y => u (j (t, y))) (sliceForm j t A)) ξ) fun i =>
        sliceForm j t (conjForm u (a i))) (h𝒟 _ hAt _ hv) (h1.gaugeTransform hv) hξ hξ' rfl
    have h5 : (fun i => conjForm (fun y => u (j (t, y))) (Matrix.vecCons (velocity j t A)
        (fun i => sliceForm j t (a i)) i)) = Matrix.vecCons (conjForm (fun y => u (j (t, y)))
          (velocity j t A)) fun i => sliceForm j t (conjForm u (a i)) :=
      funext (Fin.cases rfl fun _ => rfl)
    rw [h2, map_smul, map_smul, map_add, sliceForm_gaugeTransform h ht hu.1,
      AlternatingMap.smul_apply, AlternatingMap.smul_apply, AlternatingMap.add_apply]
    refine congrArg (c • ·) ?_
    refine (congrArg₂ (· + ·) ?_ h4).trans (add_zero _)
    rw [h5] at h3
    exact h3
  apply_eq_zero {A ξ a i} hA hA' hξ hξ' ha := by
    refine (linearIntegral_congr (g := 0) ((ae_restrict_iff' measurableSet_Ioc).2
      (.of_forall fun r hr => ?_))).trans (map_zero _)
    have hr' := Ioc_subset_Icc_self hr
    have ht := hj r hr'
    exact hΩ.apply_eq_zero (i := i.succ) (hA r hr') (isConnection_slice h ht hA')
      (isSmooth_slice h ht hξ) (fun _ => hξ' _)
        ((congrArg _ ha).trans (sliceForm_covForm h ht hξ A))

end

end FurtherProofs.InstantonKnot.QuaternionBundle
