/-
Conjugates of one-forms by gauge transformations of a part of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LocalEquivalence

/-!
# Gauge transformations of a part of a manifold

A gauge transformation `u` of a part of a manifold acts on the one-forms over this part.  Near a
closed part of it the conjugate of a one-form extends to the manifold.

## Main results

* `QuaternionBundle.exists_isConnection_conjForm`: the extension.
* `QuaternionBundle.IsGaugeEquivalentOn.isGaugeEquivalent_of_liftForm`: constant connections on a
  cylinder which are gauge equivalent on a slice.
-/

open scoped ContDiff Quaternion Topology
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

section Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} {n : ℕ}
  {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} {x : M}

theorem norm_conjForm (h : ‖u x‖ = 1) : ‖conjForm u a x‖ = ‖a x‖ := by
  simp [conjForm, PiLp.norm_eq_of_L2, h]

variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M n}
  {F : QuaternionBundle T}

/-- Conjugates of smooth one-forms are smooth. -/
theorem isSmoothAt_conjForm (ha : F.forms.IsSmoothAt a x) (hu : F.IsSmoothAt u x) (h0 : u x ≠ 0) :
    F.forms.IsSmoothAt (conjForm u a) x := by
  have h1 := F.isParallelPairing_mul.forms.isSmoothAt (isSmoothAt_inv hu h0)
    (F.isParallelPairing_mul.flip.forms.isSmoothAt hu ha)
  refine (congrArg (F.forms.IsSmoothAt · x) (funext fun y => PiLp.ext fun i => ?_)).mp h1
  simp [conjForm, mul_assoc]

/-- **The conjugate of a one-form** by a section over an open set `O` agrees near a closed part of
it with a one-form on the manifold. -/
theorem exists_isConnection_conjForm [T2Space M] [SigmaCompactSpace M] {C O : Set M}
    (hC : IsClosed C) (hO : IsOpen O) (hCO : C ⊆ O) (hu : ∀ x ∈ O, F.IsSmoothAt u x ∧ ‖u x‖ = 1)
    (ha : F.IsConnection a) : ∃ b, F.IsConnection b ∧ (∀ x, ‖b x‖ ≤ ‖O.indicator a x‖) ∧
      ∀ x ∈ C, b =ᶠ[𝓝 x] conjForm u a := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨U, hU, hCU, hUO⟩ := normal_exists_closure_subset hC hO hCO
  obtain ⟨θ, hθ1, hθ0, hθ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) I hC
    (hCU.trans (interior_maximal subset_closure hU))
  refine ⟨fun x => θ x • conjForm u a x, ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩,
    fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ O
    · exact (isSmoothAt_conjForm (ha.1.isSmoothAt x) (hu x hx).1
        (norm_ne_zero_iff.1 (by simp [(hu x hx).2]))).smul θ.contMDiff.contMDiffAt
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hUO h)] with y hy
      rw [hθ0 _ hy, zero_smul, Pi.zero_apply]
  · rw [PiLp.smul_apply, Quaternion.re_smul]
    by_cases h0 : u x = 0
    · simp [conjForm, h0]
    · rw [show conjForm u a x i = (u x)⁻¹ * a x i * u x from rfl, PropertyP.re_mul_comm,
        mul_inv_cancel_left₀ h0, ha.2, smul_zero]
  · by_cases hx : x ∈ O
    · rw [indicator_of_mem hx, norm_smul, norm_conjForm (hu x hx).2, Real.norm_of_nonneg (hθ x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ x).2
    · simp [hθ0 x fun h => hx (hUO h)]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hθ1 x hx] with y hy
    rw [hy, one_smul]

end Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {s : Set (ℝ × N)}
  {B B' : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **Constant connections on a cylinder** which are gauge equivalent on a slice. -/
theorem IsGaugeEquivalentOn.isGaugeEquivalent_of_liftForm
    (h : F.cylinder.IsGaugeEquivalentOn s (fun q => liftForm (B q.2)) fun q => liftForm (B' q.2))
    {t : ℝ} (ht : ∀ y, (t, y) ∈ s) : F.IsGaugeEquivalent B B' := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨fun y => u (t, y), ⟨MetricBundle.isSmooth_slice_of_isSmoothAt fun y => (hu _ (ht y)).1,
    fun y => (hu _ (ht y)).2⟩, funext fun y => PiLp.ext fun i => ?_⟩
  refine Eq.trans ?_ (congrArg (fun a : FormSpace => a i.succ) (h _ (ht y)))
  exact congrArg (fun q => _ + (u (t, y))⁻¹ * q)
    (MetricBundle.cylinder_deriv_succ (hu _ (ht y)).1.isDiffAt i).symm

end FurtherProofs.InstantonKnot.QuaternionBundle
