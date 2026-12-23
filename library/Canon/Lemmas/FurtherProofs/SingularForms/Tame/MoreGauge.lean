/-
Further orthonormal frames over parts of the complement of a link as gauges.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OtherGauges
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Reading
import Canon.Lemmas.FurtherProofs.SingularForms.PathReading

/-!
# More gauges

A manifold over the complement of a link has an orthonormal frame there, but its derivatives need
not have bounds.  Countably many other smooth orthonormal frames over open parts may be added as
gauges.

## Main result

* `FurtherProofs.InstantonKnot.IsReading.exists_gauges`.
-/

open scoped Manifold ContDiff Quaternion Matrix
open SingularInstanton Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3} {V U : Set ℍ[ℝ]} {G R S : Gram}
  {A₀ : Form} {F : QuaternionBundle T} {p : N → ℍ[ℝ]}

namespace IsReading

/-- The points over the complement form an open set. -/
theorem isOpen_preimage (h : IsReading V G A₀ R F p) : IsOpen (p ⁻¹' V) := by
  have h1 : p ⁻¹' V = p ⁻¹' {x | ‖x‖⁻¹ • x ∈ V} := by
    ext x
    simp [h.norm_eq_one]
  rw [h1]
  exact h.isOpen.preimage h.contMDiff.continuous

end IsReading

/-- Two matrices which make a symmetric one the unit matrix differ by a rotation. -/
private theorem mul_inv_mem {A B P : Matrix (Fin 3) (Fin 3) ℝ} (hA : A * P * Aᵀ = 1)
    (hA0 : 0 < A.det) (hB : B * P * Bᵀ = 1) (hB0 : 0 < B.det) :
    B * A⁻¹ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hu : IsUnit A.det := hA0.ne'.isUnit
  have h1 : P = A⁻¹ * (A⁻¹)ᵀ := by
    have h2 := congrArg (fun M => A⁻¹ * M * (A⁻¹)ᵀ) hA
    simpa [← mul_assoc, Matrix.nonsing_inv_mul _ hu, mul_assoc _ Aᵀ,
      ← Matrix.transpose_mul] using h2
  have h2 : B * A⁻¹ * (B * A⁻¹)ᵀ = 1 := by
    rw [Matrix.transpose_mul, ← mul_assoc, mul_assoc B, ← h1, hB]
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h2, ?_⟩
  have h3 := congrArg Matrix.det h2
  have h4 : 0 < (B * A⁻¹).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    positivity
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
  nlinarith

namespace IsReading

/-- Smooth functions over an open part of the complement. -/
private theorem contMDiffAt_comp_inter (h : IsReading V G A₀ R F p) (hU : IsOpen U) {f : ℍ[ℝ] → ℝ}
    (hf : SmoothOn f (V ∩ U)) {x : N} (hx : p x ∈ V ∩ U) : ContMDiffAt I 𝓘(ℝ) ∞ (f ∘ p) x := by
  have h1 : f ∘ p = (fun x => f (‖x‖⁻¹ • x)) ∘ p := funext fun z => by simp [h.norm_eq_one z]
  have h2 : ‖p x‖⁻¹ • p x = p x := by rw [h.norm_eq_one, inv_one, one_smul]
  have h3 : ContinuousAt (fun x : ℍ[ℝ] => ‖x‖⁻¹ • x) (p x) :=
    (continuousAt_id.norm.inv₀ (by simp [h.norm_eq_one])).smul continuousAt_id
  have h4 : ‖p x‖⁻¹ • p x ∈ V ∩ U := by rwa [h2]
  rw [h1]
  exact ContDiffAt.comp_contMDiffAt ((hf (p x) h4).contDiffAt (Filter.inter_mem
    (h.isOpen.mem_nhds h4.1) (h3.preimage_mem_nhds (hU.mem_nhds h4.2)))) h.contMDiff.contMDiffAt

/-- The frame over the complement is that of a gauge. -/
private theorem exists_gauge_eq (h : IsReading V G A₀ R F p) {x : N} (hx : p x ∈ V) :
    ∃ k, x ∈ T.source k ∧ ∀ y ∈ T.source k, ∀ j, T.gauge k j y = T.frame j y := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hx
  exact ⟨k, hk, fun y hy j => by simp [MetricFrame.gauge, (h1 y hy).2.1, Matrix.one_apply]⟩

private theorem exists_basis (h : IsReading V G A₀ R F p) {x : N} (hx : p x ∈ V) :
    ∃ b : Basis (Fin 3) ℝ (TangentSpace I x), ∀ j, b j = T.frame j x := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge_eq hx
  exact ⟨(T.isLocalFrameOn_gauge k).toBasisAt hk, fun j =>
    ((T.isLocalFrameOn_gauge k).toBasisAt_coe hk j).trans (h1 x hk j)⟩

/-- The other frame is smooth. -/
private theorem isLocalFrameOn_frame (h : IsReading V G A₀ R F p) (hU : IsOpen U)
    (hS : ∀ i a, SmoothOn (fun x => S x i a) (V ∩ U))
    (hSR : ∀ x, p x ∈ V ∩ U → S (p x) * (R (p x))⁻¹ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    IsLocalFrameOn I E ∞ (fun i x => ∑ j, (S (p x) * (R (p x))⁻¹) i j • T.frame j x)
      (p ⁻¹' (V ∩ U)) := by
  have h1 {x : N} (hx : p x ∈ V ∩ U) :
      LinearIndependent ℝ (fun i => ∑ j, (S (p x) * (R (p x))⁻¹) i j • T.frame j x) ∧
        Submodule.span ℝ (range fun i => ∑ j, (S (p x) * (R (p x))⁻¹) i j • T.frame j x) = ⊤ := by
    obtain ⟨b, hb⟩ := h.exists_basis hx.1
    refine b.is_basis_iff_det.2 ?_
    have h2 := Basis.det_sum_smul b (S (p x) * (R (p x))⁻¹)
    simp only [hb] at h2
    rw [h2, (Matrix.mem_specialOrthogonalGroup_iff.1 (hSR x hx)).2]
    exact isUnit_one
  refine ⟨fun {x} hx => (h1 hx).1, fun {x} hx => (h1 hx).2.ge, fun i x hx => ?_⟩
  obtain ⟨k, hk, h2⟩ := h.exists_gauge_eq hx.1
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.sum_section fun j _ =>
    ContMDiffAt.smul_section ?_ ?_)
  · simp only [Matrix.mul_apply]
    exact contMDiffAt_finsetSum fun a _ => (h.contMDiffAt_comp_inter hU (hS i a) hx).mul
      (h.contMDiffAt_comp (h.smoothOn_inv a j) hx.1)
  · refine ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk
      j).congr_of_eventuallyEq ?_
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy
    rw [h2 y hy]

variable [CompleteSpace E] {κ : Type} [Countable κ] {U : κ → Set ℍ[ℝ]} {S : κ → Gram}

/-- **More gauges.**  Smooth orthonormal frames over open parts of the complement, given by the
matrices `S k`, are gauges of the same manifold with the same bundle. -/
theorem exists_gauges (h : IsReading V G A₀ R F p) (hU : ∀ k, IsOpen (U k))
    (hS : ∀ k i a, SmoothOn (fun x => S k x i a) (V ∩ U k))
    (hSG : ∀ k x, p x ∈ V ∩ U k → S k (p x) * G (p x) * (S k (p x))ᵀ = 1)
    (hS0 : ∀ k x, p x ∈ V ∩ U k → 0 < (S k (p x)).det) :
    ∃ (T₁ : MetricFrame I N 3) (F₁ : QuaternionBundle T₁) (e : κ → T₁.Index), T₁.frame = T.frame ∧
      F.IsIdentification F₁.toMetricBundle (.refl N) ∧ ∀ k, T₁.source (e k) = p ⁻¹' (V ∩ U k) ∧
        ∀ x, p x ∈ V ∩ U k → (∀ i, mfderiv I 𝓘(ℝ, ℍ[ℝ]) p x (T₁.gauge (e k) i x) =
          ∑ a, S k (p x) i a • (p x * imUnit a)) ∧ (∀ v, F₁.turn (e k) x v = v) ∧
            ∀ i v, F₁.gaugeForm (e k) i x v = ⁅∑ a, S k (p x) i a • A₀ a (p x), v⁆ := by
  have hSR (k x) (hx : p x ∈ V ∩ U k) : S k (p x) * (R (p x))⁻¹ ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    mul_inv_mem (h.mul_mul_transpose hx.1) (h.det_pos hx.1) (hSG k x hx) (hS0 k x hx)
  let source : T.Index ⊕ κ → Set N := Sum.elim T.source fun k => p ⁻¹' (V ∩ U k)
  let frame : T.Index ⊕ κ → Fin 3 → (x : N) → TangentSpace I x :=
    Sum.elim T.gauge fun k i x => ∑ j, (S k (p x) * (R (p x))⁻¹) i j • T.frame j x
  have hQ (c) {x} (hx : x ∈ source c) : ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∀ i, frame c i x = ∑ j, Q i j • T.frame j x := by
    rcases c with k | k
    exacts [⟨T.turn k x, T.turn_mem k x, fun i => rfl⟩, ⟨_, hSR k x hx, fun i => rfl⟩]
  let C : FrameCover I N 3 :=
    { Index := T.Index ⊕ κ
      countable_index := by
        have := T.countable_index
        infer_instance
      source := source
      isOpen_source := by
        rintro (k | k)
        exacts [T.isOpen_source k,
          h.isOpen_preimage.inter ((hU k).preimage h.contMDiff.continuous)]
      exists_mem_source := fun x => (T.exists_mem_source x).elim fun k hk => ⟨.inl k, hk⟩
      frame := frame
      isLocalFrameOn := by
        rintro (k | k)
        exacts [T.isLocalFrameOn_gauge k, h.isLocalFrameOn_frame (hU k) (hS k) (hSR k)]
      exists_turn := fun k l x hk hl => by
        obtain ⟨Q, hQ1, hQ2⟩ := hQ k hk
        obtain ⟨P, hP1, hP2⟩ := hQ l hl
        refine ⟨Q * Pᵀ, mul_mem hQ1 (transpose_mem hP1), fun i => ?_⟩
        rw [sum_mul_smul, hQ2]
        refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
        simp only [hP2]
        rw [← sum_mul_smul, transpose_mul_of_mem hP1]
        simp [Matrix.one_apply] }
  have hC : C.toMetricFrame.IsIsometry T (.refl N) :=
    { contMDiffOn := contMDiffOn_id
      contMDiffOn_symm := contMDiffOn_id
      exists_turn := fun x _ => by
        obtain ⟨Q, hQ1, hQ2⟩ := hQ (C.first x) (C.mem_source_first x)
        exact ⟨Q, hQ1, fun i => (congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x =>
          L (frame (C.first x) i x)) mfderiv_id).trans (hQ2 i)⟩ }
  let T₁ := MetricFrame.withGauges hC
  have hT : T₁.frame = T.frame := rfl
  let τ : T₁.Index → N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := Sum.elim F.turn fun _ _ => .refl ℝ ℍ[ℝ]
  have hτ : F.IsGauge T₁ τ := by
    rintro (k | k) x hx q
    · exact (MetricBundle.isSmoothAt_iff (T := T) (k := k) hx).2
        ((contMDiffAt_const (c := q)).congr_of_eventuallyEq
          (.of_forall fun _ => (F.turn k _).apply_symm_apply q))
    · exact h.isSmoothAt_comp (g := fun _ => q) contDiffOn_const hx.1
  have hτ1 (k x q q') : τ k x (q * q') = τ k x q * τ k x q' := by
    rcases k with k | k
    exacts [F.turn_mul k x q q', rfl]
  let F₁ : QuaternionBundle T₁ := QuaternionBundle.withGauges hτ hT hτ1
  have hg (k x) (hx : p x ∈ V ∩ U k) (i) : T₁.gauge (.inr k) i x =
      ∑ j, (S k (p x) * (R (p x))⁻¹) i j • T.frame j x := MetricFrame.gauge_withGauges hC hx i
  have hR {k x} (hx : p x ∈ V) : S k (p x) * (R (p x))⁻¹ * R (p x) = S k (p x) :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (h.det_pos hx).ne'.isUnit
  refine ⟨T₁, F₁, Sum.inr, hT, MetricBundle.isIdentification_of_forall
    (MetricFrame.isIdentification_refl_iff.2 hT.symm) fun φ x _ hφ => ?_, fun k => ⟨rfl, fun x hx =>
      ⟨fun i => ?_, fun v => ?_, fun i v => ?_⟩⟩⟩
  · have h1 := (MetricBundle.isSmoothAt_withGauges hτ hT).1 hφ
    exact ⟨h1, fun i => (MetricBundle.deriv_withGauges hτ hT h1.isDiffAt i).symm⟩
  · have h1 := (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p x) (hg k x hx i)).trans (map_sum _ _ _)
    simp only [map_smul, h.mfderiv_frame _ hx.1] at h1
    refine h1.trans ((sum_mul_smul _ (R (p x)) (fun a => p x * imUnit a) i).symm.trans ?_)
    rw [hR hx.1]
  · exact congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => L v)
      (MetricBundle.turn_withGauges hτ hT (k := Sum.inr k) hx)
  · have h1 (j) : T₁.turn (.inr k) x i j = (S k (p x) * (R (p x))⁻¹) i j := by
      obtain ⟨b, hb⟩ := h.exists_basis hx.1
      have h2 := hg k x hx i
      simp only [← hb] at h2
      have h3 := congrArg (fun w => b.repr w j) h2
      have h4 : T₁.gauge (.inr k) i x = ∑ j, T₁.turn (.inr k) x i j • b j := by
        simp only [hb]
        rfl
      rw [h4] at h3
      simpa [Finsupp.single_apply] using h3
    have h2 (j) : F₁.form (.inr k) j x v = ∑ a, R (p x) j a • ⁅A₀ a (p x), v⁆ := by
      refine (MetricBundle.form_withGauges hτ hT (k := Sum.inr k) hx j v).trans
        ((h.deriv_comp (g := fun _ => v) contDiffOn_const hx.1 j).trans ?_)
      simp [covDeriv, SingularInstanton.frameDeriv]
    refine (MetricBundle.gaugeForm_apply (F := F₁.toMetricBundle) (Sum.inr k) i x v).trans
      ((Finset.sum_congr rfl fun j _ => congrArg₂ (· • ·) (h1 j) (h2 j)).trans ?_)
    rw [← sum_mul_smul, hR hx.1]
    simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      smul_sub, Finset.sum_sub_distrib]

end IsReading

end FurtherProofs.InstantonKnot
