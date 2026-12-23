/-
Connections of a bundle of quaternion algebras, and their forms in the gauges.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceTwist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.LocalGauge

/-!
# Connections

A connection is given by its difference from the reference connection, a smooth one-form with values
in the imaginary part of a bundle of quaternion algebras.  In a gauge it is a one-form with
imaginary values on the domain of the gauge, and each such form comes from a connection there.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnection`: the connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.ofLocalForm`: the connection with a given form in
  a gauge.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isConnection_iff`: connections in the gauges.
* `FurtherProofs.InstantonKnot.QuaternionBundle.localForm_ofLocalForm`: forms in a gauge come from
  connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsConnection.gaugeTransform`: transforms of
  connections are connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]} {k : T.Index}

variable (F) in
/-- The one-form `A` is the difference of a connection from the reference connection. -/
def IsConnection (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  F.forms.IsSmooth A ∧ ∀ x i, (A x i).re = 0

theorem isConnection_zero : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩

namespace IsConnection

variable {B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A)
include hA

/-- Products of one-forms with functions. -/
theorem smul {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) : F.IsConnection fun x => φ x • A x :=
  ⟨hA.1.smul hφ, fun x i => by simp [hA.2 x i]⟩

theorem const_smul (c : ℝ) : F.IsConnection (c • A) := hA.smul contMDiff_const

theorem neg : F.IsConnection (-A) := ⟨hA.1.neg, fun x i => by simp [hA.2 x i]⟩

theorem add (hB : F.IsConnection B) : F.IsConnection (A + B) :=
  ⟨hA.1.add hB.1, fun x i => by simp [hA.2 x i, hB.2 x i]⟩

theorem sub (hB : F.IsConnection B) : F.IsConnection (A - B) :=
  ⟨hA.1.sub hB.1, fun x i => by simp [hA.2 x i, hB.2 x i]⟩

end IsConnection

/-- The form of a connection in a gauge and its difference from the reference connection. -/
theorem localForm_eq (i : Fin n) (x : T.piece k) : F.localForm k A i x =
    F.forms.read k A x i + ∑ j, T.turn k x i j • F.potential k j x := by
  rw [localForm, MetricBundle.read, MetricBundle.forms_turn_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_add, add_comm]

/-- **Smooth connections in a gauge.** -/
theorem isSmoothAt_forms_iff {x : T.piece k} : F.forms.IsSmoothAt A x ↔
    ∀ i, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (F.localForm k A i) x := by
  have h1 (i : Fin n) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun y : T.piece k => ∑ j, T.turn k y i j • F.potential k j y) x :=
    contMDiffAt_subtype_iff.2
      ((F.contMDiffOn_potential k i).contMDiffAt ((T.isOpen_source k).mem_nhds x.2))
  have h2 : F.forms.IsSmoothAt A x ↔
      ∀ i, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => F.forms.read k A y i) (x : M) := by
    rw [MetricBundle.isSmoothAt_iff x.2]
    refine ⟨fun h i => ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) i :
      (PiLp 2 fun _ : Fin n => ℍ[ℝ]) →L[ℝ] ℍ[ℝ]).contMDiff.contMDiffAt.comp _ h), fun h => ?_⟩
    exact (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp _ (contMDiffAt_pi_space.2 h)
  rw [h2]
  refine forall_congr' fun i => ?_
  rw [← contMDiffAt_subtype_iff, show F.localForm k A i = _ from funext (localForm_eq i)]
  refine ⟨fun h => h.add (h1 i), fun h => ?_⟩
  refine (h.sub (h1 i)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp

omit [CompleteSpace E] in
/-- The gauges preserve forms with imaginary values. -/
theorem forall_re_localForm_iff {x : T.piece k} :
    (∀ i, (F.localForm k A i x).re = 0) ↔ ∀ i, (A x i).re = 0 := by
  have h1 (i : Fin n) : (F.localForm k A i x).re = ∑ j, T.turn k x i j • (A x j).re := by
    have h (s : Finset (Fin n)) (f : Fin n → ℍ[ℝ]) : (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Quaternion.re_add, ih, Finset.sum_cons]
    simp [localForm, h]
  simp only [h1]
  refine ⟨fun h i => ?_, fun h i => by simp [h]⟩
  have h2 := sum_smul_sum_smul (T.turn k x).transpose (T.turn k x) (fun j => (A x j).re) i
  simp only [h, smul_zero, Finset.sum_const_zero] at h2
  simpa [T.transpose_mul_turn, Matrix.one_apply] using h2.symm

/-- **Connections in the gauges.** -/
theorem isConnection_iff : F.IsConnection A ↔
    ∀ k, PropertyP.IsConnection I (1 : TrivialGroup (T.piece k) → ℍ[ℝ]) (F.localForm k A) := by
  refine ⟨fun h k i => ⟨fun x => isSmoothAt_forms_iff.1 (h.1.isSmoothAt x) i,
    fun x => forall_re_localForm_iff.2 (h.2 x) i, isTwisted_trivialGroup _⟩, fun h =>
      ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x => ?_⟩⟩
  · exact isSmoothAt_forms_iff (x := ⟨x, T.mem_source_index x⟩) |>.2 fun i => (h _ i).1 _
  · exact forall_re_localForm_iff (x := ⟨x, T.mem_source_index x⟩) |>.1 fun i => (h _ i).2.1 _

open Classical in
variable (F k) in
/-- The connection with the form `B` in a gauge, on the domain of the gauge. -/
def ofLocalForm (B : Fin n → T.piece k → ℍ[ℝ]) (x : M) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  if hx : x ∈ T.piece k then (F.forms.turn k x).symm
    (WithLp.toLp 2 fun i => B i ⟨x, hx⟩ - ∑ j, T.turn k x i j • F.potential k j x)
  else 0

/-- **Forms in a gauge come from connections.** -/
theorem localForm_ofLocalForm (B : Fin n → T.piece k → ℍ[ℝ]) :
    F.localForm k (F.ofLocalForm k B) = B := by
  funext i x
  rw [localForm_eq, MetricBundle.read, ofLocalForm, dif_pos x.2,
    LinearIsometryEquiv.apply_symm_apply]
  exact sub_add_cancel _ _

/-- A connection is determined by its form in a gauge. -/
theorem ofLocalForm_localForm (x : T.piece k) : F.ofLocalForm k (F.localForm k A) x = A x := by
  rw [ofLocalForm, dif_pos x.2, LinearIsometryEquiv.symm_apply_eq]
  ext i : 1
  exact (congrArg (· - _) (localForm_eq i x)).trans (add_sub_cancel_right _ _)

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]

/-- The transform of a connection by a gauge transformation near a point. -/
theorem IsConnection.isSmoothAt_gaugeTransform (hA : F.IsConnection A) {x : M}
    (hu : ∀ᶠ y in 𝓝 x, F.IsSmoothAt u y ∧ ‖u y‖ = 1) :
    F.forms.IsSmoothAt (F.gaugeTransform u A) x ∧ ∀ i, (F.gaugeTransform u A x i).re = 0 := by
  obtain ⟨O, hOu, hO, hx⟩ := mem_nhds_iff.1 hu
  set k := T.index x
  set y : T.piece k := ⟨x, T.mem_source_index x⟩
  set v : T.piece k → ℍ[ℝ] := fun z => F.read k u z with hv
  have hvO (z : T.piece k) (hz : (z : M) ∈ O) :
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v z ∧ ‖v z‖ = 1 := by
    refine ⟨contMDiffAt_subtype_iff.2 ((MetricBundle.isSmoothAt_iff z.2).1 (hOu hz).1), ?_⟩
    rw [hv]
    exact ((F.turn k z).norm_map _).trans (hOu hz).2
  obtain ⟨w, hw, hw1, hwv⟩ := PropertyP.exists_contMDiff_eventuallyEq (x := y)
    (hO.preimage continuous_subtype_val) (fun z hz => (hvO z hz).1.contMDiffWithinAt)
    (fun z hz => (hvO z hz).2) hx
  have h1 := (isConnection_iff.1 hA k).gaugeTransform (isTwist_trivialGroup _)
    (T.isLocalFrameOn_gaugeFrame k) (u := w) ⟨hw, hw1, fun g z => by simp [smul_trivialGroup]⟩
  have h2 : ∀ᶠ z in 𝓝 y, ∀ i, F.localForm k (F.gaugeTransform u A) i z =
      PropertyP.gaugeTransform (T.gaugeFrame k) w (F.localForm k A) i z := by
    filter_upwards [hwv.eventuallyEq_nhds, (hO.preimage continuous_subtype_val).mem_nhds hx]
      with z hz hzO i
    rw [PropertyP.gaugeTransform_congr hz, localForm_gaugeTransform (hOu hzO).1.isDiffAt
      (norm_ne_zero_iff.1 (by simp [(hOu hzO).2]))]
  refine ⟨(isSmoothAt_forms_iff (x := y)).2 fun i => ?_,
    (forall_re_localForm_iff (F := F) (x := y)).1 fun i => ?_⟩
  · exact ((h1 i).1 y).congr_of_eventuallyEq (h2.mono fun z hz => hz i)
  · rw [h2.self_of_nhds i]
    exact (h1 i).2.1 y

/-- **The transform of a connection by a gauge transformation is a connection.** -/
theorem IsConnection.gaugeTransform (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) :
    F.IsConnection (F.gaugeTransform u A) := by
  have h (x : M) := hA.isSmoothAt_gaugeTransform (x := x) (u := u)
    (Eventually.of_forall fun y => ⟨hu.1.isSmoothAt y, hu.2 y⟩)
  exact ⟨MetricBundle.isSmooth_iff.2 fun x => (h x).1, fun x => (h x).2⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
