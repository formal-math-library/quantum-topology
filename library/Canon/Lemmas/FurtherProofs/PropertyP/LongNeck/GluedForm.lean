/-
Connections with the same limit on the halves of a manifold with a long neck, glued together.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Approximate
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Carry
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Glue

/-!
# Glued connections

Let a connection on each half of a manifold with a long neck tend to the same connection on the
neck.  If both are replaced by this limit in the middle of the neck, then they glue to a connection
on the manifold.

## Main definitions

* `FurtherProofs.PropertyP.gluedForm i k s s' σ r x a y b`: the connection which is `a` on the
  left half and `b` on the right half, and their limits `x` and `y` in the middle of the neck.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.isConnection_gluedForm`: it is a connection.
* `FurtherProofs.PropertyP.IsLongNeck.integrable_energyDensity`: the energy of connections which
  are given at the ends.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R] {q : G → ℍ[ℝ]}
  {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph R M} {s : L → ℝ} {s' : R → ℝ}
  {σ : M → ℝ} {r T : ℝ} {x a : Fin 4 → L → ℍ[ℝ]} {y b : Fin 4 → R → ℍ[ℝ]}

/-- The connection which is `a` on the left half and `b` on the right half, and which is `x` and `y`
in the neck from the time `r + 1` on. -/
def gluedForm (i : OpenPartialHomeomorph L M) (k : OpenPartialHomeomorph R M) (s : L → ℝ)
    (s' : R → ℝ) (σ : M → ℝ) (r : ℝ) (x a : Fin 4 → L → ℍ[ℝ]) (y b : Fin 4 → R → ℍ[ℝ])
    (l : Fin 4) : M → ℍ[ℝ] :=
  neckGlue i k σ (truncate s r x a l) (truncate s' r y b l)

/-- Bounds on both halves. -/
theorem norm_gluedForm_le {K : ℝ} (ha : ∀ l z, ‖truncate s r x a l z‖ ≤ K)
    (hb : ∀ l z, ‖truncate s' r y b l z‖ ≤ K) (l : Fin 4) (z : M) :
    ‖gluedForm i k s s' σ r x a y b l z‖ ≤ K := by
  rw [gluedForm, neckGlue]
  split_ifs
  exacts [ha l _, hb l _]

namespace IsLongNeck

variable {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {e'' : Fin 4 → (x : R) → TangentSpace I x} (h : IsLongNeck G e' e'' e i k s s' σ T)
include h

/-- The times on the halves at a point of the neck. -/
theorem times_eq {z : M} (hz : |σ z| < T) :
    s (i.symm z) = σ z + T ∧ s' (k.symm z) = T - σ z := by
  have h1 := abs_lt.1 hz
  have h2 : z ∈ i.target := h.left.target_eq ▸ h1.2
  have h3 : z ∈ k.target := h.right.target_eq ▸ (show -σ z < T by linarith)
  have h4 := i.map_target h2
  have h5 := k.map_target h3
  rw [h.left.source_eq] at h4
  rw [h.right.source_eq] at h5
  have h6 := h.left.apply_eq _ h4
  have h7 := h.right.apply_eq _ h5
  rw [i.right_inv h2] at h6
  rw [k.right_inv h3] at h7
  constructor <;> linarith

variable (hr : 0 ≤ r) (hrT : 2 * (r + 1) ≤ T)
  (hxy : ∀ l z, |σ z| + 1 ≤ T → x l (i.symm z) = y l (k.symm z))
include hr hrT hxy

private theorem agreeOnNeck (l : Fin 4) :
    AgreeOnNeck i k σ (truncate s r x a l) (truncate s' r y b l) := fun z hz => by
  obtain ⟨h1, h2⟩ := h.times_eq (z := z) (by linarith)
  have h3 := abs_lt.1 hz
  rw [truncate_eq_right x a (by linarith), truncate_eq_right y b (by linarith)]
  exact hxy l z (by linarith)

/-- The glued connection on the left half. -/
theorem gluedForm_left {z : L} (hz : s z < 3 / 2 * T) (l : Fin 4) :
    gluedForm i k s s' σ r x a y b l (i z) = truncate s r x a l z := by
  rcases lt_or_ge (s z) (T + 1) with h1 | h1
  · exact h.neckGlue_apply_left (by linarith) (agreeOnNeck h hr hrT hxy l) h1
  have h2 : s z < 2 * T := by linarith
  have h3 : z ∈ i.source := h.left.source_eq ▸ h2
  have h4 := h.left.apply_eq z h2
  have h5 : |σ (i z)| = s z - T := by rw [h4, abs_of_nonneg (by linarith)]
  obtain ⟨-, h6⟩ := h.times_eq (z := i z) (by linarith)
  rw [gluedForm, neckGlue, if_neg (by linarith), truncate_eq_right y b (by linarith),
    ← hxy l _ (by linarith), i.left_inv h3, truncate_eq_right x a (by linarith)]

/-- The glued connection on the right half. -/
theorem gluedForm_right {z : R} (hz : s' z < 3 / 2 * T) (l : Fin 4) :
    gluedForm i k s s' σ r x a y b l (k z) = truncate s' r y b l z := by
  rcases lt_or_ge (s' z) (T + 1) with h1 | h1
  · exact h.neckGlue_apply_right (by linarith) (agreeOnNeck h hr hrT hxy l) h1
  have h2 : s' z < 2 * T := by linarith
  have h3 : z ∈ k.source := h.right.source_eq ▸ h2
  have h4 := h.right.apply_eq z h2
  have h5 : |σ (k z)| = s' z - T := by rw [← abs_neg, h4, abs_of_nonneg (by linarith)]
  obtain ⟨h6, -⟩ := h.times_eq (z := k z) (by linarith)
  rw [gluedForm, neckGlue, if_pos (by linarith), truncate_eq_right x a (by linarith),
    hxy l _ (by linarith), k.left_inv h3, truncate_eq_right y b (by linarith)]

/-- **Glued connections.** -/
theorem isConnection_gluedForm (hx : IsConnection I q x) (ha : IsConnection I q a)
    (hy : IsConnection I q y) (hb : IsConnection I q b) :
    IsConnection I q (gluedForm i k s s' σ r x a y b) :=
  h.isConnection_neckGlue (by linarith) (agreeOnNeck h hr hrT hxy)
    (isConnection_truncate h.time_left hx ha r) (isConnection_truncate h.time_right hy hb r)

end IsLongNeck

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ L] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I L] [SigmaCompactSpace L]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {e' : Fin 4 → (x : L) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}
  {A : Fin 4 → M → ℍ[ℝ]}

/-- The energy before the neck. -/
theorem IsNeckHalf.integrableOn_energyDensity (h : IsNeckHalf G e' e i s σ T) (hT : 0 < T)
    (hs : Continuous s) (hσ : Measurable σ) (hA : IsConnection I q A)
    (ha : Integrable (energyDensity he' a) (frameVolume e'))
    (hAa : ∀ z, s z < 0 → ∀ l, A l (i z) = a l z) :
    IntegrableOn (energyDensity he A) {z | σ z < -T} (frameVolume e) := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨h1, h2⟩ := h.map_restrict (e := e) (e' := e') hσ (K := Iio 0) measurableSet_Iio
    (Iio_subset_Iio (by linarith))
  have h3 : {z | σ z + T ∈ Iio 0} = {z | σ z < -T} := by
    ext z
    show σ z + T < 0 ↔ σ z < -T
    constructor <;> intro hz <;> linarith
  have hO : IsOpen {z | s z < 0} := isOpen_lt hs continuous_const
  rw [IntegrableOn, ← h3, ← h2, integrable_map_measure
    hA.continuous_energyDensity.aestronglyMeasurable h1]
  refine ha.integrableOn.congr_fun (fun z hz => ?_) (hO.measurableSet)
  simp only [Function.comp_apply, energyDensity, curvature_eq_of_identification (he := he)
    (he' := he') h.identification hO (fun z (hz : s z < 0) => by
      rw [h.source_eq]
      exact hz.trans (by linarith)) (fun l => (hA l).1) hAa hz]

variable [IsManifold I ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I R]
  [SigmaCompactSpace R] {e'' : Fin 4 → (x : R) → TangentSpace I x}
  {he'' : IsLocalFrameOn I E ∞ e'' univ}

/-- **The energy of a connection** which is given before and after the neck, is finite. -/
theorem IsLongNeck.integrable_energyDensity [T2Space M]
    (h : IsLongNeck G e' e'' e i k s s' σ T) (hT : 0 < T) (hc : IsCompact {z | |σ z| ≤ T})
    (hA : IsConnection I q A) (ha : Integrable (energyDensity he' a) (frameVolume e'))
    (hb : Integrable (energyDensity he'' b) (frameVolume e''))
    (hAa : ∀ z, s z < 0 → ∀ l, A l (i z) = a l z) (hAb : ∀ z, s' z < 0 → ∀ l, A l (k z) = b l z) :
    Integrable (energyDensity he A) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hσ := h.time.contMDiff.continuous
  have h1 := h.left.integrableOn_energyDensity (he := he) hT h.time_left.contMDiff.continuous
    hσ.measurable hA ha hAa
  have h2 := h.right.integrableOn_energyDensity (he := he) hT h.time_right.contMDiff.continuous
    hσ.neg.measurable hA hb hAb
  have h3 : IntegrableOn (energyDensity he A) {z | |σ z| ≤ T} (frameVolume e) :=
    hA.continuous_energyDensity.continuousOn.integrableOn_compact hc
  rw [← integrableOn_univ]
  refine ((h1.union h2).union h3).mono_set fun z _ => ?_
  rcases le_or_gt |σ z| T with hz | hz
  · exact .inr hz
  · refine .inl ((lt_abs.1 hz).symm.imp (fun hz => ?_) fun hz => ?_)
    · show σ z < -T
      linarith
    · show -σ z < -T
      linarith

end FurtherProofs.PropertyP
