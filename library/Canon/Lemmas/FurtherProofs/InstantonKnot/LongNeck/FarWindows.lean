/-
Windows of length one far from the cores of a four-manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.PieceEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral

/-!
# Windows far from the cores

A four-manifold with a long neck consists of two cores, of the necks and of other ends.  The necks
and the ends are covered by windows of length one.  The energy of a connection in a window is that
of its half.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.farWindows X W' W'' D`: the windows with distance at least
  `D` from the cores.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.lintegral_piece_eq`: the energy in a window, seen from a
  half.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.lintegral_piece_le`: the energy in all windows,
  seen from the halves.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'}

namespace LongNeck

section Definition

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T'' : MetricFrame I₂ R 4} {F'' : QuaternionBundle T''} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ}

/-- The windows of length one whose distance from the cores is at least `D`, on the necks and on the
other ends. -/
def farWindows (X : LongNeck T' s T'' s' T r)
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) (D : ℝ) : Set (Set M) :=
  {U | ∃ t, D ≤ t ∧ ((∃ k, t ≤ 2 * r - D ∧ U = X.left '' W'.piece (.inl k) (Ico t (t + 1))) ∨
    (∃ k, U = X.left '' W'.piece (.inr k) (Ico t (t + 1))) ∨
      ∃ k, U = X.right '' W''.piece (.inr k) (Ico t (t + 1)))}

/-- Windows further out. -/
theorem farWindows_anti (X : LongNeck T' s T'' s' T r)
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')) :
    Antitone (X.farWindows W' W'') := fun _ _ h _ ⟨t, ht, h1⟩ =>
  ⟨t, h.trans ht, h1.imp_left fun ⟨k, hk, h2⟩ => ⟨k, by linarith, h2⟩⟩

end Definition

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I M] [BoundarylessManifold I₁ L] [SigmaCompactSpace L]

/-- The energy in the direction of the time on the image of a piece of an end. -/
theorem lintegral_piece_eq {j : OpenPartialHomeomorph L M}
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) {A : M → FormSpace}
    (hA : F.IsConnection A) {B : L → FormSpace} {W : F'.Ends N ε} {k : κ} {t : ℝ} (ht : 0 < t)
    (hB : ∀ p : ℝ × (N k).Slice, ε k * p.1 ∈ Ico t (t + 1) → (W.endAt k).map p ∈ j.source ∧
      B =ᶠ[𝓝 ((W.endAt k).map p)] A ∘ j) :
    ∫⁻ x in j '' W.piece k (Ico t (t + 1)), F.endDensity (fun _ => 1) A x ∂T.volume =
      ∫⁻ x in W.piece k (Ico t (t + 1)), F'.endDensity W.time B x ∂T'.volume := by
  have hS (x : L) (hx : x ∈ W.piece k (Ico t (t + 1))) : x ∈ j.source ∧ B =ᶠ[𝓝 x] A ∘ j := by
    obtain ⟨p, hp, rfl⟩ := (Ends.mem_piece_iff fun s hs => ht.trans_le hs.1).1 hx
    exact hB p hp
  set f : M → ℝ := fun x => ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2
  have h0 (x : M) : 0 ≤ f x := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 := hj.toIsIdentification.eLpNorm_image (fun x hx => (hS x hx).1) f 1
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_one_eq_lintegral_enorm] at h1
  refine Eq.trans (lintegral_congr fun x => ?_) (h1.trans (setLIntegral_congr_fun
    ((W.endAt k).map.open_target.measurableSet.inter
      (W.isEndSystem.contMDiff.continuous.measurable measurableSet_Ico)) fun x hx => ?_))
  · rw [endDensity, if_pos one_pos, Real.enorm_of_nonneg (h0 x)]
  · rw [endDensity, if_pos (ht.trans_le hx.2.1), Function.comp_apply, Real.enorm_of_nonneg (h0 _)]
    refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ => ?_)
    rw [curvature_congr (hS x hx).2, curvature_comp hj (hS x hx).1 (hA.1.isDiffAt _)]

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] {T'' : MetricFrame I₂ R 4} {F'' : QuaternionBundle T''} {s : L → ℝ}
  {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- **The energy in the windows far from the cores**, seen from the halves. -/
theorem JoinsEnds.lintegral_piece_le (hX : X.JoinsEnds F W' W'') {A : M → FormSpace}
    (hA : F.IsConnection A) {B : L → FormSpace} {B' : R → FormSpace}
    (hB : X.HasHalves F' F'' A B B') (hr : 1 < r) {D : ℝ} (hD : 1 ≤ D) {e : ℝ≥0∞}
    (h : ∀ U ∈ X.farWindows W' W'' D, ∫⁻ x in U, F.endDensity (fun _ => 1) A x ∂T.volume ≤ e)
    {t : ℝ} (ht : D ≤ t) :
    (∀ k, t ≤ 2 * r - D →
      ∫⁻ x in W'.piece (.inl k) (Ico t (t + 1)), F'.endDensity W'.time B x ∂T'.volume ≤ e) ∧
    (∀ k, ∫⁻ x in W'.piece (.inr k) (Ico t (t + 1)), F'.endDensity W'.time B x ∂T'.volume ≤ e) ∧
      ∀ k, ∫⁻ x in W''.piece (.inr k) (Ico t (t + 1)),
        F''.endDensity W''.time B' x ∂T''.volume ≤ e := by
  have h0 : 0 < t := by linarith
  have h1 (x : L) (hx : s x ≤ 2 * r - 1) : x ∈ X.left.source ∧ B =ᶠ[𝓝 x] A ∘ X.left := by
    refine ⟨?_, hB.eventuallyEq_left x hx⟩
    rw [X.isNeckHalf_left.source_eq]
    exact hx.trans_lt (by linarith)
  have h2 (x : R) (hx : s' x ≤ 2 * r - 1) : x ∈ X.right.source ∧ B' =ᶠ[𝓝 x] A ∘ X.right := by
    refine ⟨?_, hB.eventuallyEq_right x hx⟩
    rw [X.isNeckHalf_right.source_eq]
    exact hx.trans_lt (by linarith)
  refine ⟨fun k hk => ?_, fun k => ?_, fun k => ?_⟩
  · rw [← lintegral_piece_eq (W := W') hX.isIdentification_left hA h0 fun p hp => h1 _ ?_]
    · exact h _ ⟨t, ht, .inl ⟨k, hk, rfl⟩⟩
    · have hp : 1 * p.1 ∈ Ico t (t + 1) := hp
      exact hX.isEndTime_left.apply_inl_le (by linarith) k (h0.trans_le hp.1) (by linarith [hp.2])
  · rw [← lintegral_piece_eq (W := W') hX.isIdentification_left hA h0 fun p hp => h1 _ ?_]
    · exact h _ ⟨t, ht, .inr (.inl ⟨k, rfl⟩)⟩
    · exact (hX.isEndTime_left.apply_inr k (h0.trans_le hp.1)).trans_le (by linarith)
  · rw [← lintegral_piece_eq (W := W'') hX.isIdentification_right hA h0 fun p hp => h2 _ ?_]
    · exact h _ ⟨t, ht, .inr (.inr ⟨k, rfl⟩)⟩
    · exact (hX.isEndTime_right.apply_inr k (h0.trans_le hp.1)).trans_le (by linarith)

end LongNeck

end FurtherProofs.InstantonKnot
