/-
Tangent vectors in the middle of long necks on which solutions have little energy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CalmPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.DualBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FarIntegral

/-!
# Tangent vectors in the middle of calm necks

Solutions on longer and longer necks which have little energy in all windows far from both cores are
nearly constant in the middle of the neck.  So the solutions of the linearised equation at them are
small there, with distances from the ends of the neck which do not depend on its length.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_eLpNorm_neck_le`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [T2Space L] [SigmaCompactSpace L] [BoundarylessManifold I₁ L]
  [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [T2Space R] [SigmaCompactSpace R] [MeasurableSpace R] [BorelSpace R]
  {P' : Perturbation F'} {P'' : Perturbation F''} [J.Boundaryless] [Finite η] [Finite κ]
  [∀ k, ConnectedSpace (K k).Slice] [∀ k, ConnectedSpace (N k).Slice]
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P : ∀ i, Perturbation (F i)}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **Tangent vectors are small in the middle of a calm neck.** -/
theorem IsStretching.exists_eLpNorm_neck_le
    (h : IsStretching l X W' W'' W (P'.family Λ') (P''.family Λ'')
      (fun i => (P i).family (Λ' × Λ'')) c' c'' c) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) {S : ∀ i, Set (M i → FormSpace)}
    (hS : ∀ i, ∀ A ∈ S i, (F i).IsConnection A)
    (hS' : W'.HasLimitsBefore l P' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'}) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ D : ℕ, ∀ᶠ i in l, ∀ A ∈ S i,
      ¬(X i).HasLoudWindow (F i) W' e d A → ∀ a, (F i).IsConnection a →
        (∀ x, (F i).deformation A a x + (P i).deriv A a x = 0) →
          ∀ k : η, eLpNorm a 2 ((T i).volume.restrict
            ((X i).left '' W'.piece (.inl k) (Icc D (2 * r i - D)))) ≤
              ENNReal.ofReal δ * eLpNorm a 2 (T i).volume := by
  have hc : ∀ k, ConnectedSpace (Sum.elim K N k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N k).Slice)
  obtain ⟨R₀, hP⟩ := h.isCylindrical_left.isAdapted
  obtain ⟨e, he, hv⟩ := Ends.exists_eLpNorm_middle_le (P := P') hP (Sum.rec hK hN) hc
  refine ⟨e / 2, ENNReal.half_pos he.ne', fun d δ hδ => ?_⟩
  obtain ⟨D, hD, hv⟩ := hv δ hδ
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * D + d + 1)
  refine ⟨q, ?_⟩
  filter_upwards [h.tendsto.eventually_ge_atTop (2 * D + d + 2)] with i hi A hA hAd a ha ha0 k
  have hX := h.joinsEnds i
  obtain ⟨B, B', hB⟩ := exists_hasHalves (X := X i) hX.isIdentification_left
    hX.isIdentification_right (hS i A hA)
  obtain ⟨b, b', hb⟩ := exists_hasHalves (X := X i) hX.isIdentification_left
    hX.isIdentification_right ha
  have hr := hX.isEndTime_left
  have hr2 : 1 < r i := by linarith [d.cast_nonneg (α := ℝ)]
  -- the part of the neck before its end
  have hs {S : Set ℝ} (hS : ∀ t ∈ S, t < 2 * r i) (x : L) (hx : x ∈ W'.piece (.inl k) S) :
      s x ≤ 2 * r i - 3 :=
    hr.le_of_mem_beforeOn (by linarith) (W'.piece_subset_beforeOn (fun _ => hS) hx)
  have hE (j : ℕ) (hj : d + 1 ≤ j) (hjr : j + d ≤ 2 * r i) :
      ∫⁻ x in W'.piece (.inl k) (Ico j (j + 1)), F'.endDensity W'.time B x ∂T'.volume ≤ e / 2 := by
    rw [← hB.lintegral_window hX.isIdentification_left hr (hS i A hA) hr2 (by omega) fun _ => by
      linarith [d.cast_nonneg (α := ℝ)]]
    exact not_lt.1 fun h => hAd ⟨.inl k, j, by omega, fun _ => hjr, h⟩
  have hn {S : Set ℝ} (hS : ∀ t ∈ S, t < 2 * r i) (hm : MeasurableSet S) :
      eLpNorm a 2 ((T i).volume.restrict ((X i).left '' W'.piece (.inl k) S)) =
        eLpNorm b 2 (T'.volume.restrict (W'.piece (.inl k) S)) := by
    rw [(X i).isNeckHalf_left.toIsIdentification.eLpNorm_image fun x hx => ?_]
    · exact eLpNorm_congr_ae (ae_restrict_of_forall_mem
        ((W'.endAt (.inl k)).map.open_target.measurableSet.inter
          (W'.isEndSystem.contMDiff.continuous.measurable hm)) fun x hx =>
            (hb.eventuallyEq_left x (by linarith [hs hS x hx])).eq_of_nhds.symm)
    · exact (X i).isNeckHalf_left.source_eq.ge (show s x < 2 * r i by linarith [hs hS x hx])
  have hd := d.cast_nonneg (α := ℝ)
  have h1 := hv B hB.isConnection_left (.inl k) (D + d + 1) (2 * r i - (d + 1)) (by linarith)
    (by linarith) (fun x hx => hS'.equation_eq_zero ⟨A, hA, B', hB⟩ x (W'.piece_subset_beforeOn
      (fun _ t ht => ht.2.trans (by linarith)) hx)) (fun t ht ht' => ?_) b hb.isConnection_left
        fun x hx => ?_
  · rw [← hn (fun t ht => by linarith [ht.2]) measurableSet_Icc,
      ← hn (fun t ht => by linarith [ht.2]) measurableSet_Icc] at h1
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono (image_mono fun x hx => ?_)
      le_rfl)).trans (h1.trans (mul_le_mul_right (eLpNorm_mono_measure _
        Measure.restrict_le_self) _))
    exact ⟨hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩
  · set j := ⌊t⌋₊
    have h1 := Nat.floor_le (show 0 ≤ t by linarith)
    have h2 := Nat.lt_floor_add_one t
    have h3 : d + 1 ≤ j := Nat.le_floor (by push_cast; linarith)
    refine (lintegral_mono_set fun x hx => ?_).trans ((lintegral_union_le _ _ _).trans
      ((add_le_add (hE j h3 (by linarith)) (hE (j + 1) (by omega)
        (by push_cast; linarith))).trans_eq (ENNReal.add_halves e)))
    push_cast
    rcases lt_or_ge (W'.time x) (j + 1) with h | h
    · exact .inl ⟨hx.1, h1.trans hx.2.1, h⟩
    · exact .inr ⟨hx.1, h, hx.2.2.trans (by linarith)⟩
  · have h2 : s x < 2 * r i - 1 := by
      linarith [hs (S := Ioo (D + d + 1) (2 * r i - (d + 1))) (fun t ht => by linarith [ht.2]) x hx]
    rw [← (h.isGluedProblem i).left.deformation_add_deriv_eq (hS i A hA) ha hB.isConnection_left
      hb.isConnection_left (S := 2 * r i - 1) (by linarith) (by linarith)
      (fun x hx => (hB.eventuallyEq_left x hx.le).eq_of_nhds)
      (fun x hx => (hb.eventuallyEq_left x hx.le).eq_of_nhds) h2]
    exact ha0 _

end FurtherProofs.InstantonKnot.LongNeck
