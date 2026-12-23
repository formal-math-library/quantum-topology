/-
Integrals over the solutions on long necks whose energy is far from the cores.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LoudWindows
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FarWindows
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FewSolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NearOrbits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Places

/-!
# Integrals over solutions with energy far from the cores

The solutions on longer and longer necks have much energy in few windows of length one only.  Let a
function on the space of solutions be exponentially small in the distance of these windows from both
cores.  Then its integral over the solutions with such a window far away is at most the tail of a
convergent series, which does not depend on the length of the neck.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.HasLoudWindow X F W' e d A`: on the left half the
  connection `A` has more energy than `e` in a window far from the cores.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.HasHalves.lintegral_window`: the energy in a window.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_lintegral_far_le`: the integral.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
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

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {A : M → FormSpace} {B B₁ : L → FormSpace} {B' B₁' : R → FormSpace}
  {σ : ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)} {e : ℝ≥0∞} {d : ℕ}

/-- On the left half there is a window of length one, whose distance from both cores is at least
`d`, in which the connection `A` has more energy than `e`. -/
def HasLoudWindow (X : LongNeck T' s T'' s' T r) (F : QuaternionBundle T)
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)) (e : ℝ≥0∞) (d : ℕ)
    (A : M → FormSpace) : Prop :=
  ∃ (k : η ⊕ κ) (j : ℕ), d ≤ j ∧ (k ∈ range Sum.inl → j + d ≤ 2 * r) ∧
    e < ∫⁻ x in X.left '' W'.piece k (Ico j (j + 1)), F.endDensity (fun _ => 1) A x ∂T.volume

/-- Less energy and smaller distances. -/
theorem HasLoudWindow.mono {e' : ℝ≥0∞} {d' : ℕ} (h : X.HasLoudWindow F W' e d A) (he : e' ≤ e)
    (hd : d' ≤ d) : X.HasLoudWindow F W' e' d' A :=
  let ⟨k, j, hj, hk, h⟩ := h
  ⟨k, j, hd.trans hj, fun h => (add_le_add_right (Nat.cast_le.2 hd) _).trans (hk h), he.trans_lt h⟩

variable [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace L]
  [BorelSpace L] [FiniteDimensional ℝ E₂]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- Quiet windows do not depend on the choice of the halves. -/
private theorem HasHalves.isQuietBefore [Finite η] [Finite κ]
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (h : X.HasHalves F' F'' A B B')
    (h₁ : X.HasHalves F' F'' A B₁ B₁') (hr : 3 < 2 * r) {Y : Finset ((η ⊕ κ) × ℕ)}
    (hY : W'.IsQuietBefore (range Sum.inl) (2 * r) B Y e) :
    W'.IsQuietBefore (range Sum.inl) (2 * r) B₁ Y e := fun k j hj => by
  refine (setLIntegral_congr_fun (((W'.endAt k).map.open_target.measurableSet.inter
    (W'.isEndSystem.contMDiff.continuous.measurable measurableSet_Ico)).inter
      (W'.isOpen_beforeOn hr).measurableSet) fun x hx => ?_).trans_le (hY k j hj)
  have h2 : s x ≤ 2 * r - 1 := by linarith [hs.le_of_mem_beforeOn hr.le hx.2]
  simp only [endDensity, energyDensity, curvature_congr ((h₁.eventuallyEq_left x h2).trans
    (h.eventuallyEq_left x h2).symm)]

variable [BoundarylessManifold I M] [BoundarylessManifold I₁ L] [SigmaCompactSpace L]

/-- The energy in a window on the left half. -/
theorem HasHalves.lintegral_window
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (hA : F.IsConnection A)
    (h : X.HasHalves F' F'' A B B') (hr : 1 < r) {k : η ⊕ κ} {j : ℕ} (hj : 0 < j)
    (hk : k ∈ range Sum.inl → (j : ℝ) ≤ 2 * r) :
    ∫⁻ x in X.left '' W'.piece k (Ico j (j + 1)), F.endDensity (fun _ => 1) A x ∂T.volume =
      ∫⁻ x in W'.piece k (Ico j (j + 1)), F'.endDensity W'.time B x ∂T'.volume := by
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 hj
  refine lintegral_piece_eq hX hA hj0 fun p hp => ?_
  have h1 : s ((W'.endAt k).map p) ≤ 2 * r - 1 := by
    rcases k with k | k
    · exact hs.apply_inl_le (by linarith) k (hj0.trans_le hp.1)
        (hp.2.le.trans (by linarith [hk ⟨k, rfl⟩]))
    · exact (hs.apply_inr k (hj0.trans_le hp.1)).trans_le (by linarith)
  exact ⟨X.isNeckHalf_left.source_eq.ge (h1.trans_lt (by linarith)), h.eventuallyEq_left _ h1⟩

/-- **The windows with much energy far from the cores** are among finitely many ones. -/
private theorem HasHalves.exists_mem_iff
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (hA : F.IsConnection A)
    (h : X.HasHalves F' F'' A B B') (hr : 1 < r) {Y : Finset ((η ⊕ κ) × ℕ)}
    (hY : W'.IsQuietBefore (range Sum.inl) (2 * r) B Y e)
    (hY' : ∀ i ∈ Y, e < ∫⁻ x in W'.piece i.1 (Ico i.2 (i.2 + 1)) ∩
      W'.beforeOn (range Sum.inl) (2 * r), F'.endDensity W'.time B x ∂T'.volume) (hd : 0 < d) :
    (∃ i ∈ Y, d ≤ i.2 ∧ (d : ℝ) ≤ |i.2 - Sum.elim (fun _ => 2 * r) (fun _ => 0) i.1|) ↔
      X.HasLoudWindow F W' e d A := by
  constructor
  · rintro ⟨⟨k, j⟩, hi, hdj, hdr⟩
    have h1 := hY' _ hi
    have hk : k ∈ range Sum.inl → (j : ℝ) < 2 * r := fun hk => by
      by_contra! h2
      refine h1.not_ge ((setLIntegral_measure_zero _ _ ?_).trans_le zero_le)
      convert measure_empty (μ := T'.volume)
      exact eq_empty_of_forall_notMem fun x hx => hx.2 k hk ⟨hx.1.1, h2.trans hx.1.2.1⟩
    refine ⟨k, j, hdj, ?_, ?_⟩
    · rintro ⟨k, rfl⟩
      have h2 : |(j : ℝ) - 2 * r| = 2 * r - j := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 (hk ⟨k, rfl⟩))]
      have h3 : (d : ℝ) ≤ |j - 2 * r| := hdr
      linarith
    · rw [h.lintegral_window hX hs hA hr (hd.trans_le hdj) fun h => (hk h).le]
      exact h1.trans_le (lintegral_mono_set inter_subset_left)
  · rintro ⟨k, j, hdj, hk, h1⟩
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    refine ⟨(k, j), ?_, hdj, ?_⟩
    · by_contra h2
      refine h1.not_ge ?_
      rw [h.lintegral_window hX hs hA hr (hd.trans_le hdj) fun h => by linarith [hk h]]
      refine (lintegral_mono_set (subset_inter subset_rfl
        (W'.piece_subset_beforeOn fun h a ha => ?_))).trans (hY k j h2)
      linarith [hk h, ha.2]
    · rcases k with k | k
      · have h2 := neg_abs_le ((j : ℝ) - 2 * r)
        have h3 := hk ⟨k, rfl⟩
        show (d : ℝ) ≤ |(j : ℝ) - 2 * r|
        linarith
      · show (d : ℝ) ≤ |(j : ℝ) - 0|
        rw [sub_zero, abs_of_nonneg j.cast_nonneg]
        exact_mod_cast hdj

variable [T2Space M] [BoundarylessManifold I₂ R] [T2Space L] [T2Space R] [SigmaCompactSpace R]
  [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R] [BorelSpace R] [Finite η] [Finite κ]
  [Finite κ'] {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -σ) ε')}

/-- **Integrals over solutions with energy far from the cores** of one neck. -/
private theorem lintegral_far_le
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hX' : F''.toMetricBundle.IsIdentification F.toMetricBundle X.right)
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s') (hr : 3 < r)
    {S : Set (M → FormSpace)} (hS : ∀ A ∈ S, F.IsConnection A) {m n : ℕ}
    (hm : ∀ A ∈ S, ∀ B B', X.HasHalves F' F'' A B B' → ∃ Y : Finset ((η ⊕ κ) × ℕ),
      Y.card ≤ m ∧ W'.IsQuietBefore (range Sum.inl) (2 * r) B Y e ∧ ∀ i ∈ Y, e <
        ∫⁻ x in W'.piece i.1 (Ico i.2 (i.2 + 1)) ∩ W'.beforeOn (range Sum.inl) (2 * r),
          F'.endDensity W'.time B x ∂T'.volume)
    (hm' : ∀ A ∈ S, ∀ B B', X.HasHalves F' F'' A B B' → ∃ Y : Finset ((η ⊕ κ') × ℕ),
      Y.card ≤ m ∧ W''.IsQuietBefore (range Sum.inl) (2 * r) B' Y e ∧ ∀ i ∈ Y, e <
        ∫⁻ x in W''.piece i.1 (Ico i.2 (i.2 + 1)) ∩ W''.beforeOn (range Sum.inl) (2 * r),
          F''.endDensity W''.time B' x ∂T''.volume)
    {P : Perturbation F} {Z : Set (Unit × (M → FormSpace))} [P.problem.IsInvariant Z]
    (hZ : ∀ z : P.problem.SolutionSpace Z, z.field ∈ S)
    {μ : Measure (OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace Z))} {ρ V : ℝ≥0}
    (hρ : 0 < ρ) (hV : ∀ q, μ {q' | edist q' q < ρ} ≤ V)
    (hn : ∀ (Y : Finset ((η ⊕ κ) × ℕ)) (Y' : Finset ((η ⊕ κ') × ℕ)) (C : Finset (M → FormSpace)),
      Y.card ≤ m → Y'.card ≤ m → ↑C ⊆ S → (∀ A ∈ C, ∀ B B', X.HasHalves F' F'' A B B' →
        W'.IsQuietBefore (range Sum.inl) (2 * r) B Y e ∧
          W''.IsQuietBefore (range Sum.inl) (2 * r) B' Y' e) →
        (C : Set (M → FormSpace)).Pairwise (fun A A' => ¬F.IsQuiet {A'} A univ (ρ / 2)) →
          C.card ≤ n)
    {f : OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace Z) → ℝ≥0∞} {b : ℝ≥0∞} {C : ℝ≥0}
    {δ : ℝ} (hf : ∀ z, ∀ d : ℕ, (d = 0 ∨ X.HasLoudWindow F W' e d z.exists_mk_eq.choose.field ∨
      X.swap.HasLoudWindow F W'' e d z.exists_mk_eq.choose.field) →
        f z ≤ b * ENNReal.ofReal (C * Real.exp (-δ * d))) (D : ℕ) :
    ∫⁻ z in {z | D = 0 ∨ X.HasLoudWindow F W' e D z.exists_mk_eq.choose.field ∨
      X.swap.HasLoudWindow F W'' e D z.exists_mk_eq.choose.field}, f z ∂μ ≤
        b * placesTail (n * V * C) δ (2 * m) (4 * Nat.card ((η ⊕ κ) ⊕ (η ⊕ κ'))) D := by
  classical
  choose! B B' hB using fun A (hA : A ∈ S) => exists_hasHalves (X := X) hX hX' (hS A hA)
  choose! Y hYm hY hYe using fun A (hA : A ∈ S) => hm A hA _ _ (hB A hA)
  choose! Y' hYm' hY' hYe' using fun A (hA : A ∈ S) => hm' A hA _ _ (hB A hA)
  let p (A : M → FormSpace) : Finset (((η ⊕ κ) ⊕ (η ⊕ κ')) × ℕ) :=
    (Y A).image (Prod.map Sum.inl id) ∪ (Y' A).image (Prod.map Sum.inr id)
  let t : (η ⊕ κ) ⊕ (η ⊕ κ') → ℝ :=
    Sum.elim (Sum.elim (fun _ => 2 * r) fun _ => 0) (Sum.elim (fun _ => 2 * r) fun _ => 0)
  have hloud (A : M → FormSpace) (hA : A ∈ S) (d : ℕ) :
      (d = 0 ∨ X.HasLoudWindow F W' e d A ∨ X.swap.HasLoudWindow F W'' e d A) ↔
      (d = 0 ∨ ∃ j ∈ p A, d ≤ j.2 ∧ (d : ℝ) ≤ |j.2 - t j.1|) := by
    rcases d.eq_zero_or_pos with rfl | hd
    · simp
    rw [← (hB _ hA).exists_mem_iff hX hs (hS _ hA) (by linarith) (hY _ hA) (hYe _ hA) hd,
      ← (hB _ hA).swap.exists_mem_iff hX' hs' (hS _ hA) (by linarith) (hY' _ hA) (hYe' _ hA) hd]
    refine or_congr_right ?_
    simp only [p, t, Finset.mem_union, or_and_right, exists_or, Finset.exists_mem_image]
    rfl
  have hp (A k j) : (Sum.inl k, j) ∈ p A ↔ (k, j) ∈ Y A := by simp [p]
  have hp' (A k j) : (Sum.inr k, j) ∈ p A ↔ (k, j) ∈ Y' A := by simp [p]
  let φ (z : OrbitSpace F.boundedGaugeGroup (P.problem.SolutionSpace Z)) : M → FormSpace :=
    z.exists_mk_eq.choose.field
  have hφ (z) : φ z ∈ S := hZ _
  have h1 := lintegral_le_placesTail_of_far (p := fun z => p (φ z)) (m := 2 * m) (n := n)
    (fun z => ?_) hρ hV (fun Q hQ hQ' => ?_) t
      (fun z d hd => hf z d ((hloud _ (hφ z) d).2 hd)) D
  · exact (lintegral_mono_set fun z hz => (hloud _ (hφ z) D).1 hz).trans h1
  · refine (Finset.card_union_le _ _).trans ((add_le_add (Finset.card_image_le.trans
      (hYm _ (hφ z))) (Finset.card_image_le.trans (hYm' _ (hφ z)))).trans_eq (two_mul m).symm)
  · obtain rfl | ⟨z₀, hz₀⟩ := Q.eq_empty_or_nonempty
    · exact Nat.zero_le n
    refine Problem.SolutionSpace.card_le hρ (s := {A | A ∈ S ∧ p A = p (φ z₀)}) (fun C hC =>
      hn (Y (φ z₀)) (Y' (φ z₀)) C (hYm _ (hφ z₀)) (hYm' _ (hφ z₀)) (fun A hA => (hC hA).1)
        fun A hA B₁ B₁' hAB => ⟨fun k j hj => ?_, fun k j hj => ?_⟩)
          (fun z hz => ⟨hφ z, hQ z hz z₀ hz₀⟩) hQ'
    · refine (hB A (hC hA).1).isQuietBefore hs hAB (by linarith) (hY A (hC hA).1) k j fun h => hj ?_
      exact (hp (φ z₀) k j).1 ((hC hA).2.le ((hp A k j).2 h))
    · refine (hB A (hC hA).1).swap.isQuietBefore hs' hAB.swap (by linarith) (hY' A (hC hA).1) k j
        fun h => hj ?_
      exact (hp' (φ z₀) k j).1 ((hC hA).2.le ((hp' A k j).2 h))

end One

variable [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [T2Space L]
  [SigmaCompactSpace L] [BoundarylessManifold I₁ L] [MeasurableSpace L] [BorelSpace L]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [T2Space R] [SigmaCompactSpace R]
  [BoundarylessManifold I₂ R] [MeasurableSpace R] [BorelSpace R] {P' : Perturbation F'}
  {P'' : Perturbation F''} [J.Boundaryless] [Finite η] [Finite κ] [Finite κ']
  [∀ k, ConnectedSpace (K k).Slice] [∀ k, ConnectedSpace (N k).Slice]
  [∀ k, ConnectedSpace (N' k).Slice]
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)]
  [∀ i, BoundarylessManifold I (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P : ∀ i, Perturbation (F i)}
  {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **Integrals over the solutions with energy far from the cores** of longer and longer necks.  If
the integrand is exponentially small in the distance of the loud windows from the cores, then the
integral is at most the tail of one convergent series. -/
theorem IsStretching.exists_lintegral_far_le
    (h : IsStretching l X W' W'' W (P'.family Λ') (P''.family Λ'')
      (fun i => (P i).family (Λ' × Λ'')) c' c'' c) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    {S : ∀ i, Set (M i → FormSpace)} (hS : ∀ i, ∀ A ∈ S i, (F i).IsConnection A)
    (hS' : W'.HasLimitsBefore l P' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'})
    (hS'' : W''.HasLimitsBefore l P'' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B' | ∃ A ∈ S i, ∃ B, (X i).HasHalves F' F'' A B B'})
    {Z : ∀ i, Set (Unit × (M i → FormSpace))} [∀ i, (P i).problem.IsInvariant (Z i)]
    (hZ : ∀ᶠ i in l, ∀ z : (P i).problem.SolutionSpace (Z i), z.field ∈ S i)
    {μ : ∀ i, Measure (OrbitSpace (F i).boundedGaugeGroup ((P i).problem.SolutionSpace (Z i)))}
    {ρ V : ℝ≥0} (hρ : 0 < ρ) (hV : ∀ᶠ i in l, ∀ q, μ i {q' | edist q' q < ρ} ≤ V) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∀ e' ≤ e, 0 < e' → ∃ (G : ℝ) (m q : ℕ), ∀ᶠ i in l,
      ∀ (f : OrbitSpace (F i).boundedGaugeGroup ((P i).problem.SolutionSpace (Z i)) → ℝ≥0∞)
        (b : ℝ≥0∞) (C : ℝ≥0) (δ : ℝ),
        (∀ z, ∀ d : ℕ, (d = 0 ∨ (X i).HasLoudWindow (F i) W' e' d z.exists_mk_eq.choose.field ∨
          (X i).swap.HasLoudWindow (F i) W'' e' d z.exists_mk_eq.choose.field) →
            f z ≤ b * ENNReal.ofReal (C * Real.exp (-δ * d))) → ∀ D : ℕ,
        ∫⁻ z in {z | D = 0 ∨ (X i).HasLoudWindow (F i) W' e' D z.exists_mk_eq.choose.field ∨
          (X i).swap.HasLoudWindow (F i) W'' e' D z.exists_mk_eq.choose.field}, f z ∂μ i ≤
            b * placesTail (G * C) δ m q D := by
  classical
  obtain ⟨e, he, hn⟩ := h.exists_card_le hK hN hN' hS hS' hS''
  refine ⟨e, he, fun e' hee he' => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hS'.exists_lintegral_le
  obtain ⟨C₂, hC₂⟩ := hS''.exists_lintegral_le
  obtain ⟨m₁, hm₁⟩ := W'.exists_isQuietBefore C₁ he'
  obtain ⟨m₂, hm₂⟩ := W''.exists_isQuietBefore C₂ he'
  obtain ⟨n, hn⟩ := hn (max m₁ m₂) (ρ / 2) (half_pos hρ)
  refine ⟨n * V, 2 * max m₁ m₂, 4 * Nat.card ((η ⊕ κ) ⊕ (η ⊕ κ')), ?_⟩
  filter_upwards [hn, hV, hZ, hC₁, hC₂, h.tendsto.eventually_gt_atTop 3]
    with i hn hV hZ hC₁ hC₂ hr f b C δ hf D
  have hX := h.joinsEnds i
  refine lintegral_far_le hX.isIdentification_left hX.isIdentification_right hX.isEndTime_left
    hX.isEndTime_right hr (hS i) (fun A hA B B' hB => ?_) (fun A hA B B' hB => ?_) hZ hρ hV
    (fun Y Y' C hY hY' hC hq => hn Y Y' C hY hY' hC fun A hA B B' hB =>
      ⟨fun k j hj => ((hq A hA B B' hB).1 k j hj).trans hee,
        fun k j hj => ((hq A hA B B' hB).2 k j hj).trans hee⟩) hf D
  · exact (hm₁ _ _ _ (hC₁ _ ⟨A, hA, _, hB⟩)).imp fun Y hY =>
      hY.imp_left (·.trans (le_max_left _ _))
  · exact (hm₂ _ _ _ (hC₂ _ ⟨A, hA, _, hB⟩)).imp fun Y hY =>
      hY.imp_left (·.trans (le_max_right _ _))

end FurtherProofs.InstantonKnot.LongNeck
