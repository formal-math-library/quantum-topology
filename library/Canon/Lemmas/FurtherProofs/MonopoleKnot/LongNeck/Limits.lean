/-
Limits of solutions on longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exhausting
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Convergence
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.Solution
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Limit
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Limits on long necks are solutions

Solutions of a family of equations on longer and longer necks have limits on both halves.  These
solve the equations of the halves.

## Main results

* `FurtherProofs.MonopoleKnot.IsStretchedLimit.isSolution`: the limits are solutions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Broken

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  [MeasurableSpace Y] [BorelSpace Y] {N : ℕ} {I : ℕ → Set ℝ} {τ : Fin N → ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : Fin N → ℝ → MonopoleFloer.Field Y}
  {x : Fin (N + 1) → MonopoleFloer.Field Y}

/-- A sequence which tends to a broken path is near the pairs before and after a piece. -/
private theorem TendsToBroken.exists_fieldNorm_le (h : TendsToBroken e I τ z w x) (i : Fin N) :
    ∃ R, ∀ t, R ≤ t →
      ((∀ᶠ n in atTop, τ i n + t ∈ I n) →
        ∀ᶠ n in atTop, fieldNorm e 2 (z n (τ i n + t) - x i.succ) ≤ 1) ∧
      ((∀ᶠ n in atTop, τ i n - t ∈ I n) →
        ∀ᶠ n in atTop, fieldNorm e 2 (z n (τ i n - t) - x i.castSucc) ≤ 1) := by
  obtain ⟨R, hR⟩ := h.tendsto_between 2 1 one_pos
  have h1 (j k : Fin N) (hjk : j < k) (s : ℝ) : ∀ᶠ n in atTop, s ≤ τ k n - τ j n :=
    (h.tendsto_sub j k hjk).eventually_ge_atTop s
  have h2 (s : ℝ) : ∀ᶠ n in atTop, ∀ j k : Fin N, j < k → s ≤ τ k n - τ j n := by
    simp only [eventually_all]
    exact fun j k hjk => h1 j k hjk s
  refine ⟨R, fun t ht => ⟨fun hI => ?_, fun hI => ?_⟩⟩
  · filter_upwards [hR, hI, h2 (R - t), h2 (R + t)] with n hn hnI hn1 hn2
    refine hn i.succ _ hnI (fun j hj => ?_) fun j hj => ?_
    · rcases (Fin.castSucc_lt_succ_iff.1 hj).eq_or_lt with rfl | hj
      · exact add_le_add le_rfl ht
      · linarith [hn1 j i hj]
    · linarith [hn2 i j (Fin.succ_le_castSucc_iff.1 hj)]
  · filter_upwards [hR, hI, h2 (R - t), h2 (R + t)] with n hn hnI hn1 hn2
    refine hn i.castSucc _ hnI (fun j hj => ?_) fun j hj => ?_
    · linarith [hn2 j i (Fin.castSucc_lt_castSucc_iff.1 hj)]
    · rcases (Fin.castSucc_le_castSucc_iff.1 hj).eq_or_lt with rfl | hj
      · exact sub_le_sub le_rfl ht
      · linarith [hn1 i j hj]

end Broken

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The values of pairs which converge smoothly converge. -/
theorem tendsto_apply_of_convergesSmoothly {u : ℕ → M → PairSpace} {a : M → PairSpace}
    (h : S.pairs.ConvergesSmoothly univ u a) (x : M) : Tendsto (fun n => u n x) atTop (𝓝 (a x)) :=
  tendsto_iff_edist_tendsto_0.2 <| ENNReal.tendsto_nhds_zero.2 fun δ hδ =>
    (h 0 {x} (subset_univ _) isCompact_singleton δ hδ).mono fun n hn => by
      rw [edist_eq_enorm_sub]
      exact hn x rfl

/-- On an end pairs are bounded if they are limits of pairs near one field. -/
private theorem SpincBundle.End.exists_norm_le (e : S.End) {a : M → PairSpace}
    {u : ℕ → M → PairSpace} (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (a x)))
    {x : MonopoleFloer.Field e.datum.Slice} (hx : IsSmoothField x) {R : ℝ}
    (h : ∀ t, R ≤ t → ∀ᶠ n in atTop, e.time (u n) (e.sign * t) = 0 ∧
      ∃ z, e.slice (u n) (e.sign * t) = z ∧ IsSmoothField z ∧
        fieldNorm e.datum.frame 2 (z - x) ≤ 1) :
    ∃ B, ∀ t y, R ≤ t → ‖a (e.map (e.sign * t, y))‖ ≤ B := by
  obtain ⟨C, hC, hCx⟩ := exists_norm_le_fieldNorm e.datum.isLocalFrameOn
  obtain ⟨A, hA⟩ := isCompact_univ.exists_bound_of_continuousOn hx.1.continuous.continuousOn
  obtain ⟨A', hA'⟩ := isCompact_univ.exists_bound_of_continuousOn hx.2.continuous.continuousOn
  refine ⟨2 * (C + |A| + |A'|), fun t y ht => le_of_tendsto (hu _).norm ?_⟩
  filter_upwards [h t ht] with n hn
  obtain ⟨h0, z, hz, hzs, hzx⟩ := hn
  have h1 := hCx (z - x) ⟨hzs.1.sub hx.1, hzs.2.sub hx.2⟩ y
  have h2 : C * fieldNorm e.datum.frame 2 (z - x) ≤ C := mul_le_of_le_one_right hC hzx
  have h3 : ‖z.1 y‖ ≤ C + |A| + |A'| := by
    have h4 : ‖z.1 y - x.1 y‖ ≤ C := h1.1.trans h2
    linarith [norm_le_norm_sub_add (z.1 y) (x.1 y), hA y trivial, le_abs_self A, abs_nonneg A']
  have h4 : ‖z.2 y‖ ≤ C + |A| + |A'| := by
    have h4 : ‖z.2 y - x.2 y‖ ≤ C := h1.2.trans h2
    linarith [norm_le_norm_sub_add (z.2 y) (x.2 y), hA' y trivial, le_abs_self A', abs_nonneg A]
  set B := C + |A| + |A'|
  have hB : 0 ≤ B := (norm_nonneg _).trans h3
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [e.toNeck.norm_sq_map, h0, hz, Pi.zero_apply]
  have h5 (i : Fin 3) : z.1 y i ^ 2 ≤ B ^ 2 :=
    sq_le_sq' ((abs_le.1 ((norm_le_pi_norm _ i).trans h3)).1)
      (abs_le.1 ((norm_le_pi_norm _ i).trans h3)).2
  have h6 : ‖z.2 y‖ ^ 2 ≤ B ^ 2 := by gcongr
  rw [Fin.sum_univ_three]
  nlinarith [h5 0, h5 1, h5 2]

/-- Broken limits are bounded on the end. -/
private theorem SpincBundle.End.IsBrokenLimit.exists_norm_le {e : S.End} {t₀ : ℝ}
    {a : M → PairSpace} {u : ℕ → M → PairSpace} {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice}
    {m : ℕ} {τ : Fin (m + 1) → ℕ → ℝ} {w : Fin (m + 1) → ℝ → MonopoleFloer.Field e.datum.Slice}
    {x : Fin (m + 2) → MonopoleFloer.Field e.datum.Slice}
    (h : e.IsBrokenLimit t₀ (fun _ => ⊤) u z τ w x)
    (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (a x))) :
    ∃ R B, ∀ t y, R ≤ t → ‖a (e.map (e.sign * t, y))‖ ≤ B := by
  obtain ⟨R, hR⟩ := h.toTendsToBroken.exists_fieldNorm_le 0
  refine ⟨t₀ + max R 0, e.exists_norm_le hu (h.isSmoothField (Fin.succ 0)) fun t ht => ?_⟩
  have ht₀ : t₀ ≤ t := (le_add_of_nonneg_right (le_max_right R 0)).trans ht
  have h1 (n : ℕ) : τ 0 n + (t - t₀) = t := by
    rw [h.first]
    exact add_sub_cancel _ _
  have h2 := (hR (t - t₀) ((le_max_left R 0).trans (le_sub_iff_add_le'.2 ht))).1
  simp only [h1] at h2
  filter_upwards [h2 (Eventually.of_forall fun n => ⟨ht₀, le_top⟩)] with n hn
  exact ⟨h.time_eq_zero n t ht₀ le_top, z n t, h.slice_eq n t ht₀ le_top,
    isSmoothField_slice (h.isSmoothFamily_path n) t, hn⟩

/-- Smooth pairs which are bounded far out on all ends are bounded. -/
private theorem SpincBundle.Ends.isField {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ}
    (W : S.Ends N ε) {a : M → PairSpace} (ha : S.pairs.IsSmooth a)
    (h : ∀ k, ∃ R B : ℝ, ∀ t y, R ≤ t → ‖a (W.map k (ε k * t, y))‖ ≤ B) : S.theory.IsField a := by
  choose R B h using h
  obtain ⟨R₀, hR₀⟩ := Finite.bddAbove_range R
  obtain ⟨B₀, hB₀⟩ := Finite.bddAbove_range B
  obtain ⟨C, hC⟩ := (W.isEndSystem.isCompact_le (max R₀ 0)).exists_bound_of_continuousOn
    ha.continuous_norm.continuousOn
  refine ⟨ha, max C B₀, fun x => ?_⟩
  rcases le_or_gt (W.time x) (max R₀ 0) with hx | hx
  · exact ((le_abs_self _).trans (hC x hx)).trans (le_max_left _ _)
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((le_max_right _ _).trans_lt hx)
    have h1 : W.time (W.map k p) = ε k * p.1 := W.isEndSystem.apply_map k p hp
    have h2 := h k (ε k * p.1) p.2 ((hR₀ (mem_range_self k)).trans
      ((le_max_left _ _).trans (hx.le.trans_eq h1)))
    rw [← mul_assoc, W.sign_mul_self, one_mul] at h2
    exact h2.trans ((hB₀ (mem_range_self k)).trans (le_max_right _ _))

end Ends

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [I'.Boundaryless]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {s : L → ℝ} {s' : R → ℝ} {M : ℕ → Type*}
  [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)]
  [∀ n, BoundarylessManifold I (M n)] {T : ∀ n, MetricFrame I (M n) 4} {S : ∀ n, SpincBundle (T n)}
  {r : ℕ → ℝ} (X : ∀ n, LongNeck T' s T'' s' (T n) (r n)) {Λ Λ' Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ]

include X in
/-- **Limits on one half are solutions.** -/
private theorem isSolution_of_isHalf (hr : Tendsto r atTop atTop)
    (hp : ∀ n, S'.plus.IsIdentification (S n).plus (X n).left) {P : ∀ n, (S n).Family Λ}
    {P' : S'.Family Λ'} {f : Λ → Λ'} {R₀ : ℝ} (hP : ∀ n, (P n).IsHalf P' (X n).left s (r n) R₀ f)
    {C : ∀ n, Λ → (M n → PairSpace) → Φ} {C' : Λ' → (L → PairSpace) → Φ}
    (hC' : S'.theory.IsCondition C')
    (hC : ∀ n m v u, (S n).theory.IsField v → S'.theory.IsField u →
      (∀ x, s x < R₀ → v ((X n).left x) = u x) → C n m v = C' (f m) u)
    {m : ℕ → Λ} {l₀ : Λ'} (hm : Tendsto (fun n => f (m n)) atTop (𝓝 l₀))
    {u : ∀ n, M n → PairSpace} (hu : ∀ n, (S n).theory.IsField (u n))
    (heq : ∀ n x, (S n).theory.equation ((P n).metric (m n)) (u n) x +
      (P n).term (m n) (u n) x = 0)
    (hc : ∀ n, C n (m n) (u n) = 0) {a : L → PairSpace} (ha : S'.theory.IsField a)
    (hau : S'.pairs.ConvergesSmoothly univ (fun n => u n ∘ (X n).left) a) :
    (P'.problem C').IsSolution (l₀, a) := by
  have hs : Continuous s := (X 0).isNeckTime_left.contMDiff.continuous
  set v : ℕ → L → PairSpace := fun n x =>
    PropertyP.neckLeft (s x / r n - 1) • u n ((X n).left x) with hv
  have hvs (n : ℕ) : S'.pairs.IsSmooth (v n) :=
    (X n).isSharedCutoff.isSmooth_smul_comp (SpincBundle.isIdentification_pairs (hp n)) (hu n).1
  -- the cut-off pairs are those of the solutions on larger and larger parts
  have h1 (n : ℕ) {x : L} (hx : s x < r n / 2) : v n =ᶠ[𝓝 x] u n ∘ (X n).left := by
    filter_upwards [(X n).eventuallyEq_one hx] with y hy
    rw [hv]
    dsimp only
    rw [hy, one_smul]
    rfl
  have hva : S'.pairs.ConvergesSmoothly univ v a := by
    intro k K hK hKc δ hδ
    obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hs.continuousOn
    filter_upwards [hau k K hK hKc δ hδ, hr.eventually_gt_atTop (2 * B)] with n hn hn' x hx
    refine (le_of_eq ?_).trans (hn x hx)
    refine MetricBundle.orderSize_congr_of_eventuallyEq k ?_
    have h2 : s x ≤ B := (le_abs_self _).trans (hB x hx)
    filter_upwards [h1 n (x := x) (by linarith)] with y hy
    rw [hy]
  have hvf (n : ℕ) : S'.theory.IsField (v n) := by
    obtain ⟨B, hB⟩ := (hu n).2
    refine ⟨hvs n, B, fun x => ?_⟩
    rw [hv]
    dsimp only
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hB _)
  refine ⟨ha, funext fun x => ?_, ?_⟩
  · refine P'.equation_eq_zero hm hvs (g := fun _ _ => 1) ⟨fun _ => contMDiff_const,
      fun _ _ => norm_one, ha.1, by simpa only [gauge_one] using hva⟩ ?_
    filter_upwards [hr.eventually_gt_atTop (2 * s x), hr.eventually_ge_atTop (2 * R₀)] with n hn hn'
    have hx : s x < r n / 2 := by linarith
    have hpos := (X n).pos
    have hx' : s x < 2 * r n := by linarith
    have h2 : S'.theory.equation (P'.metric (f (m n))) (u n ∘ (X n).left) x =
        (S n).theory.equation ((P n).metric (m n)) (u n) ((X n).left x) := by
      refine SpincBundle.theory_equation_comp (hp n) ((X n).isNeckHalf_left.source_eq ▸ hx') ?_
        (hu n).1
      filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hx'] with y hy
      exact (hP n).metric_eq (m n) y hy
    have h3 : S'.theory.equation (P'.metric (f (m n))) (v n) x =
        S'.theory.equation (P'.metric (f (m n))) (u n ∘ (X n).left) x := by
      refine SpincBundle.equation_congr ((h1 n hx).mono fun y hy => ?_)
      simp only [stretchPair, MetricFrame.Stretch.components, hy]
    have h4 := (hP n).term_eq (m n) (b := r n / 2) (u := v n) (v := u n) (by linarith)
      (by linarith) (fun y hy => (h1 n hy).self_of_nhds) x hx
    rw [h3, h2, ← h4]
    exact heq n _
  · obtain ⟨K, hK, hKC⟩ := hC'.exists_isCompact
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
    obtain ⟨η, hη, h2⟩ := hKC l₀ a ha δ hδ
    obtain ⟨n, hn, hn', hn''⟩ := ((hr.eventually_ge_atTop (2 * R₀)).and
      (((tendsto_iff_norm_sub_tendsto_zero.1 hm).eventually_lt_const hη).and
        (hva 0 K (subset_univ _) hK _ (ENNReal.ofReal_pos.2 (half_pos hη))))).exists
    have h3 := h2 (f (m n)) (v n) (hvf n) hn' fun x hx => by
      have h4 := hn'' x hx
      rw [MetricBundle.orderSize_zero, ← ofReal_norm,
        ENNReal.ofReal_le_ofReal_iff (half_pos hη).le] at h4
      exact h4.trans_lt (half_lt_self hη)
    have h4 := hC n (m n) (u n) (v n) (hu n) (hvf n) fun x hx =>
      ((h1 n (by linarith)).self_of_nhds).symm
    rw [← h4, hc n, zero_sub, norm_neg] at h3
    rw [zero_add]
    exact h3.le

end Half

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*} [Finite K] [Finite κ]
  [Finite κ'] {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ}
  {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)]
  [∀ n, ChartedSpace H (M n)] [∀ n, IsManifold I ∞ (M n)] {T : ∀ n, MetricFrame I (M n) 4}
  {r : ℕ → ℝ} {X : ∀ n, LongNeck T' s T'' s' (T n) (r n)} {u : ∀ n, M n → PairSpace} {t₀ : ℝ}
  {a : L → PairSpace} {b : R → PairSpace} {j : K → ℕ} {j₁ : κ → ℕ} {j₂ : κ' → ℕ}

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] [MeasurableSpace E'']
  [BorelSpace E''] [MeasurableSpace R] [BorelSpace R] in
/-- The limits are bounded. -/
private theorem IsStretchedLimit.isField (hr : Tendsto r atTop atTop)
    (h : IsStretchedLimit X W' W'' t₀ u a b j j₁ j₂) :
    S'.theory.IsField a ∧ S''.theory.IsField b := by
  have hrt (t : ℝ) : ∀ᶠ n in atTop, t ≤ r n := hr.eventually_ge_atTop t
  refine ⟨W'.isField h.isSmooth_left ?_, W''.isField h.isSmooth_right ?_⟩
  · rintro (k | k)
    · obtain ⟨z, τ, w, x, hz⟩ := h.neck k
      obtain ⟨R, hR⟩ := hz.toTendsToBroken.exists_fieldNorm_le 0
      refine ⟨t₀ + max R 0, (W'.toEnd (.inl k)).exists_norm_le
        (tendsto_apply_of_convergesSmoothly h.left) (hz.isSmoothField (Fin.succ 0)) fun t ht => ?_⟩
      have ht₀ : t₀ ≤ t := (le_add_of_nonneg_right (le_max_right R 0)).trans ht
      have h1 (n : ℕ) : τ 0 n + (t - t₀) = t := by
        rw [hz.first]
        exact add_sub_cancel _ _
      have h2 := (hR (t - t₀) ((le_max_left R 0).trans (le_sub_iff_add_le'.2 ht))).1
      simp only [h1] at h2
      filter_upwards [h2 ((hrt (t + t₀)).mono fun n hn => ⟨ht₀, by linarith [h.pos]⟩), hrt t]
        with n hn hn'
      have h3 := hz.left n t ht₀ (le_add_of_le_of_nonneg hn' (by norm_num))
      exact ⟨h3.1, _, h3.2, isSmoothField_slice (hz.isSmoothFamily_path n) _, hn⟩
    · obtain ⟨z, τ, w, x, hz⟩ := h.end_left k
      exact hz.exists_norm_le (tendsto_apply_of_convergesSmoothly h.left)
  · rintro (k | k)
    · obtain ⟨z, τ, w, x, hz⟩ := h.neck k
      obtain ⟨R, hR⟩ := hz.toTendsToBroken.exists_fieldNorm_le (Fin.last _)
      refine ⟨t₀ + max R 0, (W''.toEnd (.inl k)).exists_norm_le
        (tendsto_apply_of_convergesSmoothly h.right) (hz.isSmoothField (Fin.last _).castSucc)
          fun t ht => ?_⟩
      have ht₀ : t₀ ≤ t := (le_add_of_nonneg_right (le_max_right R 0)).trans ht
      have h1 (n : ℕ) : τ (Fin.last _) n - (t - t₀) = 2 * r n + 6 - t := by
        rw [hz.last]
        ring
      have h2 := (hR (t - t₀) ((le_max_left R 0).trans (le_sub_iff_add_le'.2 ht))).2
      simp only [h1] at h2
      filter_upwards [h2 ((hrt (t + t₀)).mono fun n hn => ⟨by linarith [h.pos], sub_le_sub le_rfl
          ht₀⟩),
        hrt t] with n hn hn'
      have h3 := hz.right n t ht₀ (le_add_of_le_of_nonneg hn' (by norm_num))
      exact ⟨h3.1, _, h3.2, isSmoothField_slice (hz.isSmoothFamily_path n) _, hn⟩
    · obtain ⟨z, τ, w, x, hz⟩ := h.end_right k
      exact hz.exists_norm_le (tendsto_apply_of_convergesSmoothly h.right)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I'.Boundaryless]
  [I''.Boundaryless] [∀ n, BoundarylessManifold I (M n)] [∀ n, MeasurableSpace (M n)]
  [∀ n, BorelSpace (M n)] {S : ∀ n, SpincBundle (T n)}
  {W : ∀ n, (S n).Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} {Λ Λ' Φ Φ' : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  {P : ∀ n, (S n).Family (Λ × Λ')} {P' : S'.Family Λ} {P'' : S''.Family Λ'}
  {C : ∀ n, Λ × Λ' → (M n → PairSpace) → Φ × Φ'} {C' : Λ → (L → PairSpace) → Φ}
  {C'' : Λ' → (R → PairSpace) → Φ'} {m : ℕ → Λ × Λ'} {m₀ : Λ × Λ'}

/-- **The limits of solutions on longer and longer necks are solutions** on both halves. -/
theorem IsStretchedLimit.isSolution (hX : IsStretching atTop X W' W'' W P P' P'' C C' C'')
    (h : IsStretchedLimit X W' W'' t₀ u a b j j₁ j₂)
    (hu : ∀ᶠ n in atTop, ((P n).problem (C n)).IsSolution (m n, u n))
    (hm : Tendsto m atTop (𝓝 m₀)) :
    (P'.problem C').IsSolution (m₀.1, a) ∧ (P''.problem C'').IsSolution (m₀.2, b) := by
  obtain ⟨R₀, hR₀⟩ := hX.exists_isHalf
  have h1 := h.isField hX.tendsto
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hu
  have hu (n : ℕ) := hn₀ (n + n₀) le_add_self
  have hν : Tendsto (fun n => n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  constructor
  · exact isSolution_of_isHalf (fun n => X (n + n₀)) (hX.tendsto.comp hν)
      (fun n => (hX.isNeckOf _).isIdentification_plus_left) (fun n => (hR₀ _).1)
      hX.hasRegularEnds_left.isCondition (C := fun n m v => (C (n + n₀) m v).1)
      (fun n => (hR₀ _).2.2.1) (((continuous_fst.tendsto _).comp hm).comp hν)
      (fun n => (hu n).isField) (fun n x => congrFun (hu n).equation_eq_zero x)
      (fun n => congrArg Prod.fst (hu n).condition_eq_zero) h1.1
      fun k K hK hKc δ hδ => hν.eventually (h.left k K hK hKc δ hδ)
  · exact isSolution_of_isHalf (fun n => (X (n + n₀)).swap) (hX.tendsto.comp hν)
      (fun n => (hX.isNeckOf _).isIdentification_plus_right) (fun n => (hR₀ _).2.1)
      hX.hasRegularEnds_right.isCondition (C := fun n m v => (C (n + n₀) m v).2)
      (fun n => (hR₀ _).2.2.2) (((continuous_snd.tendsto _).comp hm).comp hν)
      (fun n => (hu n).isField) (fun n x => congrFun (hu n).equation_eq_zero x)
      (fun n => congrArg Prod.snd (hu n).condition_eq_zero) h1.2
      fun k K hK hKc δ hδ => hν.eventually (h.right k K hK hKc δ hδ)

end Limits

end FurtherProofs.MonopoleKnot
