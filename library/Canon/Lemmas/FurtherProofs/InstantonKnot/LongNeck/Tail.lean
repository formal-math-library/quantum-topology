/-
Integrals of forms over the solutions on long necks whose energy is far from the cores.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FarIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SmallLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SmallTangent
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.UniformBalls
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FarIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.NeckFormBound

/-!
# Forms at solutions with energy far from the cores

Solutions on longer and longer necks which have much energy in a window far from both cores move
there with a velocity that is almost a solution of the linearised equation.  So they have a unit
tangent vector which is exponentially small near the cores.  A product of forms which see only
compact sets of the halves is exponentially small at these solutions, and so is its integral.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_hasNearVelocity_of_loud`: the
  velocity.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_hasTangentNear`: the tangent vector.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_lintegral_farWindows_le`: the
  integral.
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
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- Windows on the left half far from both cores. -/
private theorem disjoint_near {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {r : ℝ} {X : LongNeck T' s T'' s' T r} {σ σ' : ℝ}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => σ') ε')}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s') {k : η ⊕ κ} {j d n : ℕ}
    (hn : n + 1 < d) (hj : 2 * d ≤ j) (hk : k ∈ range Sum.inl → (j + 2 * d : ℝ) ≤ 2 * r) :
    Disjoint (X.left '' (X.left.source ∩ {x | W'.time x ≤ n}) ∪
        X.right '' (X.right.source ∩ {x | W''.time x ≤ n}))
      (X.left '' W'.piece k (Icc (j - d) (j + 1 + d))) := by
  have hj' : (2 * d : ℝ) ≤ j := by exact_mod_cast hj
  have hn' : (n + 1 : ℝ) < d := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hr := X.pos
  rw [disjoint_right]
  rintro _ ⟨x, hx, rfl⟩ hx'
  obtain ⟨p, hp, rfl⟩ := (Ends.mem_piece_iff fun t ht => show (0 : ℝ) < t by linarith [ht.1]).1 hx
  have h1 : s ((W'.endAt k).map p) ≤ max (-1) (2 * r - d - 2) := by
    rcases k with k | k
    · have h2 := hk ⟨k, rfl⟩
      have hp : σ * p.1 ∈ Icc (j - d : ℝ) (j + 1 + d) := hp
      exact le_max_of_le_right (hs.apply_inl_le (by linarith) k (by linarith [hp.1])
        (by linarith [hp.2]))
    · have hp : ε k * p.1 ∈ Icc (j - d : ℝ) (j + 1 + d) := hp
      exact le_max_of_le_left (hs.apply_inr k (by linarith [hp.1])).le
  have h2 : s ((W'.endAt k).map p) < 2 * r := h1.trans_lt (max_lt (by linarith) (by linarith))
  rcases hx' with ⟨y, ⟨hy1, hy2⟩, h3⟩ | ⟨y, ⟨hy1, hy2⟩, h3⟩
  · have h4 := X.left.injOn hy1 (X.isNeckHalf_left.source_eq.ge h2) h3
    rw [h4] at hy2
    linarith [hx.2.1, show W'.time _ ≤ (n : ℝ) from hy2]
  · have h4 := X.isNeckHalf_left.apply_eq _ h2
    have hy1 : s' y < 2 * r := X.isNeckHalf_right.source_eq.le hy1
    have h5 := X.isNeckHalf_right.apply_eq _ hy1
    have h6 := hs'.lt_of_lt (c := n + 1) (by linarith)
      (show W''.time y < n + 1 + 3 by linarith [show W''.time y ≤ n from hy2])
    rw [h3] at h5
    rcases le_max_iff.1 h1 with h1 | h1 <;> linarith

section Window

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {A : M → FormSpace} {d : ℕ} {e : ℝ≥0∞}

/-- Windows with arbitrary times meet windows with integral times. -/
private theorem hasLoudWindow_of_lt {σ : ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    {k : η ⊕ κ} {t : ℝ} (ht : d + 1 ≤ t) (hk : k ∈ range Sum.inl → t + (d + 1) ≤ 2 * r)
    (he : e < ∫⁻ x in X.left '' W'.piece k (Ico t (t + 1)), F.endDensity (fun _ => 1) A x
      ∂T.volume) : X.HasLoudWindow F W' (e / 2) d A := by
  have h1 := Nat.floor_le (show 0 ≤ t by linarith [d.cast_nonneg (α := ℝ)])
  have h2 := Nat.lt_floor_add_one t
  by_contra h
  simp only [HasLoudWindow, not_exists, not_and, not_lt] at h
  have h3 := h k ⌊t⌋₊ (Nat.le_floor (by linarith)) fun h => by linarith [hk h]
  have h4 := h k (⌊t⌋₊ + 1) ((Nat.le_floor (by linarith)).trans (Nat.le_succ _)) fun h => by
    push_cast
    linarith [hk h]
  refine he.not_ge ((lintegral_mono_set ?_).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add h3 h4).trans_eq (ENNReal.add_halves e))))
  rw [← image_union]
  refine image_mono fun x hx => ?_
  push_cast
  rcases lt_or_ge (W'.time x) (⌊t⌋₊ + 1) with h | h
  · exact .inl ⟨hx.1, h1.trans hx.2.1, h⟩
  · exact .inr ⟨hx.1, h, hx.2.2.trans (by linarith)⟩

/-- **Windows far from the cores** with much energy. -/
private theorem hasLoudWindow_of_farWindows
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {D : ℝ} (hD : d + 1 ≤ D)
    {U : Set M} (hU : U ∈ X.farWindows W' W'' D)
    (he : e < ∫⁻ x in U, F.endDensity (fun _ => 1) A x ∂T.volume) :
    X.HasLoudWindow F W' (e / 2) d A ∨ X.swap.HasLoudWindow F W'' (e / 2) d A := by
  obtain ⟨t, ht, ⟨k, hk, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ := hU
  · exact .inl (hasLoudWindow_of_lt (hD.trans ht) (fun _ => by linarith) he)
  · exact .inl (hasLoudWindow_of_lt (hD.trans ht) (by simp) he)
  · exact .inr (hasLoudWindow_of_lt (X := X.swap) (hD.trans ht) (by simp) he)

end Window

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] [T2Space L] [SigmaCompactSpace L] [BoundarylessManifold I₁ L]
  [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [T2Space R] [SigmaCompactSpace R] [BoundarylessManifold I₂ R] [MeasurableSpace R] [BorelSpace R]
  {P' : Perturbation F'} {P'' : Perturbation F''} [J.Boundaryless] [Finite η] [Finite κ] [Finite κ']
  [∀ k, ConnectedSpace (K k).Slice] [∀ k, ConnectedSpace (N k).Slice]
  [∀ k, ConnectedSpace (N' k).Slice]
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, BoundarylessManifold I (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P : ∀ i, Perturbation (F i)}

section Velocity

variable {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ'']
  [NormedSpace ℝ Φ''] {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  (h : IsStretching l X W' W'' W (P'.family Λ') (P''.family Λ'')
    (fun i => (P i).family (Λ' × Λ'')) c' c'' c) (hK : ∀ k, (K k).term.IsRegular)
  (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
  {S : ∀ i, Set (M i → FormSpace)} (hS : ∀ i, ∀ A ∈ S i, (F i).theory.IsField A)
  (hL : ∀ i, ∀ A ∈ S i, ∃ L, (P i).problem.IsLinearization ((), A) L)
  (hS' : W'.HasLimitsBefore l P' (range Sum.inl) (fun i => 2 * r i) fun i =>
    {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'})
  (hS'' : W''.HasLimitsBefore l P'' (range Sum.inl) (fun i => 2 * r i) fun i =>
    {B' | ∃ A ∈ S i, ∃ B, (X i).HasHalves F' F'' A B B'})
include h hK hN hN' hS hL hS' hS''

/-- **Solutions with a loud window far from the cores** have a velocity there which is exponentially
near to a tangent vector. -/
theorem IsStretching.exists_hasNearVelocity_of_loud (q : ℕ) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∃ D : ℕ, ∀ᶠ i in l, ∀ A ∈ S i, ∀ B B', (X i).HasHalves F' F'' A B B' →
      ∀ (a : ℝ) (d : ℕ), D ≤ d →
        ((X i).HasLoudWindow (F i) W' (ENNReal.ofReal a ^ 2) (2 * d) A → ∃ k j, 2 * d ≤ j ∧
          (k ∈ range Sum.inl → (j + 2 * d : ℝ) ≤ 2 * r i) ∧
            (X i).HasNearVelocity W' (P i) A B k j d q a (C * Real.exp (-δ * d))) ∧
        ((X i).swap.HasLoudWindow (F i) W'' (ENNReal.ofReal a ^ 2) (2 * d) A → ∃ k j, 2 * d ≤ j ∧
          (k ∈ range Sum.inl → (j + 2 * d : ℝ) ≤ 2 * r i) ∧
            (X i).swap.HasNearVelocity W'' (P i) A B' k j d q a (C * Real.exp (-δ * d))) := by
  obtain ⟨e, he, hv⟩ := h.exists_hasNearVelocity hK hN hN' hS hL hS' hS''
  obtain ⟨C₁, hC₁⟩ := hS'.exists_lintegral_le
  obtain ⟨C₂, hC₂⟩ := hS''.exists_lintegral_le
  obtain ⟨m₁, hm₁⟩ := W'.exists_isQuietBefore C₁ he
  obtain ⟨m₂, hm₂⟩ := W''.exists_isQuietBefore C₂ he
  obtain ⟨δ, hδ, C, D, hv⟩ := hv (max m₁ m₂) q
  refine ⟨δ, hδ, C, max D 2, ?_⟩
  filter_upwards [hv, hC₁, hC₂, h.tendsto.eventually_gt_atTop 1]
    with i hv hC₁ hC₂ hr A hA B B' hB a d hd
  have hX := h.joinsEnds i
  obtain ⟨Y, hYm, hY, -⟩ := hm₁ (range Sum.inl) (2 * r i) B (hC₁ _ ⟨A, hA, _, hB⟩)
  obtain ⟨Y', hYm', hY', -⟩ := hm₂ (range Sum.inl) (2 * r i) B' (hC₂ _ ⟨A, hA, _, hB⟩)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast (le_max_right D 2).trans hd
  refine ⟨fun ⟨k, j, hj, hk, ha⟩ => ⟨k, j, hj, by exact_mod_cast hk, ?_⟩,
    fun ⟨k, j, hj, hk, ha⟩ => ⟨k, j, hj, by exact_mod_cast hk, ?_⟩⟩
  · push_cast at hk
    rw [hB.lintegral_window hX.isIdentification_left hX.isEndTime_left (hS i A hA).1 hr (by omega)
      fun h => by linarith [hk h]] at ha
    exact (hv A hA B B' hB j d ((le_max_left _ _).trans hd) (by omega) a).1 Y hY
      (hYm.trans (le_max_left _ _)) k (fun h => by linarith [hk h]) ha
  · push_cast at hk
    rw [hB.swap.lintegral_window hX.isIdentification_right hX.isEndTime_right (hS i A hA).1 hr
      (by omega) fun h => by linarith [hk h]] at ha
    exact (hv A hA B B' hB j d ((le_max_left _ _).trans hd) (by omega) a).2 Y' hY'
      (hYm'.trans (le_max_right _ _)) k (fun h => by linarith [hk h]) ha

/-- **Solutions with a loud window far from the cores** have a unit tangent vector which is
exponentially small near the cores. -/
theorem IsStretching.exists_hasTangentNear {e : ℝ≥0∞} (he : 0 < e) :
    ∃ δ > 0, ∃ C : ℝ≥0, ∃ D : ℕ, ∀ᶠ i in l, ∀ A ∈ S i, ∀ d : ℕ, D ≤ d →
      ((X i).HasLoudWindow (F i) W' e (2 * d) A ∨
        (X i).swap.HasLoudWindow (F i) W'' e (2 * d) A) →
      ∃ V, (∀ n : ℕ, n + 1 < d →
        Disjoint ((X i).left '' ((X i).left.source ∩ {x | W'.time x ≤ n}) ∪
          (X i).right '' ((X i).right.source ∩ {x | W''.time x ≤ n})) V) ∧
        (P i).HasTangentNear A V (ENNReal.ofReal (C * Real.exp (-δ * d))) := by
  obtain ⟨c, hc, hce⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 he
  obtain ⟨a, ha, hae⟩ : ∃ a : ℝ, 0 < a ∧ ENNReal.ofReal a ^ 2 ≤ e := by
    refine ⟨√c, Real.sqrt_pos.2 (by exact_mod_cast hc), ?_⟩
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
    exact hce.le
  obtain ⟨δ, hδ, C, D, hv⟩ := h.exists_hasNearVelocity_of_loud hK hN hN' hS hL hS' hS'' 0
  have h0 : Tendsto (fun d : ℕ => C * Real.exp (-δ * d)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (neg_lt_zero.2 hδ))).const_mul (C : ℝ)
  obtain ⟨D', hD'⟩ := eventually_atTop.1 (h0.eventually_le_const (half_pos ha))
  refine ⟨δ, hδ, C / (a / 2).toNNReal, max D D', ?_⟩
  filter_upwards [hv] with i hv A hA d hd hloud
  have hX := h.joinsEnds i
  obtain ⟨B, B', hB⟩ := exists_hasHalves (X := X i) hX.isIdentification_left
    hX.isIdentification_right (hS i A hA).1
  obtain ⟨h1, h2⟩ := hv A hA B B' hB a d ((le_max_left _ _).trans hd)
  have h3 := hD' d ((le_max_right _ _).trans hd)
  have h4 : C * Real.exp (-δ * d) / (a / 2) =
      (C / (a / 2).toNNReal : ℝ≥0) * Real.exp (-δ * d) := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ (half_pos ha).le, div_mul_eq_mul_div]
  rw [← h4]
  rcases hloud with hloud | hloud
  · obtain ⟨k, j, hj, hk, h⟩ := h1 (hloud.mono hae le_rfl)
    exact ⟨_, fun n hn => disjoint_near hX.isEndTime_left hX.isEndTime_right hn hj hk,
      h.hasTangentNear ha h3⟩
  · obtain ⟨k, j, hj, hk, h⟩ := h2 (hloud.mono hae le_rfl)
    refine ⟨_, fun n hn => ?_, h.hasTangentNear ha h3⟩
    rw [union_comm]
    exact disjoint_near (X := (X i).swap) hX.isEndTime_right hX.isEndTime_left hn hj hk

end Velocity

variable [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] {x : ∀ k, (N k).CriticalClass}
  {y : ∀ k, (N' k).CriticalClass}

omit [∀ k, ConnectedSpace (K k).Slice] [∀ k, ConnectedSpace (N k).Slice]
  [∀ k, ConnectedSpace (N' k).Slice] in
/-- **Integrals of products of forms** over the solutions with much energy far from the cores are
small, for all long necks. -/
theorem IsStretching.exists_lintegral_farWindows_le
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) {k j : ℕ}
    (hkj : k + j ≤ 7) (hP' : W'.IsRegularUpTo P' (k + j : ℕ))
    (hP'' : W''.IsRegularUpTo P'' (k + j : ℕ))
    (hP : ∀ᶠ i in l, (W i).IsRegularUpTo (P i) (k + j : ℕ))
    {Ω' : SectionForm L FormSpace k} {dΩ' : SectionForm L FormSpace (k + 1)}
    {Ω'' : SectionForm R FormSpace j} {dΩ'' : SectionForm R FormSpace (j + 1)}
    (hΩ' : F'.IsIntegrand (W'.solutions P') Ω' dΩ')
    (hΩ'' : F''.IsIntegrand (W''.solutions P'') Ω'' dΩ'') {U : ∀ i, Set (M i → FormSpace)}
    (o : ∀ i, ((P i).family Unit).Signs (U i)) {e δ : ℝ≥0∞} (he : 0 < e) (hδ : 0 < δ) :
    ∃ D : ℝ, ∀ᶠ i in l,
      ∫⁻ q in {q | ∃ U ∈ (X i).farWindows W' W'' D, e <
        ∫⁻ x in U, (F i).endDensity (fun _ => 1) q.exists_mk_eq.choose.field x ∂(T i).volume},
          ‖(P i).problem.value (o i).sgn (((X i).wedge Ω' Ω'').onPairs Unit)
            (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field)‖ₑ
              ∂(P i).problem.volume ((W i).ofDimension (P i).problem (Sum.rec x y) (k + j : ℕ))
                (k + j) ≤ δ := by
  have hcK (k) : ConnectedSpace (K k).Slice := (hP'.isMorse (.inl k)).connectedSpace
  have hcN (k) : ConnectedSpace (N k).Slice := (hP'.isMorse (.inr k)).connectedSpace
  have hcN' (k) : ConnectedSpace (N' k).Slice := (hP''.isMorse (.inr k)).connectedSpace
  have hK (k) : (K k).term.IsRegular := (hP'.isMorse (.inl k)).isRegular
  have hN (k) : (N k).term.IsRegular := (hP'.isMorse (.inr k)).isRegular
  have hN' (k) : (N' k).term.IsRegular := (hP''.isMorse (.inr k)).isRegular
  let S (i : ι) : Set (M i → FormSpace) := {A | 1 < r i ∧ ∃ x, ((), A) ∈
    (P i).problem.solutions ((W i).ofDimension (P i).problem x (k + j : ℕ))}
  obtain ⟨hS', hS''⟩ := h.hasLimitsBefore hL hR hE hE₁ hE₂ hE' hP' hP'' (Int.natCast_nonneg _)
    (by exact_mod_cast hkj) (S := S) fun i A hA => hA
  have hxy : ∀ᶠ i in l, ∀ A, ((), A) ∈ (P i).problem.solutions
      ((W i).ofDimension (P i).problem (Sum.rec x y) (k + j : ℕ)) → A ∈ S i :=
    (h.tendsto.eventually_gt_atTop 1).mono fun i hi A hA => ⟨hi, _, hA⟩
  have hF (i A) (hA : A ∈ S i) : (F i).theory.IsField A := hA.2.choose_spec.1.isField
  obtain ⟨ρ, V, hρ, hV⟩ := h.exists_volume_ball_le hK hN hN' hE hP le_rfl (fun i A hA =>
    Perturbation.isSolution_of_problem hA.2.choose_spec.1) hxy hS' hS''
  obtain ⟨e₀, he₀, h1⟩ := h.exists_lintegral_far_le hK hN hN' (fun i A hA => (hF i A hA).1) hS' hS''
    (hxy.mono fun i hi z => hi _ z.2) hρ hV
  have he' : 0 < min e₀ (e / 2) := lt_min he₀ (ENNReal.half_pos he.ne')
  obtain ⟨G, m, q, h1⟩ := h1 _ (min_le_left _ _) he'
  obtain ⟨δ', hδ', C, D₀, h2⟩ := h.exists_hasTangentNear hK hN hN' hF (fun i A hA =>
    let ⟨_, _, hx⟩ := hA; ⟨_, hx.2.2.choose_spec.1⟩) hS' hS'' he'
  obtain ⟨B, hB⟩ := h.exists_isFormBound hL hR hE hE₁ hE₂ hE' (x := x) (y := y) hkj hP' hP'' hΩ'
    hΩ''
  set C' : ℝ≥0 := ⟨(C + 1) * Real.exp (D₀ + 2), by positivity⟩
  have h3 : Tendsto (fun D => B * placesTail (G * C') (min δ' 1 / 2) m q D) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (tendsto_placesTail (half_pos (lt_min hδ' one_pos)) (G * C') m q) (.inr ENNReal.coe_ne_top)
  obtain ⟨D, hD⟩ := (h3.eventually_le_const hδ).exists
  refine ⟨D + 1, ?_⟩
  filter_upwards [h1, h2, hB, hxy, hP] with i h1 h2 hB hxy hP
  refine (lintegral_mono_set fun q hq => ?_).trans ((h1 _ B C' (min δ' 1 / 2) (fun q d hd => ?_)
    D).trans hD)
  · obtain ⟨U, hU, hUe⟩ := hq
    exact .inr ((hasLoudWindow_of_farWindows le_rfl hU hUe).imp (·.mono (min_le_right _ _) le_rfl)
      (·.mono (min_le_right _ _) le_rfl))
  · obtain ⟨C₀, hC₀⟩ := (W i).isEndSystem.exists_isSobolevPiece_univ
    have hC₀ := (F i).imaginaryForms.isEmbedded hC₀
    have hA := hxy _ q.exists_mk_eq.choose.2
    have hreg := hP.isRegularPoint le_rfl q.exists_mk_eq.choose
    refine (Perturbation.enorm_value_le hreg (hF i _ hA) hC₀ (o i) _).trans
      (hB.enorm_le_exp hC₀ q.exists_mk_eq.choose.2 (hF i _ hA) hreg hδ' fun hd0 => ?_)
    exact h2 _ hA (d / 2) (by omega) ((hd.resolve_left (by omega)).imp
      (·.mono le_rfl (Nat.mul_div_le d 2)) (·.mono le_rfl (Nat.mul_div_le d 2)))

end FurtherProofs.InstantonKnot.LongNeck
