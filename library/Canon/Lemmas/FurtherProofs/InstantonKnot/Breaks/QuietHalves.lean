/-
Solutions on longer and longer necks with little energy in each window far from the cores.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.CalmHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.QuietSegments
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FarWindows

/-!
# Solutions with little energy in each window far from the cores

On longer and longer necks let solutions have little energy in each window of length one which is
far from the cores.  Then they lose nothing on the ends and on the necks.  So their limits on both
halves are calm if their dimension is less than eight.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsBrokenAfter.eq_zero_of_isQuietEnergy`: an
  end.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.eq_zero_of_isQuietEnergy`: all ends and
  necks.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isCalmLimit_of_isQuietEnergy`: the
  limits.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {ι : Type*} {e : ℝ}

/-- One energy for finitely many slices. -/
theorem SliceDatum.exists_forall_isQuietEnergy {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
    [∀ k, ConnectedSpace (N k).Slice] (hN : ∀ k, (N k).term.IsRegular) :
    ∃ e > 0, ∀ k, (N k).IsQuietEnergy e := by
  choose e he h using fun k => exists_isQuietEnergy (hN k)
  obtain ⟨e₀, h0, h1⟩ := ((eventually_all.2 fun k => nhdsWithin_le_nhds
    (eventually_le_nhds (he k))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨e₀, h1, fun k => (h k).mono (h0 k)⟩

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {k : κ} [ConnectedSpace (N k).Slice] {l : Filter ι} [l.NeBot]
  {A : ι → M → FormSpace} {t : ι → ℝ} {s s' : (N k).CriticalClass} {q : ℝ}

/-- **Solutions with little energy in each window of an end** lose nothing there. -/
theorem QuaternionBundle.Ends.IsBrokenAfter.eq_zero_of_isQuietEnergy
    (h : W.IsBrokenAfter l A t k s s' q) (ht : Tendsto t l atTop) (hN : (N k).term.IsRegular)
    (hA : ∀ n, F.IsConnection (A n)) (hR : ∃ R, ∀ᶠ n in l, (W.toEnd k).IsSolutionAfter (A n) R)
    (he : (N k).IsQuietEnergy e) (he0 : 0 ≤ e)
    (hw : ∃ D, ∀ᶠ n in l, ∀ τ ≥ D, ∫⁻ x in W.piece k (Ico τ (τ + 1)),
      F.endDensity W.time (A n) x ∂T.volume ≤ ENNReal.ofReal e) : q = 0 ∧ s = s' := by
  obtain ⟨B, b, hBA, -, h⟩ := h
  obtain ⟨R, hR⟩ := hR
  obtain ⟨D, hD⟩ := hw
  have hB (n : ι) : (N k).bundle.cylinder.IsConnection (B n) := by
    split_ifs at h
    all_goals
      cases h with
      | calm h => exact h.isConnection n
      | step h _ _ _ _ => exact h.isConnection n
  have hBA' (n : ι) (p : ℝ × (N k).Slice) (hp : 1 < ε k * p.1) :
      B n =ᶠ[𝓝 p] A n ∘ (W.endAt k).map := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hp]
      with p' hp' using hBA n p' (le_of_lt hp')
  have hsol : ∀ᶠ n in l, (N k).term.IsSolutionOn {τ | max R 1 < ε k * τ} (B n) := by
    filter_upwards [hR] with n hn
    refine ⟨hB n, fun τ (hτ : max R 1 < ε k * τ) y i => ?_⟩
    obtain ⟨h1, h2⟩ := max_lt_iff.1 hτ
    obtain ⟨C, -, hCA, hC⟩ := W.exists_isConnection (k := k) (hA n)
    obtain ⟨h3, h4⟩ := hC τ h2.le
    have h5 (y : (N k).Slice) : B n =ᶠ[𝓝 (τ, y)] C := (hBA' n (τ, y) h2).trans (hCA _ h2.le).symm
    have h6 : timeSlice (B n) τ = timeSlice C τ := funext fun y => by
      rw [timeSlice, timeSlice, (h5 y).eq_of_nhds]
    have h7 : (N k).bundle.cylinder.selfDualCurvature (B n) i (τ, y) =
        (N k).bundle.cylinder.selfDualCurvature C i (τ, y) := by
      simp only [selfDualCurvature, curvature_congr (h5 y)]
    rw [h7, h6, h3, h4]
    exact hn τ y h1 i
  have hE : ∀ᶠ n in l, ∀ τ ≥ t n,
      ∫ s in τ..(τ + 1), (N k).bundle.sliceEnergy (B n) (ε k * s) ≤ e := by
    filter_upwards [hD, ht.eventually_ge_atTop (max D 1)] with n hn h1 τ hτ
    obtain ⟨h2, h3⟩ := max_le_iff.1 h1
    have h4 := hn τ (h2.trans hτ)
    rwa [← Ends.ofReal_integral_sliceEnergy (hA n) (hB n) (by linarith) (by linarith)
      fun p hp => hBA' n p ((h3.trans hτ).trans_lt hp), ENNReal.ofReal_le_ofReal_iff he0] at h4
  rcases mul_self_eq_one_iff.1 (W.sign_mul_self k) with hk | hk
  · rw [hk, if_pos one_pos] at h
    simp only [hk, one_mul] at hsol hE
    obtain ⟨h1, h2, -⟩ := he.isCalmBetween_of_isChain hN (hE.mono fun n hn τ h1 _ => hn τ h1) h hB
      fun r => by
        filter_upwards [hsol, ht.eventually_ge_atTop (max R 1 + r)] with n hn h1
        exact hn.mono fun τ hτ => by
          have := hτ.1
          exact (by linarith : max R 1 < τ)
    exact ⟨h1, h2⟩
  · rw [hk, if_neg (by norm_num)] at h
    simp only [hk, neg_one_mul] at hsol hE
    obtain ⟨h1, h2, -⟩ := he.isCalmBetween_of_isChain hN (hE.mono fun n hn τ _ h1 => by
      have h2 := hn (-(τ + 1)) (by linarith)
      rwa [intervalIntegral.integral_comp_neg fun s => (N k).bundle.sliceEnergy (B n) s,
        neg_neg, show -(-(τ + 1) + 1) = τ by ring] at h2) h hB
      fun r => by
        filter_upwards [hsol, ht.eventually_ge_atTop (max R 1 + r)] with n hn h1
        exact hn.mono fun τ hτ => by
          have := hτ.2
          exact (by linarith : max R 1 < -τ)
    exact ⟨h1, h2.symm⟩

end End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*} [TopologicalSpace R]
  [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {Λ' Λ'' Φ' Φ'' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
  [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Λ'} {Q'' : Family F'' Λ''}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)}

namespace LongNeck.IsStretching

section Quiet

variable {l : Filter ι} [l.NeBot] {B : ι → L → FormSpace} {B' : ι → R → FormSpace} {t t' : ι → ℝ}
  {x : ∀ k, (N k).CriticalClass} {y : ∀ k, (N' k).CriticalClass} {z' : Λ' × (L → FormSpace)}
  {z'' : Λ'' × (R → FormSpace)} {u : ∀ k, (Sum.elim K N k).CriticalClass}
  {v : ∀ k, (Sum.elim K N' k).CriticalClass} {m m' : ℕ} {q : κ → ℝ} {q' : κ' → ℝ} {p : η → ℝ}

/-- **Solutions with little energy in each window far from the cores** lose nothing. -/
theorem eq_zero_of_isQuietEnergy (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hr : ∀ i, 1 < r i) (hK : ∀ k, (K k).IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k, (N' k).IsMorse) (hz : ∀ i, (F i).IsConnection (z i).2)
    (h0 : ∀ i, ((Q i).problem (c i)).equation (z i) = 0)
    (hb : IsBrokenLimit W' W'' F X (Q'.problem c') (Q''.problem c'') l z B B' t t' x y z' z'' u v m
      m' q q' p) (he0 : 0 ≤ e) (hKe : ∀ k, (K k).IsQuietEnergy e) (hNe : ∀ k, (N k).IsQuietEnergy e)
    (hNe' : ∀ k, (N' k).IsQuietEnergy e)
    (hw : ∃ D, ∀ᶠ i in l, ∀ U ∈ (X i).farWindows W' W'' D,
      ∫⁻ x in U, (F i).endDensity (fun _ => 1) (z i).2 x ∂(T i).volume ≤ ENNReal.ofReal e) :
    (∀ k, q k = 0 ∧ u (.inr k) = x k) ∧ (∀ k, q' k = 0 ∧ v (.inr k) = y k) ∧
      ∀ k, p k = 0 ∧ u (.inl k) = v (.inl k) := by
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have hs := (h.joinsEnds i₀).isEndTime_left
  have hs' := (h.joinsEnds i₀).isEndTime_right
  obtain ⟨R₁, hR₁, h₁⟩ := h.isCylindrical_left.isAdapted.exists_forall_selfDualCurvature_add
  obtain ⟨R₂, hR₂, h₂⟩ := h.isCylindrical_right.isAdapted.exists_forall_selfDualCurvature_add
  obtain ⟨D, hD⟩ := hw
  have h3 := hD.mono fun i hi (τ : ℝ) (hτ : max D 1 ≤ τ) =>
    (h.joinsEnds i).lintegral_piece_le (hz i) (hb.hasHalves i) (hr i) (le_max_right D 1)
      (fun U hU => hi U ((X i).farWindows_anti W' W'' (le_max_left D 1) hU)) hτ
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩
  · have : ConnectedSpace (Sum.elim K N (.inr k)).Slice := (hN k).connectedSpace
    exact (hb.left.isBrokenAfter k).eq_zero_of_isQuietEnergy hb.left.tendsto (hN k).isRegular
      (fun i => (hb.hasHalves i).isConnection_left)
      ⟨R₁, .of_forall fun i τ y (hτ : R₁ < ε k * τ) j =>
        h₁ _ _ (hb.hasHalves i).isConnection_left (.inr k) τ y hτ ((hb.hasHalves i).equation_eq_zero
          (h.isGluedProblem i).left (hz i) (h0 i) (hr i)
            ((hs.apply_inr k (hR₁.trans_lt hτ)).trans_lt (by linarith [hr i]))) j⟩ (hNe k) he0
      ⟨_, h3.mono fun i hi τ hτ => (hi τ hτ).2.1 k⟩
  · have : ConnectedSpace (Sum.elim K N' (.inr k)).Slice := (hN' k).connectedSpace
    exact (hb.right.isBrokenAfter k).eq_zero_of_isQuietEnergy hb.right.tendsto (hN' k).isRegular
      (fun i => (hb.hasHalves i).isConnection_right)
      ⟨R₂, .of_forall fun i τ y (hτ : R₂ < ε' k * τ) j =>
        h₂ _ _ (hb.hasHalves i).isConnection_right (.inr k) τ y hτ
          ((hb.hasHalves i).swap.equation_eq_zero (h.isGluedProblem i).right (hz i) (h0 i) (hr i)
            ((hs'.apply_inr k (hR₂.trans_lt hτ)).trans_lt (by linarith [hr i]))) j⟩ (hNe' k) he0
      ⟨_, h3.mono fun i hi τ hτ => (hi τ hτ).2.2 k⟩
  · have : ConnectedSpace (K k).Slice := (hK k).connectedSpace
    obtain ⟨C, hCB, hCs, hC⟩ := hb.exists_isChain k
    obtain ⟨h4, h5, -⟩ := (hKe k).isCalmBetween_of_isChain (hK k).isRegular (by
      filter_upwards [h3, hb.left.tendsto.eventually_ge_atTop (max D 1),
        hb.right.tendsto.eventually_ge_atTop (max D 1 + 5)] with i hi h4 h5 τ h6 h7
      have h8 := (Ends.ofReal_integral_sliceEnergy (W := W') (k := .inl k)
        (hb.hasHalves i).isConnection_left (hCs.isConnection i) (a := τ) (b := τ + 1)
          (by linarith [le_max_right D 1]) (by linarith) fun q (hq : τ < 1 * q.1) => hCB i q
            (by linarith [le_max_right D 1])).trans_le ((hi τ (h4.trans h6)).1 k (by linarith))
      have h9 : ∫ s in τ..(τ + 1), (K k).bundle.sliceEnergy (C i) (1 * s) ≤ e :=
        (ENNReal.ofReal_le_ofReal_iff he0).1 h8
      simpa only [one_mul] using h9) hC hCs.isConnection hCs.isSolutionOn
    exact ⟨h4, h5⟩

end Quiet

variable [T2Space L] [T2Space R] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [Finite η]
  [Finite κ] [Finite κ'] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ''] [Subsingleton Φ']
  [Subsingleton Φ''] {l : Ultrafilter ι} {x : ∀ k, (N k).CriticalClass}
  {y : ∀ k, (N' k).CriticalClass}

/-- **Solutions with little energy in each window far from the cores** converge on both halves with
no loss if their dimension is less than eight. -/
theorem exists_isCalmLimit_of_isQuietEnergy (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hr : ∀ i, 1 < r i) (hK : ∀ k, (K k).IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k, (N' k).IsMorse)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
    (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3) {U' : Set Λ'}
    {U'' : Set Λ''} (hQ' : Q'.IsRegularOver W' c' U' 0) (hQ'' : Q''.IsRegularOver W'' c'' U'' 0)
    (he0 : 0 ≤ e) (hKe : ∀ k, (K k).IsQuietEnergy e) (hNe : ∀ k, (N k).IsQuietEnergy e)
    (hNe' : ∀ k, (N' k).IsQuietEnergy e) {d : ℕ} (hd : d ≤ 7)
    (hz : ∀ i, z i ∈ ((Q i).problem (c i)).solutions
      ((W i).ofDimension ((Q i).problem (c i)) (Sum.rec x y) d) ∧
        (z i).1 ∈ closure U' ×ˢ closure U'')
    (hw : ∃ D, ∀ᶠ i in l, ∀ U ∈ (X i).farWindows W' W'' D,
      ∫⁻ x in U, (F i).endDensity (fun _ => 1) (z i).2 x ∂(T i).volume ≤ ENNReal.ofReal e) :
    ∃ (w : ∀ k, (K k).CriticalClass) (d' d'' : ℕ), d' + d'' = d ∧
      ∃ z' ∈ (Q'.problem c').solutions (W'.ofDimension (Q'.problem c') (Sum.rec w x) d'),
      ∃ z'' ∈ (Q''.problem c'').solutions (W''.ofDimension (Q''.problem c'') (Sum.rec w y) d''),
        Tendsto (fun i => (z i).1) l (𝓝 (z'.1, z''.1)) ∧
        Tendsto (fun i => (F i).charge (z i).2) l (𝓝 (F'.charge z'.2 + F''.charge z''.2)) ∧
        ∃ B B', (∀ i, (X i).HasHalves F' F'' (z i).2 (B i) (B' i)) ∧
          W'.IsCalmLimit l r B z'.2 (Sum.rec w x) s ∧
            W''.IsCalmLimit l r B' z''.2 (Sum.rec w y) s' := by
  obtain ⟨B, B', t, t', z', z'', u, v, m, m', q, q', p, d', d'', e', hb, h1, -, h2, g1, -, g2, h3,
    h4, h5⟩ := h.exists_hasDimension hr hK hN hN' hL hR hE hE₁ hE₂ hE'
      (finrank_zero_of_subsingleton.trans_le (by norm_num))
      (finrank_zero_of_subsingleton.trans_le (by norm_num)) hQ' hQ''
      (fun i => (hz i).1.1.isField) (fun i => (hz i).1.1.equation_eq_zero) (fun i => (hz i).1.2.1)
      (fun i => (hz i).2) (fun i => (hz i).1.2.2) ⟨d, fun _ => le_rfl⟩
  obtain ⟨h6, h7, h8⟩ := h.eq_zero_of_isQuietEnergy hr hK hN hN' (fun i => (hz i).1.1.isField.1)
    (fun i => (hz i).1.1.equation_eq_zero) hb he0 hKe hNe hNe' hw
  obtain rfl := h5 h6 h7 h8
  obtain ⟨i, hi⟩ := h3.exists
  lift d' to ℕ using h2 (Subsingleton.elim _ _)
  lift d'' to ℕ using g2 (Subsingleton.elim _ _)
  obtain ⟨rfl, rfl, rfl⟩ : m = 0 ∧ m' = 0 ∧ d' + d'' = d := by omega
  obtain ⟨w, hw₁, hw₂⟩ := h4 rfl rfl rfl
  refine ⟨w, d', d'', rfl, z', ⟨⟨hb.left.isField, hb.left.equation_eq_zero, Subsingleton.elim _ _⟩,
    hw₁.mem_withLimits, h1⟩, z'', ⟨⟨hb.right.isField, hb.right.equation_eq_zero,
      Subsingleton.elim _ _⟩, hw₂.mem_withLimits, g1⟩,
        hb.left.tendsto_fst.prodMk_nhds hb.right.tendsto_fst, ?_, B, B', hb.hasHalves, hw₁, hw₂⟩
  simpa only [fun k => (h6 k).1, fun k => (h7 k).1, fun k => (h8 k).1, finsum_zero, Nat.cast_zero,
    add_zero] using hb.tendsto_charge

end LongNeck.IsStretching

end FurtherProofs.InstantonKnot
