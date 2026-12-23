/-
Solutions on four-manifolds with longer and longer necks have limits on both halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ExistsChain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.HalfLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckBound

/-!
# Limits on longer and longer necks

Solutions with bounded charge on four-manifolds with longer and longer necks have limits on both
halves, up to bubbles.  In the necks and on the other ends they lose trajectories.

## Main definition and result

* `FurtherProofs.InstantonKnot.LongNeck.IsBrokenLimit`: the limits.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.exists_isBrokenLimit`: they exist.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}

section End

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] {T' : MetricFrame I₁ L 4} {F' : QuaternionBundle T'}
  {N : SliceDatum J} {ε : ℝ} {e : F.EndAt N ε} {e' : F'.EndAt N ε} {j : OpenPartialHomeomorph L M}
  {A : M → FormSpace} {B : L → FormSpace}
  (he : ∀ p : ℝ × N.Slice, 0 < ε * p.1 → e.map p = j (e'.map p))
  (hB : ∀ p : ℝ × N.Slice, 0 < ε * p.1 → e'.map p ∈ j.source ∧ B =ᶠ[𝓝 (e'.map p)] A ∘ j)

include he hB in
/-- The slices on an end of one half and on this end of the whole. -/
private theorem slice_eq_of_comp (hε : ε * ε = 1) {t : ℝ} (ht : 0 < ε * t) :
    (e.toEnd hε).slice A t = (e'.toEnd hε).slice B t := funext fun y => by
  have h1 : A (e.map (t, y)) = B (e'.map (t, y)) := by
    rw [he _ ht]
    exact (hB (t, y) ht).2.eq_of_nhds.symm
  exact congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) h1

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E₁] [BoundarylessManifold I M]
  [BoundarylessManifold I₁ L]

include he hB in
/-- The equation on an end of one half gives the equation on this end of the whole. -/
private theorem isSolutionAfter_of_comp (hε : ε * ε = 1)
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hA : F.IsConnection A) {R : ℝ}
    (hR : 0 ≤ R) (h : (e'.toEnd hε).IsSolutionAfter B R) : (e.toEnd hε).IsSolutionAfter A R :=
  fun t y ht i => by
    have h0 : 0 < ε * t := hR.trans_lt ht
    obtain ⟨h1, h2⟩ := hB (t, y) h0
    rw [slice_eq_of_comp he hB hε h0]
    refine (congrArg (· + _) ?_).trans (h t y ht i)
    show F.selfDualCurvature A i (e.map (t, y)) = F'.selfDualCurvature B i (e'.map (t, y))
    rw [he _ h0, ← selfDualCurvature_comp hj h1 (hA.1.isDiffAt _)]
    simp only [selfDualCurvature, curvature_congr h2]

end End

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} [J.Boundaryless] [I.Boundaryless] [I₁.Boundaryless]
  [I₂.Boundaryless] {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  [MeasurableSpace L] [BorelSpace L] {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ}
  {s' : R → ℝ} {η κ κ' : Type*} [Finite κ] [Finite κ'] {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} [∀ k, ConnectedSpace (N k).Slice]
  [∀ k, ConnectedSpace (N' k).Slice] {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {Λ' Λ'' Φ' Φ'' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {Q' : Family F' Λ'} {Q'' : Family F'' Λ''} {c' : Λ' → (L → FormSpace) → Φ'}
  {c'' : Λ'' → (R → FormSpace) → Φ''}

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {P : Problem F.theory (Λ' × Λ'') (Φ' × Φ'')}

/-- The outer ends of a solution, seen from the halves. -/
private theorem exists_isNearAfter (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (hP : X.IsGluedProblem P (Q'.problem c') (Q''.problem c'')) (hr : 1 < r)
    (hQ' : Q'.IsAdapted W') (hQ'' : Q''.IsAdapted W'') (hN : ∀ k, (N k).term.IsRegular)
    (hN' : ∀ k, (N' k).term.IsRegular) {z : (Λ' × Λ'') × (M → FormSpace)}
    (hz : F.IsConnection z.2) (h0 : P.equation z = 0) {x : ∀ k, (Sum.elim N N' k).CriticalClass}
    (hx : z.2 ∈ W.withLimits x) {B : L → FormSpace} {B' : R → FormSpace}
    (hB : X.HasHalves F' F'' z.2 B B') : Integrable (F.chargeDensity z.2) T.volume ∧
      (∀ k, (∀ δ > 0, ∃ R, W'.IsNearAfter B (.inr k) (x (.inl k)) δ R) ∧
        IntegrableOn (fun p => F'.chargeDensity B ((W'.endAt (.inr k)).map p)) {p | 0 < ε k * p.1}
          (N k).frame.cylinder.volume) ∧
      ∀ k, (∀ δ > 0, ∃ R, W''.IsNearAfter B' (.inr k) (x (.inr k)) δ R) ∧
        IntegrableOn (fun p => F''.chargeDensity B' ((W''.endAt (.inr k)).map p))
          {p | 0 < ε' k * p.1} (N' k).frame.cylinder.volume := by
  obtain ⟨R₁, hR₁, h₁⟩ := hQ'.exists_forall_selfDualCurvature_add
  obtain ⟨R₂, hR₂, h₂⟩ := hQ''.exists_forall_selfDualCurvature_add
  have hc : ∀ k, ConnectedSpace (Sum.elim N N' k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (N k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N' k).Slice)
  have hg : ∀ k, (Sum.elim N N' k).term.IsRegular := Sum.rec hN hN'
  -- the ends of the halves
  have h3 (k : κ) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) : s ((W'.endAt (.inr k)).map p) = -1 :=
    hX.isEndTime_left.apply_inr k hp
  have h4 (k : κ') (p : ℝ × (N' k).Slice) (hp : 0 < ε' k * p.1) :
      s' ((W''.endAt (.inr k)).map p) = -1 := hX.isEndTime_right.apply_inr k hp
  have h5 (k : κ) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) : (W'.endAt (.inr k)).map p ∈
      X.left.source ∧ B =ᶠ[𝓝 ((W'.endAt (.inr k)).map p)] z.2 ∘ X.left := by
    rw [X.isNeckHalf_left.source_eq]
    exact ⟨(h3 k p hp).trans_lt (by linarith),
      hB.eventuallyEq_left _ ((h3 k p hp).trans_le (by linarith))⟩
  have h6 (k : κ') (p : ℝ × (N' k).Slice) (hp : 0 < ε' k * p.1) : (W''.endAt (.inr k)).map p ∈
      X.right.source ∧ B' =ᶠ[𝓝 ((W''.endAt (.inr k)).map p)] z.2 ∘ X.right := by
    rw [X.isNeckHalf_right.source_eq]
    exact ⟨(h4 k p hp).trans_lt (by linarith),
      hB.eventuallyEq_right _ ((h4 k p hp).trans_le (by linarith))⟩
  have h7 (k : κ) : (W.toEnd (.inl k)).IsSolutionAfter z.2 R₁ :=
    isSolutionAfter_of_comp (e := W.endAt (.inl k)) (e' := W'.endAt (.inr k)) (hW.apply_left k)
      (h5 k) (W.sign_mul_self (.inl k)) hX.isIdentification_left hz hR₁
      fun t y ht i => h₁ _ _ hB.isConnection_left (.inr k) t y ht (hB.equation_eq_zero hP.left hz h0
        hr ((h3 k (t, y) (hR₁.trans_lt ht)).trans_lt (by linarith))) i
  have h8 (k : κ') : (W.toEnd (.inr k)).IsSolutionAfter z.2 R₂ :=
    isSolutionAfter_of_comp (e := W.endAt (.inr k)) (e' := W''.endAt (.inr k)) (hW.apply_right k)
      (h6 k) (W.sign_mul_self (.inr k)) hX.isIdentification_right hz hR₂
      fun t y ht i => h₂ _ _ hB.isConnection_right (.inr k) t y ht (hB.swap.equation_eq_zero
        hP.right hz h0 hr ((h4 k (t, y) (hR₂.trans_lt ht)).trans_lt (by linarith))) i
  have h9 : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter z.2 R :=
    Sum.rec (fun k => ⟨R₁, h7 k⟩) fun k => ⟨R₂, h8 k⟩
  have hi := Ends.integrable_chargeDensity hg hz hx h9
  refine ⟨hi, fun k => ⟨fun δ hδ => ?_, (W'.endAt (.inr k)).integrableOn_chargeDensity
    hX.isIdentification_left hz hi le_rfl (h5 k)⟩, fun k => ⟨fun δ hδ => ?_, (W''.endAt
      (.inr k)).integrableOn_chargeDensity hX.isIdentification_right hz hi le_rfl (h6 k)⟩⟩
  · obtain ⟨S, hS⟩ := W.exists_isNearAfter hz hx h9 hδ
    refine ⟨max S 1, fun t (ht : max S 1 ≤ ε k * t) => ?_⟩
    obtain ⟨h10, h11⟩ := max_le_iff.1 ht
    have h12 : (W.toEnd (.inl k)).slice z.2 t = (W'.toEnd (.inr k)).slice B t :=
      slice_eq_of_comp (e := W.endAt (.inl k)) (e' := W'.endAt (.inr k)) (hW.apply_left k) (h5 k)
        (W.sign_mul_self (.inl k)) (one_pos.trans_le h11)
    exact h12 ▸ hS (.inl k) t h10
  · obtain ⟨S, hS⟩ := W.exists_isNearAfter hz hx h9 hδ
    refine ⟨max S 1, fun t (ht : max S 1 ≤ ε' k * t) => ?_⟩
    obtain ⟨h10, h11⟩ := max_le_iff.1 ht
    have h12 : (W.toEnd (.inr k)).slice z.2 t = (W''.toEnd (.inr k)).slice B' t :=
      slice_eq_of_comp (e := W.endAt (.inr k)) (e' := W''.endAt (.inr k)) (hW.apply_right k) (h6 k)
        (W.sign_mul_self (.inr k)) (one_pos.trans_le h11)
    exact h12 ▸ hS (.inr k) t h10

end One

variable {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}

omit [J.Boundaryless] [I.Boundaryless] [I₁.Boundaryless] [I₂.Boundaryless] [Finite κ] [Finite κ']
  [∀ k, ConnectedSpace (N k).Slice] [∀ k, ConnectedSpace (N' k).Slice] in
variable (W' W'' F X) in
/-- On longer and longer necks the solutions `z i`, which are `B i` and `B' i` on the halves, have
bounded energy and the limits `z'` and `z''` there, up to `m` and `m'` bubbles.  Between the times
`t i` and `t' i` of the halves they break into chains of trajectories with the charges `p k`; on the
outer ends they lose the charges `q k` and `q' k`. -/
structure LongNeck.IsBrokenLimit (P' : Problem F'.theory Λ' Φ') (P'' : Problem F''.theory Λ'' Φ'')
    (l : Filter ι) (z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)) (B : ι → L → FormSpace)
    (B' : ι → R → FormSpace) (t t' : ι → ℝ) (x : ∀ k, (N k).CriticalClass)
    (y : ∀ k, (N' k).CriticalClass) (z' : Λ' × (L → FormSpace)) (z'' : Λ'' × (R → FormSpace))
    (u : ∀ k, (Sum.elim K N k).CriticalClass) (v : ∀ k, (Sum.elim K N' k).CriticalClass)
    (m m' : ℕ) (q : κ → ℝ) (q' : κ' → ℝ) (p : η → ℝ) : Prop where
  hasHalves (i : ι) : (X i).HasHalves F' F'' (z i).2 (B i) (B' i)
  left : W'.IsHalfLimit P' l (fun i => ((z i).1.1, B i)) t x z' u m q
  right : W''.IsHalfLimit P'' l (fun i => ((z i).1.2, B' i)) t' y z'' v m' q'
  le_left (a : ℝ) : ∀ᶠ i in l, t i + a ≤ r i / 4
  le_right (a : ℝ) : ∀ᶠ i in l, t' i + a ≤ r i / 4
  exists_isChain (k : η) : ∃ D : ι → ℝ × (K k).Slice → FormSpace,
    (∀ i (p : ℝ × (K k).Slice), 1 ≤ p.1 → D i =ᶠ[𝓝 p] B i ∘ (W'.endAt (.inl k)).map) ∧
      (K k).IsSegment l D t (fun i => 2 * r i + 6 - t' i) (u (.inl k)) (v (.inl k)) ∧
        (K k).IsChain l D (fun i => 2 * r i + 6 - t' i) (v (.inl k)) t (u (.inl k)) (p k)
  tendsto_charge : Tendsto (fun i => (F i).charge (z i).2) l (𝓝 (F'.charge z'.2 + m + ∑ᶠ k, q k +
    (F''.charge z''.2 + m' + ∑ᶠ k, q' k) + ∑ᶠ k, p k))
  exists_lintegral_le : ∃ C : ℝ≥0, ∀ᶠ i in l,
    ∫⁻ y in {y | s y < 2 * r i - 1}, F'.endDensity W'.time (B i) y ∂T'.volume ≤ C ∧
      ∫⁻ y in {y | s' y < 2 * r i - 1}, F''.endDensity W''.time (B' i) y ∂T''.volume ≤ C

variable [T2Space L] [SigmaCompactSpace L] [T2Space R] [SigmaCompactSpace R] [Finite η]
  [∀ k, ConnectedSpace (K k).Slice] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
  [∀ i, T2Space (M i)] {l : Ultrafilter ι} {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')}
  {Q : ∀ i, Family (F i) (Λ' × Λ'')} {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}

/-- **Solutions on longer and longer necks** have limits on both halves, up to bubbles.  On the
necks they break into chains of trajectories.  The times up to which they converge may tend to
infinity as slowly as one likes. -/
theorem LongNeck.IsStretching.exists_isBrokenLimit (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c)
    (hr : ∀ i, 1 < r i) (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
    (hN' : ∀ k, (N' k).term.IsRegular)
    (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
    (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y)
    {z : ∀ i, (Λ' × Λ'') × (M i → FormSpace)} (hz : ∀ i, (F i).IsConnection (z i).2)
    (h0 : ∀ i, ((Q i).problem (c i)).equation (z i) = 0)
    {l₀ : Λ' × Λ''} (hl : Tendsto (fun i => (z i).1) l (𝓝 l₀))
    {x : ∀ k, (Sum.elim N N' k).CriticalClass} (hx : ∀ i, (z i).2 ∈ (W i).withLimits x)
    (hq : ∃ q, ∀ᶠ i in l, (F i).charge (z i).2 ≤ q) {B : ι → L → FormSpace}
    {B' : ι → R → FormSpace} (hB : ∀ i, (X i).HasHalves F' F'' (z i).2 (B i) (B' i)) {ρ₀ : ι → ℝ}
    (hρ₀ : Tendsto ρ₀ l atTop) :
    ∃ t t' b b' u v m m' q q' p, (∀ a, ∀ᶠ i in l, t i + a ≤ ρ₀ i ∧ t' i + a ≤ ρ₀ i) ∧
      IsBrokenLimit W' W'' F X (Q'.problem c') (Q''.problem c'') l z B B' t t' (fun k => x (.inl k))
        (fun k => x (.inr k)) (l₀.1, b) (l₀.2, b') u v m m' q q' p := by
  have := Fintype.ofFinite η
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  have hc : ∀ k, ConnectedSpace (Sum.elim K N k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N k).Slice)
  have hc' : ∀ k, ConnectedSpace (Sum.elim K N' k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (K k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N' k).Slice)
  have hc'' : ∀ k, ConnectedSpace (Sum.elim N N' k).Slice
    | .inl k => inferInstanceAs (ConnectedSpace (N k).Slice)
    | .inr k => inferInstanceAs (ConnectedSpace (N' k).Slice)
  have hg : ∀ k, (Sum.elim K N k).term.IsRegular := Sum.rec hK hN
  have hg' : ∀ k, (Sum.elim K N' k).term.IsRegular := Sum.rec hK hN'
  obtain ⟨i₀⟩ := l.nonempty_of_neBot
  have h6 := (h.joinsEnds i₀).isEndTime_left
  have h7 := (h.joinsEnds i₀).isEndTime_right
  choose hi hx' hx'' using fun i => exists_isNearAfter (h.joinsEnds i) (h.hasOuterEnds i)
    (h.isGluedProblem i) (hr i) h.isCylindrical_left.isAdapted h.isCylindrical_right.isAdapted hN
    hN' (hz i) (h0 i) (hx i) (hB i)
  obtain ⟨C, hC⟩ := h.exists_lintegral_le hz h0 hl hi hq hB
  set ρ : ι → ℝ := fun i => min (r i / 4) (ρ₀ i)
  have hρ : Tendsto ρ l atTop := tendsto_inf_atTop _ (h.tendsto.atTop_div_const four_pos) hρ₀
  have hρr (i : ι) : ρ i ≤ r i / 4 := min_le_left _ _
  have hle (i : ι) : ρ i ≤ 2 * r i - 1 := by linarith [hρr i, hr i]
  obtain ⟨t, b, u, m, q, ht, hb⟩ := h.isCylindrical_left.isAdapted.exists_isHalfLimit (C := c')
    (N := N) (z := fun i => ((z i).1.1, B i)) (x := fun k => x (.inl k)) hL hg h6 hρ
    ((continuous_fst.tendsto l₀).comp hl) (fun i => (hB i).isConnection_left)
    (.of_forall fun i y (hy : s y < ρ i) => (hB i).equation_eq_zero (h.isGluedProblem i).left
      (hz i) (h0 i) (hr i) (by linarith [hr i, hρr i]))
    ⟨C, hC.mono fun i hi =>
      (lintegral_mono_set fun y (hy : s y < ρ i) => hy.trans_le (hle i)).trans hi.1⟩
    (fun i k => (hx' i k).1) fun i k => (hx' i k).2
  obtain ⟨t', b', u', m', q', ht', hb'⟩ := h.isCylindrical_right.isAdapted.exists_isHalfLimit
    (C := c'') (N := N') (z := fun i => ((z i).1.2, B' i)) (x := fun k => x (.inr k)) hR hg' h7 hρ
    ((continuous_snd.tendsto l₀).comp hl) (fun i => (hB i).isConnection_right)
    (.of_forall fun i y (hy : s' y < ρ i) => (hB i).swap.equation_eq_zero
      (h.isGluedProblem i).right (hz i) (h0 i) (hr i) (by linarith [hr i, hρr i]))
    ⟨C, hC.mono fun i hi =>
      (lintegral_mono_set fun y (hy : s' y < ρ i) => hy.trans_le (hle i)).trans hi.2⟩
    (fun i k => (hx'' i k).1) fun i k => (hx'' i k).2
  have ht₁ (a : ℝ) : ∀ᶠ i in l, t i + a ≤ r i / 4 := (ht a).mono fun i hi => hi.trans (hρr i)
  have ht₂ (a : ℝ) : ∀ᶠ i in l, t' i + a ≤ r i / 4 := (ht' a).mono fun i hi => hi.trans (hρr i)
  -- the necks
  have hneck (k : η) : ∃ q, ∃ D : ι → ℝ × (K k).Slice → FormSpace,
      (∀ i (p : ℝ × (K k).Slice), 1 ≤ p.1 → D i =ᶠ[𝓝 p] B i ∘ (W'.endAt (.inl k)).map) ∧
      (K k).IsSegment l D t (fun i => 2 * r i + 6 - t' i) (u (.inl k)) (u' (.inl k)) ∧
      (K k).IsChain l D (fun i => 2 * r i + 6 - t' i) (u' (.inl k)) t (u (.inl k)) q := by
    obtain ⟨R, hR, h₁⟩ := h.isCylindrical_left.isAdapted.exists_forall_selfDualCurvature_add
    obtain ⟨D, hDB, hD⟩ := LongNeck.exists_isSegment h.joinsEnds k
      (fun i => (hB i).isConnection_left) (fun i => (hB i).isConnection_right)
      (fun i => (hB i).eventuallyEq_left) (fun i => (hB i).eventuallyEq_right) hb.tendsto
      hb'.tendsto (fun a => by
        filter_upwards [ht₁ a, ht₂ 0, h.tendsto.eventually_ge_atTop 0] with i h1 h2 h3
        linarith) (u := u (.inl k)) (u' := u' (.inl k))
      (fun δ hδ => by
        obtain ⟨S, hS⟩ := hb.exists_isNear hδ
        filter_upwards [hS, hb.tendsto.eventually_ge_atTop S] with i h1 h2
        exact h1 (.inl k) (t i) (h2.trans_eq (one_mul _).symm) (one_mul _).le)
      (fun δ hδ => by
        obtain ⟨S, hS⟩ := hb'.exists_isNear hδ
        filter_upwards [hS, hb'.tendsto.eventually_ge_atTop S] with i h1 h2
        have h3 : -1 * -t' i = t' i := by ring
        exact h1 (.inl k) (-t' i) (h2.trans_eq h3.symm) h3.le)
      (W'.tendsto_lintegral_of_quiet hb.tendsto fun δ hδ => hb.exists_lintegral_le hδ)
      (W''.tendsto_lintegral_of_quiet hb'.tendsto fun δ hδ => hb'.exists_lintegral_le hδ)
      ⟨R, .of_forall fun i τ y h2 h3 => h₁ _ _ (hB i).isConnection_left (.inl k) τ y
        (h2.trans_eq (one_mul _).symm) ((hB i).equation_eq_zero (h.isGluedProblem i).left
          (hz i) (h0 i) (hr i) (h6.lt_of_lt (by linarith [hr i]) ((W'.isEndSystem.apply_map (.inl k)
            (τ, y) (((W'.endAt (.inl k)).mem_source_map (τ, y)).2 (by
              show 0 < 1 * τ
              linarith))).trans_lt (by
                show 1 * τ < 2 * r i - 1 + 3
                linarith))))⟩
    obtain ⟨p, hp, -⟩ := hD.exists_isChain (hK k) ⟨C, by
      filter_upwards [hC, ht₁ 0, ht₂ 0, h.tendsto.eventually_ge_atTop 0,
        hb.tendsto.eventually_ge_atTop 1, hb'.tendsto.eventually_ge_atTop 5]
        with i h1 h2 h3 h4 h5 h8
      have h9 := W'.ofReal_abs_integral_sliceEnergy (k := .inl k) (hB i).isConnection_left
        (hD.isConnection i) (a := t i) (b := 2 * r i + 6 - t' i) (by linarith) (by linarith)
        fun p (hp : t i < 1 * p.1) => hDB i p (by linarith)
      have h10 : ENNReal.ofReal |∫ τ in (1 * t i)..(1 * (2 * r i + 6 - t' i)),
          (K k).bundle.sliceEnergy (D i) τ| ≤ C := h9.trans_le ((lintegral_mono_set fun y hy =>
            h6.lt_of_lt (by linarith) (hy.1.2.trans_lt (by linarith))).trans h1.1)
      rw [one_mul, one_mul, ENNReal.ofReal_le_coe] at h10
      exact (le_abs_self _).trans h10⟩
    exact ⟨p, D, hDB, hD, hp⟩
  choose p D hDB hD hp using hneck
  refine ⟨t, t', b, b', u, u', m, m', q, q', p, fun a => ?_, hB, hb, hb', ht₁, ht₂,
    fun k => ⟨D k, hDB k, hD k, hp k⟩, ?_, C, hC⟩
  · filter_upwards [ht a, ht' a] with i h1 h2
    exact ⟨h1.trans (min_le_right _ _), h2.trans (min_le_right _ _)⟩
  simp only [finsum_eq_sum_of_fintype]
  refine (((hb.tendsto_charge.add (tendsto_finsetSum _ fun k _ => hb.tendsto_end k)).add
    (hb'.tendsto_charge.add (tendsto_finsetSum _ fun k _ => hb'.tendsto_end k))).add
      (tendsto_finsetSum _ fun k _ => (hp k).tendsto_charge)).congr' ?_
  filter_upwards [ht₁ 0, ht₂ 0, h.tendsto.eventually_ge_atTop 0, hb.tendsto.eventually_ge_atTop 1,
    hb'.tendsto.eventually_ge_atTop 4] with i h1 h2 h3 h4 h5
  rw [(h.joinsEnds i).charge_eq (hz i) (hi i) (hB i).isConnection_left (hB i).eventuallyEq_left
    (hB i).eventuallyEq_right (fun k => hDB k i) ⟨h4, by linarith⟩ ⟨h5, by linarith⟩]
  simp only [mul_add, Finset.mul_sum]

end FurtherProofs.InstantonKnot
