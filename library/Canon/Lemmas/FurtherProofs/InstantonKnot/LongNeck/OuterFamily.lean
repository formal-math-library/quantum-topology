/-
Families of equations on long necks, on the outer ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.ClassCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OtherMetric
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching

/-!
# Outer ends of families on long necks

On a four-manifold with a long neck the equations are those of the halves.  So they are the
equations of the slices far out on the outer ends, and the metrics are positive, if this is so on
the halves.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.IsGluedProblem.isAdapted`: the equations.
* `FurtherProofs.InstantonKnot.LongNeck.IsGluedProblem.posDef`: the metrics.
* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.isAdapted` and
  `FurtherProofs.InstantonKnot.LongNeck.IsStretching.posDef`: longer and longer necks.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- **A term on an outer end** of the left half is that of the slices if it is so on this half.  The
term `q` is `q'` on the half, where before the time `c` it may depend on the whole connection. -/
theorem isSliceTermAfter [SigmaCompactSpace L] [T2Space L] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {r c : ℝ}
    {X : LongNeck T' s T'' s' T r} {F : QuaternionBundle T}
    (hX : F'.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    {q : (M → FormSpace) → M → FormSpace} {q' : (L → FormSpace) → L → FormSpace} (hc : 0 ≤ c)
    (hcr : c < r) (h : ∀ {A A' x}, F.IsConnection A → F'.IsConnection A' → s x < 2 * r - c →
      (∀ y, max c (s y) = max c (s x) → A (X.left y) = A' y) → q A (X.left x) = q' A' x)
    {N : SliceDatum J} {ε : ℝ} (hε : ε * ε = 1) {e : F.EndAt N ε} {e' : F'.EndAt N ε}
    (he : ∀ p : ℝ × N.Slice, 0 < ε * p.1 → e.map p = X.left (e'.map p))
    (hs : ∀ p : ℝ × N.Slice, 0 < ε * p.1 → s (e'.map p) = -1) {b : ℝ} (hb : 0 ≤ b)
    (hq : (e'.toEnd hε).IsSliceTermAfter q' b) : (e.toEnd hε).IsSliceTermAfter q b := by
  intro A hA t z ht
  have hr := X.pos
  have h0 : 0 < ε * t := hb.trans_lt ht
  obtain ⟨A', hA', hAA'⟩ := exists_isConnection_left (X := X) hX hA (b := c) (by linarith)
  have h1 (z : N.Slice) : s (e'.map (t, z)) = -1 := hs (t, z) h0
  have h2 (z : N.Slice) : A' (e'.map (t, z)) = A (e.map (t, z)) :=
    (hAA' _ (by linarith [h1 z])).eq_of_nhds.trans (congrArg A (he (t, z) h0).symm)
  refine (congrArg (q A) (he (t, z) h0)).trans ((h hA hA' (by linarith [h1 z]) fun y hy =>
    (hAA' y ((le_max_right _ _).trans (hy.trans_le (max_le le_rfl
      (by linarith [h1 z]))))).eq_of_nhds.symm).trans ((hq A' hA' t z ht).trans ?_))
  exact congrArg (fun a => liftForm (N.term.toFun a z)) (funext fun z =>
    congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) (h2 z))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E₁] [BorelSpace E₁]
  [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]
  [MeasurableSpace R] [BorelSpace R] {F'' : QuaternionBundle T''} {η κ κ' : Type*}
  {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {Λ' Λ'' Φ' Φ'' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
  [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ'] [NormedAddCommGroup Φ''] [NormedSpace ℝ Φ'']
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {Q' : Family F' Λ'}
  {Q'' : Family F'' Λ''} {c' : Λ' → (L → FormSpace) → Φ'} {c'' : Λ'' → (R → FormSpace) → Φ''}

namespace IsGluedProblem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
  {X : LongNeck T' s T'' s' T r} {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {Q : Family F (Λ' × Λ'')} {c : Λ' × Λ'' → (M → FormSpace) → Φ' × Φ''}
  (h : X.IsGluedProblem (Q.problem c) (Q'.problem c') (Q''.problem c''))
include h

/-- **The metrics are positive** if those on the halves are. -/
theorem posDef (h' : ∀ m y, ((Q'.metric m).toFun y).PosDef)
    (h'' : ∀ m y, ((Q''.metric m).toFun y).PosDef) (m : Λ' × Λ'') (y : M) :
    ((Q.metric m).toFun y).PosDef := by
  rcases lt_or_ge (X.time y) r with hy | hy
  · obtain ⟨h1, h2⟩ := X.apply_left_symm hy
    have h3 : _ = _ := h.left.metric_eq m (x := X.left.symm y) (by linarith)
    rw [X.left.right_inv h1] at h3
    exact h3 ▸ h' _ _
  · obtain ⟨h1, h2⟩ := X.swap.apply_left_symm (y := y) (show -X.time y < r by linarith [X.pos])
    have h3 : _ = _ := h.right.metric_eq m (x := X.right.symm y) (by
      have h4 : s' (X.right.symm y) = -X.time y + r := h2
      linarith [X.pos])
    have h5 : X.right (X.right.symm y) = y := X.right.right_inv h1
    exact (congrArg (Q.metric m).toFun h5).symm ▸ h3 ▸ h'' _ _

variable [SigmaCompactSpace L] [T2Space L] [SigmaCompactSpace R] [T2Space R]

/-- On the outer ends the fixed term is that of the slices after the same time as on the halves. -/
theorem isSliceTermAfter (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) {b : ℝ}
    (hb : 0 ≤ b) (hQ : ∀ y ∈ Q.core, W.time y ≤ b)
    (h' : ∀ k, (W'.toEnd k).IsSliceTermAfter (Q'.term 0) b)
    (h'' : ∀ k, (W''.toEnd k).IsSliceTermAfter (Q''.term 0) b) (k : κ ⊕ κ') :
    (W.toEnd k).IsSliceTermAfter Q.fixedTerm.toFun b := by
  suffices h1 : (W.toEnd k).IsSliceTermAfter (Q.term 0) b from fun A hA t z ht => by
    refine (Q.term_eq_of_notMem 0 fun hc => ?_).symm.trans (h1 A hA t z ht)
    exact (hQ _ hc).not_gt (ht.trans_eq
      (W.isEndSystem.apply_map k _ (((W.endAt k).mem_source_map (t, z)).2 (hb.trans_lt ht))).symm)
  rcases k with k | k
  · exact LongNeck.isSliceTermAfter (X := X) (c := 0) h.left.isIdentification le_rfl X.pos
      (fun hA hA' hx => h.left.term_eq 0 hA hA' (by rwa [sub_zero] at hx))
      (W.sign_mul_self (.inl k)) (hW.apply_left k) (fun p => hX.isEndTime_left.apply_inr k) hb
        (h' (.inr k))
  · exact LongNeck.isSliceTermAfter (X := X.swap) (c := 0) h.right.isIdentification le_rfl X.pos
      (fun hA hA' hx => h.right.term_eq 0 hA hA' (by rwa [sub_zero] at hx))
      (W.sign_mul_self (.inr k)) (hW.apply_right k) (fun p => hX.isEndTime_right.apply_inr k) hb
        (h'' (.inr k))

/-- **On the outer ends** the equations are those of the slices if they are on the halves. -/
theorem isAdapted (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W)
    (h' : Q'.IsAdapted W') (h'' : Q''.IsAdapted W'') : Q.IsAdapted W := by
  obtain ⟨b', h0, -, h1⟩ := h'.exists_isSliceTermAfter
  obtain ⟨b'', -, -, h2⟩ := h''.exists_isSliceTermAfter
  obtain ⟨b, hb⟩ := (Q.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
  exact ⟨max b (max b' b''), h.isSliceTermAfter hX hW
    (h0.trans ((le_max_left _ _).trans (le_max_right _ _)))
    (fun y hy => (hb (mem_image_of_mem _ hy)).trans (le_max_left _ _))
    (fun k A hA t z ht => h1 0 k A hA t z
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht))
    fun k A hA t z ht => h2 0 k A hA t z
      (((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht)⟩

end IsGluedProblem

namespace IsStretching

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : ∀ i, Family (F i) (Λ' × Λ'')}
  {c : ∀ i, Λ' × Λ'' → (M i → FormSpace) → Φ' × Φ''}
  (h : IsStretching l X W' W'' W Q' Q'' Q c' c'' c) (i : ι)
include h

/-- **The metrics are positive.** -/
theorem posDef (m : Λ' × Λ'') (y : M i) : (((Q i).metric m).toFun y).PosDef :=
  (h.isGluedProblem i).posDef h.isCylindrical_left.posDef h.isCylindrical_right.posDef m y

/-- **On the outer ends** the equations are those of the slices. -/
theorem isAdapted [SigmaCompactSpace L] [T2Space L] [SigmaCompactSpace R] [T2Space R] :
    (Q i).IsAdapted (W i) :=
  (h.isGluedProblem i).isAdapted (h.joinsEnds i) (h.hasOuterEnds i) h.isCylindrical_left.isAdapted
    h.isCylindrical_right.isAdapted

end IsStretching

end FurtherProofs.InstantonKnot.LongNeck
