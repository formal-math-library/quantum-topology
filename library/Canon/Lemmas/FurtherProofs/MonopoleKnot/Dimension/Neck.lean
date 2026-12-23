/-
The dimension of monopoles on a four-manifold with a neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Index
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.ConstantPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.NeckEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.Dimension

/-!
# Dimensions and necks

A four-manifold with a neck consists of two halves, some of whose ends are joined.  If monopoles on
the halves have the same limits on these ends, the dimension of the monopoles on the manifold with
the remaining limits is the sum of the dimensions on the halves.

The index of an operator over the manifold and over the cylinders is the sum of the indices over the
halves.  Over a cylinder the linearised equation at a constant path is an isomorphism.

## Main result

* `FurtherProofs.MonopoleKnot.IsNeckOf.hasDimension`: the dimensions add up.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory MonopoleFloer Filter Module
open FurtherProofs.PropertyP (neckLeft)

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The derivatives of a cut-off vanish off a part of the neck. -/
private theorem frameDeriv_neckLeft_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {h : M → ℝ}
    (hh : Continuous h) {r : ℝ} (hr : 0 < r) {y : M} (hy : y ∉ {y | |h y| ≤ r / 2}) (i : Fin n) :
    frameDeriv T.frame i (fun y => neckLeft (h y / r)) y = 0 := by
  refine frameDeriv_neckLeft_comp (h := fun y => h y / r) (hh.div_const r) ?_ i
  rw [abs_div, abs_of_pos hr, lt_div_iff₀ hr]
  linarith [not_le.1 (show ¬|h y| ≤ r / 2 from hy)]

/-- Invertible operators are Fredholm of index zero. -/
theorem isFredholm_of_isInvertible {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {u : V →L[ℝ] W} (h : u.IsInvertible) :
    u.IsFredholm ∧ u.toLinearMap.index = 0 := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨FloerAnalysis.isFredholm_equiv e, LinearEquiv.index_eq_zero (e := e.toLinearEquiv)⟩

/-- A constant path tends to its limits. -/
private theorem exists_isAsymptotic_const (D : SliceDatum) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) : ∃ x' : ∀ k, MonopoleFloer.Field (D.cylinder.toEnd k).datum.Slice,
      (∀ k, IsSmoothField (x' k)) ∧ ∀ k, ∃ r, ∃ δ > 0,
        (D.cylinder.toEnd k).IsAsymptotic (D.pathEquiv (0, fun _ => x)) (x' k) r δ := by
  refine ⟨fun | .inl _ => x | .inr _ => x, ?_, fun k =>
    ⟨0, 1, one_pos, SpincBundle.End.isAsymptotic_of_eq (fun t _ => ?_) 1⟩⟩
  · rintro (k | k) <;> exact hx
  · rcases k with k | k
    · exact (D.cylinder.toEnd (.inl k)).time_slice_eq (c := 0) (z := fun _ => x) fun y => rfl
    · exact (D.cylinder.toEnd (.inr k)).time_slice_eq (c := 0) (z := fun _ => x) fun y => rfl

/-- The linearised equation at a constant path. -/
theorem SliceDatum.exists_isTermDeriv_const (D : SliceDatum) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) :
    (∃ B, (D.family ℝ).IsTermDeriv 0 (D.pathEquiv (0, fun _ => x)) B ∧
      PropertyP.IsLayered D.cylinder.time B) ∧
    MemLp (fun p => (pairProduct (D.pathEquiv (0, fun _ => x) p)).toContinuousLinearMap) ∞
      D.metric.cylinder.volume := by
  have h : IsEndSystem D.cylinder.time fun k => (D.cylinder.toEnd k).toMetricEnd :=
    D.cylinder.isEndSystem
  have hs := D.isSmooth_pathEquiv_const hx
  obtain ⟨x', hxs, hux⟩ := exists_isAsymptotic_const D hx
  exact ⟨SpincBundle.Family.exists_isTermDeriv h (D.isAdapted_family ℝ) 0 hs hxs hux,
    SpincBundle.memLp_pairProduct
      ⟨hs, SpincBundle.exists_norm_le_of_isAsymptotic h hs hxs hux⟩⟩

/-- **The linearised equation at a constant path** has the index zero. -/
private theorem exists_index_eq_zero (D : SliceDatum) {x : MonopoleFloer.Field D.Slice}
    (hx : D.IsNondegenerate x) :
    ∃ (B : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume)
      (hm : MemLp (fun p => (pairProduct (D.pathEquiv (0, fun _ => x) p)).toContinuousLinearMap) ∞
        D.metric.cylinder.volume), (D.family ℝ).IsTermDeriv 0 (D.pathEquiv (0, fun _ => x)) B ∧
      (D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm + B)).IsFredholm ∧
      (D.spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm + B)).toLinearMap.index = 0 := by
  obtain ⟨⟨B, hB, hB'⟩, hm⟩ := D.exists_isTermDeriv_const hx.1.smooth
  exact ⟨B, hm, hB, isFredholm_of_isInvertible (SliceDatum.isInvertible_family hB hm hx hB')⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {S' : SpincBundle T'}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R] {T'' : MetricFrame I'' R 4}
  {S'' : SpincBundle T''}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {K κ κ' : Type*} {N : K → SliceDatum} {N₁ : κ → SliceDatum}
  {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)}
  {Λ Λ' Λ'' Ψ Ψ' Ψ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ''] [NormedAddCommGroup Ψ]
  [NormedSpace ℝ Ψ] [NormedAddCommGroup Ψ'] [NormedSpace ℝ Ψ'] [NormedAddCommGroup Ψ'']
  [NormedSpace ℝ Ψ''] {P : S.Family Λ} {P' : S'.Family Λ'} {P'' : S''.Family Λ''} {l : Λ} {l' : Λ'}
  {l'' : Λ''} {u : M → PairSpace} {u' : L → PairSpace} {u'' : R → PairSpace} {R₀ : ℝ}
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [T2Space L] [SigmaCompactSpace L]
  {B' : Lp PairSpace 2 T'.volume →L[ℝ] Lp PairSpace 2 T'.volume}

/-- **The linearised equations** on the left half and on the cylinders. -/
theorem IsNeckOf.isCompactOperator_cylinder (hX : IsNeckOf X S W' W'')
    (hP' : P'.IsAdapted W'.toEnd) (k : K) {x₀ : MonopoleFloer.Field (N k).Slice}
    (hu' : ∀ t, R₀ < ε k * t → (W'.toEnd (.inl k)).time u' t = 0 ∧
      (W'.toEnd (.inl k)).slice u' t = x₀)
    (hB' : P'.IsTermDeriv l' u' B') {B₀ : Lp PairSpace 2 (N k).metric.cylinder.volume →L[ℝ]
      Lp PairSpace 2 (N k).metric.cylinder.volume}
    (hB₀ : ((N k).family ℝ).IsTermDeriv 0 ((N k).pathEquiv (0, fun _ => x₀)) B₀)
    (hm' : MemLp (fun y => (pairProduct (u' y)).toContinuousLinearMap) ∞ T'.volume)
    (hm₀ : MemLp (fun p => (pairProduct ((N k).pathEquiv (0, fun _ => x₀)
      p)).toContinuousLinearMap) ∞ (N k).metric.cylinder.volume) :
    IsCompactOperator (S'.pairs.diracOperator pairSymbol (fieldMulL T'.volume _ hm' + B') ∘L
      (hX.hasEnds.left.isSharedCutoff k X.pos).symm.cutJets
        (W'.isIdentification_farPart X.pos k).symm -
          (hX.hasEnds.left.isSharedCutoff k X.pos).symm.cutLp PairSpace ∘L
            (N k).spinc.pairs.diracOperator pairSymbol (fieldMulL _ _ hm₀ + B₀)) := by
  have e := SpincBundle.shareEnds_cylinder (Φ := W'.toEnd) (a := Sum.inl) hX.hasEnds.left X.pos
    (fun k p => W'.isEndSystem.farPart_apply (.inl k) X.pos p) k hu'
  have hr := X.pos
  have hε : ε k * ε k = 1 := W'.sign_mul_self (.inl k)
  refine SpincBundle.ShareEnds.isCompactOperator_sub (M := ℝ × (N k).Slice) (S := (N k).spinc)
    (P := (N k).family ℝ) e W'.isEndSystem hP' _ _
    (isCompact_abs_mul_fst_le hε (r / 2)) (fun p hp i => ?_) hB₀ hB' hm₀ hm'
  have h1 := frameDeriv_neckLeft_div (T := (N k).metric.cylinder)
    (h := fun p : ℝ × (N k).Slice => -(ε k * p.1)) (by fun_prop) hr (y := p) (by simpa using hp) i
  simpa only [neg_div] using h1

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume}
  (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume)
  (hm' : MemLp (fun y => (pairProduct (u' y)).toContinuousLinearMap) ∞ T'.volume)

/-- **The linearised equations** on a manifold with a neck and on its left half. -/
theorem IsNeckOf.isCompactOperator_left [Finite K] (hX : IsNeckOf X S W' W'')
    (hW : HasOuterEnds X W' W'' W) (hP : P.IsAdapted W.toEnd) (hP' : P'.IsAdapted W'.toEnd)
    {x' : ∀ k, MonopoleFloer.Field (W'.toEnd k).datum.Slice}
    (hu : ∀ k t, R₀ < ε₁ k * t → (W.toEnd (.inl k)).time u t = 0 ∧
      (W.toEnd (.inl k)).slice u t = x' (.inr k))
    (hu' : ∀ k t, R₀ < (W'.toEnd k).sign * t → (W'.toEnd k).time u' t = 0 ∧
      (W'.toEnd k).slice u' t = x' k)
    (hB : P.IsTermDeriv l u B) (hB' : P'.IsTermDeriv l' u' B')
    (hl : S'.pairs.IsIdentification S.pairs X.left) :
    IsCompactOperator (S'.pairs.diracOperator pairSymbol (fieldMulL T'.volume _ hm' + B') ∘L
      X.isSharedCutoff.cutJets hl - X.isSharedCutoff.cutLp PairSpace ∘L
        S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)) := by
  refine (hW.shareEnds hX hP hu fun k => hu' (.inr k)).isCompactOperator_sub W'.isEndSystem hP' _ hl
    (hX.hasEnds.isCompact_neck (half_lt_self X.pos) fun k =>
      isCompact_abs_mul_fst_le (W'.sign_mul_self (.inl k)) _)
    (fun y hy => frameDeriv_neckLeft_div X.isNeckTime.contMDiff.continuous X.pos hy) hB hB' hm hm'

/-- There are fields which are constant far out, where the linearised equation is Fredholm. -/
theorem SpincBundle.Family.IsAdapted.exists_isFredholm {κ : Type*} [Finite κ] {Φ : κ → S.End}
    {τ : M → ℝ} (h : IsEndSystem τ fun k => (Φ k).toMetricEnd) {P : S.Family Λ}
    (hP : P.IsAdapted Φ) (l : Λ)
    {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} (hx : ∀ k, (Φ k).datum.IsNondegenerate (x k)) :
    ∃ (u : M → PairSpace) (R₀ : ℝ) (B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume)
      (hm : MemLp (fun y => (pairProduct (u y)).toContinuousLinearMap) ∞ T.volume),
      S.pairs.IsSmooth u ∧
      (∀ R ≥ R₀, ∀ k t, R < (Φ k).sign * t → (Φ k).time u t = 0 ∧ (Φ k).slice u t = x k) ∧
      P.IsTermDeriv l u B ∧
      (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).IsFredholm := by
  have hx' (k) : IsSmoothField (x k) := (hx k).1.smooth
  obtain ⟨u, R₀, hu, hux⟩ := SpincBundle.exists_isSmooth_eq h hx'
  have hux' (k) : ∃ r, ∃ δ > 0, (Φ k).IsAsymptotic u (x k) r δ :=
    ⟨R₀, 1, one_pos, SpincBundle.End.isAsymptotic_of_eq (hux k) 1⟩
  obtain ⟨B, hB, hB'⟩ := SpincBundle.Family.exists_isTermDeriv h hP l hu hx' hux'
  exact ⟨u, R₀, B, SpincBundle.memLp_pairProduct
    ⟨hu, SpincBundle.exists_norm_le_of_isAsymptotic h hu hx' hux'⟩, hu,
    fun R hR k t ht => hux k t (hR.trans_lt ht), hB,
    hB.isFredholm h (fun k => (hx k).1) (fun k => (hx k).2) hP hu hux hB' _⟩

/-- The dimension is the index of the linearised equation at a field which is constant far out. -/
theorem SpincBundle.Family.IsAdapted.eq_of_hasDimension [FiniteDimensional ℝ Λ]
    [FiniteDimensional ℝ Ψ] {κ : Type*} [Finite κ] {Φ : κ → S.End} {τ : M → ℝ}
    (h : IsEndSystem τ fun k => (Φ k).toMetricEnd)
    {P : S.Family Λ} {l : Λ} (hP : P.IsAdapted Φ) (hl : ∀ y, ((P.metric l).toFun y).PosDef)
    {C : Λ → (M → PairSpace) → Ψ} {x : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice}
    (hx : ∀ k, (Φ k).datum.IsNondegenerate (x k)) {v : M → PairSpace}
    (hv : SpincBundle.IsAsymptotic Φ v x) (hu : S.pairs.IsSmooth u)
    (hux : ∀ k t, R₀ < (Φ k).sign * t → (Φ k).time u t = 0 ∧ (Φ k).slice u t = x k)
    (hB : P.IsTermDeriv l u B)
    (hF : (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).IsFredholm) {d : ℤ}
    (hd : (P.problem C).HasDimension (l, v) d) :
    d = (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).toLinearMap.index +
      finrank ℝ Λ - finrank ℝ Ψ := by
  obtain ⟨L, hL, -, hd⟩ := hd
  exact hd.symm.trans (SpincBundle.Family.IsLinearization.isFredholm_index_eq h hP hP hl hu hv.1
    (fun k => (hx k).1.smooth) (fun k => ⟨R₀, 1, one_pos,
      SpincBundle.End.isAsymptotic_of_eq (hux k) 1⟩) hv.2 hB hm hF hL).2

variable [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I'' R] [T2Space R] [SigmaCompactSpace R]
  {B'' : Lp PairSpace 2 T''.volume →L[ℝ] Lp PairSpace 2 T''.volume}
  (hm'' : MemLp (fun y => (pairProduct (u'' y)).toContinuousLinearMap) ∞ T''.volume)

/-- **The indices of the linearised equations** add up. -/
private theorem index_eq_add [Finite K] (hX : IsNeckOf X S W' W'') (hW : HasOuterEnds X W' W'' W)
    (hP : P.IsAdapted W.toEnd) (hP' : P'.IsAdapted W'.toEnd) (hP'' : P''.IsAdapted W''.toEnd)
    {x₀ : ∀ k, MonopoleFloer.Field (W.toEnd k).datum.Slice}
    {x' : ∀ k, MonopoleFloer.Field (W'.toEnd k).datum.Slice}
    {x'' : ∀ k, MonopoleFloer.Field (W''.toEnd k).datum.Slice}
    (hx : ∀ k, (N k).IsNondegenerate (x' (.inl k))) (hxx : ∀ k, x' (.inl k) = x'' (.inl k))
    (hx' : ∀ k, x₀ (.inl k) = x' (.inr k)) (hx'' : ∀ k, x₀ (.inr k) = x'' (.inr k))
    (hu : ∀ k t, R₀ < (W.toEnd k).sign * t →
      (W.toEnd k).time u t = 0 ∧ (W.toEnd k).slice u t = x₀ k)
    (hu' : ∀ k t, R₀ < (W'.toEnd k).sign * t →
      (W'.toEnd k).time u' t = 0 ∧ (W'.toEnd k).slice u' t = x' k)
    (hu'' : ∀ k t, R₀ < (W''.toEnd k).sign * t →
      (W''.toEnd k).time u'' t = 0 ∧ (W''.toEnd k).slice u'' t = x'' k)
    (hB : P.IsTermDeriv l u B) (hB' : P'.IsTermDeriv l' u' B') (hB'' : P''.IsTermDeriv l'' u'' B'')
    (hD : (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).IsFredholm)
    (hD' : (S'.pairs.diracOperator pairSymbol (fieldMulL T'.volume _ hm' + B')).IsFredholm)
    (hD'' : (S''.pairs.diracOperator pairSymbol (fieldMulL T''.volume _ hm'' + B'')).IsFredholm) :
    (S.pairs.diracOperator pairSymbol (fieldMulL T.volume _ hm + B)).toLinearMap.index =
      (S'.pairs.diracOperator pairSymbol (fieldMulL T'.volume _ hm' + B')).toLinearMap.index +
        (S''.pairs.diracOperator pairSymbol
          (fieldMulL T''.volume _ hm'' + B'')).toLinearMap.index := by
  have := Fintype.ofFinite K
  choose B₀ hm₀ hB₀ hD₀ h0 using fun k => exists_index_eq_zero (N k) (hx k)
  have hl := SpincBundle.isIdentification_pairs hX.isIdentification_plus_left
  have hr := SpincBundle.isIdentification_pairs hX.isIdentification_plus_right
  obtain ⟨R₁, hR₁⟩ := id hP
  have h1 := IsNeckOf.isCompactOperator_left hm hm' hX hW hP hP'
    (fun k t ht => hx' k ▸ hu (.inl k) t ht) hu' hB hB' hl
  have h2 := IsNeckOf.isCompactOperator_left hm hm'' hX.swap hW.swap (P := P)
    ⟨R₁, fun
      | .inl k => hR₁ (.inr k)
      | .inr k => hR₁ (.inl k)⟩ hP'' (fun k t ht => hx'' k ▸ hu (.inr k) t ht) hu'' hB hB'' hr
  have h3 := fun k => hX.isCompactOperator_cylinder hP' k (hu' (.inl k)) hB' (hB₀ k) hm' (hm₀ k)
  have h4 := fun k => hX.swap.isCompactOperator_cylinder hP'' k
    (fun t ht => hxx k ▸ hu'' (.inl k) t ht) hB'' (hB₀ k) hm'' (hm₀ k)
  have h5 := hX.hasEnds.index_add_sum_index hl hr (fun k => W'.isIdentification_farPart X.pos k)
    (fun k => W''.isIdentification_farPart X.pos k) hD hD' hD'' hD₀ h1 h2 h3 h4
  simpa only [h0, Finset.sum_const_zero, add_zero] using h5

/-- **Dimensions add up on necks.** -/
theorem IsNeckOf.hasDimension [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ']
    [FiniteDimensional ℝ Λ''] [FiniteDimensional ℝ Ψ] [FiniteDimensional ℝ Ψ']
    [FiniteDimensional ℝ Ψ''] [Finite K] [Finite κ] [Finite κ'] {X : LongNeck T' s T'' s' T r}
    {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
    {W : S.Ends (Sum.elim N₁ N₂) (Sum.elim ε₁ ε₂)} (hX : IsNeckOf X S W' W'')
    (hW : HasOuterEnds X W' W'' W) {P : S.Family Λ} {P' : S'.Family Λ'} {P'' : S''.Family Λ''}
    (hP : P.IsAdapted W.toEnd) (hP' : P'.IsAdapted W'.toEnd) (hP'' : P''.IsAdapted W''.toEnd)
    {l : Λ} {l' : Λ'} {l'' : Λ''} (hl : ∀ y, ((P.metric l).toFun y).PosDef)
    (hl' : ∀ y, ((P'.metric l').toFun y).PosDef) (hl'' : ∀ y, ((P''.metric l'').toFun y).PosDef)
    {C : Λ → (M → PairSpace) → Ψ} (hC : S.theory.IsCondition C) {C' : Λ' → (L → PairSpace) → Ψ'}
    {C'' : Λ'' → (R → PairSpace) → Ψ''} {x : ∀ k, MonopoleFloer.Field (N k).Slice}
    {y : ∀ k, MonopoleFloer.Field (N₁ k).Slice} {z : ∀ k, MonopoleFloer.Field (N₂ k).Slice}
    (hx : ∀ k, (N k).IsNondegenerate (x k)) (hy : ∀ k, (N₁ k).IsNondegenerate (y k))
    (hz : ∀ k, (N₂ k).IsNondegenerate (z k)) {v : M → PairSpace} {v' : L → PairSpace}
    {v'' : R → PairSpace}
    (hv : SpincBundle.IsAsymptotic W.toEnd v fun | .inl k => y k | .inr k => z k)
    (hv' : SpincBundle.IsAsymptotic W'.toEnd v' fun | .inl k => x k | .inr k => y k)
    (hv'' : SpincBundle.IsAsymptotic W''.toEnd v'' fun | .inl k => x k | .inr k => z k) {d' d'' : ℤ}
    (hd' : (P'.problem C').HasDimension (l', v') (d' + finrank ℝ Λ' - finrank ℝ Ψ'))
    (hd'' : (P''.problem C'').HasDimension (l'', v'') (d'' + finrank ℝ Λ'' - finrank ℝ Ψ'')) :
    (P.problem C).HasDimension (l, v) (d' + d'' + finrank ℝ Λ - finrank ℝ Ψ) := by
  have hx₀ (k) : (W.toEnd k).datum.IsNondegenerate (match k with
      | .inl k => y k
      | .inr k => z k) := by
    rcases k with k | k
    exacts [hy k, hz k]
  have hx' (k) : (W'.toEnd k).datum.IsNondegenerate (match k with
      | .inl k => x k
      | .inr k => y k) := by
    rcases k with k | k
    exacts [hx k, hy k]
  have hx'' (k) : (W''.toEnd k).datum.IsNondegenerate (match k with
      | .inl k => x k
      | .inr k => z k) := by
    rcases k with k | k
    exacts [hx k, hz k]
  obtain ⟨u, R₁, B, hm, hu, hux, hB, hF⟩ := hP.exists_isFredholm W.isEndSystem l hx₀
  obtain ⟨u', R₂, B', hm', hu', hux', hB', hF'⟩ := hP'.exists_isFredholm W'.isEndSystem l' hx'
  obtain ⟨u'', R₃, B'', hm'', hu'', hux'', hB'', hF''⟩ :=
    hP''.exists_isFredholm W''.isEndSystem l'' hx''
  obtain ⟨d, hd⟩ := SpincBundle.Family.exists_hasDimension W.isEndSystem (fun k => (hx₀ k).1)
    (fun k => (hx₀ k).2) hP hl hC hv.1 hv.2
  have h1 := hP.eq_of_hasDimension hm W.isEndSystem hl hx₀ hv hu (hux R₁ le_rfl) hB hF hd
  have h2 := hP'.eq_of_hasDimension hm' W'.isEndSystem hl' hx' hv' hu' (hux' R₂ le_rfl) hB' hF' hd'
  have h3 := hP''.eq_of_hasDimension hm'' W''.isEndSystem hl'' hx'' hv'' hu'' (hux'' R₃ le_rfl) hB''
    hF'' hd''
  have h4 := index_eq_add (R₀ := max R₁ (max R₂ R₃)) hm hm' hm'' hX hW hP hP' hP'' hx
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (hux _ (le_max_left _ _))
    (hux' _ ((le_max_left _ _).trans (le_max_right _ _)))
    (hux'' _ ((le_max_right _ _).trans (le_max_right _ _))) hB hB' hB'' hF hF' hF''
  have h5 : d = d' + d'' + finrank ℝ Λ - finrank ℝ Ψ := by linarith
  exact h5 ▸ hd

end FurtherProofs.MonopoleKnot
