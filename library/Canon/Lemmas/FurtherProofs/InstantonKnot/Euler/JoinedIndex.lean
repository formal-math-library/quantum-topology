/-
The index of real one-forms on manifolds whose ends are joined.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.Stability
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SignedTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exponent
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.IndexSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.JoinedBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.OuterEnds

/-!
# The index of real one-forms and joined ends

The operator `(d*, d⁺)` on the real one-forms of a four-manifold with cylindrical ends has an index
for small weights.  It depends on the metric only far out.  If ends of two manifolds are joined, the
index of the whole manifold is the sum of those of the two.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_hasFormIndex`: the index exists.
* `FurtherProofs.InstantonKnot.HasFormIndex.congr`: metrics which agree far out.
* `FurtherProofs.InstantonKnot.IsJoin.hasFormIndex_add`: joined ends.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

/-- The index is the same for all small multiples of a term. -/
private theorem index_add_smul_eq {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {A B : X →L[ℝ] Y}
    {S : Set ℝ} (hS : Convex ℝ S) (h : ∀ c ∈ S, IsFredholm (A + c • B)) {a b : ℝ} (ha : a ∈ S)
    (hb : b ∈ S) : (A + a • B).toLinearMap.index = (A + b • B).toLinearMap.index := by
  refine EllipticFredholm.index_eq_of_segment (𝕜 := ℝ) fun t => ?_
  have h1 := h _ (hS.add_smul_sub_mem ha hb t.2)
  have h2 : A + (a + (t : ℝ) • (b - a)) • B = A + a • B + (t : ℝ) • (A + b • B - (A + a • B)) := by
    rw [smul_eq_mul]
    module
  rwa [h2] at h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T T' : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- Two metrics agree far out if they are the same products there. -/
private theorem exists_frame_eq {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → T'.End J}
    (h : IsEndSystem τ Φ)
    (hj : ∀ k, ∃ (r : ℝ) (j : OpenPartialHomeomorph (ℝ × (Φ k).Slice) M),
      (Φ k).frame.cylinder.IsIdentification T j ∧
        ∀ p, r < (Φ k).sign * p.1 → p ∈ j.source ∧ j p = (Φ k).map p) :
    ∃ C, IsCompact C ∧ ∀ x ∉ C, ∀ i, T.frame i x = T'.frame i x := by
  choose r j hj hr using hj
  obtain ⟨B, hB⟩ := (finite_range r).bddAbove
  refine ⟨_, h.isCompact_le (max B 0), fun x hx i => ?_⟩
  have hx : max B 0 < τ x := not_le.1 hx
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq ((le_max_right _ _).trans_lt hx)
  rw [h.apply_map k p hp] at hx
  have hp' : r k < (Φ k).sign * p.1 := (hB ⟨k, rfl⟩).trans_lt ((le_max_left _ _).trans_lt hx)
  have h1 : j k =ᶠ[𝓝 p] (Φ k).map := by
    filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds hp']
      with q hq using (hr k q hq).2
  have h2 : (T.frame i ((Φ k).map p) : E) = T.frame i (j k p) :=
    congrArg (fun x => (T.frame i x : E)) h1.eq_of_nhds.symm
  rw [← (Φ k).isIdentification.mfderiv_frame i p hp]
  refine h2.trans ?_
  rw [← (hj k).mfderiv_frame i p (hr k p hp').1, h1.mfderiv_eq]
  rfl

section Exponent

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T₁ : MetricFrame I₁ L 4} {T₂ : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- The joined ends and the others are disjoint. -/
private theorem map_notMem_iUnion {δ : ℝ} (W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => δ) ε))
    {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
    (W.endAt (.inr k)).map p ∉ ⋃ l, (W.endAt (.inl l)).map.target := fun hx => by
  obtain ⟨l, hl⟩ := mem_iUnion.1 hx
  exact disjoint_left.1 (W.isEndSystem.disjoint (i := .inr k) (j := .inl l) (by simp))
    ((W.endAt (.inr k)).map.map_source (((W.endAt (.inr k)).mem_source_map p).2 hp)) hl

/-- Exponents on the halves give one on the whole manifold. -/
private theorem exists_isExponent {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T₁ s T₂ s' T r}
    {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} (hX : X.JoinsEnds F W₁ W₂)
    (hW : X.HasOuterEnds W₁ W₂ W) (c : ℝ) :
    ∃ ψ, T.IsExponent ψ ∧ HasSlope (fun k => (W.toEnd k).toEnd) ψ c ∧
      (∀ x ∈ X.left.source, ∀ i, frameDeriv T.frame i ψ (X.left x) = frameDeriv T₁.frame i
        (fun x => c * signedTime W₁.time (fun k => (W₁.toEnd k).toEnd) x) x) ∧
      ∀ x ∈ X.right.source, ∀ i, frameDeriv T.frame i ψ (X.right x) = frameDeriv T₂.frame i
        (fun x => c * signedTime W₂.time (fun k => (W₂.toEnd k).toEnd) x) x := by
  have e₁ := W₁.isEndSystem
  have e₂ := W₂.isEndSystem
  have hs := hX.isEndTime_left
  have hs' := hX.isEndTime_right
  obtain ⟨ψ, hψ, h1, h2⟩ := X.exists_isExponent (e₁.isExponent_signedTime.const_mul c)
    (e₂.isExponent_signedTime.const_mul c) (c := c * (2 * r + 2)) fun x hx y hy hxy => by
      rw [X.isNeckHalf_left.source_eq] at hx
      rw [X.isNeckHalf_right.source_eq] at hy
      have h1 := X.isNeckHalf_left.apply_eq x hx
      have h2 := X.isNeckHalf_right.apply_eq y hy
      rw [← hxy, h1] at h2
      have hx : s x < 2 * r := hx
      have hy : s' y < 2 * r := hy
      rw [e₁.signedTime_eq hs (ε := 1) (fun k => rfl) (by linarith),
        e₂.signedTime_eq hs' (ε := -1) (fun k => rfl) (by linarith)]
      linear_combination (-c) * h2
  obtain ⟨R₁, g1⟩ := e₁.hasSlope_const_mul_signedTime c
  obtain ⟨R₂, g2⟩ := e₂.hasSlope_const_mul_signedTime c
  have hr : (-1 : ℝ) < 2 * r := by linarith [X.pos]
  refine ⟨ψ, hψ, ⟨max (max R₁ R₂) 0, ?_⟩, h1, h2⟩
  rintro (k | k) p hp i
  · have hp : max (max R₁ R₂) 0 < ε k * p.1 := hp
    have hp0 := (le_max_right _ _).trans_lt hp
    refine (congrArg (frameDeriv T.frame i ψ) (hW.apply_left k p hp0)).trans ((h1 _ ?_ i).trans
      (g1 (.inr k) p ((le_max_left R₁ R₂).trans_lt ((le_max_left _ _).trans_lt hp)) i))
    rw [X.isNeckHalf_left.source_eq]
    exact (hs.eq_neg_one _ (map_notMem_iUnion W₁ hp0)).trans_lt hr
  · have hp : max (max R₁ R₂) 0 < ε' k * p.1 := hp
    have hp0 := (le_max_right _ _).trans_lt hp
    refine (congrArg (frameDeriv T.frame i ψ) (hW.apply_right k p hp0)).trans ((h2 _ ?_ i).trans
      (g2 (.inr k) p ((le_max_right R₁ R₂).trans_lt ((le_max_left _ _).trans_lt hp)) i))
    rw [X.isNeckHalf_right.source_eq]
    exact (hs'.eq_neg_one _ (map_notMem_iUnion W₂ hp0)).trans_lt hr

end Exponent

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {φ φ' : M → ℝ} {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}

/-- The operator `(d*, d⁺)` on real one-forms with an exponential weight. -/
private def formOperator (hφ : T.IsExponent φ) :=
  (trivial T ℝ).forms.diracOperator (valueSymbol ℝ) (T.weightTerm (valueSymbol ℝ) hφ)

/-- The operator depends linearly on the exponent. -/
private theorem formOperator_const_mul (hφ : T.IsExponent φ) (c : ℝ) :
    formOperator (hφ.const_mul c) = (trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0 +
      c • (T.weightTerm (valueSymbol ℝ) hφ ∘L (trivial T ℝ).forms.jetValue) := by
  refine ContinuousLinearMap.ext fun J => (diracOperator_eq_add J).trans (congrArg _ (Lp.ext ?_))
  refine (T.coeFn_weightTerm _ (hφ.const_mul c) _).trans (Filter.EventuallyEq.trans ?_
    (Lp.coeFn_smul c (T.weightTerm (valueSymbol ℝ) hφ ((trivial T ℝ).forms.jetValue J))).symm)
  filter_upwards [T.coeFn_weightTerm (valueSymbol ℝ) hφ ((trivial T ℝ).forms.jetValue J)] with x hx
  simp only [Pi.smul_apply, hx, hφ.frameDeriv_const_mul, Finset.smul_sum, mul_smul]

/-- The index is determined by the ends. -/
theorem HasFormIndex.unique (h : IsEndSystem τ Φ) {k k' : ℤ} (hk : HasFormIndex Φ k)
    (hk' : HasFormIndex Φ k') : k = k' := by
  obtain ⟨δ₁, hδ₁, h1⟩ := hk
  obtain ⟨δ₂, hδ₂, h2⟩ := hk'
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₁ hδ₂)
  obtain ⟨hδ1, hδ2⟩ := lt_min_iff.1 hδ'
  have hφ := h.isExponent_signedTime.const_mul (-δ)
  have hs := h.hasSlope_const_mul_signedTime (-δ)
  exact (h1 δ hδ hδ1 _ hφ hs).2.symm.trans (h2 δ hδ hδ2 _ hφ hs).2

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

section Congr

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''} {κ' : Type*} {τ' : M → ℝ}
  {Φ' : κ' → T'.End J'} (h : IsEndSystem τ Φ) (h' : IsEndSystem τ' Φ')
  (hT : T'.IsPositive T (.refl M))
include h h' hT

/-- The index for two metrics and two weights which agree far out. -/
private theorem isFredholm_index_eq {C : Set M} (hC : IsCompact C)
    (hf : ∀ x ∉ C, ∀ i, T.frame i x = T'.frame i x) (hφ : T.IsExponent φ) (hφ' : T'.IsExponent φ')
    {c : ℝ} (hs : HasSlope Φ φ c) (hs' : HasSlope Φ' φ' c) (hF : IsFredholm (formOperator hφ)) :
    IsFredholm (formOperator hφ') ∧
      (formOperator hφ').toLinearMap.index = (formOperator hφ).toLinearMap.index := by
  obtain ⟨R₁, h1⟩ := hs
  obtain ⟨R₂, h2⟩ := hs'
  set s : Set M := Cᶜ ∩ ({x | max R₁ 0 < τ x} ∩ {x | max R₂ 0 < τ' x})
  have hso : IsOpen s := hC.isClosed.isOpen_compl.inter
    ((isOpen_lt continuous_const h.contMDiff.continuous).inter
      (isOpen_lt continuous_const h'.contMDiff.continuous))
  have hK : IsCompact sᶜ := by
    rw [compl_inter, compl_compl, compl_inter, compl_ofPred, compl_ofPred]
    simpa only [not_lt] using hC.union ((h.isCompact_le _).union (h'.isCompact_le _))
  have hF' : (trivial T ℝ).IsIdentification (trivial T' ℝ) (.ofSet s hso) :=
    ((MetricFrame.isIdentification_iff_of_eqOn fun x _ => rfl).2
      fun i x (hx : x ∈ s) => hf x hx.1 i).trivial
  have h3 := hasSameIndex_forms (U := fun _ => .refl ℝ ℝ) hT
    (fun _ _ _ _ _ _ => contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)) hso hK hF'
      fun _ _ => rfl
  refine h3.isFredholm_fieldMulL hK (hφ.memLp_symbolAt _) (hφ'.memLp_symbolAt _) (fun x hx => ?_) hF
  obtain ⟨-, hx1, hx2⟩ := hx
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq ((le_max_right R₁ 0).trans_lt hx1)
  obtain ⟨k', p', hp', hpx⟩ := h'.exists_map_eq ((le_max_right R₂ 0).trans_lt hx2)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1 k p ((le_max_left R₁ 0).trans_lt (hx1.trans_eq (h.apply_map k p hp))) i]
  rw [← hpx] at hx2 ⊢
  rw [h2 k' p' ((le_max_left R₂ 0).trans_lt (hx2.trans_eq (h'.apply_map k' p' hp'))) i]

/-- **The index of real one-forms** is the same for metrics which are the same products far out. -/
theorem HasFormIndex.congr [Finite κ'] {k : ℤ} (hk : HasFormIndex Φ k)
    (hj : ∀ k, ∃ (r : ℝ) (j : OpenPartialHomeomorph (ℝ × (Φ' k).Slice) M),
      (Φ' k).frame.cylinder.IsIdentification T j ∧
        ∀ p, r < (Φ' k).sign * p.1 → p ∈ j.source ∧ j p = (Φ' k).map p) : HasFormIndex Φ' k := by
  obtain ⟨C, hC, hf⟩ := exists_frame_eq h' hj
  obtain ⟨δ₀, hδ₀, h1⟩ := hk
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' φ' hφ' hs' => ?_⟩
  have h2 := h1 δ hδ hδ' _ (h.isExponent_signedTime.const_mul (-δ))
    (h.hasSlope_const_mul_signedTime (-δ))
  have h3 := isFredholm_index_eq h h' hT hC hf (h.isExponent_signedTime.const_mul (-δ)) hφ'
    (h.hasSlope_const_mul_signedTime (-δ)) hs' h2.1
  exact ⟨h3.1, h3.2.trans h2.2⟩

end Congr

/-- The index depends on the metric only, not on the names of the ends. -/
theorem HasFormIndex.of_isEndSystem (h : IsEndSystem τ Φ) {k : ℤ} (hk : HasFormIndex Φ k)
    {κ' : Type*} [Finite κ'] {τ' : M → ℝ} {Φ' : κ' → T.End J} (h' : IsEndSystem τ' Φ') :
    HasFormIndex Φ' k :=
  hk.congr h h' (trivial T ℝ).isIdentification_refl.toIsIdentification.isPositive fun k =>
    ⟨0, _, (Φ' k).isIdentification, fun p hp => ⟨((Φ' k).mem_source_map p).2 hp, rfl⟩⟩

variable [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [Finite κ]

/-- **The index of real one-forms exists.** -/
theorem IsEndSystem.exists_hasFormIndex (h : IsEndSystem τ Φ) : ∃ k, HasFormIndex Φ k := by
  obtain ⟨δ₀, hδ₀, h1⟩ := (trivial T ℝ).isParallelSymbol_valueSymbol.exists_isFredholm_weightTerm
    isDiracSymbol_valueSymbol h
    (fun k => (Φ k).isSliceBundle_forms ((Φ k).isIdentification_trivial ℝ))
    (fun k => (Φ k).isSliceBundle_values ((Φ k).isIdentification_trivial ℝ))
    (fun a => by rw [valueSymbol_zero]; rfl)
    (fun k => isParallelSymbol_hessianSymbol (trivial (Φ k).frame ℝ)) consForm_symm_valueSymbol
    h.isExponent_signedTime three_pos (c := fun _ => 1) (fun _ => one_ne_zero)
    fun k P hP => h.frameDeriv_signedTime k hP
  have h2 (c : ℝ) (hc : c ∈ Ioo (-δ₀) 0) :
      IsFredholm (formOperator (h.isExponent_signedTime.const_mul c)) :=
    (h1 c hc.2.ne ((abs_of_neg hc.2).trans_lt (neg_lt.1 hc.1))).1
  refine ⟨(formOperator (h.isExponent_signedTime.const_mul (-(δ₀ / 2)))).toLinearMap.index, δ₀, hδ₀,
    fun δ hδ hδ' φ hφ hs => ?_⟩
  have hδ1 : -δ ∈ Ioo (-δ₀) 0 := ⟨neg_lt_neg hδ', neg_lt_zero.2 hδ⟩
  obtain ⟨h3, h4⟩ := isFredholm_index_eq h h
    (trivial T ℝ).isIdentification_refl.toIsIdentification.isPositive isCompact_empty
    (fun _ _ _ => rfl) (h.isExponent_signedTime.const_mul (-δ)) hφ
      (h.hasSlope_const_mul_signedTime (-δ)) hs (h2 _ hδ1)
  refine ⟨h3, h4.trans ?_⟩
  rw [formOperator_const_mul h.isExponent_signedTime,
    formOperator_const_mul h.isExponent_signedTime]
  exact index_add_smul_eq (convex_Ioo (-δ₀) 0) (fun c hc =>
    formOperator_const_mul h.isExponent_signedTime c ▸ h2 c hc) hδ1 ⟨by linarith, by linarith⟩

/-- **The index of a manifold with joined ends** is the sum of those of the two parts.  The metric
is given far out on the other ends only. -/
theorem IsJoin.hasFormIndex_add
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
    [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
    [SigmaCompactSpace L] [T2Space L] [Nonempty L]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
    [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
    [SigmaCompactSpace R] [T2Space R] [Nonempty R]
    {T₁ : MetricFrame I₁ L 4} {T₂ : MetricFrame I₂ R 4}
    {F : QuaternionBundle T'} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
    {η κ₁ κ₂ : Type*} [Finite κ₁] [Finite κ₂] {K : η → SliceDatum J} {N₁ : κ₁ → SliceDatum J}
    {N₂ : κ₂ → SliceDatum J} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ}
    {W₁ : F₁.Ends (Sum.elim K N₁) (Sum.elim (fun _ => 1) ε₁)}
    {W₂ : F₂.Ends (Sum.elim K N₂) (Sum.elim (fun _ => -1) ε₂)} {a : OpenPartialHomeomorph L M}
    {a' : OpenPartialHomeomorph R M} {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M}
    (hF : IsJoin F W₁ W₂ a a' c) {i i' : ℤ} (hi : HasFormIndex (fun k => (W₁.toEnd k).toEnd) i)
    (hi' : HasFormIndex (fun k => (W₂.toEnd k).toEnd) i') (hT : T'.IsPositive T (.refl M))
    (h : IsEndSystem τ Φ)
    (h₁ : ∀ k, ∃ (r : ℝ) (j : OpenPartialHomeomorph (ℝ × (N₁ k).Slice) M),
      (N₁ k).frame.cylinder.IsIdentification T j ∧ ∀ p, r < ε₁ k * p.1 → p ∈ j.source ∧
        j p = a ((W₁.endAt (.inr k)).map p))
    (h₂ : ∀ k, ∃ (r : ℝ) (j : OpenPartialHomeomorph (ℝ × (N₂ k).Slice) M),
      (N₂ k).frame.cylinder.IsIdentification T j ∧ ∀ p, r < ε₂ k * p.1 → p ∈ j.source ∧
        j p = a' ((W₂.endAt (.inr k)).map p)) :
    HasFormIndex Φ (i + i') := by
  obtain ⟨l, hl⟩ := h.exists_hasFormIndex
  suffices l = i + i' by rwa [← this]
  obtain ⟨δ₀, hδ₀, h0⟩ := hl
  obtain ⟨δ₁, hδ₁, h1⟩ := hi
  obtain ⟨δ₂, hδ₂, h2⟩ := hi'
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min hδ₀ (lt_min hδ₁ hδ₂))
  obtain ⟨hδ0, hδ'⟩ := lt_min_iff.1 hδ'
  obtain ⟨hδ1, hδ2⟩ := lt_min_iff.1 hδ'
  have e₁ := W₁.isEndSystem
  have e₂ := W₂.isEndSystem
  obtain ⟨s, hs⟩ := e₁.exists_isEndTime fun k : η => .inl k
  obtain ⟨s', hs'⟩ := e₂.exists_isEndTime fun k : η => .inl k
  choose S G X hX hG hXl hXr using fun r : ℕ => hF.exists_joinsEnds hs hs' (r := r + 1)
    (by positivity)
  choose W hW using fun r => (hX r).exists_hasOuterEnds
  choose ψ hψ hψs h3 h4 using fun r => exists_isExponent (hX r) (hW r) (-δ)
  obtain ⟨f1, i1⟩ := h1 δ hδ hδ1 _ (e₁.isExponent_signedTime.const_mul (-δ))
    (e₁.hasSlope_const_mul_signedTime (-δ))
  obtain ⟨f2, i2⟩ := h2 δ hδ hδ2 _ (e₂.isExponent_signedTime.const_mul (-δ))
    (e₂.hasSlope_const_mul_signedTime (-δ))
  have h5 := LongNeck.eventually_isFredholm_index_eq_add (l := Filter.atTop) X
    (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    (fun r => (X r).isNeckHalf_left.toIsIdentification.trivial.forms)
    (fun r => (X r).isNeckHalf_right.toIsIdentification.trivial.forms)
    (fun r => (hψ r).memLp_symbolAt (valueSymbol ℝ)) _ _
    (fun r x hx => Finset.sum_congr rfl fun i _ => congrArg (· • valueSymbol ℝ i) (h3 r x hx i))
    (fun r x hx => Finset.sum_congr rfl fun i _ => congrArg (· • valueSymbol ℝ i) (h4 r x hx i))
    f1 f2
  obtain ⟨r, -, h6⟩ := h5.exists
  have h7 := h0 δ hδ hδ0 _ (h.isExponent_signedTime.const_mul (-δ))
    (h.hasSlope_const_mul_signedTime (-δ))
  have hT' := (hG r).isPositive.symm.trans hT
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at hT'
  obtain ⟨C, hC, hf⟩ : ∃ C, IsCompact C ∧ ∀ x ∉ C, ∀ i, T.frame i x = (S r).frame i x := by
    refine exists_frame_eq (W r).isEndSystem ?_
    rintro (k | k)
    · obtain ⟨b, j, hj, hb⟩ := h₁ k
      refine ⟨max b 0, j, hj, fun p hp => ?_⟩
      obtain ⟨hp, hp0⟩ := max_lt_iff.1 hp
      exact ⟨(hb p hp).1, (hb p hp).2.trans (((hW r).apply_left k p hp0).trans
        (hXl r _ (map_notMem_iUnion W₁ hp0))).symm⟩
    · obtain ⟨b, j, hj, hb⟩ := h₂ k
      refine ⟨max b 0, j, hj, fun p hp => ?_⟩
      obtain ⟨hp, hp0⟩ := max_lt_iff.1 hp
      exact ⟨(hb p hp).1, (hb p hp).2.trans (((hW r).apply_right k p hp0).trans
        (hXr r _ (map_notMem_iUnion W₂ hp0))).symm⟩
  exact h7.2.symm.trans ((isFredholm_index_eq h (W r).isEndSystem hT' hC hf
    (h.isExponent_signedTime.const_mul (-δ)) (hψ r) (h.hasSlope_const_mul_signedTime (-δ)) (hψs r)
      h7.1).2.symm.trans (h6.trans (congrArg₂ (· + ·) i1 i2)))

end FurtherProofs.InstantonKnot
