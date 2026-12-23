/-
The numbers of a four-manifold with ends as a sum over the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.SignedTime
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.EndIndices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.ShiftFlow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceFlow

/-!
# Numbers and ends

Over a four-manifold with cylindrical ends the index of the linearised equation is eight times the
charge plus a number which depends on the limits only.  This number is the sum of a part of each
limit and of a part which does not depend on the limits.  The latter is given by the equation at the
reference connection with a small weight on the ends, which is Fredholm without conditions on the
slices.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceDatum.HasGap N δ`: the weight `δ` is allowed.
* `FurtherProofs.InstantonKnot.SliceDatum.limitPart N δ x`: the part of the limit `x`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.innerPart W δ`: the other part.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.eventually_hasGap`: small weights are allowed.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.innerPart_eq`: other weights.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasIndices.eq_innerPart_add`: the sum.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold Filter MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- The symbol in the direction of the time. -/
theorem imaginaryPair_imaginarySymbol_zero (p : ImaginaryForm 4) :
    imaginaryPair (imaginarySymbol 0 p) = imaginaryPair p :=
  congrArg imaginaryPair (imaginarySymbol_zero p)

namespace SliceDatum

variable (N : SliceDatum J) (δ : ℝ)

/-- The Hessian at the reference connection plus `δ`. -/
abbrev shiftedHessian : End ℝ (SmoothSection N.bundle.imaginaryPairs) :=
  N.bundle.isParallelSymbol_imaginaryPairs.operator + δ • LinearMap.id

/-- The Hessian at the reference connection plus `δ` is bounded below.  Then `δ` is allowed as a
weight on the ends with this slice. -/
def HasGap : Prop := ∃ b > 0, IsSliceOperator (N.shiftedHessian δ) (N.shiftedHessian δ) b

/-- **Small weights** are allowed. -/
theorem eventually_hasGap : ∀ᶠ δ in 𝓝[>] 0, N.HasGap δ := by
  obtain ⟨δ₀, hδ₀, h⟩ := N.bundle.isParallelSymbol_imaginaryPairs.exists_isSliceOperator_add_smul
    inner_pairSymbol fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1)
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  exact h δ hδ.1.ne' ((abs_of_pos hδ.1).trans_lt hδ.2)

/-- The flow from the reference connection to a critical connection. -/
private theorem exists_isSliceFlow (x : N.CriticalClass) :
    ∃ m, IsSliceFlow pairSymbol (N.shiftedHessian δ) (N.term.hessian x.out.2.1) m :=
  ⟨_, _, _, IsParallelSymbol.isExtension_add_smul _ δ,
    (SliceTerm.exists_isExtension_hessian _ _).choose_spec, rfl⟩

/-- The part of the limit `x` in the numbers of a manifold: the flow of the Hessians from the
reference connection plus `δ` to `x`, less eight times the charge between them. -/
def limitPart (x : N.CriticalClass) : ℝ :=
  (N.exists_isSliceFlow δ x).choose - 8 * N.bundle.chernSimonsDifference 0 x.out.1

end SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {P : Perturbation F} {c : (∀ k, (N k).CriticalClass) → ℝ}

/-- Terms of order zero which agree off a compact set. -/
private theorem index_diracOperator_eq {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {F : MetricBundle T V} {γ : Fin 4 → V →L[ℝ] W} {β β' : M → V →L[ℝ] W}
    (hβ : MemLp β ∞ T.volume) (hβ' : MemLp β' ∞ T.volume) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, β x = β' x) (hD : (F.diracOperator γ (fieldMulL T.volume β' hβ')).IsFredholm) :
    (F.diracOperator γ (fieldMulL T.volume β hβ)).toLinearMap.index =
      (F.diracOperator γ (fieldMulL T.volume β' hβ')).toLinearMap.index := by
  have h1 := FloerAnalysis.isFredholm_add_compact hD
    (F.isCompactOperator_fieldMulL (hβ.sub hβ') hK fun x hx => sub_eq_zero.2 (h x hx))
  refine (congrArg (fun D : F.jets →L[ℝ] Lp W 2 T.volume => D.toLinearMap.index) ?_).trans h1.2
  refine ContinuousLinearMap.ext fun J => ?_
  rw [add_apply, MetricBundle.diracOperator_eq_add,
    MetricBundle.diracOperator_eq_add (B := fieldMulL T.volume β' hβ'), add_assoc]
  refine congrArg (_ + ·) (Lp.ext ?_)
  filter_upwards [coeFn_fieldMulL hβ (F.jetValue J), coeFn_fieldMulL hβ' (F.jetValue J),
    coeFn_fieldMulL (hβ.sub hβ') (F.jetValue J), Lp.coeFn_add (fieldMulL T.volume β' hβ'
      (F.jetValue J)) (fieldMulL T.volume (β - β') (hβ.sub hβ') (F.jetValue J))] with x e1 e2 e3 e4
  rw [e1]
  refine Eq.trans ?_ e4.symm
  rw [Pi.add_apply, e2, e3, Pi.sub_apply, sub_apply, add_sub_cancel]

namespace QuaternionBundle.Ends

omit [Fintype κ] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] in
/-- The reference connection has no charge on the ends. -/
theorem chargeDensity_zero (W : F.Ends N ε) {p : M} (hp : 1 < W.time p) :
    F.chargeDensity 0 p = 0 :=
  W.isEndSystem.chargeDensity_eq_zero (Φ := W.toEnd) (R := 1) isConnection_zero
    (fun _ => isConnection_zero) (fun _ _ _ _ => PiLp.ext (Fin.cases rfl fun _ => rfl))
      (by simpa using hp)

omit [Fintype κ] in
/-- The equation with a weight at the reference connection is Fredholm. -/
theorem isFredholm_weightTerm [Finite κ] (W : F.Ends N ε) {δ : ℝ} (hδ : ∀ k, (N k).HasGap δ)
    {φ : M → ℝ} (hφ : T.IsExponent φ) (hφδ : HasSlope (fun k => (W.toEnd k).toEnd) φ δ) :
    (F.imaginaryForms.diracOperator imaginarySymbol
      (T.weightTerm imaginarySymbol hφ)).IsFredholm := by
  obtain ⟨R, hR⟩ := hφδ
  have hR0 : 0 < max 1 R := lt_max_of_lt_left one_pos
  choose b hb hb' using hδ
  obtain ⟨r, hr, hr0⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT (hb k)).and
    self_mem_nhdsWithin).exists
  exact (F.isParallelSymbol_imaginarySymbol.isFredholm_of_isEndOperator
    isDiracSymbol_imaginarySymbol W.isEndSystem (fun k => (W.toEnd k).isSliceBundle_imaginaryForms)
    (fun k => (W.toEnd k).isSliceBundle_imaginaryValues) (T.isLayered_weightTerm _ _ _)
    (isEndOperator_weightTerm W.isEndSystem hR0
      (fun k => (W.toEnd k).isSliceBundle_imaginaryForms) imaginaryPair_imaginarySymbol_zero
      (fun k => (N k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol hφ
      fun k p hp => hR k p ((le_max_right _ _).trans_lt hp)) hR0
    (fun k => (hb' k).mono (le_of_lt hr0) (hr k).2.le) hr0).1

/-- The part of the numbers of a manifold which does not depend on the limits: the index of the
equation at the reference connection with the weight `δ` on the ends, less eight times its
charge. -/
def innerPart (W : F.Ends N ε) (δ : ℝ) : ℝ :=
  (F.imaginaryForms.diracOperator imaginarySymbol (T.weightTerm imaginarySymbol
    (W.isEndSystem.isExponent_signedTime.const_mul δ))).toLinearMap.index - 8 * F.charge 0

omit [Fintype κ] in
/-- **Other weights** which are the same far out. -/
theorem innerPart_eq [Finite κ] (W : F.Ends N ε) {δ : ℝ} (hδ : ∀ k, (N k).HasGap δ) {φ : M → ℝ}
    (hφ : T.IsExponent φ) (hφδ : HasSlope (fun k => (W.toEnd k).toEnd) φ δ) :
    W.innerPart δ = (F.imaginaryForms.diracOperator imaginarySymbol
      (T.weightTerm imaginarySymbol hφ)).toLinearMap.index - 8 * F.charge 0 := by
  obtain ⟨R, hR⟩ := hφδ
  obtain ⟨R', hR'⟩ := W.isEndSystem.hasSlope_const_mul_signedTime δ
  have h1 : 0 ≤ max 0 (max R R') ∧ R ≤ max 0 (max R R') ∧ R' ≤ max 0 (max R R') := by simp
  refine congrArg (fun a : ℤ => (a : ℝ) - 8 * F.charge 0) (index_diracOperator_eq
    ((W.isEndSystem.isExponent_signedTime.const_mul δ).memLp_symbolAt _) (hφ.memLp_symbolAt _)
    (W.isEndSystem.isCompact_le (max 0 (max R R'))) (fun x hx => Finset.sum_congr rfl fun i _ =>
      congrArg (· • imaginarySymbol i) ?_) (W.isFredholm_weightTerm hδ hφ ⟨R, hR⟩))
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (h1.1.trans_lt (not_le.1 hx))
  have h2 := (not_le.1 hx).trans_eq (W.isEndSystem.apply_map k p hp)
  exact (hR' k p (h1.2.2.trans_lt h2) i).trans (hR k p (h1.2.1.trans_lt h2) i).symm

/-- **The numbers of a manifold** are sums over the ends, up to a constant. -/
theorem HasIndices.eq_innerPart_add (h : W.HasIndices P c) (hN : ∀ k, (N k).term.IsRegular)
    (hP : ∃ R, ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R) {δ : ℝ} (hδ : ∀ k, (N k).HasGap δ)
    (x : ∀ k, (N k).CriticalClass) :
    c x = W.innerPart δ + ∑ k, ε k * (N k).limitPart δ (x k) := by
  obtain ⟨A, hA, hAx⟩ := W.isEndSystem.exists_isConnection_map_eq (Φ := W.toEnd)
    fun k => (x k).out.2.1
  have hA₁ (k : κ) : (W.toEnd k).IsConstantAfter A (x k) 1 := ⟨(x k).out, Quotient.out_eq _, hAx k⟩
  have hA' := W.exists_norm_le hA hA₁
  obtain ⟨_, hS⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hS
  have h1 := W.isEndSystem.charge_sub_charge_eq_sum (Φ := W.toEnd) (R := 1) isConnection_zero hA
    (fun _ => isConnection_zero) (fun k => (x k).out.2.1)
    (fun _ _ _ _ => PiLp.ext (Fin.cases rfl fun _ => rfl)) hAx
  obtain ⟨R₁, hR₁⟩ := hP
  obtain ⟨R₂, hR₂⟩ := W.isEndSystem.hasSlope_const_mul_signedTime δ
  have hφ := W.isEndSystem.isExponent_signedTime.const_mul δ
  set R := max 1 (max R₁ R₂)
  have hR : 0 < R ∧ 1 ≤ R ∧ R₁ ≤ R ∧ R₂ ≤ R := by simp [R]
  have hP (k : κ) : (W.toEnd k).IsSliceTermAfter P.toFun R := fun A hA t y ht =>
    hR₁ k A hA t y (hR.2.2.1.trans_lt ht)
  have h2 := W.isEndSystem.isEndOperator_sliceDeriv (Φ := W.toEnd) hR.1 hP hA hC
    (fun k => (x k).out.2.1) hA' fun k t y ht => hAx k t y (hR.2.1.trans_lt ht)
  have h3 := isEndOperator_weightTerm W.isEndSystem hR.1
    (fun k => (W.toEnd k).isSliceBundle_imaginaryForms) imaginaryPair_imaginarySymbol_zero
    (fun k => (N k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol hφ
    fun k p hp => hR₂ k p (hR.2.2.2.trans_lt hp)
  obtain ⟨hm', e⟩ := P.exists_sliceDeriv_eq hA hC hA'
  rw [e] at h2
  choose b hb hb' using hδ
  choose d hd hd' using fun k => SliceTerm.exists_isSliceOperator_hessian (x k).out.2.1
    (hN k _ (x k).out.2)
  obtain ⟨r, hr, hr0⟩ := ((Filter.eventually_all.2 fun k => Ioo_mem_nhdsGT
    (lt_min (hb k) (hd k))).and self_mem_nhdsWithin).exists
  choose K K' hK hK' hKm using fun k => ((N k).exists_isSliceFlow δ (x k)).choose_spec
  have h4 := QuaternionBundle.isParallelSymbol_imaginarySymbol.index_sub_index_eq_sum_boundedFlow
    isDiracSymbol_imaginarySymbol W.isEndSystem (fun k => (W.toEnd k).isSliceBundle_imaginaryForms)
      (fun k => (W.toEnd k).isSliceBundle_imaginaryValues) imaginaryPair_imaginarySymbol_zero
      (fun k => (N k).bundle.isParallelSymbol_imaginaryPairs) imaginaryPair_imaginarySymbol
      (T.isLayered_weightTerm hφ imaginarySymbol _)
      ((PropertyP.isLayered_fieldMulL hm' _).add
        (W.isEndSystem.isLayered_valueDeriv (Φ := W.toEnd) hR.1 hP hA hC)) h3 h2 hR.1
      (fun k => (hb' k).mono (le_of_lt hr0) ((hr k).2.le.trans (min_le_left _ _)))
      (fun k => (hd' k).mono (le_of_lt hr0) ((hr k).2.le.trans (min_le_right _ _))) hr0 hK hK'
  have h5 := h hA hA' hC hA₁
  rw [e] at h5
  have h6 : ((F.imaginaryForms.diracOperator imaginarySymbol (fieldMulL T.volume _ hm' +
      P.valueDeriv hA hC)).toLinearMap.index - (F.imaginaryForms.diracOperator imaginarySymbol
        (T.weightTerm imaginarySymbol hφ)).toLinearMap.index : ℝ) =
          ∑ k, ε k * ((N k).exists_isSliceFlow δ (x k)).choose := by
    rw [← Int.cast_sub, h4]
    exact Finset.sum_congr rfl fun k _ => congrArg (ε k * ·) (congrArg Int.cast (hKm k))
  have h7 : F.charge A - F.charge 0 =
      ∑ k, ε k * (N k).bundle.chernSimonsDifference 0 (x k).out.1 := h1
  simp only [innerPart, SliceDatum.limitPart, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm _ (8 : ℝ), ← Finset.mul_sum]
  linarith

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
