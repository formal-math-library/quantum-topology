/-
Bundles over two Riemannian metrics whose operators have the same index.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.LowerTerm

/-!
# Equal indices

The operators of Dirac type for two bundles over a manifold with two Riemannian metrics have the
same index if the sections and the values correspond to each other by fields of linear maps so that
the operators do so up to compact ones.  On the complement of a compact set all of this is the
identity, and the operators may have any terms of lower order there.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.HasSameIndex F F' γ s`: the indices are the same.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsChange.hasSameIndex`: a criterion.
* `FurtherProofs.InstantonKnot.MetricBundle.HasSameIndex.isFredholm_fieldMulL`: bounded terms of
  order zero which agree off a compact set.
* `FurtherProofs.InstantonKnot.MetricBundle.HasSameIndex.index_eq`: closed manifolds.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (lpSmul coeFn_lpSmul IsDiracSymbol)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Sums of intertwined operators are intertwined. -/
private theorem isCompactOperator_add_comp_sub {X X' Y Y' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {e : X →L[ℝ] X'} {f : Y →L[ℝ] Y'}
    {u b : X →L[ℝ] Y} {u' b' : X' →L[ℝ] Y'} (hu : IsCompactOperator (u' ∘L e - f ∘L u))
    (hb : IsCompactOperator (b' ∘L e - f ∘L b)) :
    IsCompactOperator ((u' + b') ∘L e - f ∘L (u + b)) := by
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, add_sub_add_comm]
  exact hu.add hb

/-- Compact operators are intertwined. -/
private theorem isCompactOperator_comp_sub {X X' Y Y' : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (e : X →L[ℝ] X') (f : Y →L[ℝ] Y')
    {b : X →L[ℝ] Y} {b' : X' →L[ℝ] Y'} (hb : IsCompactOperator b) (hb' : IsCompactOperator b') :
    IsCompactOperator (b' ∘L e - f ∘L b) :=
  (hb'.comp_clm e).sub (hb.clm_comp f)

/-- Bounded fields on a part. -/
private theorem memLp_indicator {X V W : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {β : X → V →L[ℝ] W} (hβ : MemLp β ∞ μ) {K : Set X} (hK : MeasurableSet K) :
    MemLp (K.indicator β) ∞ μ :=
  MemLp.indicator (ε := V →L[ℝ] W) hK hβ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T T' : MetricFrame I M n} {K s : Set M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

namespace MetricBundle

/-- The operators with the symbol `γ` for the bundles `F` and `F'` have the same index, for all
terms of lower order which correspond up to compact operators under fields of linear maps.  These
are the identity on the set `s`. -/
def HasSameIndex (F : MetricBundle T V) (F' : MetricBundle T' V) (γ : Fin n → V →L[ℝ] W)
    (s : Set M) : Prop :=
  T'.volume ≪ T.volume ∧ ∃ (Φ : F.jets ≃L[ℝ] F'.jets)
    (ι : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T'.volume) (Y : M → V →L[ℝ] V) (O : M → W →L[ℝ] W),
      (∀ x ∈ s, ∀ p, Y x p = p) ∧ (∀ x ∈ s, ∀ p, O x p = p) ∧
      (∀ J, F'.jetValue (Φ J) =ᵐ[T'.volume] fun x => Y x (F.jetValue J x)) ∧
      (∀ f, ι f =ᵐ[T'.volume] fun x => O x (f x)) ∧
      ∀ (b : F.jets →L[ℝ] Lp W 2 T.volume) (b' : F'.jets →L[ℝ] Lp W 2 T'.volume), F.IsLowerTerm b →
        IsCompactOperator (b' ∘L Φ.toContinuousLinearMap - ι.toContinuousLinearMap ∘L b) →
        IsFredholm (F.diracOperator γ 0 + b) → IsFredholm (F'.diracOperator γ 0 + b') ∧
          (F'.diracOperator γ 0 + b').toLinearMap.index =
            (F.diracOperator γ 0 + b).toLinearMap.index

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {F : MetricBundle T V}
  {F' : MetricBundle T' V} {γ : Fin n → V →L[ℝ] W}

/-- **A criterion for equal indices**: one operator is intertwined with an operator for the other
metric whose index is known. -/
theorem IsChange.hasSameIndex {Y Z : M → V →L[ℝ] V}
    {P : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V}
    (h : IsChange F F' Y Z P K) (hK : IsCompact K)
    {A : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (hA : MemLp A ∞ T.volume) {O : M → W →L[ℝ] W}
    {e : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T.volume} (he : ∀ f, e f =ᵐ[T.volume] fun x => O x (f x))
    (hA' : ∀ x a, symbolMap γ (P x a) = O x (A x a)) (hY : ∀ x ∈ s, ∀ p, Y x p = p)
    (hO : ∀ x ∈ s, ∀ p, O x p = p)
    (hf : ∀ b, F.IsLowerTerm b → IsFredholm (F.diracOperator γ 0 + b) →
      IsFredholm (fieldMulL T.volume A hA ∘L F.jetGradient + b) ∧
        (fieldMulL T.volume A hA ∘L F.jetGradient + b).toLinearMap.index =
          (F.diracOperator γ 0 + b).toLinearMap.index) : F.HasSameIndex F' γ s := by
  obtain ⟨Φ, ι, h1, h2, h3⟩ := h.exists_intertwine hK hA he hA'
  refine ⟨h.exists_isJetField.elim fun _ hC => hC.absolutelyContinuous, Φ, ι, Y, O, hY, hO, h1, h2,
    fun b b' hb hb' hD => ?_⟩
  obtain ⟨h4, h5⟩ := hf b hb hD
  obtain ⟨h6, h7⟩ := FloerAnalysis.isFredholm_index_eq_of_intertwine h4 Φ ι
    (isCompactOperator_add_comp_sub h3 hb')
  exact ⟨h6, h7.trans h5⟩

/-- Bounded fields which agree off a compact set correspond up to a compact operator. -/
private theorem isCompactOperator_fieldMulL_sub (hK : IsCompact sᶜ)
    (hac : T'.volume ≪ T.volume) {β β' : M → V →L[ℝ] W} (hβ : MemLp β ∞ T.volume)
    (hβ' : MemLp β' ∞ T'.volume) (h1 : ∀ x ∈ s, β' x = β x)
    {Φ : F.jets ≃L[ℝ] F'.jets} {ι : Lp W 2 T.volume ≃L[ℝ] Lp W 2 T'.volume} {Y : M → V →L[ℝ] V}
    {O : M → W →L[ℝ] W} (hY : ∀ x ∈ s, ∀ p, Y x p = p) (hO : ∀ x ∈ s, ∀ p, O x p = p)
    (hΦ : ∀ J, F'.jetValue (Φ J) =ᵐ[T'.volume] fun x => Y x (F.jetValue J x))
    (hι : ∀ f, ι f =ᵐ[T'.volume] fun x => O x (f x)) :
    IsCompactOperator ((fieldMulL T'.volume β' hβ' ∘L F'.jetValue) ∘L Φ.toContinuousLinearMap -
      ι.toContinuousLinearMap ∘L (fieldMulL T.volume β hβ ∘L F.jetValue)) := by
  have hm : MeasurableSet sᶜ := hK.isClosed.measurableSet
  have h2 := (F'.isCompactOperator_fieldMulL (memLp_indicator hβ' hm) hK fun x hx =>
    indicator_of_notMem hx β').comp_clm Φ.toContinuousLinearMap
  have h3 := (F.isCompactOperator_fieldMulL (memLp_indicator hβ hm) hK fun x hx =>
    indicator_of_notMem hx β).clm_comp ι.toContinuousLinearMap
  refine (congrArg IsCompactOperator (funext fun J => Lp.ext ?_)).mp (h2.sub h3)
  refine (Lp.coeFn_sub (fieldMulL T'.volume _ (memLp_indicator hβ' hm) (F'.jetValue (Φ J)))
    (ι (fieldMulL T.volume _ (memLp_indicator hβ hm) (F.jetValue J)))).trans (EventuallyEq.trans ?_
      (Lp.coeFn_sub (fieldMulL T'.volume β' hβ' (F'.jetValue (Φ J)))
        (ι (fieldMulL T.volume β hβ (F.jetValue J)))).symm)
  filter_upwards [coeFn_fieldMulL (memLp_indicator hβ' hm) (F'.jetValue (Φ J)),
    coeFn_fieldMulL hβ' (F'.jetValue (Φ J)), hΦ J,
    hι (fieldMulL T.volume _ (memLp_indicator hβ hm) (F.jetValue J)),
    hι (fieldMulL T.volume β hβ (F.jetValue J)),
    hac.ae_le (coeFn_fieldMulL (memLp_indicator hβ hm) (F.jetValue J)),
    hac.ae_le (coeFn_fieldMulL hβ (F.jetValue J))] with x e1 e2 e3 e4 e5 e6 e7
  rw [Pi.sub_apply, Pi.sub_apply, e1, e2, e3, e4, e5, e6, e7]
  by_cases hx : x ∈ s
  · rw [indicator_of_notMem (notMem_compl_iff.2 hx), indicator_of_notMem (notMem_compl_iff.2 hx),
      h1 x hx, hY x hx, hO x hx, hO x hx, sub_self, sub_self]
  · rw [indicator_of_mem (mem_compl hx), indicator_of_mem (mem_compl hx)]

namespace HasSameIndex

variable (h : F.HasSameIndex F' γ s)
include h

/-- **The index for terms of order zero which agree off a compact set.** -/
theorem isFredholm_fieldMulL (hK : IsCompact sᶜ) {β β' : M → V →L[ℝ] W} (hβ : MemLp β ∞ T.volume)
    (hβ' : MemLp β' ∞ T'.volume) (h1 : ∀ x ∈ s, β' x = β x)
    (hf : IsFredholm (F.diracOperator γ (fieldMulL T.volume β hβ))) :
    IsFredholm (F'.diracOperator γ (fieldMulL T'.volume β' hβ')) ∧
      (F'.diracOperator γ (fieldMulL T'.volume β' hβ')).toLinearMap.index =
        (F.diracOperator γ (fieldMulL T.volume β hβ)).toLinearMap.index := by
  obtain ⟨hac, Φ, ι, Y, O, hY, hO, hΦ, hι, h2⟩ := h
  have e1 : F.diracOperator γ (fieldMulL T.volume β hβ) =
      F.diracOperator γ 0 + fieldMulL T.volume β hβ ∘L F.jetValue :=
    ContinuousLinearMap.ext fun J => diracOperator_eq_add J
  have e2 : F'.diracOperator γ (fieldMulL T'.volume β' hβ') =
      F'.diracOperator γ 0 + fieldMulL T'.volume β' hβ' ∘L F'.jetValue :=
    ContinuousLinearMap.ext fun J => diracOperator_eq_add J
  rw [e1] at hf ⊢
  rw [e2]
  exact h2 _ _ (isLowerTerm_fieldMulL hβ)
    (isCompactOperator_fieldMulL_sub hK hac hβ hβ' h1 hY hO hΦ hι) hf

omit [SigmaCompactSpace M] in
/-- **The index on a closed manifold**, for any terms of order zero. -/
theorem index_eq [CompactSpace M] (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume)
    (B' : Lp V 2 T'.volume →L[ℝ] Lp W 2 T'.volume) (hf : IsFredholm (F.diracOperator γ B)) :
    (F'.diracOperator γ B').toLinearMap.index = (F.diracOperator γ B).toLinearMap.index := by
  obtain ⟨-, Φ, ι, -, -, -, -, -, -, h1⟩ := h
  have e1 : F.diracOperator γ B = F.diracOperator γ 0 + B ∘L F.jetValue :=
    ContinuousLinearMap.ext fun J => diracOperator_eq_add J
  have e2 : F'.diracOperator γ B' = F'.diracOperator γ 0 + B' ∘L F'.jetValue :=
    ContinuousLinearMap.ext fun J => diracOperator_eq_add J
  have h2 : IsCompactOperator (B ∘L F.jetValue) := F.isCompactOperator_jetValue.clm_comp B
  have h3 : IsCompactOperator (B' ∘L F'.jetValue) := F'.isCompactOperator_jetValue.clm_comp B'
  rw [e1] at hf ⊢
  rw [e2]
  exact (h1 _ _ (isLowerTerm_of_isCompactOperator h2) (isCompactOperator_comp_sub _ _ h2 h3) hf).2

end HasSameIndex

end MetricBundle

end FurtherProofs.InstantonKnot
