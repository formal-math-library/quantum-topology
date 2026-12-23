/-
The entries of continuation maps from the signs of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.Signs

/-!
# Entries and signs of operators

The entries of a continuation map count solutions with signs.  If all solutions between two critical
classes have the same sign, the entry is a multiple of this sign.

## Main results

* `FurtherProofs.InstantonKnot.Problem.exists_count_eq_mul`: numbers of solutions with one sign.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.exists_entries_eq_mul`: **entries are
  multiples of the sign of an operator**.
-/

open scoped Manifold ContDiff
open Manifold MeasureTheory Set

noncomputable section

namespace FurtherProofs

/-- The number of solutions is a multiple of their sign, if all solutions have the same sign. -/
theorem InstantonKnot.Problem.exists_count_eq_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {P : Problem 𝒯 Λ Φ} {K : Set (Λ × (M → V))} {σ : Λ × (M → V) → ℤ} {s : ℤ}
    (h : ∀ z ∈ P.solutions K, P.IsRegular z → σ z = s) : ∃ m : ℕ, P.count K σ = m * s := by
  classical
  by_cases hf : (Function.support fun c : Quotient (P.setoid K) =>
    if P.IsRegular c.out.1 then σ c.out.1 else 0).Finite
  · refine ⟨hf.toFinset.card, (finsum_eq_sum _ hf).trans ?_⟩
    refine (Finset.sum_eq_card_nsmul (b := s) fun c hc => ?_).trans (nsmul_eq_mul ..)
    have h1 : P.IsRegular c.out.1 := of_not_not fun h => (hf.mem_toFinset.1 hc) (if_neg h)
    exact (if_pos h1).trans (h _ c.out.2 h1)
  · exact ⟨0, (finsum_of_infinite_support hf).trans (by simp)⟩

/-- The sign of an operator with borders of dimension zero. -/
private theorem sign_eq_withoutBorder {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (σ : InstantonKnot.BorderFunction E F) {p q : ℕ}
    (hp : p = 0) (hq : q = 0) (R : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) :
    σ R = σ (InstantonKnot.withoutBorder (InstantonKnot.corner R)) := by
  subst hp hq
  rw [← InstantonKnot.eq_withoutBorder]

namespace MonopoleKnot.SpincBundle.Continuation

open InstantonKnot SpincBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {N N' : CountedDatum} {W : S.Continuation N N'}
  {ρ : ∀ k, (slices N N' k).metric.FormTerm} {o : FormSigns T}
  {σ : W.NormalSigns (fun _ => 0) parity (endSigns N N') ρ o}

/-- **Entries are multiples of the sign of an operator**, if this is the sign of all solutions. -/
theorem exists_entries_eq_mul
    (hσ : W.signs = (σ.areClassSigns isRegular_slices (orientations N N') parity_eq).signSystem
      isRegular_slices) {P : S.Family Unit} (hP : P.IsCylindrical W)
    {B : ∀ k, (slices N N' k).Monopole} {s : ℤ}
    (h : ∀ v, (P.problem fun _ _ => ()).IsSolution ((), v) →
      v ∈ withLimits W.toEnd (fun k => (B k).toClass) →
      (P.problem fun _ _ => ()).IsRegular ((), v) →
      ∃ g : boundedGaugeGroup T, turn g v ∈ W.near B ∧
        σ.sign (fun k => .inl (B k)) (hP.metricAt ()) (withoutBorder
          ((P.problem fun _ _ => ()).fieldOperator ((), turn g v))) = s) :
    ∃ m : ℕ, W.entries hP univ (B (.inl ())).toClass (B (.inr ())).toClass = m * s := by
  have h0 : limits (B (.inl ())).toClass (B (.inr ())).toClass = fun k => (B k).toClass :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  show ∃ m : ℕ, W.signs.number hP univ (limits _ _) = m * s
  rw [h0, SignSystem.number, Problem.number]
  refine Problem.exists_count_eq_mul fun z hz hr => ?_
  obtain ⟨⟨⟩, v⟩ := z
  obtain ⟨g, hB, rfl⟩ := h v hz.1 hz.2.1 hr
  have h1 := isSolution_turn hz.1 g
  have hC := S.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const
  have h2 := (W.signs.isCoherent hP).isInvariant fun k => (B k).toClass
  obtain ⟨h3, h4⟩ := h2.sgn_eq hC (z := ((), v)) (w := ((), turn g v)) ⟨hz.1, hz.2.1⟩
    ⟨h1, W.near_subset _ hB⟩ rfl ⟨_, g.2.1, fun x => (g.1 x).norm_coe, rfl⟩ hr
  refine h4.trans ?_
  rw [hσ]
  obtain ⟨L, hL, hi⟩ := h3
  rw [hL.linearization_eq]
  have h5 := (σ.areClassSigns isRegular_slices (orientations N N') parity_eq).isGivenBy
    isRegular_slices hP univ B
  have h6 : ((), turn g v) ∈ P.solutions (withLimits W.toEnd fun k => (B k).toClass) :=
    ⟨h1, W.near_subset _ hB⟩
  have h7 : corner (bordered L) = (P.problem fun _ _ => ()).fieldOperator ((), turn g v) :=
    (corner_bordered L).trans (Family.fst_comp_eq_fieldOperator hL h1.isField)
  refine (dif_pos h6).trans ((h5.sign_eq (y := ⟨((), turn g v), h1, mem_univ _, hB⟩)
    (S := bordered L) h7 (isInvertible_bordered hi)).trans ?_)
  rw [← h7]
  exact sign_eq_withoutBorder _ Module.finrank_zero_of_subsingleton
    Module.finrank_zero_of_subsingleton _

end MonopoleKnot.SpincBundle.Continuation

end FurtherProofs
