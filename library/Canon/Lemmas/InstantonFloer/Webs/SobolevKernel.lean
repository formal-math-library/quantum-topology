/-
Non-degenerate critical points and the kernel of the extended Hessian on Sobolev completions.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.PairCompletions

/-!
# Non-degenerate critical points and Sobolev completions

A critical point of the perturbed Chern-Simons functional on a closed bifold is non-degenerate if
the extended Hessian has no kernel among the smooth pairs of a section and a one-form.  Then it has
none among those of class `L²_k` either, for each `k ≥ 1`, and conversely.

## Main result

* `InstantonWeb.exists_isNondegenerate_iff_injective`: the extended Hessian on Sobolev completions.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory GaugeAnalysis
open InstantonFloer.Admissible
open FurtherProofs.Orbifold.Official (IsPairCompletion)

noncomputable section

namespace InstantonWeb

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {s : Finset A.Index} {K : A.Index → Set (Coord 3)}

/-- The norm of class `L²_k` over a cover gives a completion. -/
private theorem isPairCompletion_of_enorm_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} (hK : (s, K) ∈ compactCovers A) {J : pairForms P →ₗ[ℝ] E} (hJ : DenseRange J)
    (hE : ∀ u, ‖J u‖ₑ = ∑ i ∈ s, ∑ j ∈ Finset.range (k + 1),
      eLpNorm (iteratedFDeriv ℝ j fun x => (u.1.1 i x, u.1.2 i x)) 2 (volume.restrict (K i))) :
    IsPairCompletion k J := by
  have h (u : pairForms P) : ∑ i ∈ s, sliceNormSq k i (K i) u.1 = ∑ x ∈ s ×ˢ Finset.range (k + 1),
      eLpNorm (iteratedFDeriv ℝ x.2 fun y => (u.1.1 x.1 y, u.1.2 x.1 y)) 2
        (volume.restrict (K x.1)) ^ 2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict (K i)) (p := 2)
      (f := iteratedFDeriv ℝ j fun y => (u.1.1 i y, u.1.2 i y)) two_ne_zero).symm
  refine ⟨hJ, (s, K), hK, (s ×ˢ Finset.range (k + 1)).card + 1, by finiteness, fun u => ?_⟩
  rw [hE, h, ← Finset.sum_product']
  exact ⟨(EllipticTorus.sq_sum_le_card_mul _ _).trans (mul_le_mul_left le_self_add _),
    (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => zero_le).trans
      (le_mul_of_one_le_left' le_add_self)⟩

/-- **A connection is non-degenerate exactly if its extended Hessian has no kernel on Sobolev
completions.**  Let `X` be the space of smooth pairs of a section and a one-form over a closed
bifold, and `E k` its completion in the norm of `L²_k`, taken over a finite cover by compact parts
`K i` of charts.  The extended Hessian at a connection extends from `X` to an operator `T` from
`E (k + 1)` to `E k`, and the connection is non-degenerate exactly if `T` is injective. -/
theorem exists_isNondegenerate_iff_injective [IsManifold I ∞ M] [BoundarylessManifold I M]
    [CompactSpace M] [T2Space M] (hA : A.IsOriented) {g : BifoldMetric A} {π : Perturbation A U w}
    {L : SpinLift P (U \ (S ∪ w))} {B : FrameOneForm A} (hB : P.IsConnection B)
    {X : Submodule ℝ (FramePair A)} (hX : ∀ u, u ∈ X ↔ P.IsZeroForm u.1 ∧ P.IsOneForm u.2)
    (hK : ∀ i ∈ s, IsCompact (K i) ∧ K i ⊆ A.domain i) (hs : ⋃ i ∈ s, A.chart i '' K i = univ)
    {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℝ (E k)]
    [∀ k, CompleteSpace (E k)] {J : ∀ k, X →ₗ[ℝ] E k} (hJ : ∀ k, DenseRange (J k))
    (hE : ∀ k (u : X), ‖J k u‖ₑ = ∑ i ∈ s, ∑ j ∈ Finset.range (k + 1),
      eLpNorm (iteratedFDeriv ℝ j fun x => (u.1.1 i x, u.1.2 i x)) 2 (volume.restrict (K i)))
    (k : ℕ) : ∃ T : E (k + 1) →L[ℝ] E k,
      (∀ u : X, ∃ v : X, (∀ i, ∀ x ∈ A.domain i, (extendedHessian g π L B u).1 i x = v.1.1 i x ∧
        (extendedHessian g π L B u).2 i x = v.1.2 i x) ∧ T (J (k + 1) u) = J k v) ∧
          (IsNondegenerate g π L B ↔ Function.Injective T) := by
  obtain rfl : X = pairForms P := Submodule.ext hX
  have h (k : ℕ) : IsPairCompletion k (J k) := isPairCompletion_of_enorm_eq
    ⟨hK, fun p => by simpa using hs.ge (mem_univ p)⟩ (hJ k) (hE k)
  exact exists_hessian_completion hA g π hB (h (k + 1)) (h k)

end InstantonWeb
