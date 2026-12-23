/-
Monopoles of dimension zero on unions of cylinders whose limits have the same height.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.FunctionalGap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Constant
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Energy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Height
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.NearOnto
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.TwistedPairs

/-!
# Thin slabs and heights

On a union of cylinders we consider equations which are constant in time off a slab.  If the slab is
thin, the height of the limits of a monopole of dimension zero hardly increases from the incoming to
the outgoing ends.  If it is the same at both, then such monopoles are compact: no trajectory has so
little energy that it could be lost.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.sum_height_sub_le`: the heights.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_limit_of_slab`: the limits.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory MonopoleFloer Module

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {ι : Type} [Fintype ι] {N : ι → SliceDatum} {W : S.Cobordism N N}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M} (h : W.IsCylinder c) {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : S.Family Λ}
  {f : ∀ i, (N i).CriticalClass → ℝ} {x : ∀ k, (Sum.elim N N k).CriticalClass} {s t B : ℝ}
  {D : ι → ℝ}

section Condition

variable {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  {C : Λ → (M → PairSpace) → Φ} (hf : ∀ i, (N i).IsHeight (f i)) (hP : P.HasRegularSlices W C)
  {z : Λ × (M → PairSpace)} (hz : z ∈ (P.problem C).solutions
    (W.ofDimension (P.problem C) x (finrank ℝ Λ - finrank ℝ Φ)))
include h hf hP hz

/-- The functional at the ends of monopoles of dimension zero. -/
private theorem sum_functional_eq {y : ∀ k, MonopoleFloer.Field (Sum.elim N N k).Slice}
    (hy : ∀ k, (Sum.elim N N k).IsGenerator (y k)) (hzy : IsAsymptotic W.toEnd z.2 y) :
    ∑ k, Sum.elim (fun _ => -1) (fun _ => 1) k * (Sum.elim N N k).functional (y k) =
      ∑ i, f i (x (.inr i)) - ∑ i, f i (x (.inl i)) := by
  choose x' hx using fun k => (hy k).exists_isRepresentedBy
  obtain rfl := hP.eq_of_mem_withLimits hz.1 hz.2.1
    (IsAsymptotic.mem_withLimits W.isEndSystem hzy hx)
  have hN (i : ι) : (N i).IsRegular := hP.isRegular (.inl i)
  obtain ⟨L, hL, -, hi⟩ := h.hasDimension hP.toIsCylindrical hP.isCondition (l := z.1) (v := z.2)
    (fun i => (hN i).isNondegenerate (hx (.inl i)).isMonopole)
    (fun i => (hN i).isNondegenerate (hx (.inr i)).isMonopole)
      ⟨hzy.1, Sum.rec (fun i => hzy.2 (.inl i)) fun i => hzy.2 (.inr i)⟩
  obtain ⟨L', hL', -, hi'⟩ := hz.2.2
  have h1 : ∑ i, (N i).flow (y (.inl i)) (y (.inr i)) = 0 := by
    rw [hL.eq hL', hi'] at hi
    linarith
  have h2 : ∑ i, ((N i).flow (y (.inl i)) (y (.inr i)) : ℝ) = 0 := by exact_mod_cast h1
  have h3 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hf i (hx (.inl i)) (hx (.inr i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h2, mul_zero, add_zero, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib] at h3
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, neg_one_mul, one_mul, Finset.sum_neg_distrib]
  linarith

/-- **The height** of the limits increases at most with the slopes, for the time of the slab. -/
theorem sum_height_sub_le (hst : s ≤ t) (hD : ∀ i, (N i).IsSlope B (D i)) (hz1 : P.metric z.1 = 1)
    (hB : ∀ i, (h.neck i).HasGrowth
      (fun v x => P.term z.1 v x - (h.neck i).term 1 v x) (Icc s t) B) :
    ∑ i, f i (x (.inr i)) - ∑ i, f i (x (.inl i)) ≤ (∑ i, D i) * (t - s) := by
  obtain ⟨w, hw, hzw, y, hy, hwy⟩ := Ends.exists_isAsymptotic_isRepresentedBy hP hz.1 hz.2.1
  have h1 := (W.isInvariant_ofDimension hP.isCondition (P := P) x _ univ).mem_solutions
    (z := z) ⟨hz.1, hz.2, mem_univ _⟩ hw hzw
  have hy' (k) := (hy k).isGenerator
  rw [← h.sum_functional_eq hf hP (z := (z.1, w)) ⟨h1.1, h1.2.1⟩ hy' hwy]
  exact h.sum_functional_le hst hD hz1 hB h1.1 (fun k => (hy' k).smooth) hwy

end Condition

/-- **Limits of monopoles of dimension zero** for equations which are constant off a thin slab, if
the limits at the ends have the same height. -/
theorem exists_limit_of_slab (hN : ∀ i, (N i).IsRegular) (hst : s < t)
    (hD : ∀ i, (N i).IsSlope B (D i)) {g : ℝ} (hg : ∀ i, (N i).IsFunctionalGap g)
    (hDg : (∑ i, D i) * (t - s) < g) (hf : ∀ i, (N i).IsHeight (f i))
    (hx : ∑ i, f i (x (.inl i)) = ∑ i, f i (x (.inr i))) (hP : h.IsOn P) {K : Set Λ}
    (hK : IsCompact K) (hB : ∀ i, ∀ l ∈ K, (h.neck i).HasGrowth
      (fun v x => P.term l v x - (h.neck i).term 1 v x) (Icc s t) B)
    {d : ℤ} (hd : d = finrank ℝ Λ) {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem fun _ _ => ()).solutions
      (W.ofDimension (P.problem fun _ _ => ()) x d) ∧ (z n).1 ∈ K) :
    ∃ z' ∈ (P.problem fun _ _ => ()).solutions (W.ofDimension (P.problem fun _ _ => ()) x d),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ S.TendsToPair (z ∘ φ) z' := by
  have hP' := hP.hasRegularSlices (C := fun _ _ => ()) hN
    (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
  have hd' : d = (finrank ℝ Λ : ℤ) - finrank ℝ Unit := by
    rw [hd, finrank_zero_of_subsingleton (M := Unit), Nat.cast_zero, sub_zero]
  exact hP'.exists_limit_of_functional hK (Sum.rec hg hg) (fun z hz hzK y hy hzy =>
    h.sum_functional_le hst.le hD (hP.metric_eq_one z.1) (fun i => hB i z.1 hzK) hz hy hzy)
    (fun z hz hzK y hy hzy => by
      rw [h.sum_functional_eq hf hP' (hd' ▸ hz) hy hzy, hx, sub_self]
      linarith) hz

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder
