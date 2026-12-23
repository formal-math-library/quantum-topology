/-
Paths of sections with locally bounded derivatives off a thin set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Path
import Canon.Lemmas.FurtherProofs.SingularForms.Paths

/-!
# Locally bounded paths of sections

On a closed Riemannian manifold let a path of sections be smooth off a thin set, with covariant
derivatives of all orders over the cylinder which are bounded near each point.  Then the path
extends to a smooth section over the cylinder.

## Main result

* `FurtherProofs.InstantonKnot.IsThin.exists_isSmooth_cylinder_of_orderSize`
-/

open Set Manifold Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Functions of the time which are bounded on each interval are bounded by multiples of one
function. -/
private theorem exists_weight {Q : Type*} {a : ℕ → ℕ → ℝ → Q → ℝ}
    (h : ∀ j l K, ∃ C : ℝ, ∀ t ∈ Icc (-K) K, ∀ q, a j l t q ≤ C) :
    ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧ (∀ K, ∃ C, ∀ t ∈ Icc (-K) K, w t ≤ C) ∧
      ∀ j l, ∃ C, ∀ t q, a j l t q ≤ C * w t := by
  choose C hC using h
  let b (N : ℕ) : ℝ := 1 + ∑ i ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), |C i.1 i.2 N|
  have hb (N : ℕ) : 1 ≤ b N :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hN (t : ℝ) : t ∈ Icc (-(⌈|t|⌉₊ : ℝ)) ⌈|t|⌉₊ := abs_le.1 (Nat.le_ceil _)
  refine ⟨fun t => b ⌈|t|⌉₊, fun t => zero_le_one.trans (hb _), fun K =>
    ⟨∑ N ∈ Finset.range (⌈K⌉₊ + 1), b N, fun t ht => ?_⟩, fun j l =>
      ⟨1 + |C j l (max j l : ℕ)|, fun t q => ?_⟩⟩
  · exact Finset.single_le_sum (f := b) (fun N _ => zero_le_one.trans (hb N))
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_mono (abs_le.2 ht))))
  · rw [add_mul, one_mul]
    rcases le_total (max j l) ⌈|t|⌉₊ with h1 | h1
    · refine le_add_of_le_of_nonneg ((hC j l _ t (hN t) q).trans ((le_abs_self _).trans ?_))
        (mul_nonneg (abs_nonneg _) (zero_le_one.trans (hb _)))
      refine le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
        (f := fun i : ℕ × ℕ => |C i.1 i.2 ⌈|t|⌉₊|) (fun i _ => abs_nonneg _)
        (a := (j, l)) (Finset.mem_product.2 ⟨?_, ?_⟩))
      · exact Finset.mem_range.2 (Nat.lt_succ_of_le ((le_max_left j l).trans h1))
      · exact Finset.mem_range.2 (Nat.lt_succ_of_le ((le_max_right j l).trans h1))
    · refine le_add_of_nonneg_of_le (zero_le_one.trans (hb _)) ((hC j l _ t ?_ q).trans
        ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (hb _))))
      exact abs_le.1 ((Nat.le_ceil _).trans (Nat.cast_le.2 h1))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {S : Set M}
  {u : ℝ → M → V} {γ : Fin n → V →L[ℝ] V} (h : IsParallelSymbol F F γ)
include h

/-- The iterates of an operator of first order on the derivatives in time of a path of sections
which is smooth near a point. -/
private theorem exists_iterate_path_le (hS : IsClosed S)
    (hu : ∀ t, ∀ x ∉ S, F.cylinder.IsSmoothAt (fun p => u p.1 p.2) (t, x)) (j l : ℕ) :
    ∃ C : ℝ≥0, ∀ t, ∀ x ∉ S,
      ‖(F.symbolOperator γ)^[l] (fun y => iteratedDeriv j (fun s => u s y) t) x‖ₑ ≤
        C * F.cylinder.orderSize (l + j) (fun p => u p.1 p.2) (t, x) := by
  obtain ⟨C, hC⟩ := MetricBundle.exists_iterate_symbolOperator_slice_le h j l
  refine ⟨C, fun t x hx => ?_⟩
  obtain ⟨v, hv, h1⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F.cylinder)
    (isClosed_singleton (x := (t, x))) (hS.isOpen_compl.preimage continuous_snd)
      (singleton_subset_iff.2 hx) (w := fun p => u p.1 p.2) fun p hp => hu p.1 p.2 hp
  have h2 := h1 (t, x) rfl
  have h3 : (fun y => iteratedDeriv j (fun s => u s y) t) =ᶠ[𝓝 x]
      fun y => iteratedDeriv j (fun s => v (s, y)) t := by
    filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually h2.eventually_nhds]
      with y hy
    have h4 : (fun s => u s y) =ᶠ[𝓝 t] fun s => v (s, y) :=
      ((Continuous.prodMk_left y).continuousAt.eventually hy).mono fun s hs => hs.symm
    exact h4.iteratedDeriv_eq j
  rw [(MetricBundle.iterate_symbolOperator_congr h3 l).eq_of_nhds,
    ← MetricBundle.orderSize_congr_of_eventuallyEq (l + j) h2]
  exact hC v hv t x

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Paths of sections with locally bounded derivatives** off a thin set. -/
theorem IsThin.exists_isSmooth_cylinder_of_orderSize (hS : IsThin T S)
    (hs : ∀ i p q, ⟪γ i p, q⟫ = -⟪p, γ i q⟫)
    (hcl : ∀ i j p, γ i (γ j p) + γ j (γ i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hu : ∀ t, ∀ x ∉ S, F.cylinder.IsSmoothAt (fun p => u p.1 p.2) (t, x))
    (hb : ∀ p m, ∃ C : ℝ≥0, ∀ᶠ q in 𝓝 p, q.2 ∉ S →
      F.cylinder.orderSize m (fun p => u p.1 p.2) q ≤ C) :
    ∃ v : ℝ × M → V, F.cylinder.IsSmooth v ∧ ∀ t, ∀ x ∉ S, v (t, x) = u t x := by
  have h1 (j l : ℕ) (K : ℝ) : ∃ C : ℝ, ∀ t ∈ Icc (-K) K, ∀ x : {x // x ∉ S},
      ‖(F.symbolOperator γ)^[l] (fun y => iteratedDeriv j (fun s => u s y) t) x‖ ≤ C := by
    obtain ⟨D, hD⟩ := exists_iterate_path_le h hS.isClosed hu j l
    obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ p ∈ Icc (-K) K ×ˢ (univ : Set M), p.2 ∉ S →
        F.cylinder.orderSize (l + j) (fun p => u p.1 p.2) p ≤ C := by
      refine (isCompact_Icc.prod isCompact_univ).induction_on
        (p := fun s => ∃ C : ℝ≥0, ∀ p ∈ s, p.2 ∉ S →
          F.cylinder.orderSize (l + j) (fun p => u p.1 p.2) p ≤ C) ⟨0, fun _ h => h.elim⟩
        (fun s t hst => Exists.imp fun C hC p hp => hC p (hst hp)) ?_ fun p _ => ?_
      · rintro s t ⟨C, hC⟩ ⟨C', hC'⟩
        exact ⟨max C C', fun p hp hpS => hp.elim
          (fun hp => (hC p hp hpS).trans (ENNReal.coe_le_coe.2 (le_max_left _ _)))
          fun hp => (hC' p hp hpS).trans (ENNReal.coe_le_coe.2 (le_max_right _ _))⟩
      · obtain ⟨C, hC⟩ := hb p (l + j)
        exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, fun q hq => hq⟩
    refine ⟨(D * C : ℝ≥0), fun t ht x => enorm_le_coe.1 ((hD t x x.2).trans ?_)⟩
    rw [ENNReal.coe_mul]
    exact mul_le_mul' le_rfl (hC (t, x) ⟨ht, mem_univ _⟩ x.2)
  obtain ⟨w, hw, hwb, h2⟩ := exists_weight h1
  obtain ⟨v, hv, hvu, -⟩ := hS.exists_isSmooth_cylinder_of_iterate h hs hcl hw hwb hu
    fun j l => (h2 j l).imp fun C hC t x hx => hC t ⟨x, hx⟩
  exact ⟨v, hv, hvu⟩

end FurtherProofs.InstantonKnot
