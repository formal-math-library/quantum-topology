/-
A tame perturbation is a smooth map of Sobolev spaces of paths on the whole line.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Bounds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Line
import Mathlib.Order.Filter.EventuallyConst

/-!
# Tame perturbations on the line

Let `z₀` be a smooth path of pairs which is constant for large and for small times.  The difference
of a tame perturbation along `z₀ + z` and along `z₀` is a smooth function of the path `z` of class
`L²_k` on `ℝ × Y`, for `k ≥ 2`.  No completion is chosen: the paths are parts of the vectors of a
normed space, and their images are taken to another one.

## Main results

* `FurtherProofs.MonopoleKnot.exists_bounds_onLine`: bounds for the derivatives.
* `FurtherProofs.MonopoleKnot.exists_contDiff_line`: the smooth map.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open FarTopology.InstantonClosed (exists_derivatives_of_smooth_families)
open EllipticFredholm (toCompletion norm_toCompletion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Sequences of functions with finitely many values which are Cauchy uniformly have a precompact
set of values. -/
private theorem totallyBounded_of_finite_range {α X : Type*} [PseudoMetricSpace X] {y : ℕ → α → X}
    (h : ∀ i, (range (y i)).Finite)
    (hy : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ a, dist (y i a) (y N a) < ε) :
    TotallyBounded (⋃ i, range (y i)) := by
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := hy ε hε
  refine ⟨⋃ i ∈ Iic N, range (y i), (finite_Iic N).biUnion fun i _ => h i, ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, a, rfl⟩
  simp only [mem_iUnion]
  rcases le_total i N with hi | hi
  · exact ⟨y i a, ⟨i, hi, a, rfl⟩, Metric.mem_ball_self hε⟩
  · exact ⟨y N a, ⟨N, mem_Iic.2 le_rfl, a, rfl⟩, hN i hi a⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {k : ℕ}
  {z₀ : smoothPaths Y}

/-- The translates of a path that is constant for large and for small times are finitely many paths
near `[0, 1]`. -/
theorem finite_range_shiftPath (k : ℕ) (h₁ : EventuallyConst z₀.1 atTop)
    (h₂ : EventuallyConst z₀.1 atBot) :
    (range fun n : ℤ => toCompletion (pathSeminorm he k) (shiftPath n z₀)).Finite := by
  obtain ⟨x, hx⟩ := h₁.eventuallyEq_const
  obtain ⟨x', hx'⟩ := h₂.eventuallyEq_const
  obtain ⟨M, hM⟩ := eventually_atTop.1 hx
  obtain ⟨M', hM'⟩ := eventually_atBot.1 hx'
  have h : ∀ n n' : ℤ, (∀ t : ℝ, |t| < 2 → z₀.1 (t + n) = z₀.1 (t + n')) →
      toCompletion (pathSeminorm he k) (shiftPath n z₀) =
        toCompletion (pathSeminorm he k) (shiftPath n' z₀) := fun n n' hn => by
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, norm_toCompletion]
    exact pathNormNat_eq_zero he k fun t ht => sub_eq_zero.2 (hn t ht)
  have h1 : ∀ n : ℤ, ⌈M + 2⌉ ≤ n → ∀ t : ℝ, |t| < 2 → z₀.1 (t + n) = x := fun n hn t ht =>
    hM _ (by linarith [Int.ceil_le.1 hn, (abs_lt.1 ht).1])
  have h2 : ∀ n : ℤ, n ≤ ⌊M' - 2⌋ → ∀ t : ℝ, |t| < 2 → z₀.1 (t + n) = x' := fun n hn t ht =>
    hM' _ (by linarith [Int.le_floor.1 hn, (abs_lt.1 ht).2])
  refine ((finite_uIcc ⌈M + 2⌉ ⌊M' - 2⌋).image fun n =>
    toCompletion (pathSeminorm he k) (shiftPath n z₀)).subset ?_
  rintro _ ⟨n, rfl⟩
  rcases le_total ⌈M + 2⌉ n with h3 | h3
  · exact ⟨_, left_mem_uIcc, h _ _ fun t ht => (h1 _ le_rfl t ht).trans (h1 n h3 t ht).symm⟩
  rcases le_total n ⌊M' - 2⌋ with h4 | h4
  · exact ⟨_, right_mem_uIcc, h _ _ fun t ht => (h2 _ le_rfl t ht).trans (h2 n h4 t ht).symm⟩
  · exact ⟨n, mem_uIcc_of_ge h4 h3, rfl⟩

/-- A path that is constant far out and a path on the line have finitely many unit pieces. -/
theorem finite_range_unitPiece (h₁ : EventuallyConst z₀.1 atTop) (h₂ : EventuallyConst z₀.1 atBot)
    (w : linePaths Y) : (range fun n : ℤ =>
      toCompletion (pathSeminorm he k) (shiftPath n z₀ + unitPiece n w)).Finite := by
  obtain ⟨N, hN⟩ := w.2.2
  have h3 : w.1 =ᶠ[atTop] fun _ => 0 := (eventually_ge_atTop (N : ℝ)).mono fun t ht =>
    hN t (ht.trans (le_abs_self t))
  have h4 : w.1 =ᶠ[atBot] fun _ => 0 := (eventually_le_atBot (-N : ℝ)).mono fun t ht =>
    hN t ((le_neg.1 ht).trans (neg_le_abs t))
  have h5 : EventuallyConst (z₀ + ⟨w.1, w.2.1⟩ : smoothPaths Y).1 atTop :=
    h₁.add ((EventuallyConst.const 0).congr h3.symm)
  have h6 : EventuallyConst (z₀ + ⟨w.1, w.2.1⟩ : smoothPaths Y).1 atBot :=
    h₂.add ((EventuallyConst.const 0).congr h4.symm)
  exact finite_range_shiftPath k h5 h6

/-- Along a Cauchy sequence of paths on the line, the unit pieces are precompact. -/
theorem totallyBounded_unitPieces (h₁ : EventuallyConst z₀.1 atTop)
    (h₂ : EventuallyConst z₀.1 atBot) {w : ℕ → linePaths Y}
    (hw : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ i' ≥ N, lineNorm e k (w i - w i').1 < ε) :
    TotallyBounded (toCompletion (pathSeminorm he k) ''
      {z | ∃ i n, z = shiftPath n z₀ + unitPiece n (w i)}) := by
  refine (totallyBounded_of_finite_range (y := fun i n =>
    toCompletion (pathSeminorm he k) (shiftPath n z₀ + unitPiece n (w i)))
      (fun i => finite_range_unitPiece h₁ h₂ (w i)) fun ε hε => ?_).subset ?_
  · refine (hw ε hε).imp fun N hN i hi n => ?_
    rw [dist_eq_norm, ← map_sub, norm_toCompletion, add_sub_add_left_eq_sub, ← map_sub]
    exact (pathNormNat_unitPiece_le he k _ n).trans_lt (hN i hi N le_rfl)
  · rintro _ ⟨_, ⟨i, n, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, n, rfl⟩

variable {V X Z : Type*} [AddCommGroup V] [Module ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {T : linePaths Y →ₗ[ℝ] Z} {C : ℝ}

include he in
/-- The derivatives along lines of the perturbation on the line. -/
theorem exists_derivatives_onLine (hT : ∀ w, ‖T w‖ ≤ C * lineNorm e k w.1) (hq : IsSmoothMap q)
    (z₀ : smoothPaths Y) (R : V →ₗ[ℝ] linePaths Y) :
    ∃ d : ∀ m, V → MultilinearMap ℝ (fun _ : Fin m => V) Z,
      (∀ m v (h : Fin m → V), d m v h = T (hq.onLine z₀ (fun i => R (h i)) (R v))) ∧
      ∀ m v b (h : Fin m → V), HasDerivAt (fun s : ℝ => d m (v + s • b) h)
        (d (m + 1) v (Fin.cons b h)) 0 := by
  obtain ⟨d, h0, hd, -, -⟩ := exists_derivatives_of_smooth_families
    (f := fun v => T (hq.onLine z₀ Fin.elim0 (R v))) fun n a b => by
      simpa only [map_add, map_sum, map_smul] using
        contDiff_onLine he hT hq z₀ Fin.elim0 (R a) fun k => R (b k)
  refine ⟨d, fun m => ?_, hd⟩
  induction m with
  | zero => exact fun v h => (h0 v h).trans (by rw [Subsingleton.elim (fun i => R (h i)) Fin.elim0])
  | succ m ih =>
    intro v h
    have h1 := hd m v (h 0) (Fin.tail h)
    simp only [ih, Fin.cons_self_tail, map_add, map_smul] at h1
    refine (h1.unique (hasDerivAt_onLine he hT hq z₀ _ (R v) (R (h 0)))).trans ?_
    congr 2

variable [T2Space Y]

/-- **Bounds on the line** for the derivatives of a tame perturbation along a Cauchy sequence. -/
theorem exists_bounds_onLine (hq : IsTame he u q) (hk : 2 ≤ k) (m : ℕ)
    (h₁ : EventuallyConst z₀.1 atTop) (h₂ : EventuallyConst z₀.1 atBot) {w : ℕ → linePaths Y}
    (hw : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ i' ≥ N, lineNorm e k (w i - w i').1 < ε) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ i (h : Fin (m + 1) → linePaths Y),
      lineNorm e k (hq.isSmoothMap.onLine z₀ h (w i)).1 ≤ K * ∏ j, lineNorm e k (h j).1) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ i' ≥ N, ∀ h : Fin (m + 1) → linePaths Y,
      lineNorm e k (hq.isSmoothMap.onLine z₀ h (w i) -
        hq.isSmoothMap.onLine z₀ h (w i')).1 ≤ ε * ∏ j, lineNorm e k (h j).1 := by
  obtain ⟨⟨K, hK, h1⟩, h2⟩ := exists_bounds_onPaths hq hk (m + 1)
    (totallyBounded_unitPieces (he := he) h₁ h₂ hw)
  constructor
  · refine ⟨K, hK, fun i h => lineNorm_le_of_forall_unitPiece he k hK _ h fun n => ?_⟩
    rw [IsSmoothMap.unitPiece_onLine]
    exact h1 _ ⟨i, n, rfl⟩ _
  · intro ε hε
    obtain ⟨δ, hδ, h3⟩ := h2 ε hε
    refine (hw δ hδ).imp fun N hN i hi i' hi' h =>
      lineNorm_le_of_forall_unitPiece he k hε.le _ h fun n => ?_
    rw [map_sub, IsSmoothMap.unitPiece_onLine, IsSmoothMap.unitPiece_onLine]
    refine h3 _ ⟨i, n, rfl⟩ _ ⟨i', n, rfl⟩ ?_ _
    rw [add_sub_add_left_eq_sub, ← map_sub]
    exact (pathNormNat_unitPiece_le he k _ n).trans_lt (hN i hi i' hi')

/-- **A tame perturbation on the line is a smooth map.**  The paths `R v` are parts of the vectors
of a dense subspace of `X`, and the values are taken to `Z` by `T`, both continuously for the `L²_k`
norm on the line. -/
theorem exists_contDiff_line [CompleteSpace Z] (hq : IsTame he u q) (hk : 2 ≤ k)
    (h₁ : EventuallyConst z₀.1 atTop) (h₂ : EventuallyConst z₀.1 atBot) {j : V →ₗ[ℝ] X}
    (hj : DenseRange j) {R : V →ₗ[ℝ] linePaths Y} (hR : ∀ v, lineNorm e k (R v).1 ≤ C * ‖j v‖)
    (hT : ∀ w, ‖T w‖ ≤ C * lineNorm e k w.1) :
    ∃ Q : X → Z, ContDiff ℝ ∞ Q ∧ ∀ m v (h : Fin m → V), iteratedFDeriv ℝ m Q (j v)
      (fun i => j (h i)) = T (hq.isSmoothMap.onLine z₀ (fun i => R (h i)) (R v)) := by
  obtain ⟨d, hd, hd'⟩ := exists_derivatives_onLine (he := he) hT hq.isSmoothMap z₀ R
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hR' : ∀ v, lineNorm e k (R v).1 ≤ max C 0 * ‖j v‖ := fun v => (hR v).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hT' : ∀ w, ‖T w‖ ≤ max C 0 * lineNorm e k w.1 := fun w => (hT w).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hP : ∀ {m : ℕ} (h : Fin m → V), ∏ i, lineNorm e k (R (h i)).1 ≤
      max C 0 ^ m * ∏ i, ‖j (h i)‖ := fun {m} h => by
    refine (Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) fun i _ => hR' (h i)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hw : ∀ a : ℕ → V, CauchySeq (fun i => j (a i)) → ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ i' ≥ N,
      lineNorm e k (R (a i) - R (a i')).1 < ε := fun a ha ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha (ε / (max C 0 + 1)) (by positivity)
    refine ⟨N, fun i hi i' hi' => ?_⟩
    rw [← map_sub]
    refine (hR' _).trans_lt ?_
    have h1 := hN i hi i' hi'
    rw [dist_eq_norm, ← map_sub, lt_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg (j (a i - a i'))]
  obtain ⟨Q, hQ, -, hQd⟩ := exists_contDiff_extension_of_cauchy j hj (d 0 · Fin.elim0) d
    (fun a m => by rw [Subsingleton.elim m Fin.elim0]) hd'
    (fun m v => by
      obtain ⟨⟨K, hK, hb⟩, -⟩ := exists_bounds_onLine hq hk m h₁ h₂ (w := fun _ => R v)
        (hw (fun _ => v) (cauchySeq_const (j v)))
      refine ⟨max C 0 * (K * max C 0 ^ (m + 1)), fun h => ?_⟩
      rw [hd, mul_assoc, mul_assoc]
      exact (hT' _).trans (mul_le_mul_of_nonneg_left ((hb 0 _).trans
        (mul_le_mul_of_nonneg_left (hP h) hK)) hC))
    (fun m a ha ε hε => by
      obtain ⟨-, hb⟩ := exists_bounds_onLine hq hk m h₁ h₂ (hw a ha)
      obtain ⟨N, hN⟩ := hb (ε / (max C 0 ^ (m + 2) + 1)) (by positivity)
      filter_upwards [eventually_ge_atTop (N, N)] with p hp h
      rw [hd, hd, ← map_sub]
      refine (hT' _).trans ((mul_le_mul_of_nonneg_left ((hN _ hp.1 _ hp.2 _).trans
        (mul_le_mul_of_nonneg_left (hP h) (by positivity))) hC).trans ?_)
      have h1 : max C 0 ^ (m + 2) / (max C 0 ^ (m + 2) + 1) ≤ 1 :=
        (div_le_one (by positivity)).2 (by linarith)
      have h2 : 0 ≤ ε * ∏ i, ‖j (h i)‖ :=
        mul_nonneg hε.le (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      exact (by ring : _ = _ * _).trans_le (mul_le_of_le_one_left h2 h1))
  exact ⟨Q, hQ, fun m v h => (hQd m v h).trans (hd m v h)⟩

end FurtherProofs.MonopoleKnot
