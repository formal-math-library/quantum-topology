/-
The derivatives of tame perturbations along paths on the whole line, in low Sobolev norms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LineMap

/-!
# Derivatives of tame perturbations on the line

The derivative of a tame perturbation at a path of class `L²_k` is an operator on the paths of class
`L²_j` for `j ≤ k`.  On precompact sets of paths on `[0, 1] × Y` the bounds are uniform.  So there
is one bound on the whole line, if the translates of the path are precompact, and far out the
derivatives at two paths which tend to each other are near each other.

## Main results

* `FurtherProofs.MonopoleKnot.exists_forall_sub_le_of_extendsContinuously`,
  `FurtherProofs.MonopoleKnot.exists_forall_le_of_extendsContinuously`: uniform bounds.
* `FurtherProofs.MonopoleKnot.totallyBounded_range_shiftPath`: translates of paths.
* `FurtherProofs.MonopoleKnot.exists_lineNorm_onLine_le`: the derivative on the line.
* `FurtherProofs.MonopoleKnot.exists_lineNorm_onLine_sub_le_of_near`: the derivatives along near
  paths.
* `FurtherProofs.MonopoleKnot.exists_lineNorm_onLine_sub_le`: the derivatives far out.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter
open EllipticFredholm (toCompletion norm_toCompletion)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} [MeasurableSpace Y]
  [BorelSpace Y] [CompactSpace Y] {j k m : ℕ} {σ : Fin m → (ℝ → MonopoleFloer.Field Y) → ℝ}
  {l : (ℝ → MonopoleFloer.Field Y) → ℝ} {S : Set (smoothPaths Y)}

/-- Near precompact sets of paths a map that extends continuously is uniformly continuous. -/
theorem exists_forall_sub_le_of_extendsContinuously (h : ExtendsContinuously e q k σ l)
    (hS : TotallyBounded (toCompletion (pathSeminorm he k) '' S)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ S, ∀ w, pathNormNat e k (z - w).1 < δ →
      ∀ hs : Fin m → smoothPaths Y, l (slicewiseDerivative q (fun i => (hs i).1) z.1 -
        slicewiseDerivative q (fun i => (hs i).1) w.1) ≤ ε * ∏ i, σ i (hs i).1 := by
  have hn : ∀ z, ‖toCompletion (pathSeminorm he k) z‖ = pathNormNat e k z.1 :=
    norm_toCompletion (pathSeminorm he k)
  by_contra! hcon
  choose z hz w hzw hs hlt using fun n : ℕ => hcon (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨a, -, φ, hφ, ha⟩ := (hS.closure.isCompact_of_isClosed isClosed_closure).tendsto_subseq
    fun n => subset_closure (mem_image_of_mem (toCompletion (pathSeminorm he k)) (hz n))
  have h0 : Tendsto (fun n => toCompletion (pathSeminorm he k) (z (φ n) - w (φ n))) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => ((hn _).trans_lt (hzw (φ n))).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
  have ha' : Tendsto (fun n => toCompletion (pathSeminorm he k) (w (φ n))) atTop (𝓝 a) := by
    simpa using ha.sub h0
  set x : ℕ → smoothPaths Y := fun i => if Even i then z (φ (i / 2)) else w (φ (i / 2)) with hx
  have h2 := Nat.tendsto_div_const_atTop two_ne_zero
  have h3 : Tendsto (fun i => toCompletion (pathSeminorm he k) (x i)) atTop (𝓝 a) :=
    (Tendsto.if' (p := Even) (ha.comp h2) (ha'.comp h2)).congr fun i => (apply_ite _ _ _ _).symm
  have h4 := cauchySeq_iff_tendsto_dist_atTop_0.1 h3.cauchySeq
  simp only [dist_eq_norm, ← map_sub, hn] at h4
  obtain ⟨⟨n₁, n₂⟩, hN⟩ := eventually_atTop.1 (h.2 _ (fun i => (x i).2) h4 ε hε)
  set n := max n₁ n₂
  have h5 := hN (2 * n, 2 * n + 1) ⟨by simp only; omega, by simp only; omega⟩
    (fun i => (hs (φ n) i).1) fun i => (hs (φ n) i).2
  have h6 : x (2 * n) = z (φ n) := by simp [hx]
  have h7 : x (2 * n + 1) = w (φ n) := by simp [hx, Nat.mul_add_div]
  rw [h6, h7] at h5
  exact (hlt (φ n)).not_ge h5

/-- On precompact sets of paths a map that extends continuously is bounded. -/
theorem exists_forall_le_of_extendsContinuously (hq : IsSmoothMap q) (hσ : ∀ i v, 0 ≤ σ i v)
    (h : ExtendsContinuously e q k σ (pathNormNat e j))
    (hS : TotallyBounded (toCompletion (pathSeminorm he k) '' S)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ S, ∀ hs : Fin m → smoothPaths Y,
      pathNormNat e j (slicewiseDerivative q (fun i => (hs i).1) z.1) ≤ K * ∏ i, σ i (hs i).1 := by
  have hn : ∀ z, ‖toCompletion (pathSeminorm he k) z‖ = pathNormNat e k z.1 :=
    norm_toCompletion (pathSeminorm he k)
  obtain ⟨δ, hδ, h1⟩ := exists_forall_sub_le_of_extendsContinuously h hS one_pos
  obtain ⟨t, ht, htf, hc⟩ := exists_subset_image_finite_and.1
    (totallyBounded_iff_subset.1 hS _ (Metric.dist_mem_uniformity hδ))
  choose C hC using fun z : smoothPaths Y => h.1 z.1 z.2
  refine ⟨1 + ∑ z ∈ htf.toFinset, |C z|, by positivity, fun z hz hs => ?_⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, hzw⟩ := mem_iUnion₂.1 (hc (mem_image_of_mem _ hz))
  have h2 := h1 z hz w (by
    rw [← hn, map_sub, ← dist_eq_norm]
    exact hzw) hs
  have h3 := hC w (fun i => (hs i).1) fun i => (hs i).2
  have h0 : 0 ≤ ∏ i, σ i (hs i).1 := Finset.prod_nonneg fun i _ => hσ i _
  have h4 : C w ≤ ∑ z ∈ htf.toFinset, |C z| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun z => |C z|) (fun _ _ => abs_nonneg _) (htf.mem_toFinset.2 hw))
  refine ((congrArg (pathNormNat e j) (sub_add_cancel _ _).symm).trans_le (pathNormNat_add_le he j
    (hq.onPaths hs z - hq.onPaths hs w).2 (hq.onPaths hs w).2)).trans ((add_le_add h2
      (h3.trans (mul_le_mul_of_nonneg_right h4 h0))).trans_eq (add_mul _ _ _).symm)

/-- The translates of a path which tends to a path that is constant far out. -/
theorem totallyBounded_range_shiftPath {b v : smoothPaths Y} (h₁ : EventuallyConst b.1 atTop)
    (h₂ : EventuallyConst b.1 atBot)
    (hv : Tendsto (fun n : ℤ => pathNormNat e k (shiftPath n v).1) cofinite (𝓝 0)) :
    TotallyBounded (toCompletion (pathSeminorm he k) ''
      range fun n : ℤ => shiftPath n (b + v)) := by
  have hn : ∀ z, ‖toCompletion (pathSeminorm he k) z‖ = pathNormNat e k z.1 :=
    norm_toCompletion (pathSeminorm he k)
  have h3 : Tendsto (fun n : ℤ => toCompletion (pathSeminorm he k) (shiftPath n v)) cofinite
      (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [hn] using hv)
  refine ((finite_range_shiftPath (he := he) k h₁ h₂).isCompact.add
    h3.isCompact_insert_range_of_cofinite).totallyBounded.subset ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  simp only [map_add]
  exact add_mem_add ⟨n, rfl⟩ (mem_insert_of_mem _ ⟨n, rfl⟩)

variable {u : (x : Y) → TangentSpace (𝓡 3) x} [T2Space Y] {z z' : smoothPaths Y}

/-- **The derivative of a tame perturbation on the line** along a path whose translates are
precompact. -/
theorem exists_lineNorm_onLine_le (hq : IsTame he u q) (hk : 2 ≤ k) (hj : j ≤ k)
    (hz : TotallyBounded (toCompletion (pathSeminorm he k) '' range fun n : ℤ => shiftPath n z)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : linePaths Y,
      lineNorm e j (hq.isSmoothMap.onLine z ![w] 0).1 ≤ K * lineNorm e j w.1 := by
  obtain ⟨K, hK, h⟩ := exists_forall_le_of_extendsContinuously hq.isSmoothMap
    (Fin.cases (fun _ => Real.sqrt_nonneg _) fun _ _ => Real.sqrt_nonneg _)
    (hq.derivative_sobolev k hk j hj 0) hz
  refine ⟨K, hK, fun w => ?_⟩
  have h1 := lineNorm_le_of_forall_unitPiece he j hK (hq.isSmoothMap.onLine z ![w] 0) ![w]
    fun n => ?_
  · simpa using h1
  · rw [IsSmoothMap.unitPiece_onLine, map_zero, add_zero]
    exact (h _ ⟨n, rfl⟩ fun i => unitPiece n (![w] i)).trans_eq (by simp)

/-- **Along near paths** the derivatives of a tame perturbation are near each other. -/
theorem exists_lineNorm_onLine_sub_le_of_near (hq : IsTame he u q) (hk : 2 ≤ k) (hj : j ≤ k)
    (hz : TotallyBounded (toCompletion (pathSeminorm he k) '' range fun n : ℤ => shiftPath n z))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ z' : smoothPaths Y,
      (∀ n : ℤ, pathNormNat e k (shiftPath n (z - z')).1 < δ) → ∀ w : linePaths Y,
        lineNorm e j (hq.isSmoothMap.onLine z ![w] 0 - hq.isSmoothMap.onLine z' ![w] 0).1 ≤
          ε * lineNorm e j w.1 := by
  obtain ⟨δ, hδ, h1⟩ := exists_forall_sub_le_of_extendsContinuously (he := he)
    (hq.derivative_sobolev k hk j hj 0) hz hε
  refine ⟨δ, hδ, fun z' h w => ?_⟩
  have h2 := lineNorm_le_of_forall_unitPiece he j hε.le
    (hq.isSmoothMap.onLine z ![w] 0 - hq.isSmoothMap.onLine z' ![w] 0) ![w] fun n => ?_
  · simpa using h2
  rw [map_sub, IsSmoothMap.unitPiece_onLine, IsSmoothMap.unitPiece_onLine, map_zero, add_zero,
    add_zero]
  have h3 := h n
  rw [map_sub] at h3
  exact (h1 _ ⟨n, rfl⟩ _ h3 fun i => unitPiece n (![w] i)).trans_eq (by simp)

/-- **Far out** the derivatives of a tame perturbation along two paths which tend to each other are
near each other. -/
theorem exists_lineNorm_onLine_sub_le (hq : IsTame he u q) (hk : 2 ≤ k) (hj : j ≤ k)
    (hz : TotallyBounded (toCompletion (pathSeminorm he k) '' range fun n : ℤ => shiftPath n z))
    (hz' : TotallyBounded (toCompletion (pathSeminorm he k) '' range fun n : ℤ => shiftPath n z'))
    (h : Tendsto (fun n : ℤ => pathNormNat e k (shiftPath n (z - z')).1) cofinite (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∃ N : ℕ, ∀ w : linePaths Y, (∀ t : ℝ, |t| ≤ N → w.1 t = 0) →
      lineNorm e j (hq.isSmoothMap.onLine z ![w] 0 - hq.isSmoothMap.onLine z' ![w] 0).1 ≤
        ε * lineNorm e j w.1 := by
  obtain ⟨δ, hδ, h1⟩ := exists_forall_sub_le_of_extendsContinuously (he := he)
    (hq.derivative_sobolev k hk j hj 0) (image_union _ _ _ ▸ hz.union hz') hε
  have h2 : {n : ℤ | ¬ pathNormNat e k (shiftPath n (z - z')).1 < δ}.Finite :=
    h.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := (h2.image Int.natAbs).bddAbove
  refine ⟨N + 2, fun w hw => ?_⟩
  have h3 := lineNorm_le_of_forall_unitPiece he j hε.le
    (hq.isSmoothMap.onLine z ![w] 0 - hq.isSmoothMap.onLine z' ![w] 0) ![w] fun n => ?_
  · simpa using h3
  rw [map_sub, IsSmoothMap.unitPiece_onLine, IsSmoothMap.unitPiece_onLine, map_zero, add_zero,
    add_zero]
  by_cases hn : pathNormNat e k (shiftPath n (z - z')).1 < δ
  · rw [map_sub] at hn
    exact (h1 _ (.inl ⟨n, rfl⟩) _ hn
      fun i => unitPiece n (![w] i)).trans_eq (by simp)
  · have h4 : (n.natAbs : ℝ) ≤ N := Nat.cast_le.2 (hN (mem_image_of_mem Int.natAbs hn))
    rw [Nat.cast_natAbs, Int.cast_abs] at h4
    refine (pathNormNat_eq_zero he j fun t ht => ?_).trans_le
      (mul_nonneg hε.le (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
    have h5 : (fun i => (unitPiece n ((![w] : Fin 1 → linePaths Y) i)).1 t) = fun _ => 0 := by
      funext i
      fin_cases i
      refine hw (t + n) ((abs_add_le t n).trans ?_)
      push_cast
      linarith
    have h6 (x : MonopoleFloer.Field Y) : fieldDerivative q
        (fun i => (unitPiece n ((![w] : Fin 1 → linePaths Y) i)).1 t) x = 0 := by
      rw [h5, fieldDerivative_zero_direction]
    exact (congrArg₂ (· - ·) (h6 _) (h6 _)).trans (sub_zero _)

end FurtherProofs.MonopoleKnot
