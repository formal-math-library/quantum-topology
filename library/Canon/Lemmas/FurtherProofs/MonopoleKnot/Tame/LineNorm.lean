/-
The Sobolev norms of paths of pairs on the whole line.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathNorm
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# The Sobolev norms on the line

The square of the `L²_k` norm on `ℝ × Y` of a smooth path of pairs with compact support in the time
is the sum of those on the unit intervals, and it depends continuously on parameters.

## Main definitions

* `FurtherProofs.MonopoleKnot.linePaths Y`: the smooth paths with compact support in the time.
* `FurtherProofs.MonopoleKnot.lineNorm e k z`: the `L²_k` norm on `ℝ × Y`.
* `FurtherProofs.MonopoleKnot.unitPiece n`: the path near a unit interval.

## Main results

* `FurtherProofs.MonopoleKnot.hasSum_lineNorm`: the sum over the unit intervals.
* `FurtherProofs.MonopoleKnot.continuous_lineNorm`: continuity along smooth families.
* `FurtherProofs.MonopoleKnot.lineNorm_le_of_forall_unitPiece`: bounds for products.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

variable (Y) in
/-- The smooth paths of pairs which vanish for large and for small times. -/
def linePaths : Submodule ℝ (ℝ → MonopoleFloer.Field Y) where
  carrier := {z | IsSmoothFamily z ∧ ∃ N : ℕ, ∀ t : ℝ, N ≤ |t| → z t = 0}
  add_mem' := fun ⟨hz, N, hN⟩ ⟨hw, M, hM⟩ => ⟨isSmoothFamily_add hz hw, max N M, fun t ht => by
    rw [Nat.cast_max, max_le_iff] at ht
    rw [Pi.add_apply, hN t ht.1, hM t ht.2, add_zero]⟩
  zero_mem' := ⟨(smoothPaths Y).zero_mem, 0, fun _ _ => rfl⟩
  smul_mem' := fun c _ ⟨hz, N, hN⟩ => ⟨(smoothPaths Y).smul_mem c hz, N, fun t ht => by
    rw [Pi.smul_apply, hN t ht, smul_zero]⟩

/-- The path translated by an integer. -/
def shiftPath (n : ℤ) : smoothPaths Y →ₗ[ℝ] smoothPaths Y where
  toFun z := ⟨fun t => z.1 (t + n), isSmoothFamily_comp z.2 (contDiff_id.add contDiff_const)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The path near the unit interval that begins at an integer. -/
def unitPiece (n : ℤ) : linePaths Y →ₗ[ℝ] smoothPaths Y :=
  shiftPath n ∘ₗ Submodule.inclusion fun _ hz => hz.1

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) [MeasurableSpace Y]
  [BorelSpace Y]

variable (e) in
/-- The `L²_k` norm of a path on `ℝ × Y`. -/
def lineNorm (k : ℕ) (z : ℝ → MonopoleFloer.Field Y) : ℝ :=
  √(∑ j ∈ Finset.range (k + 1), ∫ t, fieldNorm e (k - j) (timeDeriv j z t) ^ 2)

variable [CompactSpace Y]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- The derivatives in the time vanish where the path does. -/
theorem timeDeriv_eq_zero {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} (h : ∀ᶠ s in 𝓝 t, z s = 0)
    (j : ℕ) : timeDeriv j z t = 0 := by
  have h0 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V},
      (f =ᶠ[𝓝 t] 0) → iteratedDeriv j f t = 0 := fun hf => by
    rw [hf.iteratedDeriv_eq j, iteratedDeriv_const_zero]
  exact Prod.ext (funext fun y => h0 (h.mono fun s hs => congrFun (congrArg Prod.fst hs) y))
    (funext fun y => h0 (h.mono fun s hs => congrFun (congrArg Prod.snd hs) y))

include he

/-- The norms of the zero pair vanish. -/
theorem fieldNorm_zero_field (k : ℕ) : fieldNorm e k (0 : MonopoleFloer.Field Y) = 0 := by
  have h := fieldNorm_scale_le he 0 (x := 0) ⟨contMDiff_const, contMDiff_const⟩ (le_refl k)
  rw [abs_zero, zero_mul, zero_smul] at h
  exact le_antisymm h (Real.sqrt_nonneg _)

/-- The norms of the derivatives of a path vanish where the path does. -/
theorem fieldNorm_timeDeriv_eq_zero {z : ℝ → MonopoleFloer.Field Y} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, z s = 0) (j k : ℕ) : fieldNorm e k (timeDeriv j z t) ^ 2 = 0 := by
  rw [timeDeriv_eq_zero h, fieldNorm_zero_field he, zero_pow two_ne_zero]

/-- The norm on the unit interval only depends on the path near this interval. -/
theorem pathNormNat_eq_zero (k : ℕ) {z : ℝ → MonopoleFloer.Field Y}
    (hz : ∀ t : ℝ, |t| < 2 → z t = 0) : pathNormNat e k z = 0 := by
  rw [pathNormNat, Finset.sum_eq_zero, Real.sqrt_zero]
  refine fun j _ => setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  exact fieldNorm_timeDeriv_eq_zero he ((continuous_abs.continuousAt.eventually_lt_const
    (by rw [abs_of_nonneg ht.1]; linarith [ht.2])).mono fun s hs => hz s hs) j _

/-- The norm of the zero path vanishes. -/
theorem lineNorm_zero (k : ℕ) : lineNorm e k (0 : ℝ → MonopoleFloer.Field Y) = 0 := by
  rw [lineNorm, Finset.sum_eq_zero, Real.sqrt_zero]
  exact fun j _ => integral_eq_zero_of_ae (ae_of_all _ fun t =>
    fieldNorm_timeDeriv_eq_zero he (Eventually.of_forall fun _ => rfl) j _)

/-- **The square of the norm on the line** is the sum of those on the unit intervals. -/
theorem hasSum_lineNorm (k : ℕ) (z : linePaths Y) :
    HasSum (fun n : ℤ => pathNormNat e k (unitPiece n z).1 ^ 2) (lineNorm e k z.1 ^ 2) := by
  have hi : ∀ j, Integrable fun t => fieldNorm e (k - j) (timeDeriv j z.1 t) ^ 2 := fun j => by
    obtain ⟨N, hN⟩ := z.2.2
    refine (continuous_fieldNorm_sq he (MonopoleFloer.isSmoothFamily_timeDeriv z.2.1 j)
      _).integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall 0 (N : ℝ))
        fun t ht => fieldNorm_timeDeriv_eq_zero he ?_ j _)
    rw [mem_closedBall_zero_iff, not_le] at ht
    exact (continuous_abs.continuousAt.eventually_const_lt ht).mono fun s hs => hN s hs.le
  simp only [lineNorm, pathNormNat]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
  simp only [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
  refine hasSum_sum fun j _ => ?_
  refine Eq.subst (motive := fun f => HasSum f _) (funext fun n => Eq.symm ?_)
    (hi j).hasSum_intervalIntegral_comp_add_int
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have h1 : timeDeriv j (unitPiece n z).1 t = timeDeriv j z.1 (t + n) :=
    Prod.ext (funext fun y => congrFun (iteratedDeriv_comp_add_const j (fun s => (z.1 s).1 y) n) t)
      (funext fun y => congrFun (iteratedDeriv_comp_add_const j (fun s => (z.1 s).2 y) n) t)
  exact congrArg (fun x => fieldNorm e (k - j) x ^ 2) h1

/-- The norm on a unit interval is at most the norm on the line. -/
theorem pathNormNat_unitPiece_le (k : ℕ) (z : linePaths Y) (n : ℤ) :
    pathNormNat e k (unitPiece n z).1 ≤ lineNorm e k z.1 :=
  (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).1
    (le_hasSum (hasSum_lineNorm he k z) n fun _ _ => sq_nonneg _)

/-- **Products.**  A path that is bounded on the unit intervals by the products of the norms of at
least one path is bounded on the line by the product of the norms. -/
theorem lineNorm_le_of_forall_unitPiece (k : ℕ) {m : ℕ} {K : ℝ} (hK : 0 ≤ K) (w : linePaths Y)
    (h : Fin (m + 1) → linePaths Y) (hw : ∀ n : ℤ,
      pathNormNat e k (unitPiece n w).1 ≤ K * ∏ i, pathNormNat e k (unitPiece n (h i)).1) :
    lineNorm e k w.1 ≤ K * ∏ i, lineNorm e k (h i).1 := by
  have h0 : ∀ z, 0 ≤ pathNormNat e k z := fun _ => Real.sqrt_nonneg _
  have h1 : ∀ z, 0 ≤ lineNorm e k z := fun _ => Real.sqrt_nonneg _
  set c := K * ∏ i : Fin m, lineNorm e k (h i.succ).1
  have hc : 0 ≤ c := mul_nonneg hK (Finset.prod_nonneg fun _ _ => h1 _)
  have h2 : ∀ n, pathNormNat e k (unitPiece n w).1 ≤ c * pathNormNat e k (unitPiece n (h 0)).1 :=
      fun n => by
    refine (hw n).trans ?_
    rw [Fin.prod_univ_succ, mul_comm (pathNormNat e k _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.prod_le_prod
      (fun _ _ => h0 _) fun i _ => pathNormNat_unitPiece_le he k (h i.succ) n) hK) (h0 _)
  have h3 : lineNorm e k w.1 ^ 2 ≤ (c * lineNorm e k (h 0).1) ^ 2 := by
    rw [mul_pow]
    refine hasSum_le (fun n => ?_) (hasSum_lineNorm he k w)
      ((hasSum_lineNorm he k (h 0)).mul_left (c ^ 2))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (h0 _) (h2 n) 2
  refine ((sq_le_sq₀ (h1 _) (mul_nonneg hc (h1 _))).1 h3).trans_eq ?_
  rw [Fin.prod_univ_succ]
  ring

/-- **The norms on the line of a smooth family of paths are continuous.** -/
theorem continuous_lineNorm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [LocallyCompactSpace P] {z : P → ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily fun p : P × ℝ => z p.1 p.2) {N : ℕ} (hN : ∀ p (t : ℝ), N ≤ |t| → z p t = 0)
    (k : ℕ) : Continuous fun p => lineNorm e k (z p) := by
  refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => ?_)
  refine (continuous_parametric_integral_of_continuous (μ := volume) (f := fun p t =>
    fieldNorm e (k - j) (timeDeriv j (z p) t) ^ 2)
    (continuous_fieldNorm_sq_family he (isSmoothFamily_timeDeriv hz j) _)
      (isCompact_closedBall (0 : ℝ) N)).congr fun p => ?_
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
    fieldNorm_timeDeriv_eq_zero he ?_ j _
  rw [mem_closedBall_zero_iff, not_le] at ht
  exact (continuous_abs.continuousAt.eventually_const_lt ht).mono fun s hs => hN p s hs.le

end FurtherProofs.MonopoleKnot
