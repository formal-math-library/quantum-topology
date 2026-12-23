/-
The special unitary groups and the rotation group as gauge groups inside complex matrices.
-/
import Canon.Lemmas.Gauge.Uhlenbeck.Basic
import Canon.Lemmas.Gauge.RotationGroup
import Canon.Lemmas.Gauge.SU2
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# `SU(n)` and `SO(3)` as gauge groups

The special unitary group, with its Lie algebra, and the rotation group, seen inside the complex
`3 × 3` matrices with its Lie algebra, satisfy the axioms of `Gauge.Uhlenbeck.GaugeGroup`: the
logarithmic derivative of a curve in the group lies in the Lie algebra, and a solution of
`u' = u X` from `1` with `X` in the Lie algebra stays in the group.

## Main results

* `Gauge.Uhlenbeck.gaugeGroup_specialUnitaryGroup`.
* `Gauge.Uhlenbeck.gaugeGroup_map_specialOrthogonalGroup_three`.
-/

open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace Gauge.Uhlenbeck

section Unitary

variable {A : Type*} [CStarAlgebra A]

/-- For a curve of unitary elements the element `u⋆ u'` is skew-adjoint. -/
theorem star_star_mul_eq_neg {u : ℝ → A} {t : ℝ} {v : A} (hu : ∀ s, u s ∈ unitary A)
    (hv : HasDerivAt u v t) : star (star (u t) * v) = -(star (u t) * v) := by
  have h := hv.star.mul hv
  have hconst : (fun s => star (u s)) * u = fun _ => (1 : A) :=
    funext fun s => Unitary.star_mul_self_of_mem (hu s)
  rw [hconst] at h
  rw [star_mul, star_star]
  exact eq_neg_of_add_eq_zero_left (h.unique (hasDerivAt_const t 1))

/-- For two solutions `u`, `w` of `f' = f X` with skew-adjoint `X`, the element `w u⋆` is
constant. -/
theorem mul_star_eq_of_hasDerivAt {u w X : ℝ → A} (hX : ∀ s, star (X s) = -X s)
    (hu : ∀ s, HasDerivAt u (u s * X s) s) (hw : ∀ s, HasDerivAt w (w s * X s) s) (s : ℝ) :
    w s * star (u s) = w 0 * star (u 0) := by
  have hd : ∀ r, HasDerivAt (fun r => w r * star (u r)) 0 r := fun r => by
    refine ((hw r).mul (hu r).star).congr_deriv ?_
    rw [star_mul, hX r, mul_assoc, ← mul_add, neg_mul, add_neg_cancel, mul_zero]
  exact is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s 0

end Unitary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of the determinant along a curve of matrices at a time where it passes `1` is
the trace of the derivative. -/
theorem hasDerivAt_det_of_eq_one {w : ℝ → Matrix n n ℂ} {v : Matrix n n ℂ} {t : ℝ}
    (hw : HasDerivAt w v t) (h1 : w t = 1) : HasDerivAt (fun s => (w s).det) v.trace t := by
  have hent : ∀ i j, HasDerivAt (fun s => w s i j) (v i j) t := fun i j =>
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt
      (x := w t)).comp_hasDerivAt t hw
  have hsum : HasDerivAt (fun s => ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, w s (σ i) i)
      (∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ i, (∏ j ∈ Finset.univ.erase i, w t (σ j) j) • v (σ i) i) t :=
    HasDerivAt.fun_sum fun σ _ =>
      (HasDerivAt.fun_finsetProd fun i _ => hent (σ i) i).const_mul _
  have e1 : (fun s => (w s).det) = fun s => ∑ σ : Equiv.Perm n,
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, w s (σ i) i :=
    funext fun s => Matrix.det_apply' (w s)
  rw [e1]
  refine hsum.congr_deriv ?_
  rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
  · simp [h1, Matrix.trace]
  · intro σ _ hσ
    obtain ⟨j, hj⟩ : ∃ j, σ j ≠ j := by
      by_contra h
      exact hσ (Equiv.ext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
    have hzero : ∀ i, (∏ j ∈ Finset.univ.erase i, w t (σ j) j) = 0 := fun i => by
      by_cases hji : j = i
      · subst hji
        refine Finset.prod_eq_zero (i := σ j) (by simp [hj]) ?_
        rw [h1, Matrix.one_apply_ne]
        exact fun h => hj (σ.injective h)
      · refine Finset.prod_eq_zero (i := j) (by simp [hji]) ?_
        rw [h1, Matrix.one_apply_ne hj]
    simp [hzero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Along a curve of matrices which is unitary at the time `t` the derivative of the determinant
is the determinant times the trace of `u⋆ u'`. -/
theorem hasDerivAt_det_of_mem_unitary {u : ℝ → Matrix n n ℂ} {v : Matrix n n ℂ} {t : ℝ}
    (hv : HasDerivAt u v t) (hu : u t ∈ unitary (Matrix n n ℂ)) :
    HasDerivAt (fun s => (u s).det) ((u t).det * (star (u t) * v).trace) t := by
  have h := (hasDerivAt_det_of_eq_one (hv.const_mul (star (u t)))
    (Unitary.star_mul_self_of_mem hu)).const_mul (u t).det
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  show (u s).det = (u t).det * (star (u t) * u s).det
  rw [← det_mul, ← mul_assoc, Unitary.mul_star_self_of_mem hu, one_mul]

/-- A solution of `u' = u X` from `1` with skew-adjoint `X` is unitary. -/
theorem mem_unitary_of_hasDerivAt {u X : ℝ → Matrix n n ℂ} (h0 : u 0 = 1)
    (hX : ∀ s, star (X s) = -X s) (hu : ∀ s, HasDerivAt u (u s * X s) s) (s : ℝ) :
    u s ∈ unitary (Matrix n n ℂ) := by
  have h : u s * star (u s) = 1 := by
    rw [mul_star_eq_of_hasDerivAt hX hu hu s, h0, star_one, one_mul]
  exact ⟨mul_eq_one_comm.1 h, h⟩

/-- The matrices in the span of the Lie algebra of `SU(n)` are the skew-adjoint ones of trace
zero. -/
theorem mem_span_lieAlgebra_specialUnitaryGroup_iff (X : Matrix n n ℂ) :
    X ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup n ℂ)) ↔
      star X = -X ∧ X.trace = 0 := by
  rw [← SetLike.mem_coe, coe_span_lieAlgebra_specialUnitaryGroup,
    mem_lieAlgebra_specialUnitaryGroup_iff, star_eq_conjTranspose]

/-- The logarithmic derivative of a curve in `SU(n)` lies in its Lie algebra. -/
theorem logDeriv_mem_specialUnitaryGroup {u : ℝ → Matrix n n ℂ} {t : ℝ} {v : Matrix n n ℂ}
    (hu : ∀ s, u s ∈ specialUnitaryGroup n ℂ) (hv : HasDerivAt u v t) :
    star (u t) * v ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup n ℂ)) := by
  have hun : ∀ s, u s ∈ unitary (Matrix n n ℂ) := fun s => (hu s).1
  rw [mem_span_lieAlgebra_specialUnitaryGroup_iff]
  refine ⟨star_star_mul_eq_neg hun hv, ?_⟩
  have h := hasDerivAt_det_of_mem_unitary hv (hun t)
  have hconst : (fun s => (u s).det) = fun _ => (1 : ℂ) :=
    funext fun s => (mem_specialUnitaryGroup_iff.mp (hu s)).2
  rw [hconst, (mem_specialUnitaryGroup_iff.mp (hu t)).2, one_mul] at h
  exact h.unique (hasDerivAt_const t 1)

/-- A solution of `u' = u X` from `1` with `X` in the Lie algebra of `SU(n)` stays in `SU(n)`. -/
theorem transport_mem_specialUnitaryGroup {u X : ℝ → Matrix n n ℂ} (h0 : u 0 = 1)
    (hX : ∀ s, X s ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup n ℂ)))
    (hu : ∀ s, HasDerivAt u (u s * X s) s) (s : ℝ) : u s ∈ specialUnitaryGroup n ℂ := by
  have hX' : ∀ s, star (X s) = -X s ∧ (X s).trace = 0 := fun s =>
    (mem_span_lieAlgebra_specialUnitaryGroup_iff _).mp (hX s)
  have hun := mem_unitary_of_hasDerivAt h0 (fun s => (hX' s).1) hu
  refine mem_specialUnitaryGroup_iff.mpr ⟨hun s, ?_⟩
  have hd : ∀ r, HasDerivAt (fun r => (u r).det) 0 r := fun r => by
    refine (hasDerivAt_det_of_mem_unitary (hu r) (hun r)).congr_deriv ?_
    rw [← mul_assoc, Unitary.star_mul_self_of_mem (hun r), one_mul, (hX' r).2, mul_zero]
  rw [is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s 0,
    h0, det_one]

/-- Conjugation by a unitary matrix preserves the Lie algebra of `SU(n)`. -/
theorem star_mul_mul_mem_span_lieAlgebra {g : Matrix n n ℂ} (hg : g ∈ unitary (Matrix n n ℂ))
    {X : Matrix n n ℂ} (hX : X ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup n ℂ))) :
    star g * X * g ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup n ℂ)) := by
  rw [mem_span_lieAlgebra_specialUnitaryGroup_iff] at hX ⊢
  refine ⟨?_, ?_⟩
  · rw [star_mul, star_mul, star_star, hX.1, neg_mul, mul_neg, ← mul_assoc]
  · rw [Matrix.trace_mul_cycle, Unitary.mul_star_self_of_mem hg, one_mul, hX.2]

/-- `SU(n)`, with its Lie algebra, is a gauge group. -/
theorem gaugeGroup_specialUnitaryGroup (n : Type*) [Fintype n] [DecidableEq n] :
    GaugeGroup (specialUnitaryGroup n ℂ)
      (Submodule.span ℝ (lieAlgebra (specialUnitaryGroup n ℂ))) where
  mem_unitary _ hg := hg.1
  star_mem g hg := (star (⟨g, hg⟩ : specialUnitaryGroup n ℂ)).2
  star_eq_neg X hX := ((mem_span_lieAlgebra_specialUnitaryGroup_iff X).mp hX).1
  conj_mem _ hg _ hX := star_mul_mul_mem_span_lieAlgebra hg.1 hX
  logDeriv_mem _ _ _ hu hv := logDeriv_mem_specialUnitaryGroup hu hv
  transport_mem _ _ h0 _ hX hu := transport_mem_specialUnitaryGroup h0 hX hu

/-- The rotation group, as a group of complex matrices, consists of the special unitary matrices
fixed by complex conjugation. -/
theorem mem_map_specialOrthogonalGroup_three_iff_conj (U : Matrix (Fin 3) (Fin 3) ℂ) :
    U ∈ (specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ) ↔
      U ∈ specialUnitaryGroup (Fin 3) ℂ ∧ U.map (starRingEnd ℂ) = U := by
  rw [mem_map_specialOrthogonalGroup_three_iff]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨U.map Complex.re, ?_⟩⟩
  · rintro ⟨R, rfl⟩
    ext i j
    simp
  · ext i j
    exact Complex.conj_eq_iff_re.mp (congrFun (congrFun h i) j)

/-- The matrices in the span of the Lie algebra of the rotation group are those in the span of
the Lie algebra of `SU(3)` that are fixed by complex conjugation. -/
theorem mem_span_lieAlgebra_map_specialOrthogonalGroup_three_iff
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ Submodule.span ℝ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))) ↔
      X ∈ Submodule.span ℝ (lieAlgebra (specialUnitaryGroup (Fin 3) ℂ)) ∧
        X.map (starRingEnd ℂ) = X := by
  constructor
  · intro hX
    induction hX using Submodule.span_induction with
    | mem Y hY =>
      obtain ⟨R, hR, rfl⟩ := (mem_lieAlgebra_map_specialOrthogonalGroup_three_iff Y).mp hY
      refine ⟨Submodule.subset_span fun t => ?_, by ext i j; simp⟩
      exact ((mem_map_specialOrthogonalGroup_three_iff _).mp (hY t)).1
    | zero => exact ⟨zero_mem _, by ext i j; simp⟩
    | add Y Z _ _ hY hZ =>
      exact ⟨add_mem hY.1 hZ.1, by rw [Matrix.map_add _ (map_add _), hY.2, hZ.2]⟩
    | smul c Y _ hY =>
      refine ⟨Submodule.smul_mem _ c hY.1, ?_⟩
      ext i j
      have h := congrFun (congrFun hY.2 i) j
      simp only [map_apply] at h
      simp [Complex.real_smul, h]
  · rintro ⟨hX, hreal⟩
    refine Submodule.subset_span ?_
    rw [mem_lieAlgebra_map_specialOrthogonalGroup_three_iff]
    have hre : ∀ i j, ((X i j).re : ℂ) = X i j := fun i j =>
      Complex.conj_eq_iff_re.mp (congrFun (congrFun hreal i) j)
    refine ⟨X.map Complex.re, ?_, by ext i j; exact hre i j⟩
    ext i j
    have h := congrArg Complex.re (congrFun
      (congrFun ((mem_span_lieAlgebra_specialUnitaryGroup_iff X).mp hX).1 i) j)
    simpa [star_apply] using h

/-- The entrywise conjugate of a differentiable curve of matrices has the conjugate derivative. -/
theorem hasDerivAt_map_conj {u : ℝ → Matrix n n ℂ} {v : Matrix n n ℂ} {t : ℝ}
    (hv : HasDerivAt u v t) :
    HasDerivAt (fun s => (u s).map (starRingEnd ℂ)) (v.map (starRingEnd ℂ)) t :=
  ((LinearMap.toContinuousLinearMap
    (Complex.conjAe.toLinearMap.mapMatrix : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ)).hasFDerivAt
      (x := u t)).comp_hasDerivAt t hv

/-- The rotation group, with its Lie algebra, is a gauge group. -/
theorem gaugeGroup_map_specialOrthogonalGroup_three :
    GaugeGroup
      ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix : Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))
      (Submodule.span ℝ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
        (Complex.ofRealHom.mapMatrix :
          Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ)))) := by
  have hG := gaugeGroup_specialUnitaryGroup (Fin 3)
  have hstar : ∀ U : Matrix (Fin 3) (Fin 3) ℂ,
      (star U).map (starRingEnd ℂ) = star (U.map (starRingEnd ℂ)) := fun U => by
    ext i j
    simp [star_apply]
  refine ⟨fun g hg => ?_, fun g hg => ?_, fun X hX => ?_, fun g hg X hX => ?_,
    fun u t v hu hv => ?_, fun u X h0 hc hX hu s => ?_⟩
  · exact hG.mem_unitary g ((mem_map_specialOrthogonalGroup_three_iff_conj g).mp hg).1
  · obtain ⟨hgS, hgr⟩ := (mem_map_specialOrthogonalGroup_three_iff_conj g).mp hg
    exact (mem_map_specialOrthogonalGroup_three_iff_conj _).mpr
      ⟨hG.star_mem g hgS, by rw [hstar, hgr]⟩
  · exact hG.star_eq_neg X
      ((mem_span_lieAlgebra_map_specialOrthogonalGroup_three_iff X).mp hX).1
  · obtain ⟨hgS, hgr⟩ := (mem_map_specialOrthogonalGroup_three_iff_conj g).mp hg
    obtain ⟨hXS, hXr⟩ := (mem_span_lieAlgebra_map_specialOrthogonalGroup_three_iff X).mp hX
    exact (mem_span_lieAlgebra_map_specialOrthogonalGroup_three_iff _).mpr
      ⟨hG.conj_mem g hgS X hXS, by rw [Matrix.map_mul, Matrix.map_mul, hstar, hgr, hXr]⟩
  · have hu' := fun s => (mem_map_specialOrthogonalGroup_three_iff_conj (u s)).mp (hu s)
    refine (mem_span_lieAlgebra_map_specialOrthogonalGroup_three_iff _).mpr
      ⟨hG.logDeriv_mem u t v (fun s => (hu' s).1) hv, ?_⟩
    have hd := hasDerivAt_map_conj hv
    rw [show (fun s => (u s).map (starRingEnd ℂ)) = u from funext fun s => (hu' s).2] at hd
    rw [Matrix.map_mul, hstar, (hu' t).2, hd.unique hv]
  · have hX' := fun r => (mem_span_lieAlgebra_map_specialOrthogonalGroup_three_iff (X r)).mp (hX r)
    have huS := hG.transport_mem u X h0 hc (fun r => (hX' r).1) hu
    refine (mem_map_specialOrthogonalGroup_three_iff_conj _).mpr ⟨huS s, ?_⟩
    have hw : ∀ r, HasDerivAt (fun r => (u r).map (starRingEnd ℂ))
        ((u r).map (starRingEnd ℂ) * X r) r := fun r => by
      have hd := hasDerivAt_map_conj (hu r)
      rwa [Matrix.map_mul, (hX' r).2] at hd
    have h := mul_star_eq_of_hasDerivAt (fun r => hG.star_eq_neg _ (hX' r).1) hu hw s
    rw [h0, star_one, mul_one, Matrix.map_one _ (map_zero _) (map_one _)] at h
    calc (u s).map (starRingEnd ℂ)
        = (u s).map (starRingEnd ℂ) * (star (u s) * u s) := by
          rw [Unitary.star_mul_self_of_mem (hG.mem_unitary _ (huS s)), mul_one]
      _ = u s := by rw [← mul_assoc, h, one_mul]

end Gauge.Uhlenbeck
