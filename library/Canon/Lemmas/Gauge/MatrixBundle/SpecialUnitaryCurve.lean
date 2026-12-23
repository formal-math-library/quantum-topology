/-
Curves in special unitary and special orthogonal groups and their logarithmic derivatives.
-/
import Canon.Gauge.Connection
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Curves in `SU(n)` and `SO(n)`

The group `specialUnitaryGroup n 𝕜` is `SU(n)` for `𝕜 = ℂ` and `SO(n)` for `𝕜 = ℝ`.  Its Lie
algebra consists of the skew matrices of trace zero, a solution of `γ' = β γ` with `β` in the Lie
algebra and `γ 0 = 1` stays in the group, and the logarithmic derivative of a curve in the group
lies in the Lie algebra.

## Main results

* `Matrix.mem_specialUnitaryGroup_of_hasDerivWithinAt`: solutions stay in the group.
* `Matrix.logDeriv_mem_lieAlgebra`: logarithmic derivatives lie in the Lie algebra.
* `Matrix.mem_lieAlgebra_specialUnitary_iff`: the Lie algebra.
* `Matrix.conj_mem_lieAlgebra`: the group acts on the Lie algebra.
-/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology ContDiff

noncomputable section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]

/-- Matrices over `ℝ` or `ℂ` with the operator norm as a normed algebra over `ℝ`; its algebra
structure is the one of matrices. -/
@[instance_reducible]
def normedAlgebraReal : NormedAlgebra ℝ (Matrix n n 𝕜) :=
  { (inferInstance : Algebra ℝ (Matrix n n 𝕜)) with
    norm_smul_le := fun r x => by
      rw [← algebraMap_smul 𝕜 r x]
      exact (norm_smul_le _ _).trans_eq (by rw [norm_algebraMap']) }

attribute [local instance] normedAlgebraReal

/-- A member of the group is invertible. -/
theorem isUnit_of_mem_specialUnitary {a : Matrix n n 𝕜} (ha : a ∈ specialUnitaryGroup n 𝕜) :
    IsUnit a :=
  .of_mul_eq_one _ (mem_unitaryGroup_iff.1 ha.1)

/-- The inverse of a member of the group is its adjoint. -/
theorem inverse_eq_star {a : Matrix n n 𝕜} (ha : a ∈ specialUnitaryGroup n 𝕜) :
    Ring.inverse a = star a :=
  Ring.inverse_unit (⟨a, star a, mem_unitaryGroup_iff.1 ha.1, mem_unitaryGroup_iff'.1 ha.1⟩ :
    (Matrix n n 𝕜)ˣ)

/-- The adjoint of a member of the group is a member. -/
theorem star_mem_specialUnitary {a : Matrix n n 𝕜} (ha : a ∈ specialUnitaryGroup n 𝕜) :
    star a ∈ specialUnitaryGroup n 𝕜 := by
  refine mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_star]
    exact mem_unitaryGroup_iff'.1 ha.1
  · rw [star_eq_conjTranspose, det_conjTranspose, (mem_specialUnitaryGroup_iff.1 ha).2, star_one]

/-- The determinant of a curve through `1` has there the trace of the velocity as derivative. -/
theorem hasDerivWithinAt_det_of_eq_one {γ : ℝ → Matrix n n 𝕜} {v : Matrix n n 𝕜} {s : Set ℝ}
    {t : ℝ} (hγ : HasDerivWithinAt γ v s t) (h1 : γ t = 1) :
    HasDerivWithinAt (fun x => (γ x).det) v.trace s t := by
  have hentry : ∀ i j : n, ContDiff 𝕜 1 fun A : Matrix n n 𝕜 => A i j := fun i j =>
    (LinearMap.toContinuousLinearMap (entryLinearMap 𝕜 𝕜 i j)).contDiff
  have hdiff : ContDiff 𝕜 1 (det : Matrix n n 𝕜 → 𝕜) := by
    simp only [funext fun A : Matrix n n 𝕜 => det_apply' A]
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hentry _ _)
  have hd := ((hdiff.differentiable one_ne_zero) 1).hasFDerivAt
  set L := fderiv 𝕜 (det : Matrix n n 𝕜 → 𝕜) 1
  have hval : L v = v.trace := by
    let P : Polynomial 𝕜 := det (1 + (Polynomial.X : Polynomial 𝕜) • v.map Polynomial.C)
    have hP : ∀ x : 𝕜, P.eval x = (1 + x • v).det := fun x => by
      simp only [P]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      simp [one_apply, apply_ite (Polynomial.eval x), mul_comm x]
    have hline : HasDerivAt (fun x : 𝕜 => 1 + x • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const v).const_add 1
    have h₁ := hd.comp_hasDerivAt_of_eq (0 : 𝕜) hline (by simp)
    have h₂ := P.hasDerivAt (0 : 𝕜)
    simp only [hP] at h₂
    exact (h₁.unique h₂).trans (derivative_det_one_add_X_smul v)
  have h := (hd.restrictScalars ℝ).comp_hasDerivWithinAt_of_eq t hγ h1.symm
  exact h.congr_deriv hval

/-- A skew, traceless velocity keeps a solution of `γ' = β γ` in the group. -/
theorem mem_specialUnitaryGroup_of_hasDerivWithinAt_of_skew {γ β : ℝ → Matrix n n 𝕜}
    (h0 : γ 0 = 1) (hd : ∀ t, 0 ≤ t → HasDerivWithinAt γ (β t * γ t) (Ici 0) t)
    (hs : ∀ t, 0 ≤ t → star (β t) = -β t) (htr : ∀ t, 0 ≤ t → (β t).trace = 0)
    {T : ℝ} (hT : 0 ≤ T) : γ T ∈ specialUnitaryGroup n 𝕜 := by
  have hc : ContinuousOn γ (Ici 0) := fun t ht => (hd t ht).continuousWithinAt
  have hunit : ∀ t, 0 ≤ t → star (γ t) * γ t = 1 := by
    intro t ht
    have hq : ∀ x, 0 ≤ x → HasDerivWithinAt (fun y => star (γ y) * γ y) 0 (Ici 0) x := by
      intro x hx
      refine ((hd x hx).star.mul (hd x hx)).congr_deriv ?_
      rw [star_mul, hs x hx, mul_neg, neg_mul, mul_assoc, ← mul_assoc (star (γ x)),
        neg_add_cancel]
    have h := constant_of_has_deriv_right_zero (a := 0) (b := t)
      (fun x hx => ((hq x hx.1).continuousWithinAt).mono Icc_subset_Ici_self)
      (fun x hx => (hq x hx.1).mono (Ici_subset_Ici.2 hx.1)) t ⟨ht, le_rfl⟩
    simpa [h0] using h
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 (hunit T hT), ?_⟩
  have hdet : ∀ x, 0 ≤ x → HasDerivWithinAt (fun y => (γ y).det) 0 (Ici 0) x := by
    intro x hx
    have hu : γ x * star (γ x) = 1 := mul_eq_one_comm.1 (hunit x hx)
    have h := hasDerivWithinAt_det_of_eq_one ((hd x hx).mul_const (star (γ x))) hu
    rw [mul_assoc, hu, mul_one, htr x hx] at h
    refine ((h.mul_const (γ x).det).congr_deriv (zero_mul _)).congr (fun y _ => ?_) ?_ <;>
      rw [← det_mul, mul_assoc, hunit x hx, mul_one]
  have h := constant_of_has_deriv_right_zero (a := 0) (b := T)
    (fun x hx => ((hdet x hx.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun x hx => (hdet x hx.1).mono (Ici_subset_Ici.2 hx.1)) T ⟨hT, le_rfl⟩
  rw [h, h0, det_one]

/-- The velocity of a curve in the group, moved to `1`, is skew and traceless. -/
theorem skew_and_trace_eq_zero_of_curve {γ : ℝ → Matrix n n 𝕜} {v : Matrix n n 𝕜} {s : Set ℝ}
    {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) (hγ : HasDerivWithinAt γ v s t)
    (hG : ∀ᶠ x in 𝓝[s] t, γ x ∈ specialUnitaryGroup n 𝕜) :
    star (star (γ t) * v) = -(star (γ t) * v) ∧ (star (γ t) * v).trace = 0 := by
  have htG : γ t ∈ specialUnitaryGroup n 𝕜 := hG.self_of_nhdsWithin ht
  have hu : star (γ t) * γ t = 1 := mem_unitaryGroup_iff'.1 htG.1
  constructor
  · have h1 : HasDerivWithinAt (fun x => star (γ x) * γ x) (star v * γ t + star (γ t) * v) s t :=
      hγ.star.mul hγ
    have h2 : HasDerivWithinAt (fun x => star (γ x) * γ x) 0 s t :=
      (hasDerivWithinAt_const t s (1 : Matrix n n 𝕜)).congr_of_eventuallyEq
        (hG.mono fun x hx => mem_unitaryGroup_iff'.1 hx.1) hu
    rw [star_mul, star_star, eq_neg_iff_add_eq_zero]
    exact hs.eq_deriv _ h1 h2
  · have h1 := hasDerivWithinAt_det_of_eq_one (hγ.const_mul (star (γ t))) hu
    have h2 : HasDerivWithinAt (fun x => (star (γ t) * γ x).det) 0 s t :=
      (hasDerivWithinAt_const t s (1 : 𝕜)).congr_of_eventuallyEq
        (hG.mono fun x hx => (mem_specialUnitaryGroup_iff.1
          (mul_mem (star_mem_specialUnitary htG) hx)).2) (by rw [hu, det_one])
    exact hs.eq_deriv _ h1 h2

/-- The Lie algebra of the group: the skew matrices of trace zero. -/
theorem mem_lieAlgebra_specialUnitary_iff {X : Matrix n n 𝕜} :
    X ∈ Gauge.lieAlgebra (specialUnitaryGroup n 𝕜) ↔ star X = -X ∧ X.trace = 0 := by
  constructor
  · intro hX
    have hd : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
    simpa using skew_and_trace_eq_zero_of_curve uniqueDiffWithinAt_univ (mem_univ 0)
      hd.hasDerivWithinAt (Eventually.of_forall hX)
  · intro hX
    have key : ∀ Y : Matrix n n 𝕜, star Y = -Y → Y.trace = 0 → ∀ t : ℝ, 0 ≤ t →
        NormedSpace.exp (t • Y) ∈ specialUnitaryGroup n 𝕜 := fun Y hY hY' t ht =>
      mem_specialUnitaryGroup_of_hasDerivWithinAt_of_skew (β := fun _ => Y) (by simp)
        (fun x _ => (hasDerivAt_exp_smul_const' Y x).hasDerivWithinAt) (fun _ _ => hY)
        (fun _ _ => hY') ht
    intro t
    rcases le_total 0 t with ht | ht
    · exact key X hX.1 hX.2 t ht
    · simpa using key (-X) (by rw [star_neg, hX.1]) (by rw [trace_neg, hX.2, neg_zero]) (-t)
        (neg_nonneg.2 ht)

/-- A solution of `γ' = β γ` that starts at `1`, with `β` in the Lie algebra, stays in the
group. -/
theorem mem_specialUnitaryGroup_of_hasDerivWithinAt {γ β : ℝ → Matrix n n 𝕜} (h0 : γ 0 = 1)
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt γ (β t * γ t) (Ici 0) t)
    (hβ : ∀ t, 0 ≤ t → β t ∈ Gauge.lieAlgebra (specialUnitaryGroup n 𝕜))
    {T : ℝ} (hT : 0 ≤ T) : γ T ∈ specialUnitaryGroup n 𝕜 :=
  mem_specialUnitaryGroup_of_hasDerivWithinAt_of_skew h0 hd
    (fun t ht => (mem_lieAlgebra_specialUnitary_iff.1 (hβ t ht)).1)
    (fun t ht => (mem_lieAlgebra_specialUnitary_iff.1 (hβ t ht)).2) hT

/-- The logarithmic derivative of a curve in the group lies in the Lie algebra. -/
theorem logDeriv_mem_lieAlgebra {γ : ℝ → Matrix n n 𝕜} {v : Matrix n n 𝕜} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) (hγ : HasDerivWithinAt γ v s t)
    (hG : ∀ᶠ x in 𝓝[s] t, γ x ∈ specialUnitaryGroup n 𝕜) :
    star (γ t) * v ∈ Gauge.lieAlgebra (specialUnitaryGroup n 𝕜) :=
  mem_lieAlgebra_specialUnitary_iff.2 (skew_and_trace_eq_zero_of_curve hs ht hγ hG)

/-- Conjugation by a member of the group preserves the Lie algebra. -/
theorem conj_mem_lieAlgebra {a X : Matrix n n 𝕜} (ha : a ∈ specialUnitaryGroup n 𝕜)
    (hX : X ∈ Gauge.lieAlgebra (specialUnitaryGroup n 𝕜)) :
    star a * X * a ∈ Gauge.lieAlgebra (specialUnitaryGroup n 𝕜) := by
  rw [mem_lieAlgebra_specialUnitary_iff] at hX ⊢
  refine ⟨?_, ?_⟩
  · simp only [star_mul, star_star, hX.1, neg_mul, mul_neg, mul_assoc]
  · rw [trace_mul_comm, ← mul_assoc, mem_unitaryGroup_iff.1 ha.1, one_mul, hX.2]

/-- The Lie algebra is closed under addition. -/
theorem add_mem_lieAlgebra {X Y : Matrix n n 𝕜}
    (hX : X ∈ Gauge.lieAlgebra (specialUnitaryGroup n 𝕜))
    (hY : Y ∈ Gauge.lieAlgebra (specialUnitaryGroup n 𝕜)) :
    X + Y ∈ Gauge.lieAlgebra (specialUnitaryGroup n 𝕜) := by
  rw [mem_lieAlgebra_specialUnitary_iff] at hX hY ⊢
  exact ⟨by rw [star_add, hX.1, hY.1, neg_add], by rw [trace_add, hX.2, hY.2, add_zero]⟩

end Matrix
