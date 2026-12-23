/-
Horizontal unit vectors along curves of representations.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.UnitaryEquation
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.Total
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Horizontal unit vectors along curves of representations

Along a smooth curve of representations, reducible ones included, the lines of a `RelatorLine` have
a smooth horizontal unit vector: the solution of Kato's equation `v' = [P', P] v - i a v`, with `P`
the projection to the line and `a` the value of the one-form on the velocity.

## Main result

* `FurtherTheory.Faithful.RelatorLine.exists_horizontal`
-/

open FlatConnection QuantumRep.SUn Matrix
open scoped ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {ι : Type*} [Fintype ι]

/-- A solution of a linear differential equation with smooth coefficients is smooth. -/
theorem contDiff_of_hasDerivAt_mulVec {A : ℝ → Matrix ι ι ℂ}
    (hA : ∀ i j, ContDiff ℝ ∞ fun t => A t i j) {v : ℝ → ι → ℂ}
    (hv : ∀ t, HasDerivAt v (A t *ᵥ v t) t) : ContDiff ℝ ∞ v := by
  refine contDiff_infty.2 fun m => ?_
  induction m with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => (hv t).continuousAt)
  | succ m hm =>
    refine (contDiff_succ_iff_deriv (n := m)).2 ⟨fun t => (hv t).differentiableAt, by simp, ?_⟩
    rw [funext fun t => (hv t).deriv]
    refine contDiff_pi.2 fun i => ContDiff.sum fun j _ => ?_
    exact ((hA i j).of_le (by exact_mod_cast le_top)).mul (contDiff_pi.1 hm j)

/-- **Kato's transport.** A smooth family `P` of orthogonal projections carries vectors of the
range of `P 0` along the ranges, with velocity `-i a v` up to vectors orthogonal to the range. -/
theorem exists_transport [DecidableEq ι] {P : ℝ → Matrix ι ι ℂ} {a : ℝ → ℝ}
    (hP : ∀ i j, ContDiff ℝ ∞ fun t => P t i j) (ha : ContDiff ℝ ∞ a)
    (hPP : ∀ t, P t * P t = P t) (hPs : ∀ t, star (P t) = P t) {w : ι → ℂ} (hw : P 0 *ᵥ w = w) :
    ∃ v : ℝ → ι → ℂ, ContDiff ℝ ∞ v ∧ ∀ t, star (v t) ⬝ᵥ v t = star w ⬝ᵥ w ∧
      P t *ᵥ v t = v t ∧ star (v t) ⬝ᵥ deriv v t = -(a t * Complex.I) * (star w ⬝ᵥ w) := by
  let P' : ℝ → Matrix ι ι ℂ := fun t => Matrix.of fun i j => deriv (fun s => P s i j) t
  have hd : ∀ t, HasDerivAt P (P' t) t := fun t => hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j =>
    ((hP i j).differentiable (by simp) t).hasDerivAt
  have hP's : ∀ t, star (P' t) = P' t := fun t => by
    have h := (hd t).star
    rw [funext hPs] at h
    exact h.unique (hd t)
  have hP'P : ∀ t, P' t * P t + P t * P' t = P' t := fun t => by
    have h := (hd t).mul (hd t)
    rw [show P * P = P from funext hPP] at h
    exact h.unique (hd t)
  have hPP'P : ∀ t, P t * P' t * P t = 0 := fun t => by
    have h := congrArg (fun X => P t * X * P t) (hP'P t)
    simp only [mul_add, add_mul, ← mul_assoc, hPP] at h
    rw [mul_assoc (P t * P' t), hPP] at h
    exact left_eq_add.1 h.symm
  let A : ℝ → Matrix ι ι ℂ := fun t => P' t * P t - P t * P' t - (a t * Complex.I) • 1
  have hAs : ∀ t, star (-A t) = - -A t := fun t => by
    have hc : star ((a t : ℂ) * Complex.I) = -(a t * Complex.I) := by simp
    simp only [A, star_neg, star_sub, star_mul, hP's, hPs, star_smul, star_one, hc, neg_smul]
    abel
  have hAe : ∀ i j, ContDiff ℝ ∞ fun t => A t i j := fun i j => by
    have hP'e : ∀ i j, ContDiff ℝ ∞ fun t => P' t i j := fun i j =>
      (contDiff_infty_iff_deriv.1 (hP i j)).2
    exact ((ContDiff.sum fun k _ => (hP'e i k).mul (hP k j)).sub
      (ContDiff.sum fun k _ => (hP i k).mul (hP'e k j))).sub
        (((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const).mul contDiff_const)
  obtain ⟨h, h0, hu, hh⟩ := UnitaryEquation.exists_solution (a := fun t => -A t)
    (continuous_matrix fun i j => (hAe i j).neg.continuous) hAs
  have hU : ∀ t, HasDerivAt (fun s => star (h s)) (A t * star (h t)) t := fun t => by
    have := (hh t).star
    rwa [star_mul, hAs, neg_neg] at this
  have hconst : ∀ t, h t * P t * star (h t) = P 0 := fun t => by
    have hF : ∀ s, HasDerivAt (fun s => h s * P s * star (h s)) 0 s := fun s => by
      refine (((hh s).mul (hd s)).mul (hU s)).congr_deriv ?_
      have hc : -A s * P s + P' s + P s * A s = 0 := by
        simp only [A, mul_sub, sub_mul, neg_mul, ← mul_assoc, hPP, hPP'P, smul_mul_assoc, one_mul,
          mul_smul_comm, mul_one]
        rw [mul_assoc (P' s), hPP]
        nth_rw 2 [← hP'P s]
        abel
      calc _ = h s * (-A s * P s + P' s + P s * A s) * star (h s) := by
            simp only [mul_add, add_mul, mul_assoc, Pi.mul_apply]
        _ = 0 := by rw [hc, mul_zero, zero_mul]
    have := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0
    simpa only [h0, one_mul, star_one, mul_one] using this
  have hPU : ∀ t, P t * star (h t) = star (h t) * P 0 := fun t => by
    rw [← hconst t, ← mul_assoc, ← mul_assoc, (Unitary.mem_iff.1 (hu t)).1, one_mul]
  let f : Matrix ι ι ℂ →L[ℝ] ι → ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => X *ᵥ w
      map_add' := fun X Y => add_mulVec X Y w
      map_smul' := fun r X => smul_mulVec r X w }
  have hv : ∀ t, HasDerivAt (fun s => star (h s) *ᵥ w) (A t *ᵥ star (h t) *ᵥ w) t := fun t => by
    rw [mulVec_mulVec]
    exact f.hasFDerivAt.comp_hasDerivAt t (hU t)
  have hPv : ∀ t, P t *ᵥ star (h t) *ᵥ w = star (h t) *ᵥ w := fun t => by
    rw [mulVec_mulVec, hPU, ← mulVec_mulVec, hw]
  have hvv : ∀ t, star (star (h t) *ᵥ w) ⬝ᵥ (star (h t) *ᵥ w) = star w ⬝ᵥ w := fun t => by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← star_eq_conjTranspose, star_star,
      (Unitary.mem_iff.1 (hu t)).2, vecMul_one]
  refine ⟨fun t => star (h t) *ᵥ w, contDiff_of_hasDerivAt_mulVec hAe hv, fun t =>
    ⟨hvv t, hPv t, ?_⟩⟩
  have hv' : star (star (h t) *ᵥ w) ᵥ* P t = star (star (h t) *ᵥ w) := by
    conv_rhs => rw [← hPv t, star_mulVec, ← star_eq_conjTranspose, hPs]
  rw [(hv t).deriv]
  simp only [A, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, hvv]
  rw [← mulVec_mulVec, hPv, ← mulVec_mulVec, dotProduct_mulVec _ (P t), hv', sub_self, zero_sub,
    smul_eq_mul, neg_mul]

/-- **Horizontal lifts.** Along a smooth curve of representations there is a smooth horizontal unit
vector in the lines. -/
theorem RelatorLine.exists_horizontal (L : RelatorLine g n d)
    {γ : ℝ → centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    (hγ : ContDiff ℝ ∞ fun t => entries (γ t)) :
    ∃ v : ℝ → L.ι → ℂ, ContDiff ℝ ∞ v ∧ ∀ t, star (v t) ⬝ᵥ v t = 1 ∧
      L.proj (entries (γ t)) *ᵥ v t = v t ∧
      connectionForm L.form (entries (γ t)) (deriv (fun s => entries (γ s)) t) (v t)
        (deriv v t) = 0 := by
  obtain ⟨p, hp⟩ := L.exists_unitVector (γ 0)
  obtain ⟨v, hv, h⟩ := exists_transport (P := fun t => L.proj (entries (γ t)))
    (a := fun t => L.form (entries (γ t)) (deriv (fun s => entries (γ s)) t))
    (fun i j => contDiff_iff_contDiffAt.2 fun t =>
      ContDiffAt.comp (g := fun e => L.proj e i j) t (L.contDiffAt_proj (γ t) i j) hγ.contDiffAt)
    (contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := Function.uncurry L.form) t
      (L.contDiffAt_form (γ t) _)
      (hγ.contDiffAt.prodMk (contDiff_infty_iff_deriv.1 hγ).2.contDiffAt))
    (fun t => L.proj_mul_proj (γ t)) (fun t => L.star_proj (γ t)) (hp ▸ p.2.2)
  refine ⟨v, hv, fun t => ⟨(h t).1.trans p.2.1, (h t).2.1, ?_⟩⟩
  rw [connectionForm, (h t).2.2, p.2.1]
  simp

end FurtherTheory.Faithful
