/-
The pulled-back products of direction forms are closed.
-/
import Canon.Lemmas.Jacobi.Invariance.PairForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The pulled-back products of direction forms are closed

The solid angle form is closed away from the origin.  So for maps `G h` into punctured space and
`n + 1` vectors the alternating sum of the derivatives of the product of the pulled-back forms
along each vector, evaluated on the others, vanishes.

## Main results

* `Jacobi.Convergence.solidAngleForm_hasDerivAt`
* `Jacobi.Convergence.pairForm_closed`

This file contains lemmas and auxiliary definitions only.
-/

open Manifold Filter
open scoped Topology ContDiff RealInnerProductSpace

noncomputable section

namespace Jacobi.Convergence

/-- The determinant of three vectors, in coordinates. -/
def tripleDet (y u v : Space) : ℝ :=
  y 0 * (u 1 * v 2 - u 2 * v 1) - u 0 * (y 1 * v 2 - y 2 * v 1) +
    v 0 * (y 1 * u 2 - y 2 * u 1)

theorem spaceVolume_eq_tripleDet (y u v : Space) : spaceVolume ![y, u, v] = tripleDet y u v := by
  have : Fact (Module.finrank ℝ Space = 3) := ⟨finrank_euclideanSpace_fin⟩
  show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm
    (![y, u, v] ∘ Fin.cast rfl) = _
  rw [Orientation.volumeForm_robust _ (EuclideanSpace.basisFun (Fin 3) ℝ) rfl,
    Module.Basis.det_apply,
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix (![y, u, v] ∘ Fin.cast rfl) =
      !![y 0, u 0, v 0; y 1, u 1, v 1; y 2, u 2, v 2] by
        ext i j; fin_cases i <;> fin_cases j <;> rfl]
  simp [Matrix.det_fin_three, tripleDet]
  ring

theorem solidAngleForm_eq (y u v : Space) :
    solidAngleForm y ![u, v] = tripleDet y u v / (4 * Real.pi * ‖y‖ ^ 3) := by
  rw [solidAngleForm_apply, spaceVolume_eq_tripleDet, inv_mul_eq_div]

/-- The derivative of the solid angle form in its base point. -/
def solidAngleDeriv (y a u v : Space) : ℝ :=
  (tripleDet a u v * ‖y‖ ^ 2 - 3 * ⟪y, a⟫ * tripleDet y u v) / (4 * Real.pi * ‖y‖ ^ 5)

/-- The solid angle form is closed. -/
theorem solidAngleDeriv_cyclic (y a u v : Space) :
    solidAngleDeriv y a u v + solidAngleDeriv y u v a + solidAngleDeriv y v a u = 0 := by
  simp only [solidAngleDeriv, ← add_div]
  refine div_eq_zero_iff.2 (Or.inl ?_)
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, tripleDet]
  ring

theorem hasDerivAt_coord {x : ℝ → Space} {x' : Space} {r : ℝ} (h : HasDerivAt x x' r) (i : Fin 3) :
    HasDerivAt (fun r => x r i) (x' i) r :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt r h

/-- The derivative of the solid angle form along a path. -/
theorem solidAngleForm_hasDerivAt {y u v : ℝ → Space} {y' u' v' : Space} {r : ℝ}
    (hy : HasDerivAt y y' r) (hu : HasDerivAt u u' r) (hv : HasDerivAt v v' r) (h0 : y r ≠ 0) :
    HasDerivAt (fun r => solidAngleForm (y r) ![u r, v r])
      (solidAngleDeriv (y r) y' (u r) (v r) + solidAngleForm (y r) ![u', v r] +
        solidAngleForm (y r) ![u r, v']) r := by
  have hy' := hasDerivAt_coord hy
  have hu' := hasDerivAt_coord hu
  have hv' := hasDerivAt_coord hv
  have hdet : HasDerivAt (fun r => tripleDet (y r) (u r) (v r))
      (tripleDet y' (u r) (v r) + tripleDet (y r) u' (v r) + tripleDet (y r) (u r) v') r := by
    refine ((((hy' 0).mul (((hu' 1).mul (hv' 2)).sub ((hu' 2).mul (hv' 1)))).sub
      ((hu' 0).mul (((hy' 1).mul (hv' 2)).sub ((hy' 2).mul (hv' 1))))).add
      ((hv' 0).mul (((hy' 1).mul (hu' 2)).sub ((hy' 2).mul (hu' 1))))).congr_deriv ?_
    simp only [tripleDet, Pi.mul_apply, Pi.sub_apply]
    ring
  have hn : ‖y r‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hnorm : HasDerivAt (fun r => ‖y r‖) (⟪y r, y'⟫ / ‖y r‖) r := by
    have h := (hy.norm_sq).sqrt (pow_ne_zero 2 hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_deriv ?_
    field_simp
  have hπ : (4 * Real.pi) ≠ 0 := by positivity
  have h := hdet.div ((hnorm.pow 3).const_mul (4 * Real.pi))
    (mul_ne_zero hπ (pow_ne_zero 3 hn))
  simp only [solidAngleForm_eq]
  refine h.congr_deriv ?_
  simp only [solidAngleDeriv, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one]
  field_simp
  ring

variable {H : Type*} [Fintype H] [DecidableEq H] {p : H → H} {T : Finset H}
  {M : Type*}

/-- The variation of one factor of the product. -/
def factorVariation (p : H → H) (T : Finset H) (y : H → Space) (L : H → M → Space)
    (B : H → M → M → Space) (z : Option H → M) (h : H) : ℝ :=
  (solidAngleDeriv (y h) (L h (z none)) (L h (z (some h))) (L h (z (some (p h)))) +
      solidAngleForm (y h) ![B h (z none) (z (some h)), L h (z (some (p h)))] +
      solidAngleForm (y h) ![L h (z (some h)), B h (z none) (z (some (p h)))]) *
    ∏ h' ∈ T.erase h, solidAngleForm (y h') ![L h' (z (some h')), L h' (z (some (p h')))]

/-- The alternating sum of the variations vanishes. -/
theorem sum_factorVariation_eq_zero (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (y : H → Space) (L : H → M → Space) (B : H → M → M → Space)
    (hB : ∀ h a b, B h a b = B h b a) (z : Option H → M) {h : H} (hh : h ∈ T) :
    ∑ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      factorVariation p T y L B (z ∘ τ) h = 0 := by
  have hne : h ≠ p h := fun e => (hT h).1 hh (e ▸ hh)
  have hrest : ∀ h' ∈ T.erase h, h' ≠ h ∧ h' ≠ p h ∧ p h' ≠ h ∧ p h' ≠ p h := by
    intro h' hh'
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hh'
    exact ⟨h1, fun e => (hT h).1 hh (e ▸ h2), fun e => (hT h').1 h2 (e ▸ hh),
      fun e => h1 (hp.injective e)⟩
  set R : Equiv.Perm (Option H) → ℝ := fun τ => ∏ h' ∈ T.erase h,
    solidAngleForm (y h') ![L h' (z (τ (some h'))), L h' (z (τ (some (p h'))))] with hR
  have hRcongr : ∀ (τ c : Equiv.Perm (Option H)), (∀ h', h' ≠ h → h' ≠ p h →
      c (some h') = some h') → R (τ * c) = R τ := fun τ c hc => by
    refine Finset.prod_congr rfl fun h' hh' => ?_
    obtain ⟨h1, h2, h3, h4⟩ := hrest h' hh'
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hc _ h1 h2, hc _ h3 h4]
  set a : Equiv.Perm (Option H) → ℝ := fun τ => solidAngleDeriv (y h) (L h (z (τ none)))
    (L h (z (τ (some h)))) (L h (z (τ (some (p h))))) with ha
  have h1 : ∑ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      (solidAngleForm (y h) ![B h (z (τ none)) (z (τ (some h))), L h (z (τ (some (p h))))] *
        R τ) = 0 := by
    refine eq_zero_of_neg_eq ?_
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap none (some h))) _ _ fun τ => ?_
    rw [Equiv.coe_mulRight, hRcongr τ _ fun h' e1 _ =>
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [e1])]
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, Ne.symm hne, hB h (z (τ (some h)))]
  have h2 : ∑ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      (solidAngleForm (y h) ![L h (z (τ (some h))), B h (z (τ none)) (z (τ (some (p h))))] *
        R τ) = 0 := by
    refine eq_zero_of_neg_eq ?_
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap none (some (p h)))) _ _ fun τ => ?_
    rw [Equiv.coe_mulRight, hRcongr τ _ fun h' _ e2 =>
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [e2])]
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hne,
      hB h (z (τ (some (p h))))]
  have h3 : ∑ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) * (a τ * R τ) = 0 := by
    set c : Equiv.Perm (Option H) :=
      Equiv.swap (some h) (some (p h)) * Equiv.swap none (some h) with hc
    have hcfix : ∀ h', h' ≠ h → h' ≠ p h → c (some h') = some h' := fun h' e1 e2 => by
      simp [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, e1, e2]
    have hc0 : c none = some (p h) := by simp [hc, Equiv.Perm.mul_apply]
    have hc1 : c (some h) = none := by
      simp [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    have hc2 : c (some (p h)) = some h := by
      simp [hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, Ne.symm hne]
    have hsign : Equiv.Perm.sign c = 1 := by
      simp [hc, hne]
    have hshift : ∀ d : Equiv.Perm (Option H),
        ∑ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) * (a τ * R τ) =
          ∑ τ, ((Equiv.Perm.sign (τ * d) : ℤ) : ℝ) * (a (τ * d) * R (τ * d)) := fun d =>
      (Fintype.sum_equiv (Equiv.mulRight d) _ _ fun _ => rfl).symm
    have e := hshift c
    have e' := hshift (c * c)
    have hsum : ∀ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) * (a τ * R τ) +
        ((Equiv.Perm.sign (τ * c) : ℤ) : ℝ) * (a (τ * c) * R (τ * c)) +
        ((Equiv.Perm.sign (τ * (c * c)) : ℤ) : ℝ) * (a (τ * (c * c)) * R (τ * (c * c))) = 0 := by
      intro τ
      have hR2 : R (τ * (c * c)) = R τ := by
        rw [← mul_assoc, hRcongr _ _ hcfix, hRcongr _ _ hcfix]
      rw [hR2, hRcongr _ _ hcfix]
      simp only [map_mul, hsign, mul_one, ha, Equiv.Perm.mul_apply, hc0, hc1, hc2]
      have := solidAngleDeriv_cyclic (y h) (L h (z (τ none))) (L h (z (τ (some h))))
        (L h (z (τ (some (p h)))))
      linear_combination (((Equiv.Perm.sign τ : ℤ) : ℝ) * R τ) * this
    have := Finset.sum_eq_zero (s := Finset.univ) fun τ _ => hsum τ
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← e, ← e'] at this
    linarith
  simp only [factorVariation, Function.comp_apply, add_mul, mul_add, Finset.sum_add_distrib]
  simp only [ha, hR] at h1 h2 h3
  rw [h1, h2, h3]
  simp

variable [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- The derivative of the product along a line, as a sum of variations. -/
theorem pairForm_hasDerivAt_line (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    {G : H → M → Space} {q : M} (hG : ∀ h, ContDiffAt ℝ 2 (G h) q) (h0 : ∀ h ∈ T, G h q ≠ 0)
    (a : M) (w : H → M) :
    HasDerivAt (fun r : ℝ => pairForm hp hT (fun h => G h (q + r • a))
        (fun h => (fderiv ℝ (G h) (q + r • a) : M →ₗ[ℝ] Space)) w)
      (∑ σ : Equiv.Perm H, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ h ∈ T,
        factorVariation p T (fun h => G h q) (fun h => fderiv ℝ (G h) q)
          (fun h u v => fderiv ℝ (fderiv ℝ (G h)) q u v)
          (fun o => o.elim a fun h => w (σ h)) h) 0 := by
  simp only [pairForm_apply, ContinuousLinearMap.coe_coe]
  have hline : HasDerivAt (fun r : ℝ => q + r • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
  have hq : q + (0 : ℝ) • a = q := by simp
  have hd : ∀ h, HasDerivAt (fun r : ℝ => G h (q + r • a)) (fderiv ℝ (G h) q a) 0 := fun h => by
    exact HasFDerivAt.comp_hasDerivAt_of_eq (f := fun r : ℝ => q + r • a) (0 : ℝ)
      ((hG h).differentiableAt two_ne_zero).hasFDerivAt hline hq.symm
  have hdd : ∀ h u, HasDerivAt (fun r : ℝ => fderiv ℝ (G h) (q + r • a) u)
      (fderiv ℝ (fderiv ℝ (G h)) q a u) 0 := fun h u => by
    have h' : HasDerivAt (fun r : ℝ => fderiv ℝ (G h) (q + r • a))
        (fderiv ℝ (fderiv ℝ (G h)) q a) 0 :=
      HasFDerivAt.comp_hasDerivAt_of_eq (f := fun r : ℝ => q + r • a) (0 : ℝ)
        (((hG h).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
        hline hq.symm
    exact (h'.clm_apply (hasDerivAt_const (0 : ℝ) u)).congr_deriv (by simp)
  refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.const_mul _ ?_
  refine (HasDerivAt.fun_finsetProd fun h hh => solidAngleForm_hasDerivAt (hd h)
    (hdd h (w (σ h))) (hdd h (w (σ (p h)))) (by rw [hq]; exact h0 h hh)).congr_deriv ?_
  simp only [hq, factorVariation, Option.elim_none, Option.elim_some, smul_eq_mul]
  exact Finset.sum_congr rfl fun h _ => mul_comm _ _

/-- **Closedness.** -/
theorem pairForm_closed (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    {G : H → M → Space} {q : M} (hG : ∀ h, ContDiffAt ℝ 2 (G h) q) (h0 : ∀ h ∈ T, G h q ≠ 0)
    (a : M) (w : H → M) :
    deriv (fun r : ℝ => pairForm hp hT (fun h => G h (q + r • a))
        (fun h => (fderiv ℝ (G h) (q + r • a) : M →ₗ[ℝ] Space)) w) 0 =
      ∑ j, deriv (fun r : ℝ => pairForm hp hT (fun h => G h (q + r • w j))
        (fun h => (fderiv ℝ (G h) (q + r • w j) : M →ₗ[ℝ] Space))
          (Function.update w j a)) 0 := by
  rw [(pairForm_hasDerivAt_line hp hT hG h0 a w).deriv]
  simp only [(pairForm_hasDerivAt_line hp hT hG h0 _ _).deriv]
  set B : H → M → M → Space := fun h u v => fderiv ℝ (fderiv ℝ (G h)) q u v with hBdef
  set y : H → Space := fun h => G h q
  set L : H → M → Space := fun h => fderiv ℝ (G h) q
  set z : Option H → M := fun o => o.elim a w with hz
  have hB : ∀ h u v, B h u v = B h v u := fun h =>
    ((hG h).isSymmSndFDerivAt (by simp)).eq
  have key : ∑ τ : Equiv.Perm (Option H), ((Equiv.Perm.sign τ : ℤ) : ℝ) *
      ∑ h ∈ T, factorVariation p T y L B (z ∘ τ) h = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun h hh => sum_factorVariation_eq_zero hp hT y L B hB z hh
  rw [← Equiv.Perm.decomposeOption.symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_option] at key
  have hnone : ∀ σ : Equiv.Perm H, z ∘ (Equiv.Perm.decomposeOption.symm (none, σ)) =
      fun o => o.elim a fun h => w (σ h) := fun σ => by
    funext o
    cases o <;> simp [hz]
  have hsome : ∀ (j : H) (σ : Equiv.Perm H),
      z ∘ (Equiv.Perm.decomposeOption.symm (some j, σ)) =
        fun o => o.elim (w j) fun h => Function.update w j a (σ h) := fun j σ => by
    funext o
    cases o with
    | none => simp [hz]
    | some h =>
      rcases eq_or_ne (σ h) j with e | e
      · simp [hz, e]
      · simp [hz, e, Equiv.swap_apply_of_ne_of_ne, Function.update_of_ne]
  have hsign : ∀ (j : H) (σ : Equiv.Perm H),
      Equiv.Perm.sign (Equiv.Perm.decomposeOption.symm (some j, σ)) = -Equiv.Perm.sign σ :=
    fun j σ => by
      rw [Equiv.Perm.decomposeOption_symm_apply, map_mul, Equiv.optionCongr_sign,
        Equiv.Perm.sign_swap (Option.some_ne_none j).symm, neg_one_mul]
  simp only [hnone, hsome, hsign, Equiv.Perm.decomposeOption_symm_sign, neg_mul, Units.val_neg,
    Int.cast_neg, Finset.sum_neg_distrib] at key
  exact add_neg_eq_zero.1 key

end Jacobi.Convergence
