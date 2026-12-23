/-
The linearised Kapustin–Witten equations at a point after a change of coordinates.
-/
import Canon.Gauge.KapustinWitten
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.PosDef

/-!
# The linearised equations under a change of coordinates, at a point

Let `J μ ν = ∂z'^ν/∂z^μ` be the Jacobian of an orientation preserving change of coordinates and
`H` its second derivatives.  The components of one-forms and two-forms are moved by `J`, jets by
the chain rule with `H`.  The Hodge star on two-forms commutes with `J`, the derivative `d` does
by the symmetry of `H`, and the divergence is a scalar when its coefficients are related as those
of two metrics moved by `J` are.

## Main definitions

* `KapustinWitten.pullOne`, `KapustinWitten.pullJet`, `KapustinWitten.pullTarget`: the rules of
  change.

## Main results

* `KapustinWitten.starTwo_pull`: the star commutes with the change.
* `KapustinWitten.linearization_pull`: so does the linearisation.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace KapustinWitten

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- A one-form moved by a Jacobian. -/
def pullOne (J : Matrix (Fin 4) (Fin 4) ℝ) (p : Fin 4 → 𝔸) (μ : Fin 4) : 𝔸 := ∑ ν, J μ ν • p ν

/-- A two-tensor moved by a Jacobian. -/
def pullTwo (J : Matrix (Fin 4) (Fin 4) ℝ) (ω : Fin 4 → Fin 4 → 𝔸) (μ ν : Fin 4) : 𝔸 :=
  ∑ κ, ∑ l, (J μ κ * J ν l) • ω κ l

/-- The first jet of a one-form moved by the chain rule, for a Jacobian `J` and second
derivatives `H`. -/
def pullJet (J : Matrix (Fin 4) (Fin 4) ℝ) (H : Fin 4 → Fin 4 → Fin 4 → ℝ) (j : OneJet 𝔸) :
    OneJet 𝔸 :=
  (pullOne J j.1, fun μ ν => ∑ l, H μ ν l • j.1 l + pullTwo J j.2 μ ν)

/-- A value of the equations moved by a Jacobian. -/
def pullTarget (J : Matrix (Fin 4) (Fin 4) ℝ) (v : Target 𝔸) : Target 𝔸 :=
  (pullTwo J v.1, v.2)

private theorem sum_comm_four {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-- The action of a matrix on pairs of indices on two-tensors. -/
def pairAct (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) (ω : Fin 4 → Fin 4 → 𝔸)
    (μ ν : Fin 4) : 𝔸 :=
  ∑ x, M (μ, ν) x • ω x.1 x.2

theorem pairAct_mul (M N : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ)
    (ω : Fin 4 → Fin 4 → 𝔸) : pairAct (M * N) ω = pairAct M (pairAct N ω) := by
  funext μ ν
  simp only [pairAct, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

/-- The symbol `ε` as a matrix on pairs of indices. -/
def leviCivitaPairs : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ :=
  fun x y => leviCivita ![x.1, x.2, y.1, y.2]

theorem pullTwo_eq_pairAct (J : Matrix (Fin 4) (Fin 4) ℝ) (ω : Fin 4 → Fin 4 → 𝔸) :
    pullTwo J ω = pairAct (J ⊗ₖ J) ω := by
  funext μ ν
  simp [pullTwo, pairAct, Fintype.sum_prod_type]

theorem starTwo_eq_pairAct (g : Matrix (Fin 4) (Fin 4) ℝ) (ω : Fin 4 → Fin 4 → 𝔸) :
    starTwo g ω = pairAct ((Real.sqrt g.det / 2) • (leviCivitaPairs * (g⁻¹ ⊗ₖ g⁻¹))) ω := by
  funext α β
  simp only [starTwo, pairAct, Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    smul_eq_mul, leviCivitaPairs, kronecker_apply, Finset.mul_sum, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [sum_comm_four]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_
  exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => by ring_nf

section Determinant

private theorem det_rows_first (x y u w : Fin 4 → ℝ) :
    (of ![x, y, u, w]).det =
      ∑ a, ∑ b, x a * y b * (of ![Pi.single a 1, Pi.single b 1, u, w]).det := by
  let D := (detRowAlternating (R := ℝ) (n := Fin 4)).toMultilinearMap
  have hx : ∀ y : Fin 4 → ℝ, (of ![x, y, u, w]).det =
      ∑ a, x a * (of ![Pi.single a 1, y, u, w]).det := fun y => by
    have h : ∀ z : Fin 4 → ℝ, D.toLinearMap ![0, y, u, w] 0 z = (of ![z, y, u, w]).det := fun z => by
      rw [MultilinearMap.toLinearMap_apply]
      exact congrArg D (funext fun i => by fin_cases i <;> simp <;> rfl)
    conv_lhs => rw [← h, pi_eq_sum_univ' x, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, h, smul_eq_mul]
  have hy : ∀ a, (of ![Pi.single a 1, y, u, w]).det =
      ∑ b, y b * (of ![Pi.single a 1, Pi.single b 1, u, w]).det := fun a => by
    have h : ∀ z : Fin 4 → ℝ, D.toLinearMap ![Pi.single a 1, 0, u, w] 1 z =
        (of ![Pi.single a 1, z, u, w]).det := fun z => by
      rw [MultilinearMap.toLinearMap_apply]
      exact congrArg D (funext fun i => by fin_cases i <;> simp <;> rfl)
    conv_lhs => rw [← h, pi_eq_sum_univ' y, map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, h, smul_eq_mul]
  rw [hx y]
  simp only [hy, Finset.mul_sum, mul_assoc]

private theorem det_rows_swap (x y u w : Fin 4 → ℝ) :
    (of ![x, y, u, w]).det = (of ![u, w, x, y]).det := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have h : of ![x, y, u, w] = (of ![u, w, x, y]).submatrix σ id := by
    ext i j; fin_cases i <;> rfl
  have hσ : Equiv.Perm.sign σ = 1 := by decide
  rw [h, Matrix.det_permute, hσ]
  simp

private theorem det_rows_last (x y u w : Fin 4 → ℝ) :
    (of ![x, y, u, w]).det =
      ∑ c, ∑ d, u c * w d * (of ![x, y, Pi.single c 1, Pi.single d 1]).det := by
  rw [det_rows_swap, det_rows_first]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [det_rows_swap]

private theorem leviCivita_eq_det (a b c d : Fin 4) :
    leviCivita ![a, b, c, d] =
      (of ![Pi.single a 1, Pi.single b 1, Pi.single c 1, Pi.single d (1 : ℝ)]).det := by
  refine congrArg det ?_
  ext i j
  fin_cases i <;> simp [Matrix.one_apply, Pi.single_apply, eq_comm] <;> rfl

/-- A matrix moves the symbol `ε` to its determinant times `ε`, two indices at a time. -/
theorem kronecker_mul_leviCivitaPairs {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : IsUnit J.det) :
    (J ⊗ₖ J) * leviCivitaPairs = J.det • (leviCivitaPairs * (J⁻¹ᵀ ⊗ₖ J⁻¹ᵀ)) := by
  ext ⟨α, β⟩ ⟨p, q⟩
  have h1 : ∑ a, ∑ b, J α a * J β b * leviCivita ![a, b, p, q] =
      (of ![J α, J β, Pi.single p 1, Pi.single q 1]).det := by
    rw [det_rows_first]; simp only [leviCivita_eq_det]
  have h2 : (of ![Pi.single α 1, Pi.single β 1, J⁻¹ p, J⁻¹ q]).det =
      ∑ c, ∑ d, leviCivita ![α, β, c, d] * (J⁻¹ p c * J⁻¹ q d) := by
    rw [det_rows_last]
    simp only [leviCivita_eq_det]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
  have h3 : of ![J α, J β, Pi.single p 1, Pi.single q 1] =
      of ![Pi.single α 1, Pi.single β 1, J⁻¹ p, J⁻¹ q] * J := by
    ext i j
    have hI : ∀ k, ∑ m, J⁻¹ k m * J m j = (1 : Matrix (Fin 4) (Fin 4) ℝ) k j := fun k => by
      rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hJ]
    fin_cases i <;> simp [Matrix.mul_apply, Pi.single_apply, hI, Matrix.one_apply, eq_comm]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Fintype.sum_prod_type, kronecker_apply,
    leviCivitaPairs, transpose_apply, smul_eq_mul]
  rw [h1, h3, det_mul, h2, mul_comm]

end Determinant

variable {J : Matrix (Fin 4) (Fin 4) ℝ} {g g' : Matrix (Fin 4) (Fin 4) ℝ}

/-- The Hodge star commutes with an orientation preserving change of coordinates. -/
theorem starTwo_pull (hJ : 0 < J.det) (hg : g = J * g' * Jᵀ) (ω : Fin 4 → Fin 4 → 𝔸) :
    starTwo g (pullTwo J ω) = pullTwo J (starTwo g' ω) := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ.ne'
  have hs : Real.sqrt g.det = J.det * Real.sqrt g'.det := by
    rw [hg, det_mul, det_mul, det_transpose, mul_comm (J.det * g'.det), ← mul_assoc,
      Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hJ.le]
  have hinv : g⁻¹ * J = J⁻¹ᵀ * g'⁻¹ := by
    rw [hg, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
  rw [starTwo_eq_pairAct, starTwo_eq_pairAct, pullTwo_eq_pairAct, pullTwo_eq_pairAct,
    ← pairAct_mul, ← pairAct_mul]
  refine congrArg (fun M => pairAct M ω) ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← mul_kronecker_mul, hinv,
    mul_kronecker_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc (J ⊗ₖ J),
    kronecker_mul_leviCivitaPairs hu, Matrix.smul_mul, smul_smul, hs]
  congr 1
  ring

/-- The contraction of two moved one-forms by the inverse metric is unchanged. -/
theorem sum_inverse_pullOne (hJ : IsUnit J.det) (hg : g = J * g' * Jᵀ)
    (f : 𝔸 →ₗ[ℝ] 𝔸 →ₗ[ℝ] 𝔸) (p q : Fin 4 → 𝔸) :
    ∑ μ, ∑ ν, g⁻¹ μ ν • f (pullOne J p μ) (pullOne J q ν) =
      ∑ κ, ∑ l, g'⁻¹ κ l • f (p κ) (q l) := by
  have hinv : Jᵀ * g⁻¹ * J = g'⁻¹ := by
    rw [hg, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_transpose _ hJ), Matrix.one_mul, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hJ, Matrix.mul_one]
  simp only [pullOne, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    Finset.smul_sum, smul_smul, ← hinv, Matrix.mul_apply, transpose_apply, Finset.sum_mul,
    Finset.sum_smul]
  rw [sum_comm_four, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring_nf

/-- The commutator of moved one-forms is the moved commutator. -/
theorem comm_pullOne (J : Matrix (Fin 4) (Fin 4) ℝ) (p q : Fin 4 → 𝔸) (μ ν : Fin 4) :
    pullOne J p μ * pullOne J q ν - pullOne J q ν * pullOne J p μ =
      pullTwo J (fun κ l => p κ * q l - q l * p κ) μ ν := by
  simp only [pullOne, pullTwo, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_comm
  · exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

theorem pullTwo_swap (J : Matrix (Fin 4) (Fin 4) ℝ) (ω : Fin 4 → Fin 4 → 𝔸) (μ ν : Fin 4) :
    pullTwo J ω ν μ = pullTwo J (fun κ l => ω l κ) μ ν := by
  simp only [pullTwo]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

theorem pullTwo_add (J : Matrix (Fin 4) (Fin 4) ℝ) (ω η : Fin 4 → Fin 4 → 𝔸) (μ ν : Fin 4) :
    pullTwo J (fun κ l => ω κ l + η κ l) μ ν = pullTwo J ω μ ν + pullTwo J η μ ν := by
  simp [pullTwo, Finset.sum_add_distrib]

theorem pullTwo_sub (J : Matrix (Fin 4) (Fin 4) ℝ) (ω η : Fin 4 → Fin 4 → 𝔸) (μ ν : Fin 4) :
    pullTwo J (fun κ l => ω κ l - η κ l) μ ν = pullTwo J ω μ ν - pullTwo J η μ ν := by
  simp [pullTwo, smul_sub, Finset.sum_sub_distrib]

variable {H : Fin 4 → Fin 4 → Fin 4 → ℝ} {c c' : Fin 4 → ℝ}

/-- The divergence of a moved jet is that of the jet, when the coefficients are related as those
of the two metrics. -/
theorem divergence_pull (hJ : IsUnit J.det) (hg : g = J * g' * Jᵀ)
    (hc : ∀ l, ∑ ν, c ν * J ν l + ∑ μ, ∑ ν, g⁻¹ μ ν * H μ ν l = c' l) (A : Fin 4 → 𝔸)
    (j : OneJet 𝔸) :
    divergence g⁻¹ c (pullOne J A) (pullJet J H j) = divergence g'⁻¹ c' A j := by
  have h1 : ∑ ν, c ν • pullOne J j.1 ν + ∑ μ, ∑ ν, g⁻¹ μ ν • ∑ l, H μ ν l • j.1 l =
      ∑ l, c' l • j.1 l := by
    simp only [← hc, pullOne, Finset.smul_sum, smul_smul, add_smul, Finset.sum_smul,
      Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_comm
    · exact Finset.sum_comm_cycle
  have h2 : ∑ μ, ∑ ν, g⁻¹ μ ν • (pullTwo J j.2 μ ν +
      (pullOne J A μ * pullOne J j.1 ν - pullOne J j.1 ν * pullOne J A μ)) =
      ∑ κ, ∑ l, g'⁻¹ κ l • (j.2 κ l + (A κ * j.1 l - j.1 l * A κ)) := by
    simp only [smul_add, Finset.sum_add_distrib]
    congr 1
    · have hinv : Jᵀ * g⁻¹ * J = g'⁻¹ := by
        rw [hg, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ (isUnit_det_transpose _ hJ), Matrix.one_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hJ, Matrix.mul_one]
      simp only [pullTwo, Finset.smul_sum, smul_smul, ← hinv, Matrix.mul_apply, transpose_apply,
        Finset.sum_mul, Finset.sum_smul]
      rw [sum_comm_four]
      refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring_nf
    · exact sum_inverse_pullOne hJ hg (LinearMap.mul ℝ 𝔸 - (LinearMap.mul ℝ 𝔸).flip) A j.1
  simp only [divergence, pullJet, add_assoc, smul_add, Finset.sum_add_distrib] at h2 ⊢
  rw [← h1, add_assoc, ← h2]

/-- **The linearised equations under a change of coordinates**, at a point. -/
theorem linearization_pull (hJ : 0 < J.det) (hg : g = J * g' * Jᵀ)
    (hH : ∀ μ ν l, H μ ν l = H ν μ l)
    (hc : ∀ l, ∑ ν, c ν * J ν l + ∑ μ, ∑ ν, g⁻¹ μ ν * H μ ν l = c' l) (A φ : Fin 4 → 𝔸)
    (j : OneJet 𝔸 × OneJet 𝔸) :
    jetLinearization g c (pullOne J A) (pullOne J φ) (pullJet J H j.1, pullJet J H j.2) =
      pullTarget J (jetLinearization g' c' A φ j) := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ.ne'
  have hd : ∀ (i : OneJet 𝔸) μ ν, (pullJet J H i).2 μ ν - (pullJet J H i).2 ν μ =
      pullTwo J (fun κ l => i.2 κ l - i.2 l κ) μ ν := fun i μ ν => by
    rw [pullTwo_sub J i.2 fun κ l => i.2 l κ, ← pullTwo_swap J i.2]
    simp only [pullJet, hH μ ν]
    abel
  have hb : ∀ (p q : Fin 4 → 𝔸) μ ν,
      (pullOne J p μ * pullOne J q ν - pullOne J q ν * pullOne J p μ) -
        (pullOne J p ν * pullOne J q μ - pullOne J q μ * pullOne J p ν) =
      pullTwo J (fun κ l => (p κ * q l - q l * p κ) - (p l * q κ - q κ * p l)) μ ν :=
    fun p q μ ν => by
      rw [comm_pullOne, comm_pullOne,
        pullTwo_sub J (fun κ l => p κ * q l - q l * p κ) fun κ l => p l * q κ - q κ * p l,
        ← pullTwo_swap J fun κ l => p κ * q l - q l * p κ]
  have hdiv : ∀ i, divergence g⁻¹ c (pullOne J A) (pullJet J H i) = divergence g'⁻¹ c' A i :=
    fun i => divergence_pull hu hg hc A i
  have hsum : ∀ p q : Fin 4 → 𝔸, ∑ μ, ∑ ν, g⁻¹ μ ν •
      (pullOne J p μ * pullOne J q ν - pullOne J q ν * pullOne J p μ) =
      ∑ μ, ∑ ν, g'⁻¹ μ ν • (p μ * q ν - q ν * p μ) :=
    fun p q => sum_inverse_pullOne hu hg (LinearMap.mul ℝ 𝔸 - (LinearMap.mul ℝ 𝔸).flip) p q
  refine Prod.ext (funext₂ fun μ ν => ?_) (Prod.ext ?_ ?_)
  · show (pullJet J H j.1).2 μ ν - (pullJet J H j.1).2 ν μ + _ - _ - _ + starTwo g _ μ ν = _
    simp only [show (pullJet J H j.1).1 = pullOne J j.1.1 from rfl,
      show (pullJet J H j.2).1 = pullOne J j.2.1 from rfl]
    rw [show (fun κ l => (pullJet J H j.2).2 κ l - (pullJet J H j.2).2 l κ +
        (pullOne J A κ * pullOne J j.2.1 l - pullOne J j.2.1 l * pullOne J A κ) -
        (pullOne J A l * pullOne J j.2.1 κ - pullOne J j.2.1 κ * pullOne J A l) +
        ((pullOne J j.1.1 κ * pullOne J φ l - pullOne J φ l * pullOne J j.1.1 κ) -
        (pullOne J j.1.1 l * pullOne J φ κ - pullOne J φ κ * pullOne J j.1.1 l))) =
      pullTwo J (fun κ l => j.2.2 κ l - j.2.2 l κ + (A κ * j.2.1 l - j.2.1 l * A κ) -
        (A l * j.2.1 κ - j.2.1 κ * A l) + ((j.1.1 κ * φ l - φ l * j.1.1 κ) -
        (j.1.1 l * φ κ - φ κ * j.1.1 l))) from funext₂ fun κ l => by
      rw [add_sub_assoc, hd, hb, hb, ← pullTwo_add, ← pullTwo_add]
      simp only [add_sub_assoc],
      starTwo_pull hJ hg, hd, add_sub_assoc, hb, hb, ← pullTwo_add, ← pullTwo_sub, ← pullTwo_add]
    simp only [pullTarget, jetLinearization, add_sub_assoc]
  · show divergence g⁻¹ c _ _ + _ = _
    rw [hdiv]
    exact congrArg _ (hsum j.1.1 φ)
  · show -(divergence g⁻¹ c _ _ + _) = _
    rw [hdiv]
    exact congrArg _ (congrArg _ (hsum φ j.2.1))

end KapustinWitten

end
