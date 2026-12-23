/-
The first fundamental theorem for SL₂ acting on several vectors.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Shift
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.LinearCombination

/-!
# The first fundamental theorem for `SL₂`

A polynomial in the coordinates of vectors `(x i, y i)` of `ℂ²` that is fixed by `SL₂` is a
polynomial in the minors `x i * y j - y i * x j`.  An invariant is killed by
`E = ∑ x i ∂_{y i}` and `F = ∑ y i ∂_{x i}`; so by Capelli's identity a homogeneous one of degree
`N` is a combination of products of a minor and an invariant of degree `N - 2`.

## Main definitions

* `GarsideBaxter.MooreTachikawa.pairMinor i j`: the minor of two vectors.
* `GarsideBaxter.MooreTachikawa.substitute g`: the linear substitution of a matrix.

## Main results

* `GarsideBaxter.MooreTachikawa.mem_adjoin_pairMinor`: the theorem.
-/

noncomputable section

open MvPolynomial

namespace GarsideBaxter.MooreTachikawa

variable {n : Type*}

/-- The minor of the vectors `i` and `j`. -/
def pairMinor (i j : n) : MvPolynomial (Fin 2 × n) ℂ :=
  X (0, i) * X (1, j) - X (1, i) * X (0, j)

/-- The substitution of a matrix in all vectors. -/
def substitute (g : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 2 × n) ℂ →ₐ[ℂ] MvPolynomial (Fin 2 × n) ℂ :=
  aeval fun v ↦ ∑ b, C (g v.1 b) * X (b, v.2)

/-- The raising derivation `∑ x i ∂_{y i}`. -/
def raising : Derivation ℂ (MvPolynomial (Fin 2 × n) ℂ) (MvPolynomial (Fin 2 × n) ℂ) :=
  mkDerivation ℂ fun v ↦ if v.1 = 1 then X (0, v.2) else 0

/-- The lowering derivation `∑ y i ∂_{x i}`. -/
def lowering : Derivation ℂ (MvPolynomial (Fin 2 × n) ℂ) (MvPolynomial (Fin 2 × n) ℂ) :=
  mkDerivation ℂ fun v ↦ if v.1 = 0 then X (1, v.2) else 0

/-- The derivation `∑ v_r ∂_{v_r}` of the row `r`. -/
def rowEuler (r : Fin 2) :
    Derivation ℂ (MvPolynomial (Fin 2 × n) ℂ) (MvPolynomial (Fin 2 × n) ℂ) :=
  mkDerivation ℂ fun v ↦ if v.1 = r then X v else 0

/-- An invariant of `SL₂` is killed by the two root derivations. -/
theorem raising_eq_zero_and_lowering_eq_zero {f : MvPolynomial (Fin 2 × n) ℂ}
    (hf : ∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det = 1 → substitute g f = f) :
    raising f = 0 ∧ lowering f = 0 := by
  constructor
  · refine mkDerivation_eq_zero_of_shift_eq (fun v ↦ ?_) fun s ↦ ?_
    · obtain ⟨r, i⟩ := v
      fin_cases r <;> simp [shiftFamily]
    · rw [show shift _ s = substitute !![1, 0; s, 1] from MvPolynomial.algHom_ext fun v ↦ by
        obtain ⟨r, i⟩ := v
        fin_cases r <;> simp [shift, substitute, Fin.sum_univ_two, add_comm]]
      exact hf _ (by simp [Matrix.det_fin_two])
  · refine mkDerivation_eq_zero_of_shift_eq (fun v ↦ ?_) fun s ↦ ?_
    · obtain ⟨r, i⟩ := v
      fin_cases r <;> simp [shiftFamily]
    · rw [show shift _ s = substitute !![1, s; 0, 1] from MvPolynomial.algHom_ext fun v ↦ by
        obtain ⟨r, i⟩ := v
        fin_cases r <;> simp [shift, substitute, Fin.sum_univ_two]]
      exact hf _ (by simp [Matrix.det_fin_two])

variable [Fintype n]

/-- A derivation of polynomials from the partial derivatives. -/
theorem mkDerivation_apply_eq_sum {σ : Type*} [Fintype σ] (w : σ → MvPolynomial σ ℂ)
    (f : MvPolynomial σ ℂ) : mkDerivation ℂ w f = ∑ v, w v * pderiv v f := by
  classical
  have happly : ∀ g, (∑ v, w v • pderiv v) g = ∑ v, w v * pderiv v g := fun g ↦
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := MvPolynomial σ ℂ)
      (M := MvPolynomial σ ℂ)) _ Finset.univ) g).trans (Finset.sum_apply _ _ _)
  rw [← happly, show mkDerivation ℂ w = ∑ v, w v • pderiv v from derivation_ext fun u ↦ by
    rw [happly, mkDerivation_X]
    simp [Pi.single_apply]]

/-- The raising derivation in coordinates. -/
theorem raising_apply (f : MvPolynomial (Fin 2 × n) ℂ) :
    raising f = ∑ i, X (0, i) * pderiv (1, i) f := by
  simp [raising, mkDerivation_apply_eq_sum, Fintype.sum_prod_type]

/-- The lowering derivation in coordinates. -/
theorem lowering_apply (f : MvPolynomial (Fin 2 × n) ℂ) :
    lowering f = ∑ i, X (1, i) * pderiv (0, i) f := by
  simp [lowering, mkDerivation_apply_eq_sum, Fintype.sum_prod_type]

/-- The Euler derivation of a row in coordinates. -/
theorem rowEuler_apply (r : Fin 2) (f : MvPolynomial (Fin 2 × n) ℂ) :
    rowEuler r f = ∑ i, X (r, i) * pderiv (r, i) f := by
  fin_cases r <;> simp [rowEuler, mkDerivation_apply_eq_sum, Fintype.sum_prod_type]

omit [Fintype n] in
/-- Partial derivatives commute. -/
theorem pderiv_comm_apply {σ : Type*} (u v : σ) (f : MvPolynomial σ ℂ) :
    pderiv u (pderiv v f) = pderiv v (pderiv u f) := by
  classical
  have h : ⁅(pderiv u : Derivation ℂ (MvPolynomial σ ℂ) _), pderiv v⁆ = 0 :=
    derivation_ext fun t ↦ by
      rw [Derivation.commutator_apply]
      simp [Pi.single_apply, apply_ite]
  simpa [Derivation.commutator_apply, sub_eq_zero] using DFunLike.congr_fun h f

omit [Fintype n] in
/-- The root derivations have the difference of the two row derivations as commutator. -/
theorem commutator_raising_lowering :
    (⁅(raising (n := n)), (lowering (n := n))⁆ :
      Derivation ℂ (MvPolynomial (Fin 2 × n) ℂ) (MvPolynomial (Fin 2 × n) ℂ)) =
      rowEuler 0 - rowEuler 1 := by
  refine derivation_ext fun v ↦ ?_
  obtain ⟨r, i⟩ := v
  fin_cases r <;> simp [Derivation.commutator_apply, raising, lowering, rowEuler]

omit [Fintype n] in
/-- A partial derivative in `x` against the raising derivation. -/
theorem pderiv_zero_raising (i : n) (f : MvPolynomial (Fin 2 × n) ℂ) :
    pderiv (0, i) (raising f) = raising (pderiv (0, i) f) + pderiv (1, i) f := by
  classical
  have h : ⁅(pderiv (0, i) : Derivation ℂ (MvPolynomial (Fin 2 × n) ℂ) _), raising⁆ =
      pderiv (1, i) := derivation_ext fun v ↦ by
    obtain ⟨r, j⟩ := v
    fin_cases r <;> by_cases hij : i = j <;>
      simp [Derivation.commutator_apply, raising, hij, Ne.symm, Prod.ext_iff]
  simpa [Derivation.commutator_apply, sub_eq_iff_eq_add'] using DFunLike.congr_fun h f

omit [Fintype n] in
/-- A partial derivative in `y` commutes with the raising derivation. -/
theorem pderiv_one_raising (i : n) (f : MvPolynomial (Fin 2 × n) ℂ) :
    pderiv (1, i) (raising f) = raising (pderiv (1, i) f) := by
  classical
  have h : ⁅(pderiv (1, i) : Derivation ℂ (MvPolynomial (Fin 2 × n) ℂ) _), raising⁆ = 0 :=
    derivation_ext fun v ↦ by
      obtain ⟨r, j⟩ := v
      fin_cases r <;> by_cases hij : i = j <;>
        simp [Derivation.commutator_apply, raising, hij, Ne.symm, Prod.ext_iff]
  simpa [Derivation.commutator_apply, sub_eq_zero] using DFunLike.congr_fun h f

omit [Fintype n] in
/-- A partial derivative in `y` against the lowering derivation. -/
theorem pderiv_one_lowering (i : n) (f : MvPolynomial (Fin 2 × n) ℂ) :
    pderiv (1, i) (lowering f) = lowering (pderiv (1, i) f) + pderiv (0, i) f := by
  classical
  have h : ⁅(pderiv (1, i) : Derivation ℂ (MvPolynomial (Fin 2 × n) ℂ) _), lowering⁆ =
      pderiv (0, i) := derivation_ext fun v ↦ by
    obtain ⟨r, j⟩ := v
    fin_cases r <;> by_cases hij : i = j <;>
      simp [Derivation.commutator_apply, lowering, hij, Ne.symm, Prod.ext_iff]
  simpa [Derivation.commutator_apply, sub_eq_iff_eq_add'] using DFunLike.congr_fun h f

omit [Fintype n] in
/-- A partial derivative in `x` commutes with the lowering derivation. -/
theorem pderiv_zero_lowering (i : n) (f : MvPolynomial (Fin 2 × n) ℂ) :
    pderiv (0, i) (lowering f) = lowering (pderiv (0, i) f) := by
  classical
  have h : ⁅(pderiv (0, i) : Derivation ℂ (MvPolynomial (Fin 2 × n) ℂ) _), lowering⁆ = 0 :=
    derivation_ext fun v ↦ by
      obtain ⟨r, j⟩ := v
      fin_cases r <;> by_cases hij : i = j <;>
        simp [Derivation.commutator_apply, lowering, hij, Ne.symm, Prod.ext_iff]
  simpa [Derivation.commutator_apply, sub_eq_zero] using DFunLike.congr_fun h f

/-- The Cayley operator of two vectors. -/
def cayley (i j : n) (f : MvPolynomial (Fin 2 × n) ℂ) : MvPolynomial (Fin 2 × n) ℂ :=
  pderiv (0, i) (pderiv (1, j) f) - pderiv (0, j) (pderiv (1, i) f)

omit [Fintype n] in
/-- The Cayley operator commutes with the raising derivation. -/
theorem raising_cayley (i j : n) (f : MvPolynomial (Fin 2 × n) ℂ) :
    raising (cayley i j f) = cayley i j (raising f) := by
  simp only [cayley, map_sub, pderiv_one_raising, pderiv_zero_raising,
    pderiv_comm_apply ((1 : Fin 2), i) ((1 : Fin 2), j)]
  ring

omit [Fintype n] in
/-- The Cayley operator commutes with the lowering derivation. -/
theorem lowering_cayley (i j : n) (f : MvPolynomial (Fin 2 × n) ℂ) :
    lowering (cayley i j f) = cayley i j (lowering f) := by
  simp only [cayley, map_sub, map_add, pderiv_one_lowering, pderiv_zero_lowering,
    pderiv_comm_apply ((0 : Fin 2), i) ((0 : Fin 2), j)]
  ring

/-- **Capelli's identity** on an invariant. -/
theorem sum_pairMinor_mul_cayley {f : MvPolynomial (Fin 2 × n) ℂ} (hE : raising f = 0) :
    ∑ i, ∑ j, pairMinor i j * cayley i j f =
      2 * (rowEuler 0 (rowEuler 1 f) + rowEuler 1 f) := by
  classical
  have hA : rowEuler 0 (rowEuler 1 f) =
      ∑ i, ∑ j, X (0, i) * X (1, j) * pderiv (0, i) (pderiv (1, j) f) := by
    simp only [rowEuler_apply, map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp; ring
  have hB : lowering (raising f) =
      (∑ i, ∑ j, X (1, i) * X (0, j) * pderiv (0, i) (pderiv (1, j) f)) + rowEuler 1 f := by
    simp only [lowering_apply, raising_apply, map_sum, Derivation.leibniz, smul_eq_mul,
      Finset.mul_sum, rowEuler_apply, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring)) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
    simp
    ring
  rw [hE, map_zero] at hB
  have e : ∀ i j, pairMinor i j * cayley i j f =
      X (0, i) * X (1, j) * pderiv (0, i) (pderiv (1, j) f) +
      X (0, j) * X (1, i) * pderiv (0, j) (pderiv (1, i) f) -
      X (1, i) * X (0, j) * pderiv (0, i) (pderiv (1, j) f) -
      X (1, j) * X (0, i) * pderiv (0, j) (pderiv (1, i) f) := fun i j ↦ by
    simp only [pairMinor, cayley]
    ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦
      X (0, j) * X (1, i) * pderiv (0, j) (pderiv (1, i) f)),
    Finset.sum_comm (f := fun i j ↦
      X (1, j) * X (0, i) * pderiv (0, j) (pderiv (1, i) f)), ← hA]
  linear_combination 2 * hB

/-- A homogeneous polynomial killed by the root derivations is a polynomial in the minors. -/
theorem mem_adjoin_of_isHomogeneous (N : ℕ) :
    ∀ f : MvPolynomial (Fin 2 × n) ℂ, f.IsHomogeneous N → raising f = 0 → lowering f = 0 →
      f ∈ Algebra.adjoin ℂ (Set.range fun p : n × n ↦ pairMinor p.1 p.2) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro f hhom hE hF
    obtain rfl | hN := Nat.eq_zero_or_pos N
    · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hhom
      rw [hhom]
      exact Subalgebra.algebraMap_mem _ _
    have hdiff : rowEuler 0 f = rowEuler 1 f := by
      have h := DFunLike.congr_fun commutator_raising_lowering f
      rw [Derivation.commutator_apply, hE, hF, map_zero, map_zero, sub_zero] at h
      exact sub_eq_zero.1 h.symm
    have hsum : rowEuler 0 f + rowEuler 1 f = C (N : ℂ) * f := by
      rw [rowEuler_apply, rowEuler_apply, map_natCast, ← nsmul_eq_mul,
        ← hhom.sum_X_mul_pderiv, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h1 : rowEuler 1 f = C ((N : ℂ) / 2) * f := by
      rw [hdiff, ← two_mul] at hsum
      refine mul_left_cancel₀ (two_ne_zero' (MvPolynomial (Fin 2 × n) ℂ)) ?_
      rw [hsum, ← mul_assoc, ← map_ofNat C, ← map_mul]
      congr 2
      ring
    have hcap := sum_pairMinor_mul_cayley hE
    rw [h1, ← smul_eq_C_mul, Derivation.map_smul, hdiff, h1, smul_eq_C_mul, smul_eq_C_mul,
      ← mul_assoc, ← map_mul C, ← map_ofNat C, ← add_mul, ← mul_assoc, ← map_add, ← map_mul] at hcap
    have hc : (2 : ℂ) * ((N : ℂ) / 2 * ((N : ℂ) / 2) + (N : ℂ) / 2) ≠ 0 := by
      rw [show (2 : ℂ) * ((N : ℂ) / 2 * ((N : ℂ) / 2) + (N : ℂ) / 2) =
        (((N * (N + 2) : ℕ) : ℂ)) / 2 by push_cast; ring]
      exact div_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_ne_zero hN.ne' (by omega))) two_ne_zero
    rw [← one_mul f, ← map_one C, ← inv_mul_cancel₀ hc, map_mul, mul_assoc, ← hcap]
    refine mul_mem (Subalgebra.algebraMap_mem _ _)
      (sum_mem fun i _ ↦ sum_mem fun j _ ↦ mul_mem (Algebra.subset_adjoin ⟨(i, j), rfl⟩) ?_)
    refine ih (N - 2) (by omega) _ ?_ ?_ ?_
    · have h := fun i j : n ↦ (hhom.pderiv (i := ((1 : Fin 2), j))).pderiv (i := ((0 : Fin 2), i))
      rw [show N - 1 - 1 = N - 2 by omega] at h
      exact (h i j).sub (h j i)
    · rw [raising_cayley, hE]
      simp [cayley]
    · rw [lowering_cayley, hF]
      simp [cayley]

/-- A derivation by linear forms commutes with taking homogeneous components. -/
theorem mkDerivation_homogeneousComponent {σ : Type*} [Fintype σ] {w : σ → MvPolynomial σ ℂ}
    (hw : ∀ v, (w v).IsHomogeneous 1) {f : MvPolynomial σ ℂ} (hf : mkDerivation ℂ w f = 0)
    (N : ℕ) : mkDerivation ℂ w (homogeneousComponent N f) = 0 := by
  obtain rfl | hN := Nat.eq_zero_or_pos N
  · rw [homogeneousComponent_zero, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
  have hdeg : ∀ M (g : MvPolynomial σ ℂ), g.IsHomogeneous M → 0 < M →
      (mkDerivation ℂ w g).IsHomogeneous M := fun M g hg hM ↦ by
    rw [mkDerivation_apply_eq_sum]
    refine IsHomogeneous.sum _ _ _ fun v _ ↦ ?_
    have := (hw v).mul (hg.pderiv (i := v))
    rwa [Nat.add_sub_cancel' hM] at this
  have hcomp : ∀ M, homogeneousComponent N (mkDerivation ℂ w (homogeneousComponent M f)) =
      if M = N then mkDerivation ℂ w (homogeneousComponent M f) else 0 := fun M ↦ by
    obtain rfl | hM := Nat.eq_zero_or_pos M
    · simp [homogeneousComponent_zero, ← MvPolynomial.algebraMap_eq]
    · rw [homogeneousComponent_of_mem (hdeg M _ (homogeneousComponent_isHomogeneous M f) hM)]
      simp only [eq_comm]
  by_cases hNf : N ∈ Finset.range (f.totalDegree + 1)
  · have h := congrArg (homogeneousComponent N) hf
    rw [map_zero] at h
    conv_lhs at h => rw [← sum_homogeneousComponent f, map_sum, map_sum]
    simpa [hcomp, Finset.sum_ite_eq', hNf] using h
  · rw [homogeneousComponent_eq_zero, map_zero]
    simpa [Nat.lt_succ_iff] using hNf

/-- A polynomial killed by the root derivations is a polynomial in the minors. -/
theorem mem_adjoin_of_raising_eq_zero {f : MvPolynomial (Fin 2 × n) ℂ} (hE : raising f = 0)
    (hF : lowering f = 0) :
    f ∈ Algebra.adjoin ℂ (Set.range fun p : n × n ↦ pairMinor p.1 p.2) := by
  rw [← sum_homogeneousComponent f]
  refine sum_mem fun N _ ↦ mem_adjoin_of_isHomogeneous N _ (homogeneousComponent_isHomogeneous N f)
    ?_ ?_
  · refine mkDerivation_homogeneousComponent (fun v ↦ ?_) hE N
    split
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  · refine mkDerivation_homogeneousComponent (fun v ↦ ?_) hF N
    split
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _

/-- **The first fundamental theorem for `SL₂`.** A polynomial in vectors of `ℂ²` fixed by the
matrices of determinant one is a polynomial in their minors. -/
theorem mem_adjoin_pairMinor {f : MvPolynomial (Fin 2 × n) ℂ}
    (hf : ∀ g : Matrix (Fin 2) (Fin 2) ℂ, g.det = 1 → substitute g f = f) :
    f ∈ Algebra.adjoin ℂ (Set.range fun p : n × n ↦ pairMinor p.1 p.2) :=
  (raising_eq_zero_and_lowering_eq_zero hf).elim mem_adjoin_of_raising_eq_zero

end GarsideBaxter.MooreTachikawa
