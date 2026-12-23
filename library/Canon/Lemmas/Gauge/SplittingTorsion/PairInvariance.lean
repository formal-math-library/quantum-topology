/-
Invariance of the torsion of two representations that agree on a surface group.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.FourTermExpansion
import Canon.Lemmas.Gauge.SplittingTorsion.FoxAutomorphism
import Canon.Lemmas.Gauge.SplittingTorsion.Pair
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Changes of generators and conjugation

The torsion of two representations that agree on a surface group does not change when the free
generators are changed by automorphisms that keep the relator up to inversion and conjugation,
nor when the representations are conjugated by one matrix with determinant `±1`.

* `Gauge.SplittingTorsion.pairTorsion_changeGenerators`.
* `Gauge.SplittingTorsion.pairTorsion_conj`.
-/

open Matrix Kronecker

noncomputable section

namespace Gauge.SplittingTorsion

section Fox

variable {ι κ n R : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R]

/-- Conjugated representations have conjugated Fox derivatives. -/
theorem fox_mul_kronecker {ρ ρ' : FreeGroup ι →* Matrix n n R} {h : Matrix n n R}
    (hc : ∀ x, ρ' x * h = h * ρ x) (w : FreeGroup ι) :
    fox ρ' w * ((1 : Matrix ι ι R) ⊗ₖ h) = h * fox ρ w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i =>
    rw [fox_of, fox_of, generatorRow_mul]
    ext a ⟨j, b⟩
    rcases eq_or_ne j i with rfl | hj
    · simp [Matrix.mul_apply]
    · simp [Matrix.mul_apply, hj, hj.symm]
  | inv_of i ih =>
    rw [fox_inv, fox_inv, Matrix.neg_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hc,
      Matrix.mul_neg, Matrix.mul_assoc]
  | mul x y hx hy =>
    rw [fox_mul, fox_mul, Matrix.add_mul, hx, Matrix.mul_assoc, hy, ← Matrix.mul_assoc, hc,
      Matrix.mul_add, Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq n] in
theorem one_kronecker_mul_apply [Fintype κ] [DecidableEq κ] (h : Matrix n n R)
    {m : Type*} (A : Matrix (κ × n) m R) (p : κ × n) (q : m) :
    (((1 : Matrix κ κ R) ⊗ₖ h) * A) p q = (h * A.submatrix (Prod.mk p.1) id) p.2 q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply]

theorem foxJacobian_mul_kronecker [Fintype κ] [DecidableEq κ]
    {ρ ρ' : FreeGroup ι →* Matrix n n R} {h : Matrix n n R} (hc : ∀ x, ρ' x * h = h * ρ x)
    (w : κ → FreeGroup ι) :
    foxJacobian ρ' w * ((1 : Matrix ι ι R) ⊗ₖ h) =
      ((1 : Matrix κ κ R) ⊗ₖ h) * foxJacobian ρ w := by
  ext p q
  rw [one_kronecker_mul_apply]
  exact congrFun₂ (fox_mul_kronecker hc (w p.1)) p.2 q

theorem kronecker_mul_foxColumn {ρ ρ' : FreeGroup ι →* Matrix n n R} {h : Matrix n n R}
    (hc : ∀ x, ρ' x * h = h * ρ x) :
    foxColumn ρ' * h = ((1 : Matrix ι ι R) ⊗ₖ h) * foxColumn ρ := by
  ext p q
  rw [one_kronecker_mul_apply]
  have := congrFun₂ (show (ρ' (.of p.1) - 1) * h = h * (ρ (.of p.1) - 1) by
    rw [Matrix.sub_mul, hc, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]) p.2 q
  exact this

end Fox

variable {α β ι n : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ι]
  [DecidableEq ι] [Fintype n] [DecidableEq n]
  {R : FreeGroup ι} {wU : ι → FreeGroup α} {wV : ι → FreeGroup β}
  {u : FreeGroup α →* Matrix n n ℝ} {v : FreeGroup β →* Matrix n n ℝ}

/-- The maps of the complex of two representations that agree on the surface compose to zero. -/
theorem pairTorsion_complex (hRU : FreeGroup.lift wU R = 1) (hRV : FreeGroup.lift wV R = 1)
    (hagree : u.comp (FreeGroup.lift wU) = v.comp (FreeGroup.lift wV)) :
    fromCols (foxJacobian u wU) (-foxJacobian v wV) * fromRows (foxColumn u) (foxColumn v) = 0 ∧
      fox (u.comp (FreeGroup.lift wU)) R * fromCols (foxJacobian u wU) (-foxJacobian v wV) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [fromCols_mul_fromRows, Matrix.neg_mul, foxJacobian_mul_foxColumn,
      foxJacobian_mul_foxColumn, hagree, add_neg_cancel]
  · rw [mul_fromCols, Matrix.mul_neg, ← fox_lift, hagree, ← fox_lift, hRU, hRV, fox_one, fox_one,
      neg_zero, fromCols_zero]

/-- The Fox Jacobian of an automorphism has a determinant of square `1`. -/
theorem det_foxJacobian_sq (φ : FreeGroup α ≃* FreeGroup α) (hu : ∀ x, (u x).det = 1) :
    (foxJacobian u fun i => φ (FreeGroup.of i)).det ^ 2 = 1 := by
  rw [← sq_abs, abs_det_foxJacobian_eq_one u (fun i => hu _)
    (v := fun i => φ.symm (FreeGroup.of i)) fun i => ?_, one_pow]
  rw [show FreeGroup.lift (fun i => φ (FreeGroup.of i)) = φ.toMonoidHom from
    FreeGroup.ext_hom _ _ fun i => by simp]
  simp

/-- **Changes of generators.**  Automorphisms of the three free groups, that of the surface
keeping the relator up to inversion and conjugation, keep the torsion. -/
theorem pairTorsion_changeGenerators (hu : ∀ x, (u x).det = 1) (hv : ∀ x, (v x).det = 1)
    (hRU : FreeGroup.lift wU R = 1) (hRV : FreeGroup.lift wV R = 1)
    (hagree : u.comp (FreeGroup.lift wU) = v.comp (FreeGroup.lift wV))
    (φ : FreeGroup α ≃* FreeGroup α) (ψ : FreeGroup β ≃* FreeGroup β)
    (s : FreeGroup ι ≃* FreeGroup ι) {c : FreeGroup ι}
    (hs : s R = c * R * c⁻¹ ∨ s R = c * R⁻¹ * c⁻¹) :
    pairTorsion R (fun j => φ.symm (FreeGroup.lift wU (s (FreeGroup.of j))))
        (fun j => ψ.symm (FreeGroup.lift wV (s (FreeGroup.of j))))
        (u.comp φ.toMonoidHom) (v.comp ψ.toMonoidHom) =
      pairTorsion R wU wV u v := by
  set ρS := u.comp (FreeGroup.lift wU) with hρS
  have key : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (w : ι → FreeGroup γ)
      (x : FreeGroup γ →* Matrix n n ℝ) (χ : FreeGroup γ ≃* FreeGroup γ),
      x.comp (FreeGroup.lift fun i => χ (FreeGroup.of i)) = x.comp χ.toMonoidHom ∧
      foxJacobian (x.comp χ.toMonoidHom) (fun j => χ.symm (FreeGroup.lift w (s (FreeGroup.of j)))) *
          foxJacobian x (fun i => χ (FreeGroup.of i)) =
        foxJacobian (x.comp (FreeGroup.lift w)) (fun j => s (FreeGroup.of j)) *
          foxJacobian x w ∧
      (x.comp χ.toMonoidHom).comp
          (FreeGroup.lift fun j => χ.symm (FreeGroup.lift w (s (FreeGroup.of j)))) =
        (x.comp (FreeGroup.lift w)).comp (FreeGroup.lift fun j => s (FreeGroup.of j)) := by
    intro γ _ _ w x χ
    have hl : FreeGroup.lift (fun i => χ (FreeGroup.of i)) = χ.toMonoidHom :=
      FreeGroup.ext_hom _ _ fun i => by simp
    refine ⟨by rw [hl], ?_, FreeGroup.ext_hom _ _ fun j => by simp⟩
    rw [← foxJacobian_comp, ← hl, ← foxJacobian_comp, hl]
    congr 1
    funext j
    simp
  obtain ⟨hu', hJu, hSu⟩ := key wU u φ
  obtain ⟨hv', hJv, -⟩ := key wV v ψ
  obtain ⟨h₁, h₂⟩ := pairTorsion_complex hRU hRV hagree
  have hdetS : ∀ x, (ρS x).det = 1 := fun x => hu _
  have hRS : ρS R = 1 := by rw [hρS, MonoidHom.comp_apply, hRU, _root_.map_one]
  obtain ⟨D, hD, hDeq⟩ : ∃ D : Matrix n n ℝ, D.det ^ 2 = 1 ∧
      fox ρS (s R) = D * fox ρS R := by
    rcases hs with h | h
    · exact ⟨ρS c, by rw [hdetS, one_pow], by rw [h, fox_conj ρS c hRS]⟩
    · refine ⟨-ρS c, ?_, ?_⟩
      · rw [det_neg, hdetS, mul_one, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      · have hi : ρS R⁻¹ = 1 := by
          calc ρS R⁻¹ = ρS R⁻¹ * ρS R := by rw [hRS, Matrix.mul_one]
            _ = 1 := by rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]
        rw [h, fox_conj ρS c hi, fox_inv, hi, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul]
  refine fourTermTorsion_mul (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (A := (1 : Matrix n n ℝ))
    (B := fromBlocks (foxJacobian u fun i => φ (FreeGroup.of i)) 0 0
      (foxJacobian v fun i => ψ (FreeGroup.of i)))
    (C := foxJacobian ρS fun j => s (FreeGroup.of j)) (D := D) (by simp) ?_ ?_ (by simpa using hD)
    h₁ h₂ ?_ ?_ ?_
  · simp only [Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id, det_fromBlocks_zero₂₁, mul_pow,
      det_foxJacobian_sq φ hu, det_foxJacobian_sq ψ hv, mul_one]
  · simpa using det_foxJacobian_sq s hdetS
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add, foxJacobian_mul_foxColumn, foxJacobian_mul_foxColumn, hu', hv']
  · rw [fromCols_mul_fromBlocks, mul_fromCols, Matrix.mul_zero, Matrix.mul_zero, add_zero,
      zero_add, Matrix.neg_mul, hJu, hJv, Matrix.mul_neg, ← hρS, ← hagree]
  · rw [hSu, ← hρS, ← fox_lift, show FreeGroup.lift (fun j => s (FreeGroup.of j)) = s.toMonoidHom
      from FreeGroup.ext_hom _ _ fun i => by simp]
    exact hDeq

/-- **Conjugation.**  One matrix with determinant `±1` intertwining both representations with
new ones keeps the torsion. -/
theorem pairTorsion_conj (hRU : FreeGroup.lift wU R = 1) (hRV : FreeGroup.lift wV R = 1)
    (hagree : u.comp (FreeGroup.lift wU) = v.comp (FreeGroup.lift wV))
    {u' : FreeGroup α →* Matrix n n ℝ} {v' : FreeGroup β →* Matrix n n ℝ} {h : Matrix n n ℝ}
    (hh : h.det ^ 2 = 1) (hu : ∀ x, u' x * h = h * u x) (hv : ∀ x, v' x * h = h * v x) :
    pairTorsion R wU wV u' v' = pairTorsion R wU wV u v := by
  obtain ⟨h₁, h₂⟩ := pairTorsion_complex hRU hRV hagree
  have hk : ∀ {γ : Type} [Fintype γ] [DecidableEq γ],
      ((1 : Matrix γ γ ℝ) ⊗ₖ h).det ^ 2 = 1 := fun {γ} _ _ => by
    rw [det_kronecker, det_one, one_pow, one_mul, ← pow_mul, mul_comm, pow_mul, hh, one_pow]
  refine fourTermTorsion_mul (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (A := h)
    (B := fromBlocks ((1 : Matrix α α ℝ) ⊗ₖ h) 0 0 ((1 : Matrix β β ℝ) ⊗ₖ h))
    (C := (1 : Matrix ι ι ℝ) ⊗ₖ h) (D := h) (by simpa using hh) ?_ (by simpa using hk)
    (by simpa using hh) h₁ h₂ ?_ ?_ ?_
  · simp only [Equiv.refl_symm, Equiv.coe_refl, submatrix_id_id, det_fromBlocks_zero₂₁, mul_pow,
      hk, mul_one]
  · rw [fromRows_mul, fromBlocks_mul_fromRows, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add, kronecker_mul_foxColumn hu, kronecker_mul_foxColumn hv]
  · rw [fromCols_mul_fromBlocks, mul_fromCols, Matrix.mul_zero, Matrix.mul_zero, add_zero,
      zero_add, Matrix.neg_mul, foxJacobian_mul_kronecker hu, foxJacobian_mul_kronecker hv,
      Matrix.mul_neg]
  · exact fox_mul_kronecker (fun x => hu (FreeGroup.lift wU x)) R

end Gauge.SplittingTorsion
