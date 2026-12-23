/-
The equivariance of the quantum Frobenius map determines it at a loop.
-/
import Canon.Lemmas.FurtherTheorems.QuiverCentre.BasisChange
import Canon.Lemmas.FurtherTheorems.QuiverCentre.Descent

/-!
# The last row of a loop determines the quantum Frobenius map

* `FurtherTheorems.QuiverCentre.IsEquivariantMatrix.eq_of_top`: a matrix on which every quantum change
  of basis acts by `ℓ`-th powers is determined by its last row.
-/

open Matrix

namespace FurtherTheorems.QuiverCentre

open QuantumGroup QuantumGroup.QuiverFrobenius

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {q : ℂˣ} {ℓ : ℕ}

/-- **An equivariant matrix is determined by its last row.** -/
theorem IsEquivariantMatrix.eq_of_top (hq : IsPrimitiveRoot (q : ℂ) ℓ) (hℓ : Odd ℓ) {v w : Q.I₀}
    {M M' : Matrix (Fin (d v)) (Fin (d w)) (QuantumQuiverAlgebra q Q d)}
    (hM : IsEquivariantMatrix ℓ M) (hM' : IsEquivariantMatrix ℓ M')
    (h : ∀ i, IsTop i → ∀ j, M i j = M' i j) : M = M' := by
  suffices H : ∀ n (i : Fin (d v)), (i : ℕ) + n + 1 = d v → M i = M' i from
    funext fun i => H (d v - 1 - i) i (by omega)
  intro n
  induction n with
  | zero => exact fun i hi => funext fun j => h i (fun i' => Fin.le_def.2 (by omega)) j
  | succ n ih =>
    intro a ha
    let b : Fin (d v) := ⟨a + 1, by omega⟩
    obtain ⟨B, _, _, f, g, T, T', hT, hfT, hg, hf, hinv, hTv⟩ :=
      exists_basisChange (d := d) hq hℓ (a := a) (b := b) rfl
    have hab : a ≠ b := fun h => by simpa [b] using congrArg Fin.val h
    have key : ∀ N : Matrix (Fin (d v)) (Fin (d w)) (QuantumQuiverAlgebra q Q d),
        IsEquivariantMatrix ℓ N → ∀ j,
          f (N b j) + f (N a j) = ((fun j => g (N b j)) ᵥ* (T w).map (· ^ ℓ)) j := fun N hN j => by
      have := congrArg (· * (T w).map (· ^ ℓ)) (hN hT hfT hg)
      simp only [Matrix.mul_assoc, hinv, Matrix.mul_one, hTv] at this
      have := congrFun (congrFun this b) j
      rw [shear_one, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
        Matrix.single_mul_apply_same, one_mul] at this
      exact this.symm
    funext j
    have := (key M hM j).trans ((congrArg (fun P => ((fun j => g (P j)) ᵥ* (T w).map (· ^ ℓ)) j)
      (ih b (by simp only [b]; omega))).trans (key M' hM' j).symm)
    rw [ih b (by simp only [b]; omega)] at this
    exact hf (add_left_cancel this)

end FurtherTheorems.QuiverCentre
