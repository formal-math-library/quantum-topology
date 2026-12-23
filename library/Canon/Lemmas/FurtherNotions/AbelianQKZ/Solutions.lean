/-
The abelian qKZ equations for any choice of the R-matrices.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Coefficients

/-!
# Solutions of the abelian qKZ equations

The commutative R-matrices of two modules over the Yangian agree outside a discrete set, so the
abelian qKZ equations may be written with any of them.

## Main results

* `FurtherNotions.isAbelianQKZSolution_iff`: the solutions of the equations, for given R-matrices.
-/

open MeasureTheory QuantumGroup TensorProduct

namespace FurtherNotions

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ} {n : ℕ}
  {V : Fin n → Type v} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
  [∀ k, Module (Yangian C ħ) (V k)] [∀ k, IsScalarTower ℂ (Yangian C ħ) (V k)]
  {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {ε : Bool}

/-- **The solutions of the abelian qKZ equations** are the meromorphic functions `F` with
`F(s + e_i) = A_i(s) F(s)`, whichever commutative R-matrices of the modules the coefficients `A_i`
are formed with. -/
theorem isAbelianQKZSolution_iff {R : ∀ i j, ℂ → Module.End ℂ (V i ⊗[ℂ] V j)}
    (hR : ∀ i j, i < j → Yangian.IsCommutativeRMatrix C ħ l c ε (R i j))
    {F : (Fin n → ℂ) → Module.End ℂ (⨂[ℂ] k, V k)} :
    IsAbelianQKZSolution C ħ l c ε F ↔ (∀ k, Module.Finite ℂ (V k)) ∧
      (∀ (φ : Module.Dual ℂ (⨂[ℂ] k, V k)) (t : ⨂[ℂ] k, V k),
        Manifold.IsMeromorphic (Fin n → ℂ) fun s => φ (F s t)) ∧
      ∀ i, ∀ᵐ s, F (s + Pi.single i 1) = qkzCoeff R i s * F s := by
  refine ⟨fun ⟨hV, hF, R', hR', h⟩ => ⟨hV, hF, fun i => ?_⟩, fun ⟨hV, hF, h⟩ => ⟨hV, hF, R, hR, h⟩⟩
  filter_upwards [h i, AbelianQKZ.ae_qkzCoeff_eq hR hR' i] with s hs he
  rw [hs, he]

end FurtherNotions
