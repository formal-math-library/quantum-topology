/-
The torsion of a complex of four terms given by matrices.
-/
import Canon.Lemmas.Torsion.ExpansionMatrix
import Mathlib.Data.Real.Basic

/-!
# The torsion of a complex of four terms

Matrices `d₀`, `d₁` and `d₂` are the coboundaries of a complex of cochains of degrees zero to
three.  When it is a complex and is acyclic, its torsion in the normalisation of Ray and Singer
is the inverse of the absolute value of the torsion of the transposed chain complex.

* `Gauge.SplittingTorsion.FourTerm`, `Gauge.SplittingTorsion.fourTermDifferential`: the complex.
* `Gauge.SplittingTorsion.fourTermTorsion`: the torsion, zero if the complex is not acyclic.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

/-- The index sets of a complex of four terms, in each degree. -/
abbrev FourTerm (α β γ δ : Type) : ℕ → Type
  | 0 => α
  | 1 => β
  | 2 => γ
  | 3 => δ
  | _ + 4 => Empty

variable {α β γ δ : Type}

instance instFintypeFourTerm [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] :
    ∀ n, Fintype (FourTerm α β γ δ n)
  | 0 => inferInstanceAs (Fintype α)
  | 1 => inferInstanceAs (Fintype β)
  | 2 => inferInstanceAs (Fintype γ)
  | 3 => inferInstanceAs (Fintype δ)
  | _ + 4 => inferInstanceAs (Fintype Empty)

instance instDecidableEqFourTerm [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq δ] : ∀ n, DecidableEq (FourTerm α β γ δ n)
  | 0 => inferInstanceAs (DecidableEq α)
  | 1 => inferInstanceAs (DecidableEq β)
  | 2 => inferInstanceAs (DecidableEq γ)
  | 3 => inferInstanceAs (DecidableEq δ)
  | _ + 4 => inferInstanceAs (DecidableEq Empty)

/-- The boundaries of the transposed chain complex. -/
def fourTermDifferential (d₀ : Matrix β α ℝ) (d₁ : Matrix γ β ℝ) (d₂ : Matrix δ γ ℝ) :
    ∀ n, Matrix (FourTerm α β γ δ n) (FourTerm α β γ δ (n + 1)) ℝ
  | 0 => d₀ᵀ
  | 1 => d₁ᵀ
  | 2 => d₂ᵀ
  | _ + 3 => 0

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem fourTermDifferential_mul {d₀ : Matrix β α ℝ} {d₁ : Matrix γ β ℝ} {d₂ : Matrix δ γ ℝ}
    (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0) :
    ∀ n, fourTermDifferential d₀ d₁ d₂ n * fourTermDifferential d₀ d₁ d₂ (n + 1) = 0
  | 0 => by
    change d₀ᵀ * d₁ᵀ = 0
    rw [← transpose_mul, h₁, transpose_zero]
  | 1 => by
    change d₁ᵀ * d₂ᵀ = 0
    rw [← transpose_mul, h₂, transpose_zero]
  | 2 => Matrix.mul_zero _
  | _ + 3 => Matrix.mul_zero _

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

open Classical in
/-- The torsion of the complex with the coboundaries `d₀`, `d₁`, `d₂`; zero if they do not form
an acyclic complex. -/
def fourTermTorsion (d₀ : Matrix β α ℝ) (d₁ : Matrix γ β ℝ) (d₂ : Matrix δ γ ℝ) : ℝ :=
  if h : d₁ * d₀ = 0 ∧ d₂ * d₁ = 0 then
    if (Torsion.matrixComplex _ (fourTermDifferential_mul h.1 h.2)).Acyclic then
      |Torsion.acyclicTorsion (Torsion.matrixComplex _ (fourTermDifferential_mul h.1 h.2))
        (Torsion.matrixBasis _ (fourTermDifferential_mul h.1 h.2)
          fun n => Fintype.equivFin (FourTerm α β γ δ n))|⁻¹
    else 0
  else 0

/-- An acyclic complex has the torsion of its chain complex, in any order of the bases. -/
theorem fourTermTorsion_eq {d₀ : Matrix β α ℝ} {d₁ : Matrix γ β ℝ} {d₂ : Matrix δ γ ℝ}
    (h₁ : d₁ * d₀ = 0) (h₂ : d₂ * d₁ = 0)
    (hA : (Torsion.matrixComplex _ (fourTermDifferential_mul h₁ h₂)).Acyclic) {N : ℕ → ℕ}
    (e : ∀ n, FourTerm α β γ δ n ≃ Fin (N n)) :
    fourTermTorsion d₀ d₁ d₂ =
      |Torsion.acyclicTorsion (Torsion.matrixComplex _ (fourTermDifferential_mul h₁ h₂))
        (Torsion.matrixBasis _ (fourTermDifferential_mul h₁ h₂) e)|⁻¹ := by
  rw [fourTermTorsion, dif_pos ⟨h₁, h₂⟩, if_pos hA]
  refine congrArg Inv.inv ?_
  have hm : ∀ i, 3 < i → Fintype.card (FourTerm α β γ δ i) = 0 := fun i hi => by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 4 := ⟨i - 4, by omega⟩
    exact Fintype.card_eq_zero_iff.2 ⟨fun x : Empty => x.elim⟩
  rcases Torsion.acyclicTorsion_matrixComplex_reorder _ (fourTermDifferential_mul h₁ h₂)
      (fun n => Fintype.equivFin (FourTerm α β γ δ n)) e 3 hm with h | h <;> simp [h]

end Gauge.SplittingTorsion
