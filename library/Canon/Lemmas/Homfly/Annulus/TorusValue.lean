/-
Closures of torus braids with the pattern of a partition in the skein of the annulus.
-/
import Canon.Lemmas.Homfly.Annulus.SchurValues
import Canon.Lemmas.Homfly.TorusSatelliteValue

/-!
# Torus braids with a pattern in the skein of the annulus

Let `Q_ν` be the closure of the normalised element of Aiston and Morton of `ν`.  The closure of
the torus braid on `N = (k + 1) l` strands with `l n` twists times the normalised element of `λ`,
`l = |λ|`, is `∑ x ^ (n l (N - 1)) w ^ (n κ_ν) r_ν Q_ν`.

* `Homfly.Annulus.exists_closure_torusBraid_mul`: this formula.
-/

namespace Homfly.Annulus

open YoungDiagram HeckeAlgebraB.ContentRep

variable {K : Type} [Field K] [CharZero K] {x s : Kˣ} (v : Kˣ) {z : K}

/-- **Closures of torus braids with the pattern of a partition.**  The integers `r_ν` are the
coefficients of `ψ s_λ` in the Schur functions for every `ψ` with `ψ p_j = p_((k + 1) j)`. -/
theorem exists_closure_torusBraid_mul [DecidableEq YoungDiagram]
    (hs : Transcendental ℤ (s : K)) (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K)) {N k b : ℕ}
    (hN : N = (k + 1) * (b + 1)) (hlN : b + 1 ≤ N) {w : Kˣ} (hw : w ^ (k + 1) = s)
    (lam : YoungDiagram) (hlam : lam.cells.card = b + 1) (n : ℤ)
    (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n) :
    ∃ r : YoungDiagram → ℤ,
      (∀ (P : ℕ → MvPolynomial ℕ ℤ)
        (_ : ∀ j : ℕ, ((j + 1 : ℕ) : MvPolynomial ℕ ℤ) * SymmetricFunction.complete ℤ (j + 1 : ℕ) =
          ∑ i ∈ Finset.range (j + 1), P (i + 1) * SymmetricFunction.complete ℤ (j - i : ℕ))
        (ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ)
        (_ : ∀ j, ψ (P (j + 1)) = P ((k + 1) * (j + 1))),
        ψ (SymmetricFunction.schur ℤ lam) =
          ∑ ν ∈ (Finset.univ : Finset (Std N)).image Std.shape,
            r ν • SymmetricFunction.schur ℤ ν) ∧
      ∀ (α : K) (β : YoungDiagram → K),
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z (b + 1) (aistonMortonAt x s lam hlam) *
            braidSkeinClass ((x⁻¹ : Kˣ) : K) z (b + 1) (aistonMortonAt x s lam hlam) =
          α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z (b + 1) (aistonMortonAt x s lam hlam) →
        (∀ ν ∈ (Finset.univ : Finset (Std N)).image Std.shape,
          braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) *
              braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν) =
            β ν • braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν)) →
        closure x v z N (SkeinAlgebra.ofBraid _ z (Braid.torusBraid N ((b + 1 : ℕ) * n)) *
            SkeinAlgebra.castHom x z hlN
              (α⁻¹ • braidSkeinClass ((x⁻¹ : Kˣ) : K) z (b + 1) (aistonMortonAt x s lam hlam))) =
          ∑ ν ∈ (Finset.univ : Finset (Std N)).image Std.shape,
            (((x ^ (n * ((b + 1 : ℕ) * (N - 1 : ℕ))) * w ^ (n * (2 * contentSum ν)) : Kˣ) : K) *
              r ν) • ((β ν)⁻¹ • closure x v z _
                (braidSkeinClass ((x⁻¹ : Kˣ) : K) z ν.cells.card (aistonMortonSum x s ν))) := by
  obtain ⟨f, hmul, hf1, hX⟩ := exists_map_row v (x := x) hs hz
  obtain ⟨r, hpsi, hval⟩ := Homfly.exists_torusSatellite_value s hz mul_assoc' mul_comm' empty_mul
    (closure x v z) (closure_one_zero v) (closure_ofBraid_mul_comm v)
    (a := fun j => braidClosure x v z
      ((List.finRange (j + 1 - 1)).map (Braid.BraidGroup.σ (n := j + 1))).prod)
    (closure_cast_mul_cycle v) hs hmul hf1 hX hN hlN hw lam hlam n hn
  refine ⟨r, hpsi, fun α β hα hβ => (hval α hα).trans (Finset.sum_congr rfl fun ν hν => ?_)⟩
  rw [← map_jacobiTrudi v hs hz hmul hf1 hX ν (hβ ν hν) _ le_rfl]
  rfl

end Homfly.Annulus
