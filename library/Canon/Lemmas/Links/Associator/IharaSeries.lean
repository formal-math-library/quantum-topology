import Canon.Lemmas.Algebra.Lie.FreeElimination
import Canon.Lemmas.Jacobi.Wheeling.GraftModel
import Canon.Lemmas.Links.Associator.IharaBracket

/-!
# The Ihara bracket of Lie series

The commutator of the tangential derivations `(0, ψ)` and `(0, φ)` of the completed free Lie algebra
on two letters, for Lie series `ψ` and `φ`, is `(0, χ)` for a Lie series `χ`, the Ihara bracket of
`ψ` and `φ`. If `ψ` and `φ` are solutions of the defining equations of the Grothendieck–Teichmüller
Lie algebra, then so is `χ`.

## Main statements

* `Published.Links.GrothendieckTeichmuller.exists_ihara_mem_grtSolutions`.
-/

open KV Published.Associator
open FreeAlgebra (gradedPart)
open GradedCompletion (component)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published.Links.GrothendieckTeichmuller

/-- The noncommutative polynomial of `D φ`, for the derivation `D` with `D x = 0` and
`D y = ⁅y, ψ⁆`, is the tangential derivation of the pair of polynomials `0`, `ψ` at `φ`. -/
theorem toFreeAlgebra_derivation {R : Type*} [CommRing R]
    {D : LieDerivation R (FreeLieAlgebra R (Fin 2)) (FreeLieAlgebra R (Fin 2))}
    {ψ : FreeLieAlgebra R (Fin 2)} (hx : D (FreeLieAlgebra.of R 0) = 0)
    (hy : D (FreeLieAlgebra.of R 1) = ⁅FreeLieAlgebra.of R (1 : Fin 2), ψ⁆)
    {b : Fin 2 → FreeAlgebra R (Fin 2)} (h0 : b 0 = 0)
    (h1 : b 1 = FreeLieAlgebra.toFreeAlgebra R (Fin 2) ψ) (φ : FreeLieAlgebra R (Fin 2)) :
    FreeLieAlgebra.toFreeAlgebra R (Fin 2) (D φ) =
      polyTupleDer b (FreeLieAlgebra.toFreeAlgebra R (Fin 2) φ) := by
  have h := eq_of_leibniz (FreeLieAlgebra.toFreeAlgebra R (Fin 2))
    (δ := (FreeLieAlgebra.toFreeAlgebra R (Fin 2) : _ →ₗ[R] _) ∘ₗ D.toLinearMap)
    (δ' := polyTupleDer b ∘ₗ (FreeLieAlgebra.toFreeAlgebra R (Fin 2) : _ →ₗ[R] _))
    (fun u v => ?_) (fun u v => ?_) fun i => ?_
  · exact LinearMap.congr_fun h φ
  · change FreeLieAlgebra.toFreeAlgebra R (Fin 2) (D ⁅u, v⁆) = _
    rw [D.apply_lie_eq_add, map_add, LieHom.map_lie, LieHom.map_lie, add_comm]
    rfl
  · change polyTupleDer b (FreeLieAlgebra.toFreeAlgebra R (Fin 2) ⁅u, v⁆) = _
    rw [FreeLieAlgebra.toFreeAlgebra_lie, map_sub, polyTupleDer_mul, polyTupleDer_mul, Ring.lie_def,
      Ring.lie_def]
    change _ = polyTupleDer b _ * _ - _ * polyTupleDer b _ + (_ * polyTupleDer b _ -
      polyTupleDer b _ * _)
    simp only [LieHom.coe_toLinearMap]
    abel
  · change FreeLieAlgebra.toFreeAlgebra R (Fin 2) (D _) =
      polyTupleDer b (FreeLieAlgebra.toFreeAlgebra R (Fin 2) _)
    rw [FreeLieAlgebra.toFreeAlgebra_of, polyTupleDer_ι]
    fin_cases i
    · simp [hx, h0]
    · simp [hy, h1, Ring.lie_def, FreeLieAlgebra.toFreeAlgebra_of]

variable {K : Type*} [Field K] [CharZero K]

/-- Let `u = (0, ψ)` and `v = (0, φ)` for Lie series `ψ` and `φ` that satisfy the defining equations
of the Grothendieck–Teichmüller Lie algebra. Then their Ihara bracket `u φ - v ψ + [ψ, φ]` satisfies
them. -/
theorem exists_ihara_mem_grtSolutions {u v : Fin 2 → Ass K (Fin 2)} (hu : u 0 = 0) (hv : v 0 = 0)
    {ψ φ : ℕ → FreeLieAlgebra K (Fin 2)} (hψ : ψ ∈ grtSolutions K) (hφ : φ ∈ grtSolutions K)
    (huψ : ∀ n, component (gradedPart K (Fin 2)) n (u 1) =
      FreeLieAlgebra.toFreeAlgebra K (Fin 2) (ψ n))
    (hvφ : ∀ n, component (gradedPart K (Fin 2)) n (v 1) =
      FreeLieAlgebra.toFreeAlgebra K (Fin 2) (φ n)) :
    ∃ χ ∈ grtSolutions K, ∀ n, component (gradedPart K (Fin 2)) n
      (tupleDer u (v 1) - tupleDer v (u 1) + (u 1 * v 1 - v 1 * u 1)) =
        FreeLieAlgebra.toFreeAlgebra K (Fin 2) (χ n) := by
  choose D hD using fun n => FreeLieAlgebra.exists_derivation (R := K) (Y := Fin 2)
    ![0, ⁅FreeLieAlgebra.of K (1 : Fin 2), ψ n⁆]
  choose E hE using fun n => FreeLieAlgebra.exists_derivation (R := K) (Y := Fin 2)
    ![0, ⁅FreeLieAlgebra.of K (1 : Fin 2), φ n⁆]
  refine ⟨fun n => ∑ p ∈ Finset.antidiagonal n,
    (D p.1 (φ p.2) - E p.2 (ψ p.1) + ⁅ψ p.1, φ p.2⁆), fun n => ?_, fun n => ?_⟩
  · refine Submodule.sum_mem _ fun p hp => ?_
    rw [← Finset.mem_antidiagonal.1 hp]
    exact ihara_mem_grtPart (hψ p.1) (hφ p.2) (hD p.1 0) (hD p.1 1) (hE p.2 0) (hE p.2 1)
  · have hDu (i : ℕ) := toFreeAlgebra_derivation (hD i 0) (hD i 1)
      (b := fun k => component (gradedPart K (Fin 2)) i (u k)) (by rw [hu, map_zero]) (huψ i)
    have hEv (i : ℕ) := toFreeAlgebra_derivation (hE i 0) (hE i 1)
      (b := fun k => component (gradedPart K (Fin 2)) i (v k)) (by rw [hv, map_zero]) (hvφ i)
    rw [map_add, map_sub, map_sub, component_tupleDer, component_tupleDer, Ass.component_mul,
      Ass.component_mul]
    simp only [huψ, hvφ, ← hDu, ← hEv]
    rw [← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ =>
        FreeLieAlgebra.toFreeAlgebra K (Fin 2) (E p.1 (ψ p.2))),
      ← Finset.Nat.sum_antidiagonal_swap (f := fun p : ℕ × ℕ =>
        FreeLieAlgebra.toFreeAlgebra K (Fin 2) (φ p.1) *
          FreeLieAlgebra.toFreeAlgebra K (Fin 2) (ψ p.2))]
    simp only [Prod.fst_swap, Prod.snd_swap, map_sum, map_add, map_sub,
      FreeLieAlgebra.toFreeAlgebra_lie, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end Published.Links.GrothendieckTeichmuller
