import Canon.Lemmas.FurtherNotions.Agreement.RankOneModules
import Canon.Lemmas.FurtherNotions.Agreement.WeightProjections
import Canon.Lemmas.FurtherNotions.RMatrixBraiding.SlTwo
import Canon.QuantumGroup.RootVector

/-!
# Values of the universal R-matrix in rank one

Let `C` be a Cartan datum with one index, `d` its symmetrizer, and let `V` and `W` be modules of
finite dimension of the quantum group at `q = s ^ 2` that are the direct sums of their weight
spaces, where `s` is not a root of unity. The universal R-matrix is the operator
`R₀ ∑ c n E ^ n ⊗ F ^ n` for certain coefficients `c n`. This file evaluates the operator on the
tensors of weight vectors, for any coefficients.

## Main results

* `FurtherNotions.rankOne_prod_ofFn`: the product over the letters of the word of one letter.
* `FurtherNotions.cartanPart_mul_finsum_tmul`, `FurtherNotions.rankOne_productFormula_tmul`: the values on
  tensors of weight vectors.
* `FurtherNotions.RankOne.comm_productFormula_tmul`: a value on the two-dimensional module.
-/

open scoped TensorProduct

namespace FurtherNotions

open QuantumGroup RMatrixBraiding

variable {k : Type*} [Field k]

section

variable {C : CartanDatum Unit} {s : kˣ} {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]
  [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) W]

/-- The value of `R₀ ∑ c n E ^ n ⊗ F ^ n` on the tensor of vectors of weights `x` and `y`, the first
of which is killed by `E ^ N`. -/
theorem cartanPart_mul_finsum_tmul [FiniteDimensional k V] (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1)
    (hV : DirectSum.IsInternal (vectors C s V)) (hW : DirectSum.IsInternal (vectors C s W))
    (c : ℕ → k) {x y : ℤ} {v : V} {w : W} {N : ℕ} (hv : v ∈ vectors C s V fun _ => x)
    (hw : w ∈ vectors C s W fun _ => y)
    (hN : Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ N • v = 0) :
    (cartanPart hV hW * ∑ᶠ n : ℕ, c n • TensorProduct.map
        (Algebra.lsmul k k V (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ n))
        (Algebra.lsmul k k W (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () ^ n)))
        (v ⊗ₜ[k] w) =
      ∑ n ∈ Finset.range N, (c n * ((s ^ (C.d () * ((x + 2 * n) * (y - 2 * n))) : kˣ) : k)) •
        (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • v) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • w) := by
  have hE : ∀ v' : V, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^
      Module.finrank k V • v' = 0 :=
    E_pow_finrank_smul (index_pow_ne_one (index_unit_ne_zero C) hs) ()
  rw [Module.End.mul_apply, finsum_smul_map_lsmul_tmul _ _ hE, map_sum]
  have h : ∀ n : ℕ, cartanPart hV hW (c n •
        (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • v) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • w)) =
      (c n * ((s ^ (C.d () * ((x + 2 * n) * (y - 2 * n))) : kˣ) : k)) •
        (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • v) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • w) := fun n => by
    have h2 : C.scaledWeightForm ((fun _ => x) + (n : ℤ) • C.simpleRoot ())
        ((fun _ => y) - (n : ℤ) • C.simpleRoot ()) = C.d () * ((x + 2 * n) * (y - 2 * n)) := by
      rw [scaledWeightForm_unit]
      simp [CartanDatum.simpleRoot, C.cartan_diag, mul_comm]
    rw [map_smul, cartanPart_tmul hV hW (E_pow_smul_mem_vectors hv () n)
      (F_pow_smul_mem_vectors hw () n), h2, smul_smul]
  have h0 : ∀ {L n : ℕ}, Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ L • v = 0 →
      L ≤ n → (c n * ((s ^ (C.d () * ((x + 2 * n) * (y - 2 * n))) : kˣ) : k)) •
        (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • v) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • w) = 0 := fun hL hn => by
    rw [E_pow_smul_eq_zero_of_le () hL hn, TensorProduct.zero_tmul, smul_zero]
  rw [Finset.sum_congr rfl fun n _ => h n]
  rcases le_total (Module.finrank k V) N with hMN | hNM
  · exact (Finset.eventually_constant_sum (fun n hn => h0 (hE v) hn) hMN).symm
  · exact Finset.eventually_constant_sum (fun n hn => h0 hN hn) hNM

/-- The product over the letters of the word of one letter, for any coefficients `c v n`. -/
theorem rankOne_prod_ofFn (c : kˣ → ℕ → k) :
    (List.ofFn fun r : Fin [()].length =>
        ∑ᶠ n : ℕ, c ((s ^ C.index) ^ C.d ([()].get r)) n • TensorProduct.map
          (Algebra.lsmul k k V (Uq.posRootVector k (s ^ C.index) C [()] r ^ n))
          (Algebra.lsmul k k W (Uq.negRootVector k (s ^ C.index) C [()] r ^ n))).prod =
      ∑ᶠ n : ℕ, c ((s ^ 2) ^ C.d ()) n • TensorProduct.map
        (Algebra.lsmul k k V (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ n))
        (Algebra.lsmul k k W (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () ^ n)) := by
  have h : (s ^ C.index : kˣ) = s ^ 2 := by
    rw [index_unit]
    rfl
  have hE : Uq.posRootVector k (s ^ C.index) C [()] 0 =
      Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () := by
    simp [Uq.posRootVector, rootVectorE]
  have hF : Uq.negRootVector k (s ^ C.index) C [()] 0 =
      Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () := by
    simp [Uq.negRootVector, rootVectorF]
  refine (mul_one _).trans (finsum_congr fun n => ?_)
  rw [← hE, ← hF, ← h]
  rfl

/-- The value of the product formula of the universal R-matrix along the word of one letter, for any
coefficients `c v n`. -/
theorem rankOne_productFormula_tmul [FiniteDimensional k V] [FiniteDimensional k W]
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) (hV : DirectSum.IsInternal (vectors C s V))
    (hW : DirectSum.IsInternal (vectors C s W)) {P : (Unit → ℤ) → Module.End k V}
    {Q : (Unit → ℤ) → Module.End k W}
    (hP : ∀ x, P x = (vectors C s V x).projection _ (isCompl_vectors hV x))
    (hQ : ∀ y, Q y = (vectors C s W y).projection _ (isCompl_vectors hW y)) (c : kˣ → ℕ → k)
    {x y : ℤ} {v : V} {w : W} {N : ℕ} (hv : v ∈ vectors C s V fun _ => x)
    (hw : w ∈ vectors C s W fun _ => y)
    (hN : Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ N • v = 0) :
    ((∑ᶠ p : (Unit → ℤ) × (Unit → ℤ), ((s ^ C.scaledWeightForm p.1 p.2 : kˣ) : k) •
          TensorProduct.map (P p.1) (Q p.2)) *
        (List.ofFn fun r : Fin [()].length =>
          ∑ᶠ n : ℕ, c ((s ^ C.index) ^ C.d ([()].get r)) n • TensorProduct.map
            (Algebra.lsmul k k V (Uq.posRootVector k (s ^ C.index) C [()] r ^ n))
            (Algebra.lsmul k k W (Uq.negRootVector k (s ^ C.index) C [()] r ^ n))).prod)
        (v ⊗ₜ[k] w) =
      ∑ n ∈ Finset.range N,
        (c ((s ^ 2) ^ C.d ()) n * ((s ^ (C.d () * ((x + 2 * n) * (y - 2 * n))) : kˣ) : k)) •
        (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • v) ⊗ₜ[k]
          (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) () ^ n • w) := by
  rw [finsum_smul_map_eq_cartanPart hV hP hW hQ, rankOne_prod_ofFn,
    cartanPart_mul_finsum_tmul hs hV hW (c ((s ^ 2) ^ C.d ())) hv hw hN]

end

namespace RankOne

/-- The value on `e₁ ⊗ e₀`, for the two-dimensional module, of the flip after the product formula.
-/
theorem comm_productFormula_tmul (C : CartanDatum Unit) (s : kˣ)
    (hs : ∀ n : ℕ, n ≠ 0 → s ^ n ≠ 1) {P : (Unit → ℤ) → Module.End k (V C s hs)}
    (hP : ∀ x, P x = (vectors C s _ x).projection _ (isCompl_vectors (isInternal C s hs) x))
    (c : kˣ → ℕ → k) :
    TensorProduct.comm k _ _ (((∑ᶠ p : (Unit → ℤ) × (Unit → ℤ),
            ((s ^ C.scaledWeightForm p.1 p.2 : kˣ) : k) • TensorProduct.map (P p.1) (P p.2)) *
          (List.ofFn fun r : Fin [()].length =>
            ∑ᶠ n : ℕ, c ((s ^ C.index) ^ C.d ([()].get r)) n • TensorProduct.map
              (Algebra.lsmul k k (V C s hs) (Uq.posRootVector k (s ^ C.index) C [()] r ^ n))
              (Algebra.lsmul k k (V C s hs) (Uq.negRootVector k (s ^ C.index) C [()] r ^ n))).prod)
        (e C s hs 1 ⊗ₜ[k] e C s hs 0)) =
      ((s : k) ^ C.d ())⁻¹ • (c ((s ^ 2) ^ C.d ()) 0 • e C s hs 0 ⊗ₜ[k] e C s hs 1 +
        c ((s ^ 2) ^ C.d ()) 1 • e C s hs 1 ⊗ₜ[k] e C s hs 0) := by
  have : FiniteDimensional k (V C s hs) := .of_basis (basis C s hs)
  rw [rankOne_productFormula_tmul hs (isInternal C s hs) (isInternal C s hs) hP hP c
    (e_one_mem C s hs) (e_zero_mem C s hs) (N := 2)
    (by rw [pow_two, mul_smul, E_smul_e_one, E_smul_e_zero])]
  simp [Finset.sum_range_succ, F_smul_e_zero, E_smul_e_one, smul_smul, mul_comm]

end RankOne

end FurtherNotions
