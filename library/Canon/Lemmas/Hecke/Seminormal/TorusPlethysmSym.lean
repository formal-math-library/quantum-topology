/-
The integers of the cabled torus braid in the ring of symmetric functions.
-/
import Canon.Lemmas.Hecke.Seminormal.RowValue
import Canon.Lemmas.Hecke.Seminormal.TorusPlethysm
import Canon.Lemmas.SymmetricFunction.CompleteFunctions

/-!
# The cabled torus braid and the plethysm of Schur functions

At `t = 1` the row values of the power sums are the complete functions, both satisfying Newton's
recursion.  So the integers of `HeckeAlgebraB.ContentRep.exists_torusPlethysm` are coefficients
of the image of `s_λ` under an endomorphism that sends every power sum `p_r` to `p_((k + 1) r)` in
the Schur functions of the diagrams with `(k + 1)|λ|` cells.

* `HeckeAlgebraB.ContentRep.exists_torusPlethysm_schur`: this statement.
-/

namespace HeckeAlgebraB

namespace ContentRep

open YoungDiagram Braid JacobiTrudi SymmetricFunction

/-- Over a field of characteristic zero Newton's recursion determines the row values. -/
theorem rowValue_cycleTraceFamily_eq_of_newton {K S : Type*} [Field K] [CharZero K] [CommRing S]
    [IsDomain S] [CharZero S] [Algebra K S] (p g : ℕ → S) (h0 : g 0 = 1)
    (h : ∀ n, ((n + 1 : ℕ) : S) * g (n + 1) =
      ∑ j ∈ Finset.range (n + 1), p (j + 1) * g (n - j)) :
    rowValue (cycleTraceFamily (K := K) p) admissible_one = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [h0, (isTraceFamily_cycleTraceFamily p).rowValue_zero]
    | succ n =>
      refine mul_left_cancel₀ (Nat.cast_ne_zero.2 n.succ_ne_zero) ?_
      rw [succ_mul_rowValue_cycleTraceFamily, h]
      exact Finset.sum_congr rfl fun j _ => by rw [ih (n - j) (by omega)]

/-- **The plethysm of a Schur function.**  One family of integers gives the block traces of the
cabled torus braid at all admissible parameters and the coefficients of `ψ s_λ` in the Schur
functions, for every endomorphism `ψ` with `ψ p_r = p_((k + 1) r)`, the power sums `P r = p_r`
given by Newton's recursion. -/
theorem exists_torusPlethysm_schur [DecidableEq YoungDiagram] {N k b : ℕ}
    (hN : N = (k + 1) * (b + 1)) (U : Std (b + 1)) (n : ℤ)
    (hn : IsCoprime ((k + 1 : ℕ) : ℤ) n) :
    ∃ r : YoungDiagram → ℤ,
      (∀ (ν : YoungDiagram) {R : Type} [CommRing R] {t : Rˣ} (ht : Admissible t) {u : Rˣ},
        u ^ (k + 1) = t → Matrix.blockTrace (seminormalRep ht N
            (braidHom ((t : R) - 1) (t : R) N
                (ArtinFamily.blockProd (BraidGroup.σNat N) (k * (b + 1)) (b + 1) ^ n) *
              bundleProd ((t : R) - 1) (t : R) N (matUnit ht U U) 0 (k + 1))) Std.shape ν =
          zp u (n * ((N.choose 2 : ℤ) + contentSum ν -
            ((k + 1 : ℕ) : ℤ) * (((b + 1).choose 2 : ℤ) + contentSum U.shape))) * r ν) ∧
      ∀ (P : ℕ → MvPolynomial ℕ ℤ)
        (_ : ∀ j : ℕ, ((j + 1 : ℕ) : MvPolynomial ℕ ℤ) * complete ℤ (j + 1 : ℕ) =
          ∑ i ∈ Finset.range (j + 1), P (i + 1) * complete ℤ (j - i : ℕ))
        (ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ)
        (_ : ∀ j, ψ (P (j + 1)) = P ((k + 1) * (j + 1))),
        ψ (schur ℤ U.shape) =
          ∑ ν ∈ (Finset.univ : Finset (Std N)).image Std.shape, r ν • schur ℤ ν := by
  obtain ⟨r, h1, h2⟩ := exists_torusPlethysm hN U n hn
  refine ⟨r, h1, fun P hP ψ hψ => ?_⟩
  let φ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hinj : Function.Injective φ := MvPolynomial.map_injective _ Int.cast_injective
  have hc0 : complete ℤ ((0 : ℕ) : ℤ) = 1 := by simp [complete]
  have hcX : ∀ j : ℕ, complete ℤ ((j + 1 : ℕ) : ℤ) = MvPolynomial.X j := fun j => by
    rw [complete, if_neg (by omega), if_neg (by omega)]
    congr 1
  have hh : rowValue (cycleTraceFamily (K := ℚ) fun j => φ (P j)) admissible_one =
      fun j : ℕ => φ (complete ℤ j) :=
    rowValue_cycleTraceFamily_eq_of_newton _ _ (by rw [hc0, map_one]) fun j => by
      have h := congrArg φ (hP j)
      simpa only [map_mul, map_natCast, map_sum] using h
  have hh' : rowValue (cycleTraceFamily (K := ℚ) fun j => φ (P ((k + 1) * j))) admissible_one =
      fun j : ℕ => φ (ψ (complete ℤ j)) :=
    rowValue_cycleTraceFamily_eq_of_newton _ _ (by rw [hc0, map_one, map_one]) fun j => by
      have h := congrArg (φ.comp ψ) (hP j)
      simp only [map_mul, map_natCast, map_sum, RingHom.comp_apply, hψ] at h
      exact h
  have h := h2 fun j => φ (P j)
  rw [hh, hh'] at h
  apply hinj
  rw [map_sum, show φ (ψ (schur ℤ U.shape)) = (φ.comp ψ) (schur ℤ U.shape) from rfl,
    map_schur (φ.comp ψ) (h := fun j : ℕ => φ (ψ (complete ℤ j))) (by rw [hc0, map_one, map_one])
      (fun j => by rw [hcX]; rfl) U.shape le_rfl]
  refine h.symm.trans (Finset.sum_congr rfl fun ν _ => ?_)
  rw [map_zsmul, zsmul_eq_mul, map_schur φ (h := fun j : ℕ => φ (complete ℤ j))
    (by rw [hc0, map_one]) (fun j => by rw [hcX]) ν le_rfl]
  rfl

end ContentRep

end HeckeAlgebraB
