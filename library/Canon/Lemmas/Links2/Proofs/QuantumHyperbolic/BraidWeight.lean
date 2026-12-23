import Canon.Lemmas.Links2.Proofs.QuantumHyperbolic.Dilogarithm
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Basic

/-!
# The weights of the tetrahedra of a closed braid

The proof that Kashaev's invariant is a quantum hyperbolic state sum decomposes the complement of a
closed braid into tetrahedra, and gives each of them the weight
`QuantumHyperbolic.BraidComplex.weight` once its vertices have real parameters.  For odd `N` this
weight is the official symmetrised quantum dilogarithm of a charged tetrahedron exactly if the
parameters of the four vertices are different, namely of the tetrahedron with these points of the
real line as its vertices.

## Main statements

* `Published2.Links.QuantumHyperbolic.exists_weight_eq_symDilog`
* `Published2.Links.QuantumHyperbolic.injective_of_roots`
-/

open QuantumHyperbolic SpineCalculus.Dilogarithm

namespace Published2.Links.QuantumHyperbolic

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (a : ℕ → ℝ) (t : BraidComplex.Tet w)

/-- The parameter of the `i`-th vertex of a tetrahedron of a closed braid. -/
def vertex (i : Fin 4) : ℝ := a (BraidComplex.code w t i)

/-- The numerators of the moduli of the tetrahedron with the parameters as its vertices. -/
def numerators : Fin 3 → ℝ :=
  let x := vertex w a t
  ![(x 1 - x 0) * (x 3 - x 2), (x 2 - x 1) * (x 3 - x 0), -((x 2 - x 0) * (x 3 - x 1))]

/-- The charges of the edges at a face of a tetrahedron of a closed braid have sum one. -/
theorem charge_sum :
    BraidComplex.charge w t 0 + BraidComplex.charge w t 1 + BraidComplex.charge w t 2 = 1 := by
  rcases t with k | ⟨e, s⟩
  · simp only [BraidComplex.charge, Matrix.cons_val]
    ring
  · cases h : BraidComplex.reversed w e <;>
      simp only [BraidComplex.charge, h, cond_true, cond_false, Matrix.cons_val] <;> ring

variable {N : ℕ} (hN : Odd N)
include hN

/-- The roots that the proof chooses are roots of these numerators. -/
theorem roots_pow (j : Fin 3) : BraidComplex.roots w N a t j ^ N = numerators w a t j := by
  fin_cases j <;>
    simp [BraidComplex.roots, numerators, vertex, mul_pow, edgeRoot_pow hN, hN.neg_pow]

omit hN in
/-- The roots that the proof chooses are real numbers. -/
theorem _root_.Supplements.exists_roots_eq_ofReal :
    ∃ x : Fin 3 → ℝ, ∀ j, BraidComplex.roots w N a t j = x j := by
  have h (b : ℝ) : ∃ y : ℝ, edgeRoot N b = y := by
    have hb : ((b : ℂ) ^ 2) ^ ((1 : ℂ) / (2 * N)) = ((b ^ 2) ^ ((1 : ℝ) / (2 * N)) : ℝ) := by
      rw [Complex.ofReal_cpow (sq_nonneg b)]
      push_cast
      rfl
    rw [edgeRoot, hb]
    split_ifs
    exacts [⟨_, rfl⟩, ⟨-_, (Complex.ofReal_neg _).symm⟩]
  choose y hy using h
  refine ⟨fun j => BraidComplex.roots w N a t j |>.re, fun j => ?_⟩
  fin_cases j <;> simp [BraidComplex.roots, hy, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
    -Complex.ofReal_sub]

variable [NeZero N]

/-- If the parameters of the four vertices are different, the weight of a tetrahedron is the
official entry of the symmetrised quantum dilogarithm of the charged tetrahedron with these points
as its vertices, for the states of the faces opposite to the vertices `3, 1, 2, 0`. -/
theorem exists_weight_eq_symDilog (ha : Function.Injective (vertex w a t)) :
    ∃ (D : ChargedTetrahedron) (r : D.Roots N),
      (∀ j, D.modulus j = -(numerators w a t (j + 1) : ℂ) / numerators w a t (j + 2)) ∧
      (D.index = 1 ↔ BraidComplex.isPos w t = true) ∧
      (∀ j, D.edgeCharge j = BraidComplex.charge w t j) ∧ r.root = BraidComplex.roots w N a t ∧
      ∀ σ : BraidComplex.Face w → ZMod N, BraidComplex.weight w N a σ t =
        symDilog N D r (σ (BraidComplex.face w t 3)) (σ (BraidComplex.face w t 1))
          (σ (BraidComplex.face w t 2)) (σ (BraidComplex.face w t 0)) := by
  have hd (i j : Fin 4) (h : i ≠ j) : vertex w a t i - vertex w a t j ≠ 0 :=
    sub_ne_zero.2 (ha.ne h)
  have h0 (j : Fin 3) : BraidComplex.roots w N a t j ≠ 0 := fun h => by
    have := roots_pow w a t hN j
    rw [h, zero_pow (NeZero.ne N), eq_comm, Complex.ofReal_eq_zero] at this
    fin_cases j <;> simp [numerators, hd] at this
  have hs : BraidComplex.roots w N a t 0 ^ N + BraidComplex.roots w N a t 1 ^ N +
      BraidComplex.roots w N a t 2 ^ N = 0 := by
    simp only [roots_pow w a t hN, numerators]
    simp
    ring
  obtain ⟨x, hx⟩ := Supplements.exists_roots_eq_ofReal (N := N) w a t
  have hinj (i j) (h : BraidComplex.roots w N a t i ^ N = BraidComplex.roots w N a t j ^ N) :
      BraidComplex.roots w N a t i = BraidComplex.roots w N a t j := by
    rw [hx, hx] at h ⊢
    exact congrArg _ (hN.strictMono_pow.injective (by exact_mod_cast h))
  obtain ⟨D, r, hr, hD, hc₀, hc₁, h⟩ := exists_symDilog_eq (BraidComplex.isPos w t = true) _ h0 hs
    hinj (BraidComplex.charge w t 0) (BraidComplex.charge w t 1)
  have hp (j : Fin 3) : r.numerator j = numerators w a t j := by
    rw [← roots_pow w a t hN, ← hr]
    exact (r.determination_pow _).symm
  refine ⟨D, r, fun j => ?_, hD, fun j => ?_, hr, fun σ => h _ _ _ _⟩
  · rw [r.modulus_eq, hp, hp]
  · have hD : D.edgeCharge 0 + D.edgeCharge 1 + D.edgeCharge 2 = 1 := D.charge_sum
    have ht := charge_sum w t
    fin_cases j
    exacts [hc₀, hc₁, by change D.edgeCharge 2 = BraidComplex.charge w t 2; omega]

/-- Conversely the roots that the proof chooses are those of a charged tetrahedron only if the
parameters of the four vertices are different. -/
theorem injective_of_roots (D : ChargedTetrahedron) (r : D.Roots N)
    (hr : r.root = BraidComplex.roots w N a t) : Function.Injective (vertex w a t) := by
  have h (j : Fin 3) : numerators w a t j ≠ 0 := fun h => by
    have := roots_pow w a t hN j
    rw [← hr, h, Complex.ofReal_zero] at this
    exact pow_ne_zero N (one_mul (r.root j) ▸ r.turn_ne_zero 1 j) this
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [numerators] at h0 h1 h2
  simp [sub_eq_zero] at h0 h1 h2
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

end Published2.Links.QuantumHyperbolic
