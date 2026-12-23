import Canon.Lemmas.OblomkovRozansky.FramedSpaces
import Canon.Lemmas.OblomkovRozansky.LinearVanishing
import Canon.OblomkovRozansky.ReducedSpace

/-!
# Coordinates of the reduced space

The regular functions of the reduced space are the polynomials in the entries of the matrices,
divided by powers of the determinant.  So the functions that vanish where some entries of `g` do are
known.

## Main definitions

* `FurtherTheory.lowerLocus A`: the points where the entries of `g` opposite to `A` vanish.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace MvPolynomial OblomkovRozansky

namespace FurtherTheory

variable {n : ℕ}

/-- The coordinates: the entries of `X`, of `g` and of `Y`. -/
abbrev ReducedIndex (n : ℕ) : Type :=
  (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n)

/-- The values of the coordinates at a point. -/
def reducedCoordinates (z : ReducedPoint n) : ReducedIndex n → ℂ :=
  Sum.elim (fun p => z.X p.1 p.2) (Sum.elim (fun p => z.g.val p.1 p.2) fun p => z.Y p.1 p.2)

/-- The determinant of `g`, as a polynomial. -/
def detPolynomial (n : ℕ) : MvPolynomial (ReducedIndex n) ℂ :=
  (Matrix.of fun i j => X (Sum.inr (Sum.inl (i, j)))).det

theorem eval_detPolynomial (x : ReducedIndex n → ℂ) :
    eval x (detPolynomial n) = (Matrix.of fun i j => x (Sum.inr (Sum.inl (i, j)))).det := by
  rw [detPolynomial, RingHom.map_det]
  congr 1
  ext i j
  simp

theorem eval_coordinates_detPolynomial (z : ReducedPoint n) :
    eval (reducedCoordinates z) (detPolynomial n) = z.g.val.det :=
  eval_detPolynomial _

theorem det_ne_zero (z : ReducedPoint n) : z.g.val.det ≠ 0 :=
  (Matrix.isUnits_det_units z.g).ne_zero

theorem eval_coordinates_mem (p : MvPolynomial (ReducedIndex n) ℂ) :
    (fun z => eval (reducedCoordinates z) p) ∈ reducedRing n := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p v hp =>
    simp only [map_mul, eval_X]
    refine mul_mem hp ?_
    rcases v with p | p | p
    · exact X_mem_reducedRing p.1 p.2
    · exact g_mem_reducedRing p.1 p.2
    · exact Y_mem_reducedRing p.1 p.2

/-- A regular function is a polynomial divided by a power of the determinant. -/
theorem exists_mul_det_pow {f : ReducedPoint n → ℂ} (hf : f ∈ reducedRing n) :
    ∃ (k : ℕ) (p : MvPolynomial (ReducedIndex n) ℂ),
      ∀ z, f z * z.g.val.det ^ k = eval (reducedCoordinates z) p := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | rfl) | ⟨p, rfl⟩
    · exact ⟨0, X (Sum.inl p), fun z => by simp [reducedCoordinates]⟩
    · exact ⟨0, X (Sum.inr (Sum.inl p)), fun z => by simp [reducedCoordinates]⟩
    · exact ⟨1, 1, fun z => by simp [inv_mul_cancel₀ (det_ne_zero z)]⟩
    · exact ⟨0, X (Sum.inr (Sum.inr p)), fun z => by simp [reducedCoordinates]⟩
  | algebraMap c => exact ⟨0, C c, fun z => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨k, p, hp⟩ := hf
    obtain ⟨l, q, hq⟩ := hg
    refine ⟨k + l, p * detPolynomial n ^ l + q * detPolynomial n ^ k, fun z => ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, eval_coordinates_detPolynomial, ← hp, ← hq,
      Pi.add_apply]
    ring
  | mul f g _ _ hf hg =>
    obtain ⟨k, p, hp⟩ := hf
    obtain ⟨l, q, hq⟩ := hg
    refine ⟨k + l, p * q, fun z => ?_⟩
    rw [map_mul, ← hp, ← hq, Pi.mul_apply]
    ring

/-- The coordinates that vanish where the entries of `g` opposite to `A` do. -/
def killedIndices (A : Finset (Root n 1)) : Set (ReducedIndex n) :=
  {v | Sum.elim (fun p => p.2 < p.1) (Sum.elim (fun p => ∃ a ∈ A, p = (a.col, a.row))
    fun p => p.2 ≤ p.1) v}

theorem killVars_detPolynomial_ne_zero (A : Finset (Root n 1)) :
    killVars (killedIndices A) (detPolynomial n) ≠ 0 := fun h => by
  have e := congrArg (eval (Sum.elim 0 (Sum.elim (fun p => (1 : Matrix (Fin n) (Fin n) ℂ) p.1 p.2)
    0))) h
  rw [eval_killVars_of_eq_zero, eval_detPolynomial, map_zero] at e
  · exact one_ne_zero ((Matrix.det_one (n := Fin n) (R := ℂ)).symm.trans e)
  · rintro (p | p | p) hp
    · rfl
    · obtain ⟨a, -, rfl⟩ := hp
      exact Matrix.one_apply_ne a.row_lt_col.ne'
    · rfl

/-- A polynomial that vanishes where the entries of `g` opposite to `A` do lies in the ideal of the
coordinates that vanish there. -/
theorem mem_span_killedIndices {A : Finset (Root n 1)} {p : MvPolynomial (ReducedIndex n) ℂ}
    (hp : ∀ z : ReducedPoint n, (∀ a ∈ A, z.g.val a.col a.row = 0) →
      eval (reducedCoordinates z) p = 0) : p ∈ Ideal.span (X '' killedIndices A) := by
  refine mem_span_of_vanishing (killVars_detPolynomial_ne_zero A) fun x hx hD => ?_
  rw [eval_detPolynomial] at hD
  let z : ReducedPoint n := .mk (Matrix.of fun i j => x (Sum.inl (i, j)))
    (GeneralLinearGroup.mkOfDetNeZero _ hD) (Matrix.of fun i j => x (Sum.inr (Sum.inr (i, j))))
    (fun i j hij => hx (Sum.inl (i, j)) hij) fun i j hij => hx (Sum.inr (Sum.inr (i, j))) hij
  have hz : reducedCoordinates z = x := by
    funext v
    rcases v with p | p | p <;> rfl
  rw [← hz]
  exact hp z fun a ha => hx (Sum.inr (Sum.inl (a.col, a.row))) ⟨a, ha, rfl⟩

end FurtherTheory
