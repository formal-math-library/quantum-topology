import Canon.RingTheory.NilHecke.Strands

/-!
# The relations of the nilHecke algebra on `n` strands

The defining relations `NilHecke.StrandRel` as equations between dots and crossings, and the
extension principle for homomorphisms.
-/

namespace NilHecke

variable (k : Type*) [CommSemiring k] {n : ℕ}

theorem dot_mul_dot (i i' : Fin n) : dot k i * dot k i' = dot k i' * dot k i := by
  simpa [dot] using RingQuot.mkAlgHom_rel k (StrandRel.dot_comm (k := k) i i')

theorem crossing_mul_self (j : Fin (n - 1)) : crossing k j * crossing k j = 0 := by
  simpa [crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_sq (k := k) j)

theorem crossing_mul_crossing {j j' : Fin (n - 1)} (h : (j : ℕ) + 1 < j') :
    crossing k j * crossing k j' = crossing k j' * crossing k j := by
  simpa [crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_comm (k := k) j j' h)

theorem crossing_braid {j j' : Fin (n - 1)} (h : (j' : ℕ) = j + 1) :
    crossing k j * crossing k j' * crossing k j = crossing k j' * crossing k j * crossing k j' := by
  simpa [crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_braid (k := k) j j' h)

theorem crossing_mul_dot {j : Fin (n - 1)} {i : Fin n} (hl : i ≠ leftStrand j)
    (hr : i ≠ rightStrand j) : crossing k j * dot k i = dot k i * crossing k j := by
  simpa [dot, crossing] using
    RingQuot.mkAlgHom_rel k (StrandRel.crossing_dot_comm (k := k) j i hl hr)

theorem crossing_mul_dot_left (j : Fin (n - 1)) :
    crossing k j * dot k (leftStrand j) = dot k (rightStrand j) * crossing k j + 1 := by
  simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.crossing_dot (k := k) j)

theorem dot_left_mul_crossing (j : Fin (n - 1)) :
    dot k (leftStrand j) * crossing k j = crossing k j * dot k (rightStrand j) + 1 := by
  simpa [dot, crossing] using RingQuot.mkAlgHom_rel k (StrandRel.dot_crossing (k := k) j)

/-- A homomorphism of coefficient rings induces one of nilHecke algebras. -/
theorem exists_baseChange {R k : Type*} [CommRing R] [CommRing k] (f : R →+* k) (n : ℕ) :
    ∃ φ : StrandAlgebra R n →+* StrandAlgebra k n,
      (∀ r, φ (algebraMap R _ r) = algebraMap k _ (f r)) ∧ (∀ i, φ (dot R i) = dot k i) ∧
        ∀ j, φ (crossing R j) = crossing k j := by
  let _ : Algebra R (StrandAlgebra k n) :=
    ((algebraMap k (StrandAlgebra k n)).comp f).toAlgebra' fun r z => Algebra.commutes (f r) z
  have h {u v : FreeAlgebra R (Fin n ⊕ Fin (n - 1))} (h : StrandRel R n u v) :
      FreeAlgebra.lift R (Sum.elim (dot k) (crossing k)) u =
        FreeAlgebra.lift R (Sum.elim (dot k) (crossing k)) v := by
    cases h <;> simp only [map_mul, map_add, map_one, map_zero, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl, Sum.elim_inr]
    case dot_comm i i' => exact dot_mul_dot k i i'
    case crossing_sq j => exact crossing_mul_self k j
    case crossing_comm j j' h => exact crossing_mul_crossing k h
    case crossing_braid j j' h => exact crossing_braid k h
    case crossing_dot_comm j i hl hr => exact crossing_mul_dot k hl hr
    case crossing_dot j => exact crossing_mul_dot_left k j
    case dot_crossing j => exact dot_left_mul_crossing k j
  let φ : StrandAlgebra R n →ₐ[R] StrandAlgebra k n := RingQuot.liftAlgHom R ⟨_, fun _ _ => h⟩
  exact ⟨φ, φ.commutes, fun i => by simp [φ, dot], fun j => by simp [φ, crossing]⟩

end NilHecke
