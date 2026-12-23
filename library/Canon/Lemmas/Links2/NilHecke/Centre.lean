import Canon.Lemmas.NilHecke.StrandRep
import Canon.Published2.NilHecke.SymmetricPolynomials

/-!
# The centre of the nilHecke algebra

Over a domain the symmetric polynomials in the dots are the centre of the nilHecke algebra.
-/

namespace Published2.NilHecke

open _root_.NilHecke MvPolynomial

theorem ofPolynomial_X (k : Type*) [CommRing k] {n : ℕ} (i : Fin n) :
    ofPolynomial k n (X i) = dot k i := by
  simp [ofPolynomial]

variable (k : Type*) [CommRing k] [IsDomain k] (n : ℕ)

/-- The symmetric polynomials in the dots are the centre of the nilHecke algebra. -/
theorem symmetricPolynomials_eq_center :
    symmetricPolynomials k n = Subalgebra.center k (StrandAlgebra k n) := by
  obtain ⟨ρ, hinj, hdot, hcr⟩ := exists_strandRep k n
  have hne (j : Fin (n - 1)) : (X (leftStrand j) - X (rightStrand j) : MvPolynomial (Fin n) k) ≠ 0 :=
    sub_ne_zero.2 (X_injective.ne (by simp [leftStrand, rightStrand, Fin.ext_iff]))
  have hρ (f : MvPolynomial (Fin n) k) : ρ (ofPolynomial k n f) = LinearMap.mulLeft k f := by
    have h : ρ.comp (ofPolynomial k n) = Algebra.lmul k (MvPolynomial (Fin n) k) :=
      algHom_ext fun i => by
        rw [AlgHom.comp_apply, ofPolynomial_X, hdot]
        rfl
    exact AlgHom.congr_fun h f
  refine le_antisymm ?_ fun z hz => ?_
  · rintro _ ⟨f, hf, rfl⟩
    rw [Subalgebra.mem_center_iff]
    intro w
    induction (adjoin_range_dot_union_range_crossing k n ▸ Algebra.mem_top :
        w ∈ Algebra.adjoin k (Set.range (dot k) ∪ Set.range (crossing k)))
      using Algebra.adjoin_induction with
    | mem w hw =>
      refine hinj (LinearMap.ext fun P => ?_)
      rcases hw with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · simp [hdot, hρ, mul_left_comm]
      · have hf' : rename (Equiv.swap (leftStrand j) (rightStrand j)) f = f := hf _
        refine mul_left_cancel₀ (hne j) ?_
        simp [hρ, hcr, hf', mul_left_comm _ f, mul_sub]
    | algebraMap r => exact Algebra.commutes r _
    | add y z _ _ hy hz => rw [add_mul, mul_add, hy, hz]
    | mul y z _ _ hy hz => rw [mul_assoc, hz, ← mul_assoc, hy, mul_assoc]
  · rw [Subalgebra.mem_center_iff] at hz
    have hz' : z = ofPolynomial k n (ρ z 1) := hinj (LinearMap.ext fun P => by
      have h := LinearMap.congr_fun (congrArg ρ (hz (ofPolynomial k n P))) 1
      simp only [map_mul, Module.End.mul_apply, hρ, LinearMap.mulLeft_apply, mul_one] at h ⊢
      rw [← h, mul_comm])
    refine ⟨ρ z 1, ?_, hz'.symm⟩
    have hs (j : Fin (n - 1)) :
        rename (Equiv.swap (leftStrand j) (rightStrand j)) (ρ z 1) = ρ z 1 := by
      have h := LinearMap.congr_fun (congrArg ρ (hz (crossing k j))) 1
      have h1 : ρ (crossing k j) 1 = 0 := by
        simpa [hne j] using hcr j 1
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, map_zero] at h
      have := hcr j (ρ z 1)
      rw [h, mul_zero] at this
      exact (sub_eq_zero.1 this.symm).symm
    rcases n with - | m
    · exact fun σ => by simp [Subsingleton.elim σ 1]
    · exact Schubert.mem_symmetricSubalgebra_of_coxeterGen k m _ hs

end Published2.NilHecke
