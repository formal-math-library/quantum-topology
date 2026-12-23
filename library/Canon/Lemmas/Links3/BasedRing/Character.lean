/-
Characters of based rings of finite rank.
-/
import Canon.Lemmas.ZPlusRing.Basic
import Canon.Published3.BasedRing.FormalCodegree
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Characters of based rings

* `Published3.BasedRingCharacter.map_dual`: a complex character takes conjugate values at dual basis
  elements, and a real one the same value (`Published3.BasedRingCharacter.map_dual_real`). So its
  formal codegree is the sum of the squares of the values
  (`Published3.BasedRingCharacter.formalCodegree_real`).
* `Published3.BasedRingCharacter.exists_ringHom`: an eigenvector of the multiplication by one
  element of the ring whose multiples are its eigenspace gives the values of a character.
-/

namespace Published3.BasedRingCharacter

open ComplexConjugate Matrix

variable {ι A : Type*} [Ring A]

/-- The coefficient of `b k` in `b i * b j` is that of `b j` in `b i* * b k`. -/
theorem repr_dual_mul (R : BasedRing ι A) (i j k : ι) :
    R.basis.repr (R.basis (R.dual i) * R.basis k) j = R.basis.repr (R.basis i * R.basis j) k := by
  have h1 (j : ι) : ZPlusRingB.tau R.basis (R.basis (R.dual j) * R.basis j) = 1 := by
    have h := R.tau_mul_dual (R.dual j)
    rwa [R.dual_involutive j] at h
  have h2 := ZPlusRingB.repr_constr_star (b := R.basis) R.dual_involutive
    (R.basis i * R.basis j) k
  have h3 := ZPlusRingB.repr_mul_star_cyclic (b := R.basis) R.dual_involutive h1 R.tau_mul_of_ne
    (R.dual j) (R.dual i) k
  rw [R.dual_involutive j] at h3
  have h4 : R.toZPlusRing.dualMap R.dual (R.basis i * R.basis j) =
      R.basis (R.dual j) * R.basis (R.dual i) := by
    rw [R.dualMap_mul]
    simp [ZPlusRing.dualMap]
  rw [← h3, ← h4]
  exact h2

variable [Fintype ι]

/-- The value of a character in terms of its values at the basis elements. -/
theorem map_eq_sum {K : Type*} [CommRing K] (R : BasedRing ι A) (χ : A →+* K) (x : A) :
    χ x = ∑ k, (R.basis.repr x k : K) * χ (R.basis k) := by
  conv_lhs => rw [← R.basis.sum_repr x]
  simp

/-- A complex character takes conjugate values at dual basis elements. -/
theorem map_dual (R : BasedRing ι A) (χ : A →+* ℂ) (i : ι) :
    χ (R.basis (R.dual i)) = conj (χ (R.basis i)) := by
  set S : ℂ := ∑ j, χ (R.basis j) * conj (χ (R.basis j)) with hS
  have hS0 : S ≠ 0 := by
    intro h0
    have h : ∀ j, χ (R.basis j) = 0 := by
      have h1 : ∑ j, Complex.normSq (χ (R.basis j)) = 0 := by
        have : ((∑ j, Complex.normSq (χ (R.basis j)) : ℝ) : ℂ) = 0 := by
          rw [← h0, hS]
          push_cast
          exact Finset.sum_congr rfl fun j _ => (Complex.mul_conj _).symm
        exact_mod_cast this
      intro j
      exact Complex.normSq_eq_zero.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1 h1 j
          (Finset.mem_univ j))
    have h1 := map_eq_sum R χ 1
    simp [h] at h1
  have h1 : χ (R.basis i) * S = conj (χ (R.basis (R.dual i))) * S := by
    have e1 : χ (R.basis i) * S = ∑ j, ∑ k, (R.basis.repr (R.basis i * R.basis j) k : ℂ) *
        χ (R.basis k) * conj (χ (R.basis j)) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← map_mul, map_eq_sum R χ (R.basis i * R.basis j), Finset.sum_mul]
    have e2 : conj (χ (R.basis (R.dual i))) * S = ∑ k, ∑ j,
        (R.basis.repr (R.basis i * R.basis j) k : ℂ) * χ (R.basis k) * conj (χ (R.basis j)) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_left_comm, ← map_mul, ← map_mul, map_eq_sum R χ (R.basis (R.dual i) * R.basis k),
        map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [repr_dual_mul, map_mul, map_intCast]
      ring
    rw [e1, e2, Finset.sum_comm]
  have h2 := mul_right_cancel₀ hS0 h1
  rw [h2, Complex.conj_conj]

/-- A real character takes the same value at dual basis elements. -/
theorem map_dual_real (R : BasedRing ι A) (χ : A →+* ℝ) (i : ι) :
    χ (R.basis (R.dual i)) = χ (R.basis i) := by
  have h := map_dual R (Complex.ofRealHom.comp χ) i
  simpa only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.conj_ofReal,
    Complex.ofReal_inj] using h

/-- The formal codegree of a real character is the sum of the squares of its values. -/
theorem formalCodegree_real (R : BasedRing ι A) (χ : A →+* ℝ) :
    formalCodegree R χ = ∑ i, χ (R.basis i) ^ 2 :=
  Finset.sum_congr rfl fun i _ => by rw [map_dual_real, sq]

/-- The formal codegree of a real character, seen as a complex one. -/
theorem formalCodegree_ofReal (R : BasedRing ι A) (χ : A →+* ℝ) :
    formalCodegree R (Complex.ofRealHom.comp χ) = (formalCodegree R χ : ℝ) := by
  simp [formalCodegree]

/-- Let `M` be the matrix of the multiplication by an element `x` of the ring. An eigenvector `v` of
`M` that is `1` at the unit and whose multiples are its eigenspace gives the values of a
character. -/
theorem exists_ringHom {K : Type*} [Field K] (R : BasedRing ι A) {e : ι} (he : R.basis e = 1)
    {x : A} {M : Matrix ι ι K} (hM : ∀ i j, M i j = R.basis.repr (x * R.basis i) j) {v : ι → K}
    (hv : v e = 1) {a : K} (h : ∀ u, M *ᵥ u = a • u ↔ ∃ c : K, u = c • v) :
    ∃ χ : A →+* K, ∀ i, χ (R.basis i) = v i := by
  let φ (u : ι → K) : A →ₗ[ℤ] K := R.basis.constr ℤ u
  have hφ (u : ι → K) (i : ι) : φ u (R.basis i) = u i := R.basis.constr_basis ℤ u i
  have hx (u : ι → K) (i : ι) : φ u (x * R.basis i) = (M *ᵥ u) i :=
    (R.basis.constr_apply_fintype ℤ u _).trans (by simp [mulVec, dotProduct, hM])
  have hva : M *ᵥ v = a • v := (h v).2 ⟨1, (one_smul K v).symm⟩
  have hmul (y : A) : φ v (x * y) = a * φ v y := by
    have : φ v ∘ₗ LinearMap.mulLeft ℤ x = LinearMap.mulLeft ℤ a ∘ₗ φ v :=
      R.basis.ext fun i => by simp [hx, hφ, hva]
    exact LinearMap.congr_fun this y
  have key (z y : A) : φ v (z * y) = φ v z * φ v y := by
    have h1 (z : A) : φ (fun i => φ v (R.basis i * y)) z = φ v (z * y) := by
      have : φ (fun i => φ v (R.basis i * y)) = φ v ∘ₗ LinearMap.mulRight ℤ y :=
        R.basis.ext fun i => by simp [hφ]
      exact LinearMap.congr_fun this z
    obtain ⟨c, hc⟩ := (h fun i => φ v (R.basis i * y)).1 <| funext fun i => by
      rw [← hx, h1, mul_assoc, hmul]
      rfl
    have h2 : c = φ v y := by
      have := congrFun hc e
      rw [he, one_mul, Pi.smul_apply, hv, smul_eq_mul, mul_one] at this
      exact this.symm
    have h3 : φ v ∘ₗ LinearMap.mulRight ℤ y = LinearMap.mulRight ℤ (φ v y) ∘ₗ φ v :=
      R.basis.ext fun i => by
        have := congrFun hc i
        rw [h2, Pi.smul_apply, smul_eq_mul, mul_comm] at this
        simpa [hφ] using this
    exact LinearMap.congr_fun h3 z
  have h1 : φ v 1 = 1 := by rw [← he, hφ, hv]
  exact ⟨⟨⟨⟨φ v, h1⟩, key⟩, map_zero _, map_add _⟩, hφ v⟩

end Published3.BasedRingCharacter
