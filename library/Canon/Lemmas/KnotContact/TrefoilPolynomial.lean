import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination

/-!
# The augmentation polynomial of the trefoil is irreducible

`(1 - V μ) μ³ V² λ² + U V (U² - U μ + 2 μ² (1 - U V) - V μ³ + V² μ⁴) λ - (U - μ) U²` is of degree two
in `λ`, no non-constant polynomial free of `λ` divides its coefficients, and its discriminant at
`μ = 1`, `V = 2` is not a square.
-/

noncomputable section

-- the iterated polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

namespace KnotContact

open MvPolynomial

/-- The augmentation polynomial of the right-handed trefoil. -/
def trefoilPoly (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R :=
  (1 - X 3 * X 1) * X 1 ^ 3 * X 3 ^ 2 * X 0 ^ 2 +
    X 2 * X 3 * (X 2 ^ 2 - X 2 * X 1 + 2 * X 1 ^ 2 * (1 - X 2 * X 3) - X 3 * X 1 ^ 3 +
      X 3 ^ 2 * X 1 ^ 4) * X 0 - (X 2 - X 1) * X 2 ^ 2

/-- Changing the coefficients of the polynomial of the trefoil. -/
theorem map_trefoilPoly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (trefoilPoly R) = trefoilPoly S := by
  simp [trefoilPoly, map_ofNat]

/-- The polynomial of the trefoil at a point. -/
theorem aeval_trefoilPoly {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (p : Fin 4 → S) :
    aeval p (trefoilPoly R) = (1 - p 3 * p 1) * p 1 ^ 3 * p 3 ^ 2 * p 0 ^ 2 +
      p 2 * p 3 * (p 2 ^ 2 - p 2 * p 1 + 2 * p 1 ^ 2 * (1 - p 2 * p 3) - p 3 * p 1 ^ 3 +
        p 3 ^ 2 * p 1 ^ 4) * p 0 - (p 2 - p 1) * p 2 ^ 2 := by
  simp [trefoilPoly, map_ofNat]

open Polynomial in
/-- A quadratic whose coefficients have no common factor and whose discriminant is not a square
is irreducible. -/
theorem irreducible_quadratic {D : Type*} [CommRing D] [IsDomain D] {a b c : D} (ha : a ≠ 0)
    (hgcd : ∀ h, h ∣ a → h ∣ c → IsUnit h) (hdisc : ∀ k, k ^ 2 ≠ b ^ 2 - 4 * a * c) :
    Irreducible (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
      Polynomial.C c) := by
  set Q := Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
    with hQ
  have h2 : Q.natDegree = 2 := natDegree_quadratic ha
  refine ⟨fun h => ?_, fun f g hfg => ?_⟩
  · have := natDegree_eq_zero_of_isUnit h
    omega
  have hne : f * g ≠ 0 := hfg ▸ fun h => by simp [h] at h2
  have hf := left_ne_zero_of_mul hne
  have hg := right_ne_zero_of_mul hne
  have hsum : f.natDegree + g.natDegree = 2 := by rw [← natDegree_mul hf hg, ← hfg, h2]
  have key : ∀ f g : D[X], Q = f * g → f.natDegree = 0 → IsUnit f := by
    intro f g hfg hf
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hf
    refine isUnit_C.2 (hgcd r ?_ ?_)
    · have := congrArg (fun p => p.coeff 2) hfg
      simp [hQ] at this
      exact ⟨_, this⟩
    · have := congrArg (fun p => p.coeff 0) hfg
      simp [hQ] at this
      exact ⟨_, this⟩
  rcases (show f.natDegree = 0 ∨ g.natDegree = 0 ∨ (f.natDegree = 1 ∧ g.natDegree = 1) by omega)
    with h | h | ⟨hf1, hg1⟩
  · exact Or.inl (key f g hfg h)
  · exact Or.inr (key g f (by rw [hfg, mul_comm]) h)
  · exfalso
    obtain ⟨p, q, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hf1.le
    obtain ⟨r, s, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hg1.le
    have e : Q = Polynomial.C (p * r) * Polynomial.X ^ 2 +
        Polynomial.C (p * s + q * r) * Polynomial.X + Polynomial.C (q * s) := by
      rw [hfg]
      simp only [map_mul, map_add]
      ring
    have e0 : c = q * s := by
      have := congrArg (fun p => p.coeff 0) e; simpa [hQ, -map_mul] using this
    have e1 : b = p * s + q * r := by
      have := congrArg (fun p => p.coeff 1) e; simpa [hQ, -map_mul] using this
    have e2 : a = p * r := by
      have := congrArg (fun p => p.coeff 2) e; simpa [hQ, -map_mul] using this
    exact hdisc (p * s - q * r) (by rw [e0, e1, e2]; ring)

open scoped Polynomial in
/-- The polynomial of the trefoil is irreducible over the complex numbers. -/
theorem irreducible_trefoilPoly : Irreducible (trefoilPoly ℂ) := by
  -- the variables `μ`, `V`, `U` from inside, then `λ`
  let μ : ℂ[X][X][X] := Polynomial.C (Polynomial.C Polynomial.X)
  let V : ℂ[X][X][X] := Polynomial.C Polynomial.X
  let U : ℂ[X][X][X] := Polynomial.X
  let ψ : MvPolynomial (Fin 4) ℂ →+* ℂ[X][X][X][X] :=
    eval₂Hom (Polynomial.C.comp (Polynomial.C.comp (Polynomial.C.comp Polynomial.C)))
      ![Polynomial.X, Polynomial.C μ, Polynomial.C U, Polynomial.C V]
  let φ : ℂ[X][X][X][X] →+* MvPolynomial (Fin 4) ℂ := Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C
      (MvPolynomial.X 1)) (MvPolynomial.X 3)) (MvPolynomial.X 2)) (MvPolynomial.X 0)
  have hφψ : φ.comp ψ = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [φ, ψ]) fun i => ?_
    fin_cases i <;> simp [φ, ψ, μ, U, V]
  have hψ : ψ (trefoilPoly ℂ) =
      Polynomial.C ((1 - V * μ) * μ ^ 3 * V ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (U * V * (U ^ 2 - U * μ + 2 * μ ^ 2 * (1 - U * V) - V * μ ^ 3 +
          V ^ 2 * μ ^ 4)) * Polynomial.X + Polynomial.C (-((U - μ) * U ^ 2)) := by
    simp [trefoilPoly, ψ, map_ofNat, sub_eq_add_neg]
  have hirr : Irreducible (ψ (trefoilPoly ℂ)) := by
    rw [hψ]
    have ha : (1 - V * μ) * μ ^ 3 * V ^ 2 = Polynomial.C
        ((1 - Polynomial.X * Polynomial.C Polynomial.X) * Polynomial.C Polynomial.X ^ 3 *
          Polynomial.X ^ 2) := by
      simp [μ, V]
      ring
    have hne : ((1 - Polynomial.X * Polynomial.C Polynomial.X) * Polynomial.C Polynomial.X ^ 3 *
        Polynomial.X ^ 2 : ℂ[X][X]) ≠ 0 := by
      intro h
      have e := congrArg (Polynomial.eval₂RingHom (Polynomial.evalRingHom (1 : ℂ)) 2) h
      simp at e
      norm_num at e
    refine irreducible_quadratic (ha ▸ Polynomial.C_ne_zero.2 hne) (fun h h1 h2 => ?_)
      fun k hk => ?_
    · rw [ha] at h1
      have hd := Polynomial.natDegree_le_of_dvd h1 (Polynomial.C_ne_zero.2 hne)
      rw [Polynomial.natDegree_C, Nat.le_zero] at hd
      obtain ⟨r, rfl⟩ := Polynomial.natDegree_eq_zero.1 hd
      have h3 := (Polynomial.C_dvd_iff_dvd_coeff _ _).1 h2 3
      refine Polynomial.isUnit_C.2 (isUnit_of_dvd_unit h3 ?_)
      simp [U, μ, sub_mul, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul]
    · -- at `μ = 1`, `V = 2` the root `U = 1` of the discriminant is simple
      let ev : ℂ[X][X][X] →+* ℂ[X] := Polynomial.mapRingHom
        (Polynomial.eval₂RingHom (Polynomial.evalRingHom (1 : ℂ)) 2)
      have e := congrArg ev hk
      simp [ev, μ, U, V, map_ofNat] at e
      set s : ℂ[X] := Polynomial.X
      set k' := Polynomial.map (Polynomial.eval₂RingHom (Polynomial.evalRingHom (1 : ℂ)) 2) k
      have e' : k' ^ 2 = (s - 1) * (4 * s ^ 2 * ((s - 1) * (s - 4) ^ 2 - 4)) := by
        rw [e]; ring
      have hroot : Polynomial.IsRoot k' 1 := by
        have := congrArg (Polynomial.eval (1 : ℂ)) e'
        simpa [s] using this
      obtain ⟨j, hj⟩ := Polynomial.dvd_iff_isRoot.2 hroot
      have hne : (s - 1 : ℂ[X]) ≠ 0 := by
        simpa [s] using Polynomial.X_sub_C_ne_zero (1 : ℂ)
      have hs : (Polynomial.X - Polynomial.C (1 : ℂ)) = s - 1 := by simp [s]
      rw [hs] at hj
      rw [hj] at e'
      have e'' : (s - 1) * j ^ 2 = 4 * s ^ 2 * ((s - 1) * (s - 4) ^ 2 - 4) :=
        mul_left_cancel₀ hne (by linear_combination e')
      have := congrArg (Polynomial.eval (1 : ℂ)) e''
      simp [s] at this
  refine ⟨fun h => hirr.not_isUnit (h.map ψ), fun f g hfg => ?_⟩
  have hinv : ∀ x, φ (ψ x) = x := fun x => DFunLike.congr_fun hφψ x
  rcases hirr.isUnit_or_isUnit (by rw [hfg, map_mul]) with h | h
  · exact Or.inl (hinv f ▸ h.map φ)
  · exact Or.inr (hinv g ▸ h.map φ)

/-- The polynomial of the trefoil is prime over the complex numbers. -/
theorem prime_trefoilPoly : Prime (trefoilPoly ℂ) :=
  irreducible_trefoilPoly.prime

end KnotContact
