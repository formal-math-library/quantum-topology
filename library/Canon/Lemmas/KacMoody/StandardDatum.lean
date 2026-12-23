/-
Lemmas on the parameters of Khovanov and Lauda for a Cartan datum.
-/
import Canon.KacMoody.Half
import Canon.KacMoody.StandardDatum
import Canon.KacMoody.TwoCategory
import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.KLR.BraidCorrection

/-!
# The matrix of Khovanov and Lauda: values and divided differences

* `KacMoody.standardDatum_of_pairing_eq_zero`, `KacMoody.standardDatum_of_pairing_ne_zero`: the
  entries of `KacMoody.standardDatum` for two different colours, by whether `i · j` vanishes.
* `KacMoody.evalTwo_pow_add_pow`, `KacMoody.divDiff_pow_add_pow`: the value and the divided
  difference of `u ^ a + v ^ b`.
* `KacMoody.toHalf`: the algebra map from the diagrams of the generators `KacMoody.Gen` to the
  diagrams of Rouquier's category `B` that keeps dots and crossings and forgets weights.
* `KacMoody.isBubbleCompatible_standardDatum`: the bubble parameters one are compatible with the
  matrix of Khovanov and Lauda.
-/

universe u v w w'

open PresentedBicategory

namespace KacMoody

variable {I : Type u} (C : QuantumGroup.CartanDatum I)

/-- Two colours are orthogonal for the form `i · j` exactly when the entry `a_ij` of the Cartan
matrix vanishes. -/
theorem pairing_eq_zero_iff_cartan (i j : I) : C.pairing i j = 0 ↔ C.cartan i j = 0 := by
  have hi := C.d_pos i
  simp only [QuantumGroup.CartanDatum.pairing, mul_eq_zero, Int.natCast_eq_zero]
  constructor
  · rintro (h | h)
    · omega
    · exact h
  · exact Or.inr

/-- The entries `a_ij` and `a_ji` of the Cartan matrix vanish together. -/
theorem cartan_eq_zero_comm (i j : I) : C.cartan i j = 0 ↔ C.cartan j i = 0 := by
  rw [← pairing_eq_zero_iff_cartan, ← pairing_eq_zero_iff_cartan]
  exact ⟨fun h => (C.symm j i).trans h, fun h => (C.symm i j).trans h⟩

/-- For `i ≠ j` the exponent `d_ij` is `-a_ij` itself. -/
theorem natCast_toNat_neg_cartan {i j : I} (hij : i ≠ j) :
    (((-C.cartan i j).toNat : ℕ) : ℤ) = -C.cartan i j :=
  Int.toNat_of_nonneg (by have := C.cartan_nonpos i j hij; omega)

section Values

variable (k : Type w) [CommRing k]

/-- The value of `u ^ a + v ^ b` at two elements. -/
theorem evalTwo_pow_add_pow {A : Type*} [Semiring A] [Algebra k A] (a b : ℕ) (x y : A) :
    KLRAlgebra.evalTwo (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) k) 1
      x y = x ^ a + y ^ b := by
  rw [KLRAlgebra.evalTwo_add, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    KLRAlgebra.evalTwo_monomial, KLRAlgebra.evalTwo_monomial]
  simp

/-- The divided difference of `u ^ a + v ^ b` in the first variable. -/
theorem divDiff_pow_add_pow {A : Type*} [Semiring A] [Algebra k A] (a b : ℕ) (x y z : A) :
    KLRAlgebra.divDiff (MvPolynomial.X 0 ^ a + MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) k) 1
      x y z = ∑ j ∈ Finset.range a, x ^ j * z ^ (a - 1 - j) := by
  rw [KLRAlgebra.divDiff_add, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    KLRAlgebra.divDiff_monomial, KLRAlgebra.divDiff_monomial]
  simp

/-- For orthogonal colours `i ≠ j` the entry `Q i j` of the matrix of Khovanov and Lauda
is `1`. -/
theorem standardDatum_of_pairing_eq_zero {i j : I} (hij : i ≠ j) (h0 : C.pairing i j = 0) :
    standardDatum k C i j = 1 := by
  simp [standardDatum, hij, (pairing_eq_zero_iff_cartan C i j).1 h0]

/-- For colours `i ≠ j` that are not orthogonal the entry `Q i j` of the matrix of Khovanov and
Lauda is `u ^ d_ij + v ^ d_ji`. -/
theorem standardDatum_of_pairing_ne_zero {i j : I} (hij : i ≠ j) (h0 : C.pairing i j ≠ 0) :
    standardDatum k C i j =
      MvPolynomial.X 0 ^ (-C.cartan i j).toNat + MvPolynomial.X 1 ^ (-C.cartan j i).toNat := by
  simp [standardDatum, hij, mt (pairing_eq_zero_iff_cartan C i j).2 h0]

end Values

section ToHalf

variable {X : Type v} [AddCommGroup X] {Ex : Type w'} (k : Type w) [CommRing k] (α : I → X)

/-- The algebra map from the diagrams of the generators `KacMoody.Gen` to the diagrams of
Rouquier's category `B` that sends a dot and a crossing to the dot and the crossing of `B`
between the words of the colours of the letters around them, and every other generator to
zero. -/
noncomputable def toHalf : PreCell k (Letter I) (Gen I X Ex) →ₐ[k] PreCell k I (HalfGen I) :=
  FreeAlgebra.lift k fun l : Layer (Letter I) (Gen I X Ex) =>
    Sum.elim (fun p : I × X => halfDot k (l.1.map Prod.snd) p.1 (l.2.2.map Prod.snd))
      (Sum.elim (fun p : I × I × X =>
        halfCross k (l.1.map Prod.snd) p.1 p.2.1 (l.2.2.map Prod.snd)) fun _ => 0) l.2.1

/-- The map `toHalf` sends a dot to the dot of `B` between the colours around it. -/
theorem toHalf_dot (lam : X) (u : List (Letter I)) (s : I) (v : List (Letter I)) :
    toHalf k (gen k α lam u (Gen.dot s : X → Gen I X Ex) v) =
      halfDot k (u.map Prod.snd) s (v.map Prod.snd) := by
  simp only [toHalf, gen, FreeAlgebra.lift_ι_apply, Gen.dot, Sum.elim_inl]

/-- The map `toHalf` sends a crossing to the crossing of `B` between the colours around it. -/
theorem toHalf_cross (lam : X) (u : List (Letter I)) (s t : I) (v : List (Letter I)) :
    toHalf k (gen k α lam u (Gen.cross s t : X → Gen I X Ex) v) =
      halfCross k (u.map Prod.snd) s t (v.map Prod.snd) := by
  simp only [toHalf, gen, FreeAlgebra.lift_ι_apply, Gen.cross, Sum.elim_inl, Sum.elim_inr]

end ToHalf

section Compatible

variable {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] {α : I → X} {h : I → X →+ ℤ}

/-- When the simple roots and coroots pair to the Cartan matrix, the bubble parameters one are
compatible with the matrix of Khovanov and Lauda. -/
theorem isBubbleCompatible_standardDatum (hα : ∀ i j, h i (α j) = C.cartan i j) :
    IsBubbleCompatible α h (standardDatum k C) fun _ _ => 1 :=
  ⟨fun _ _ => rfl, fun _ i j hij => by
    rw [hα, coeff_single_standardDatum C k hij, Units.val_one, mul_one]⟩

end Compatible

end KacMoody
