/-
A free Khovanov module makes the unrolled reduced complex exact in characteristic zero.
-/
import Canon.Lemmas.FloerLinks.Detection.UnrolledFree
import Canon.Lemmas.FloerLinks.Detection.UnrolledRank
import Mathlib.Algebra.Field.ZMod

/-!
# The unrolled reduced complex

For arcs `a`, `b` with free Khovanov module over the field of two elements, every square-zero
lift of `d + t X_b` on the complex reduced at `a` is exact.  In particular the complex with
differential `d + l ε X_b`, where `ε` is the sign of the height and `l` is transcendental, is
exact.

## Main results

* `FloerLinks.Detection.exact_lift_of_free`: every lift;
* `FloerLinks.Detection.exact_unrolled_of_free`: the signed complex.
-/

namespace FloerLinks.Detection

open KhovanovB Diagram Matrix Polynomial

variable {D : PD} {a b : D.Edge}

/-- **Every lift of the unrolled complex is exact.**  If the Khovanov homology over the field of
two elements is free over the algebra of the arcs `a` and `b`, a square-zero matrix over a ring
reducing to `d + t X_b` on the complex reduced at `a` is exact over any field containing it. -/
theorem exact_lift_of_free (hD : D.IsPlanar)
    (hfree : letI := basepointModule (ZMod 2) D ![a, b]
      Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D))
    {A L : Type*} [CommRing A] [Field L] (φ : A →+* (ZMod 2)[X]) (g : A →+* L)
    (hg : Function.Injective g) (N : Matrix (ReducedState D a) (ReducedState D a) A)
    (hN : N * N = 0)
    (hφ : N.map φ = unrolled (reducedMatrix (ZMod 2) a) (pointMatrix (ZMod 2) a b))
    (z : ReducedState D a → L) (hz : z ᵥ* N.map g = 0) : ∃ u, u ᵥ* N.map g = z :=
  exact_of_unrolled φ g hg N hN _ _ hφ (reducedMatrix_sq _ hD a)
    (fun w hw => by
      rw [vecMul_vecMul, ← reducedMatrix_mul_pointMatrix _ hD, ← vecMul_vecMul, hw, zero_vecMul])
    (fun w v => reduced_point_exact hfree hD w v) z hz

/-- **The unrolled complex is exact at every transcendental parameter.**  Over a field with a
transcendental element `l` the differential `d + l ε X_b` on the complex reduced at `a` is exact. -/
theorem exact_unrolled_of_free (hD : D.IsPlanar)
    (hfree : letI := basepointModule (ZMod 2) D ![a, b]
      Module.Free (BasepointAlgebra (ZMod 2) (Fin 2)) (TotalHomology (ZMod 2) D))
    {L : Type} [Field L] {l : L} (hl : Transcendental ℤ l) (z : ReducedState D a → L)
    (hz : z ᵥ* (reducedMatrix L a + l • (signMatrix L a * pointMatrix L a b)) = 0) :
    ∃ u, u ᵥ* (reducedMatrix L a + l • (signMatrix L a * pointMatrix L a b)) = z := by
  let N : Matrix (ReducedState D a) (ReducedState D a) ℤ[X] := reducedMatrix ℤ[X] a +
    (Polynomial.X : ℤ[X]) • (signMatrix ℤ[X] a * pointMatrix ℤ[X] a b)
  have h₁ : reducedMatrix ℤ[X] a * (signMatrix ℤ[X] a * pointMatrix ℤ[X] a b) =
      -(signMatrix ℤ[X] a * pointMatrix ℤ[X] a b * reducedMatrix ℤ[X] a) := by
    rw [← mul_assoc, ← neg_neg (reducedMatrix ℤ[X] a * signMatrix ℤ[X] a),
      ← sign_mul_reducedMatrix ℤ[X] hD, neg_mul, mul_assoc,
      reducedMatrix_mul_pointMatrix ℤ[X] hD, ← mul_assoc]
  have h₂ : signMatrix ℤ[X] a * pointMatrix ℤ[X] a b *
      (signMatrix ℤ[X] a * pointMatrix ℤ[X] a b) = 0 := by
    rw [mul_assoc, ← mul_assoc (pointMatrix ℤ[X] a b), ← sign_mul_pointMatrix ℤ[X], mul_assoc,
      pointMatrix_sq ℤ[X], mul_zero, mul_zero]
  have hN : N * N = 0 := by
    simp only [N, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, h₁, h₂,
      reducedMatrix_sq ℤ[X] hD a, smul_zero, smul_neg, add_zero, zero_add]
    exact add_neg_cancel _
  have hcast : ∀ {B : Type} [CommRing B] (f : ℤ[X] →+* B), N.map f = reducedMatrix B a +
      f Polynomial.X • (signMatrix B a * pointMatrix B a b) := by
    intro B _ f
    have h₁ : (reducedMatrix ℤ[X] a).map f = reducedMatrix B a := by
      ext x y
      simp
    have h₂ : (signMatrix ℤ[X] a).map f = signMatrix B a := by
      ext x y
      by_cases h : x = y <;> simp [h]
    have h₃ : (pointMatrix ℤ[X] a b).map f = pointMatrix B a b := by
      ext x y
      simp only [Matrix.map_apply, of_apply]
      split_ifs <;> simp
    rw [← h₁, ← h₂, ← h₃, ← Matrix.map_mul]
    ext x y
    simp only [N, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
      map_mul]
  let φ : ℤ[X] →+* (ZMod 2)[X] := mapRingHom (Int.castRingHom (ZMod 2))
  have hφ : N.map φ = unrolled (reducedMatrix (ZMod 2) a) (pointMatrix (ZMod 2) a b) := by
    have hs : signMatrix (ZMod 2)[X] a = 1 := by
      refine (congrArg diagonal (funext fun x => ?_)).trans diagonal_one
      rw [CharTwo.neg_eq, one_pow]
    rw [hcast φ, hs, one_mul, show φ Polynomial.X = Polynomial.X by simp [φ]]
    ext x y
    simp [unrolled]
  let g : ℤ[X] →+* L := (aeval l : ℤ[X] →ₐ[ℤ] L).toRingHom
  have hgX : g Polynomial.X = l := aeval_X l
  rw [← hgX, ← hcast g] at hz
  obtain ⟨u, hu⟩ :=
    exact_lift_of_free hD hfree φ g (transcendental_iff_injective.1 hl) N hN hφ z hz
  exact ⟨u, by rw [← hgX, ← hcast g]; exact hu⟩

end FloerLinks.Detection
