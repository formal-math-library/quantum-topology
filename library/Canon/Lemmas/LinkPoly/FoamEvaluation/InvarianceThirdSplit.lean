/-
The splitting of the middle corner of a braid-like third move.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdAlgebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination

/-!
# The splitting of the middle corner

The middle corner of the cube of a braid-like third move has two maps down to the corner below: the
step `r` and a map `π` of negative degree.  When `g` is a section of `r` killed by `π`, the map
`e` that goes down by `π` after coming up by `ι` and the step `d` squares to one, and `r` and `π`
together tell vectors apart, the part `g` and `H = ι e π` split the corner.  At a colouring the
round trip has two terms, known up to signs, and is an integer, so it is a sign.

* `GlFoam.MiddleSplit`: these maps.
* `GlFoam.MiddleSplit.upper`: the map `H`.
* `GlFoam.MiddleSplit.upper_g`, `GlFoam.MiddleSplit.upper_d_upper`,
  `GlFoam.MiddleSplit.complete`: the axioms of `GlFoam.BraidCube` that they give.
* `GlFoam.sq_add_eq_one_of_sq`: two terms known up to signs that add up to an integer.
-/

namespace GlFoam

/-- Maps that split a module `M` between a module `A` below it and a module `T` above it. -/
structure MiddleSplit (R A M T : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup M] [Module R M] [AddCommGroup T] [Module R T] where
  /-- The step down. -/
  r : M →ₗ[R] A
  /-- The second map down. -/
  π : M →ₗ[R] A
  /-- The section of the step down. -/
  g : A →ₗ[R] M
  /-- The map up past the middle. -/
  ι : A →ₗ[R] T
  /-- The step from above into the middle. -/
  d : T →ₗ[R] M
  /-- The section is one. -/
  r_g : ∀ a, r (g a) = a
  /-- The second map kills it. -/
  π_g : ∀ a, π (g a) = 0
  /-- The round trip through the top squares to one. -/
  sq : ∀ a, π (d (ι (π (d (ι a))))) = a
  /-- The two maps down tell vectors apart. -/
  eq_zero : ∀ x, r x = 0 → π x = 0 → x = 0

namespace MiddleSplit

variable {R A M T : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup M] [Module R M]
  [AddCommGroup T] [Module R T] (S : MiddleSplit R A M T)

/-- The part of the middle under the top. -/
def upper : M →ₗ[R] T :=
  S.ι ∘ₗ S.π ∘ₗ S.d ∘ₗ S.ι ∘ₗ S.π

/-- It vanishes on the section. -/
theorem upper_g (a : A) : S.upper (S.g a) = 0 := by
  simp [upper, S.π_g]

/-- It is a retraction of the step from above on its image. -/
theorem upper_d_upper (x : M) : S.upper (S.d (S.upper x)) = S.upper x := by
  simp only [upper, LinearMap.comp_apply, S.sq]

/-- The two parts make up the middle. -/
theorem complete (x : M) :
    x - S.g (S.r x) - S.d (S.upper x) + S.g (S.r (S.d (S.upper x))) = 0 := by
  refine S.eq_zero _ ?_ ?_
  · simp [S.r_g]
  · simp [upper, S.π_g, S.sq]

end MiddleSplit

section Sign

open MvPolynomial

variable {σ : Type*} [DecidableEq σ]

/-- Two terms known up to sign that add up to an integer add up to a sign. -/
theorem sq_add_eq_one_of_sq {x y z : σ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    {a b : FractionRing (MvPolynomial σ ℤ)} {n : ℤ} (hn : a + b = n)
    (ha : a ^ 2 * algebraMap (MvPolynomial σ ℤ) _ (X x - X y) ^ 2 =
      algebraMap (MvPolynomial σ ℤ) _ (X y - X z) ^ 2)
    (hb : b ^ 2 * algebraMap (MvPolynomial σ ℤ) _ (X x - X y) ^ 2 =
      algebraMap (MvPolynomial σ ℤ) _ (X x - X z) ^ 2) : (a + b) ^ 2 = 1 := by
  rw [← mul_pow, sq_eq_sq_iff_eq_or_eq_neg] at ha hb
  have key : ∀ s t : ℤ,
      (a + b) * algebraMap (MvPolynomial σ ℤ) _ (X x - X y) =
        algebraMap (MvPolynomial σ ℤ) _ (C s * (X y - X z) + C t * (X x - X z)) →
      (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → n ^ 2 = 1 := by
    intro s t h hs ht
    rw [hn, ← map_intCast (algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ))) n,
      ← map_mul] at h
    have hp := IsFractionRing.injective (MvPolynomial σ ℤ) _ h
    have h₁ := congrArg (eval fun i => if i = x then (1 : ℤ) else if i = y then 1 else 0) hp
    have h₂ := congrArg (eval fun i => if i = x then (1 : ℤ) else 0) hp
    simp [hxy.symm, hxz.symm, hyz.symm] at h₁ h₂
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all
  have hsq : n ^ 2 = 1 := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact key 1 1 (by simp at ha hb ⊢; linear_combination ha + hb) (.inl rfl) (.inl rfl)
    · exact key 1 (-1) (by simp at ha hb ⊢; linear_combination ha + hb) (.inl rfl) (.inr rfl)
    · exact key (-1) 1 (by simp at ha hb ⊢; linear_combination ha + hb) (.inr rfl) (.inl rfl)
    · exact key (-1) (-1) (by simp at ha hb ⊢; linear_combination ha + hb) (.inr rfl) (.inr rfl)
  rw [hn, ← Int.cast_pow, hsq, Int.cast_one]

end Sign

end GlFoam
