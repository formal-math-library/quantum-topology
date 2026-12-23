/-
The algebra of loops is the free commutative algebra in which trivial loops are `N`.
-/
import Canon.Goldman.LoopValue
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Mathlib.Topology.Homotopy.Contractible

/-!
# The algebra of loops

## Main results

* `Goldman.FreeLoopClass.isTrivial_mk_iff`: the class of a loop is trivial exactly when the loop is
  nullhomotopic; `Goldman.FreeLoopClass.isTrivial_mk_iff_eq_one`: exactly when it is the neutral
  element of the fundamental group.
* `Goldman.existsUnique_algHom_loopValue`: the algebra of loops is the free commutative algebra on
  the free homotopy classes, with every trivial class set equal to `N`.
-/

noncomputable section

namespace Goldman

variable {S : Type*} [TopologicalSpace S]

/-- **The class of a loop is trivial exactly when the loop is nullhomotopic.** -/
theorem FreeLoopClass.isTrivial_mk_iff {γ : C(Circle, S)} :
    (FreeLoopClass.mk γ).IsTrivial ↔ γ.Nullhomotopic :=
  exists_congr fun _ => Quotient.eq

/-- The class of a loop is trivial exactly when the elements of the fundamental group that it
represents are neutral. -/
theorem FreeLoopClass.isTrivial_mk_iff_eq_one {γ : C(Circle, S)} {x : S}
    {g : FundamentalGroup S x} (h : FundamentalGroup.RepresentsLoop g γ) :
    (FreeLoopClass.mk γ).IsTrivial ↔ g = 1 :=
  isTrivial_mk_iff.trans h.eq_one_iff_nullhomotopic.symm

/-- **The universal property of the algebra of loops.**  A function on the free homotopy classes
with values in a commutative algebra over `ℚ` that takes the value `N` at every trivial class
extends in exactly one way to a homomorphism of algebras. -/
theorem existsUnique_algHom_loopValue {A : Type*} [CommRing A] [Algebra ℚ A] (N : ℕ)
    (f : FreeLoopClass S → A) (hf : ∀ c, c.IsTrivial → f c = N) :
    ∃! φ : LoopAlgebra S →ₐ[ℚ] A, ∀ c, φ (loopValue N c) = f c := by
  refine ⟨MvPolynomial.aeval fun c => f c.1, fun c => ?_, fun φ hφ => ?_⟩
  · by_cases h : c.IsTrivial
    · simp [loopValue, h, hf c h]
    · simp [loopValue, h]
  · refine MvPolynomial.algHom_ext fun c => ?_
    rw [MvPolynomial.aeval_X, ← hφ c.1, loopValue, dif_neg c.2]

end Goldman

end
