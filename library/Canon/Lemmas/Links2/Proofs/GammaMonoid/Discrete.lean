/-
The Γ-objects of a commutative monoid: the versions of the proofs and the official ones.
-/
import Canon.Lemmas.HigherCat.HoCatMonoid
import Canon.Published2.GammaMonoid

/-!
# The Γ-objects of a commutative monoid

The proofs use Segal's Γ-set `HigherCat.gammaSet` of a commutative monoid and the Γ-objects
`HigherCat.gammaConst` and `HigherCat.gammaOne` of n-uple simplicial spaces with discrete levels
that it gives.  They are equal to the official ones.

## Main results

* `Published2.Links.GammaMonoid.gammaSet_eq`: the Γ-sets.
* `Published2.Links.GammaMonoid.gammaObject_eq`, `Published2.Links.GammaMonoid.gammaOne_eq`: the
  Γ-objects of n-uple simplicial spaces.
-/

open CategoryTheory

namespace Published2.Links.GammaMonoid

universe u

/-- The sum over the fibres of a pointed map is the push-forward of tuples. -/
theorem sum_eq_gammaPush {M : Type u} [AddCommMonoid M] {m k : ℕ}
    (f : Fin (m + 1) → Fin (k + 1)) :
    (fun (a : Fin m → M) (j : Fin k) => ∑ i with f i.succ = j.succ, a i) = HigherCat.gammaPush f :=
  funext fun a => funext fun j => Finset.sum_filter (fun i => f i.succ = j.succ) a

/-- The official Γ-set of a commutative monoid is that of the proofs. -/
theorem gammaSet_obj_eq (M : AddCommMonCat.{u}) :
    Published2.GammaMonoid.gammaSet.obj M = HigherCat.gammaSet.obj M :=
  Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq <|
    congrArg (fun g => ↾g) (sum_eq_gammaPush f.hom.toFun)

/-- The two Γ-sets are the same functor of the monoid. -/
theorem gammaSet_eq : Published2.GammaMonoid.gammaSet.{u} = HigherCat.gammaSet := by
  refine CategoryTheory.Functor.ext gammaSet_obj_eq fun M N φ => ?_
  ext m a
  simp [eqToHom_app]
  rfl

/-- The official Γ-object of n-uple simplicial spaces of a commutative monoid is that of the
proofs. -/
theorem gammaObject_eq (n : ℕ) :
    Published2.GammaMonoid.gammaObject.{u} n = HigherCat.gammaConst n := by
  unfold Published2.GammaMonoid.gammaObject
  rw [gammaSet_eq]
  rfl

/-- The Γ-object of simplicial spaces of a commutative monoid is the official one. -/
theorem gammaOne_eq (M : Type u) [AddCommMonoid M] : HigherCat.gammaOne M =
    (Published2.GammaMonoid.gammaObject 1).obj (AddCommMonCat.of M) := by
  rw [gammaObject_eq]

end Published2.Links.GammaMonoid
