import Canon.HigherCat.DwyerKan
import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.ConstDiscreteObj
import Canon.Lemmas.HigherCat.MonoidNerve
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Constant maps of `Γ`-objects

Every `Γ`-object in uple simplicial spaces maps to the constant `Γ`-object at a constant space
by sending everything to a chosen vertex. Into a discrete space with a second point such a map
is not essentially surjective, hence no Dwyer–Kan equivalence.

The constant target is a complete uple Segal space when the space is a Kan complex, and is not
when the space is the simplicial interval.

## Main results

* `HigherCat.toConstGamma X y`: the constant map at the vertex `y`.
* `HigherCat.not_isDwyerKanEquivalence_toConstGamma_app`: into a discrete space with two
  different points, no component of it is a Dwyer–Kan equivalence.
* `HigherCat.isCompleteNFoldSegal_const_of_kanComplex`,
  `HigherCat.not_isCompleteNFoldSegal_const_stdSimplex_one`: completeness of the constant
  targets.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

variable {d : ℕ}

/-- The map from a `Γ`-object in `d`-uple simplicial spaces to the constant `Γ`-object at the
constant space on `K` that sends everything to the vertex `y`. -/
def toConstGamma (X : SegalGamma ⥤ NUpleSimplicialSpace.{u} d) {K : SSet.{u}} (y : K _⦋0⦌) :
    X ⟶ (Functor.const SegalGamma).obj (NUpleSimplicialSpace.const d K) where
  app _ := { app := fun _ => SSet.const y }

/-- The constant map at a point `s` of a discrete space sends every object to `s`. -/
theorem objMap_toConstGamma_app (X : SegalGamma ⥤ NUpleSimplicialSpace.{u} d) {S : Type u} (s : S)
    (m : SegalGamma) (x : (X.obj m).Obj) :
    objMap ((toConstGamma X (K := discrete.obj S) s).app m) x = s :=
  rfl

/-- The constant map at a point `s` of a discrete space that has another point `t` is at no
`⟨m⟩` a Dwyer–Kan equivalence: the point `t` is not equivalent to the image of any object. -/
theorem not_isDwyerKanEquivalence_toConstGamma_app (X : SegalGamma ⥤ NUpleSimplicialSpace.{u} d)
    {S : Type u} {s t : S} (h : s ≠ t) (m : SegalGamma) :
    ¬ IsDwyerKanEquivalence ((toConstGamma X (K := discrete.obj S) s).app m) := by
  intro hDK
  cases d with
  | zero =>
    obtain ⟨c, hc⟩ := (IsWeakEquivalence.bijective_mapπ₀ hDK).2
      (SSet.π₀.mk (X := discrete.obj S) t)
    induction c with | _ x
    exact h (congrArg (π₀DiscreteEquiv S) hc)
  | succ d =>
    obtain ⟨x, hx⟩ := hDK.1 t
    exact h (eq_of_isEquivalentObj_const_discrete hx)

/-- The constant uple simplicial space on a Kan complex is a complete uple Segal space. -/
theorem isCompleteNFoldSegal_const_of_kanComplex (n : ℕ) (K : SSet.{u}) [SSet.KanComplex K] :
    IsCompleteNFoldSegal (NUpleSimplicialSpace.const n K) :=
  ⟨isNFoldSegal_const n K, fun _ => inferInstanceAs (SSet.KanComplex K),
    fun _ _ => (isCompleteSegalSpace_const_iff K).2 inferInstance⟩

/-- The constant uple simplicial space on the simplicial interval is not a complete uple Segal
space: the interval is not a Kan complex. -/
theorem not_isCompleteNFoldSegal_const_stdSimplex_one (n : ℕ) :
    ¬ IsCompleteNFoldSegal (NUpleSimplicialSpace.const n (Δ[1] : SSet.{u})) :=
  fun h => not_kanComplex_stdSimplex_one (h.2.1 (zeroIndex n))

end HigherCat
