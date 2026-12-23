import Canon.HigherCat.DwyerKan
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Objects of a constant uple space at a discrete simplicial set

In the constant uple simplicial space at a discrete simplicial set there are arrows only from
an object to itself, so equivalent objects are equal.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

variable {S : Type u}

/-- In the constant uple space at a discrete simplicial set, an arrow from `x` to `y` exists
only if `x = y`. -/
theorem eq_of_homSpace_const_discrete {n : ℕ}
    {x y : (NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).Obj}
    (u : ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).homSpace x y).Obj) : x = y := by
  have hZ : HasConstantPaths (discrete.obj S ⊗ discrete.obj S) :=
    (hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete S)
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) u) (hZ.hoPullback_condition
    ((lift ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).curry.map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n)))
    ((lift ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).objPoint x)
      ((NUpleSimplicialSpace.const (n + 1) (discrete.obj S)).objPoint y)).app
        (op (zeroIndex n))))
  exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)

/-- Equivalent objects of a constant uple space at a discrete simplicial set are equal. -/
theorem eq_of_isEquivalentObj_const_discrete : ∀ {n : ℕ}
    {x y : (NUpleSimplicialSpace.const n (discrete.obj S)).Obj},
    IsEquivalentObj (NUpleSimplicialSpace.const n (discrete.obj S)) x y → x = y
  | 0, x, y, h => congrArg (π₀DiscreteEquiv S)
    (show SSet.π₀.mk (X := discrete.obj S) x = SSet.π₀.mk (X := discrete.obj S) y from h)
  | _ + 1, _, _, ⟨u, _, _⟩ => by
    obtain ⟨u, rfl⟩ := Quot.exists_rep u
    exact eq_of_homSpace_const_discrete u

end HigherCat
