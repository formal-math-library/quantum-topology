import Canon.Lemmas.InfinityCat.JoinFamiliesModulesMembers

/-!
# The values of an object of modules in a join-semilattice

For a partial order with finite joins an object of modules over commutative algebras takes at every
semi-inert map the values of its pair.

## Main results

* `InfinityCat.ModFam.vertexFam_map`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open ChainFactorization.JoinFam

namespace InfinityCat.ModFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  (X : CommutativeModuleSimplex (JoinFam.proj L) ⦋0⦌)

/-- The underlying family of an object is the family of its pair. -/
theorem vertexFam_forget :
    vertexFam ((commutativeModules.forget (JoinFam.proj L)).app _ X) = (pairVertex X).fam := by
  conv_lhs => rw [← toModules_pairVertex X]
  exact congrArg vertexFam ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (pairVertex X)))
    toModules_forget).trans (nerveMap_app_mk₀ (family L) _))

/-- The value of an object at a semi-inert map is that of its pair. -/
theorem vertexFam_map (w : (matchedPairs X.chain semiInertArrows.source : SSet.{u}) _⦋0⦌) :
    vertexFam (X.map.app _ w) =
      ⟨(w.1.2 : ComposableArrows FinPtd.SemiInertArrow.{u} 0).left.obj.right.card,
        fun j =>
          value (pairVertex X) (w.1.2 : ComposableArrows FinPtd.SemiInertArrow.{u} 0).left.obj j⟩ :=
  map_vertex_eq X (pairVertex X) (base_pairVertex X) (fun c =>
    congrArg (fun Y => memOr Y ⊥ (c : ℕ))
      ((vertexFam_forget X).symm.trans (congrArg vertexFam (forget_eq_map_point X)))) w

end InfinityCat.ModFam
