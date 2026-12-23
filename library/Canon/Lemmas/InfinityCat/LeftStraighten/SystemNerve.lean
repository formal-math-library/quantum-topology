import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.LeftStraighten.ChainValues

/-!
# The simplex of the coherent nerve of a system

The values of a system on chains of paths, with left fibrations as objects, form a simplicial
functor from the simplicial thickening of `[n]` to left fibrations over `S`: a simplex of the
coherent nerve of left fibrations over `S`.  Restricting the system along a simplicial operator
restricts this simplex.

## Main definitions and results

* `InfinityCat.LeftStraighten.System.toNerve`, with `System.chainValue_toNerve`.
* `System.toNerve_restrict`: compatibility with the simplicial operators.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet
open CoherentNerve (Chains chainValue)

namespace InfinityCat.LeftStraighten.System

variable {S : SSet.{u}} {n : ℕ} {e : Family (S ⊗ Δ[n])} {X : Fin (n + 1) → SSet.LFib S}

/-- The simplicial functor of the values of a system on chains of paths. -/
noncomputable def toNerve (σ : System e fun i => (X i).obj) :
    (SSet.LFib.nerve S).obj (op ⦋n⦌) :=
  CoherentNerve.Diagram.toFunctor
    (obj := fun a : ULift.{u} (Fin (n + 1)) => X a.down)
    { app := fun a b d s => σ.value a b d s
      app_map := fun _ _ _ _ θ s => σ.value_map θ s
      app_id := fun a d => σ.value_id a d
      app_comp := fun _ _ _ _ s t => σ.value_comp s t }

/-- The simplex of a system takes the values of the system. -/
theorem chainValue_toNerve (σ : System e fun i => (X i).obj) {d : SimplexCategoryᵒᵖ}
    {a b : ULift.{u} (Fin (n + 1))} (s : (Chains a b).obj d) :
    chainValue (toNerve σ) d ⟨a, b, s⟩ =
      ⟨X a.down, X b.down, σ.value a b d s⟩ :=
  rfl

/-- The simplex of a restricted system is the restricted simplex. -/
theorem toNerve_restrict (σ : System e fun i => (X i).obj) {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    toNerve (X := fun a => X (θ.toOrderHom a)) (σ.restrict θ) =
      (SSet.LFib.nerve S).map θ.op (toNerve σ) := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d s => ?_
  refine Eq.trans ?_ (CoherentNerve.chainValue_map (C := SSet.LFib S) (toNerve σ) θ d
    (i := i.as) (j := j.as) s).symm
  refine congrArg (fun v => (⟨X (θ.toOrderHom i.as.down), X (θ.toOrderHom j.as.down), v⟩ :
    Σ A B : SSet.LFib S, (SSet.overSHom A.obj B.obj).obj d)) ?_
  change (σ.restrict θ).value i.as j.as d s =
    σ.value (θ.toOrderHom.uliftMap i.as) (θ.toOrderHom.uliftMap j.as) d
      (Chains.push θ.toOrderHom.uliftMap s)
  refine Subtype.ext (Functor.HomObj.ext (funext fun k => funext fun f =>
    ConcreteCategory.hom_ext _ _ fun x => ?_))
  refine (σ.along_restrict θ _ x).trans ?_
  rfl

end InfinityCat.LeftStraighten.System
