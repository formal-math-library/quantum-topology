/-
Systems of transports mapped to the coherent nerve of left fibrations, naturally in the base.
-/
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemNerve
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemSpan

/-!
# From left systems to left fibrations

The values of a system on chains of paths give a map from left systems over `S` to the
∞-category of left fibrations over `S`.  Change of base of a system along `f : T ⟶ S` pulls
these values back along `f`, so the map is natural in `S`.

## Main definitions and results

* `InfinityCat.LeftStraighten.SystemSimplex.along_baseChange`: transports after change of base.
* `InfinityCat.LeftStraighten.leftSystemsToNerve` and `leftSystemsBaseChange_toNerve`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityFoundations
open CoherentNerve (Chains)

namespace InfinityCat.LeftStraighten

variable {S T : SSet.{u}}

namespace SystemSimplex

variable {n : SimplexCategory}

/-- After change of base a simplex is transported in its first coordinate. -/
theorem along_baseChange (f : T ⟶ S) (q : SystemSimplex S n)
    {a b : ULift.{u} (Fin (n.len + 1))} {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d)
    (x : (pullbackOver f (q.obj a.down)).left.obj d) :
    (q.baseChange f).system.along s x =
      ⟨(q.system.along s x.1.1, x.1.2), (q.system.hom_along s x.1.1).trans x.2⟩ := by
  refine (q.baseChange f).system.point_eq _ _ _ ?_
  refine q.family.pull_total_ext _ ?_ ?_
  · exact Prod.ext rfl ((out.maxMap_single b.down).trans (out.maxMap_ofPath s).symm)
  · exact (q.baseChangeMap_pullMap f b.down _ _).trans
      ((q.system.map_point _ _ (q.system.proj_ofPath x.1.1 s)).trans
        (q.baseChangeMap_pullMap f a.down x _).symm)

end SystemSimplex

variable (S) in
/-- The simplex of the ∞-category of left fibrations of a left system. -/
noncomputable def leftSystemsToNerve : leftSystems S ⟶ leftFibrationCategory S where
  app _ := ↾fun q => System.toNerve (X := fun i => ⟨q.1.obj i, q.2.2 i⟩) q.1.system
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun q =>
    System.toNerve_restrict (X := fun i => ⟨q.1.obj i, q.2.2 i⟩) q.1.system θ.unop

/-- Change of base of left systems is pullback of left fibrations. -/
theorem leftSystemsBaseChange_toNerve (f : T ⟶ S) :
    leftSystemsBaseChange f ≫ leftSystemsToNerve T =
      leftSystemsToNerve S ≫ leftFibrationPullback f := by
  refine NatTrans.ext <| funext fun n => ConcreteCategory.hom_ext _ _ fun q => ?_
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d s => ?_
  refine congrArg (fun v => (⟨⟨pullbackOver f (q.1.obj i.as.down), _⟩,
    ⟨pullbackOver f (q.1.obj j.as.down), _⟩, v⟩ :
      Σ A B : SSet.LFib T, (SSet.overSHom A.obj B.obj).obj d)) ?_
  exact System.value_ext fun m g x => q.1.along_baseChange f _ x

end InfinityCat.LeftStraighten
