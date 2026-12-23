import Canon.Lemmas.InfinityCat.CommutativeModules.InertLift
import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion
import Canon.Lemmas.InfinityCat.CommutativeModules.Over

/-!
# Algebras of modules from values at the semi-inert maps

A module over a commutative algebra `A` is given by its values at the semi-inert maps out of its
pointed set.  Let a map on all semi-inert maps, over their targets, have the values of `A` at the
null maps and keep inert maps.  Then the values at the maps out of a pointed set are a module, and
together they are a commutative algebra in the modules over `A`, whose underlying algebra consists
of the values at the identities.

## Main definitions and results

* `InfinityCat.IsModuleFamily q A G`
* `InfinityCat.IsModuleFamily.algebra`, with `algebra_forget` and `isOperadMap_algebra`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Degenerate edges of pointed sets are inert. -/
theorem NFin.isInertEdge_σ (x : NFin.{u} _⦋0⦌) : NFin.IsInertEdge (NFin.{u}.σ 0 x) := fun j =>
  have h : ComposableArrows.hom (NFin.{u}.σ 0 x) = 𝟙 _ :=
    CategoryTheory.Functor.map_id (x : ComposableArrows FinPtd.{u} 0) _
  ⟨j, congrFun h j, fun i hi => Option.some.inj ((congrFun h i).symm.trans hi)⟩

variable {C : SSet.{u}} (q : C ⟶ NFin.{u}) (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

/-- A map on the semi-inert maps, over their targets, that has the values of the algebra `A` at the
null maps and carries arrows of inert maps to coCartesian edges. -/
structure IsModuleFamily (G : semiInertArrows.{u} ⟶ C) : Prop where
  proj : G ≫ q = semiInertArrows.target
  null : semiInertArrows.null.ι ≫ G =
    semiInertArrows.null.ι ≫ semiInertArrows.target ≫ algebraSection q A
  inert : ∀ s : semiInertArrows.{u} _⦋1⦌, NFin.IsInertEdge (semiInertArrows.source.app _ s) →
    NFin.IsInertEdge (semiInertArrows.target.app _ s) → IsCoCartesianEdge q (G.app _ s)

namespace IsModuleFamily

variable {q A} {G : semiInertArrows.{u} ⟶ C} (hG : IsModuleFamily q A G)
include hG

/-- The module with the given values over a chain of pointed sets. -/
noncomputable def simplex {n : SimplexCategory} (c : stdSimplex.{u}.obj n ⟶ NFin.{u}) :
    CommutativeModuleSimplex q n where
  chain := c
  algebra := SSet.const A
  map := (matchedPairs _ semiInertArrows.source).ι ≫ snd _ _ ≫ G
  map_proj := by rw [Category.assoc, Category.assoc, hG.proj]
  map_null Δ p hp := congrArg (fun φ => φ.app Δ ⟨p.1.2, hp⟩) hG.null
  map_inert v p hv hp := hG.inert p.1.2 (by
    have h : NFin.σ 0 (c.app _ v) = semiInertArrows.source.app _ p.1.2 :=
      ((NatTrans.naturality_apply c (SimplexCategory.σ 0).op v).symm.trans
        (congrArg (c.app _) hv.symm)).trans p.2
    rw [← h]
    exact NFin.isInertEdge_σ _) hp

/-- The values at the semi-inert maps out of each pointed set, as an algebra in the modules. -/
noncomputable def algebra : NFin.{u} ⟶ (commutativeModulesOver q A : SSet.{u}) :=
  Subcomplex.lift
    { app := fun _ => TypeCat.ofHom fun σ => hG.simplex (yonedaEquiv.symm σ)
      naturality := fun m n α => by
        refine ConcreteCategory.hom_ext _ _ fun σ => ?_
        refine CommutativeModuleSimplex.ext ?_ ?_ fun Δ p p' h => ?_
        · exact yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
            (yonedaEquiv_naturality α.unop _ ▸
              congrArg (NFin.{u}.map α) (Equiv.apply_symm_apply yonedaEquiv σ).symm))
        · exact (comp_const _ _).symm
        · obtain ⟨⟨a, b⟩, _⟩ := p
          obtain ⟨⟨a', b'⟩, _⟩ := p'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rfl }
    (commutativeModulesOver.range_le q A _ (by
      ext n σ
      rfl))

/-- The algebra lies over the pointed sets. -/
theorem algebra_proj : hG.algebra ≫ commutativeModulesOver.proj q A = 𝟙 _ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun σ => SSet.yonedaEquiv.apply_symm_apply σ

/-- The underlying algebra has the values at the identities. -/
theorem algebra_forget : hG.algebra ≫ (commutativeModulesOver q A).ι ≫ commutativeModules.forget q =
    semiInertArrows.diagonal ≫ G :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun σ =>
    congrArg (fun x => G.app n (semiInertArrows.diagonal.app n x))
      (SSet.yonedaEquiv.apply_symm_apply σ)

/-- **The algebra is a map of operads.** -/
theorem isOperadMap_algebra [InnerFibration q] :
    IsOperadMap (𝟙 _) (commutativeModulesOver.proj q A) hG.algebra := by
  refine ⟨hG.algebra_proj, fun e he => ?_⟩
  have h : (commutativeModulesOver.proj q A).app _ (hG.algebra.app _ e) = e :=
    congrArg (fun φ : NFin.{u} ⟶ NFin.{u} => φ.app _ e) hG.algebra_proj
  refine ⟨(congrArg NFin.IsInertEdge h).mpr he.1,
    IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q A) ?_⟩
  refine commutativeModules.isCoCartesianEdge_proj_of_inert _
    ((congrArg NFin.IsInertEdge h).mpr he.1) fun s hs ⟨T, hT⟩ => ?_
  refine hG.inert s ?_ ?_
  · rw [← hs]
    exact (congrArg NFin.IsInertEdge h).mpr he.1
  · rw [hT]
    exact NFin.isInertEdge_σ _

end IsModuleFamily

end InfinityCat
