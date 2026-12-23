import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Mapping objects out of nothing

When no arrow out of the image of `b : T ⟶ S` ends under a point of `N`, there are no triples over
the simplices of `T`, so `b` lifts uniquely to the mapping object of `N` and `W`.

## Main definitions

* `InfinityCat.mappingFibration.ofNoSupport`: the lift.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat

variable {S T : SSet.{u}}

/-- A point with an arrow out of its image gives an edge with the same ends. -/
theorem exists_edge_of_pair {X : SSet.{u}} (p : X ⟶ S) (q : (pullback p (arrowSource S)) _⦋0⦌) :
    ∃ e : S _⦋1⦌, vertexOf e (0 : Fin 2) = p.app _ ((pullback.fst p (arrowSource S)).app _ q) ∧
      vertexOf e (1 : Fin 2) = (pullback.snd p (arrowSource S) ≫ arrowTarget S).app _ q := by
  let v : ((Δ[1] : SSet.{u}) ⊗ pullback p (arrowSource S) : SSet.{u}) _⦋0⦌ :=
    (SSet.stdSimplex.obj₀Equiv.symm 1, q)
  refine ⟨(IsDiscreteLeftFibration.pairArrow p).app _ (IsDiscreteLeftFibration.edgeFromStart v),
    (IsDiscreteLeftFibration.image_start v).symm, ?_⟩
  rw [vertexOf_app, IsDiscreteLeftFibration.end_edgeFromStart]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (IsDiscreteLeftFibration.lift_const_uncurry (pullback.snd p (arrowSource S))
      (SSet.stdSimplex.obj₀Equiv.symm 1)) (op ⦋0⦌)) q
  refine (congrArg ((IsDiscreteLeftFibration.pairArrow p).app _) (Prod.ext ?_ rfl)).trans h
  exact (const_app_vertex _ q).symm

namespace mappingFibration

variable (b : T ⟶ S) {N : Over S}
  (h : ∀ (e : S _⦋1⦌) (t : T _⦋0⦌) (z : N.left _⦋0⦌), vertexOf e (0 : Fin 2) = b.app _ t →
    vertexOf e (1 : Fin 2) = N.hom.app _ z → False)

include h

/-- Nothing lies over the arrows out of the image. -/
theorem isEmpty_arrowsOut {n : SimplexCategoryᵒᵖ} (t : T.obj n) (m : SimplexCategoryᵒᵖ) :
    IsEmpty (((arrowsOut N).obj (Over.mk (SSet.yonedaEquiv.symm (b.app n t)))).left.obj m) := by
  refine ⟨fun w => ?_⟩
  let σ := SSet.yonedaEquiv.symm (b.app n t)
  let P := pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom
  let w₀ : P _⦋0⦌ := P.map (SimplexCategory.const ⦋0⦌ m.unop 0).op w
  let q := (pullback.fst (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom).app _ w₀
  let i := (pullback.fst σ (arrowSource S)).app _ q
  obtain ⟨e, h₀, h₁⟩ := exists_edge_of_pair σ q
  refine h e (T.map (SSet.stdSimplex.objEquiv i).op t)
    ((pullback.snd (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom).app _ w₀)
    (h₀.trans ?_) (h₁.trans ?_)
  · exact (NatTrans.naturality_apply b _ t).symm
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := pullback.snd σ (arrowSource S) ≫ arrowTarget S) (g := N.hom)) (op ⦋0⦌)) w₀

/-- The lift to the mapping object: its maps have empty domains. -/
def ofNoSupport (W : Over S) : Over.mk b ⟶ mappingFibration N W :=
  Over.homMk
    { app n := ↾fun t => MappingSimplex.mk (SSet.yonedaEquiv.symm (b.app n t))
        (Over.homMk
          { app m := ↾fun w => ((isEmpty_arrowsOut b h t m).false w).elim
            naturality m _ _ := ConcreteCategory.hom_ext _ _
              fun w => ((isEmpty_arrowsOut b h t m).false w).elim }
          (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _
            fun w => ((isEmpty_arrowsOut b h t m).false w).elim)))
      naturality n m θ := by
        refine ConcreteCategory.hom_ext _ _ fun t => ?_
        refine MappingSimplex.eq_of_map_eq ?_ (Over.OverMorphism.ext (NatTrans.ext
          (funext fun l => ConcreteCategory.hom_ext _ _
            fun w => ((isEmpty_arrowsOut b h _ l).false w).elim)))
        refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
        refine (NatTrans.naturality_apply b θ t).trans ?_
        exact ((SSet.yonedaEquiv_naturality θ.unop _).symm.trans
          (congrArg (S.map θ) (Equiv.apply_symm_apply _ _))).symm }
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      Equiv.apply_symm_apply _ _))

end mappingFibration

end InfinityCat

end
