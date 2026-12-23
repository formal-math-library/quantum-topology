import Canon.Lemmas.InfinityCat.CatLimits.SimplexSheafOver

/-!
# Families of simplicial sets glued on simplices, level by level

A contravariant functor of simplicial sets over a base with values in simplicial sets whose sets
of simplices of every degree are sheaves on simplices has its maps into values glued on
simplices as well, also after a change of universe.

## Main results

* `SSet.IsSheafOnSimplicesOver.coyoneda_of_levels`.
-/

universe w v u

open CategoryTheory Simplicial Opposite

namespace SSet

variable {B : SSet.{u}}

/-- Maps into the values glue if the simplices of the values glue in every degree. -/
theorem IsSheafOnSimplicesOver.coyoneda_of_levels {F : (Over B)ᵒᵖ ⥤ SSet.{v}}
    (hF : ∀ d, IsSheafOnSimplicesOver (F ⋙ (CategoryTheory.evaluation _ _).obj d)) (W : SSet.{v}) :
    IsSheafOnSimplicesOver (F ⋙ coyoneda.obj (op W)) := by
  intro C x hx
  have key : ∀ (d : SimplexCategoryᵒᵖ) (w : W.obj d), ∃! a : (F.obj (op C)).obj d,
      ∀ (n : ℕ) (t : Δ[n] ⟶ C.left),
        (F.map (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C).op).app d a = (x n t).app d w :=
    fun d w => hF d C (fun n t => (x n t).app d w) fun m n θ t =>
      congrArg (fun φ : W ⟶ F.obj (op (Over.mk ((θ ≫ t) ≫ C.hom))) => φ.app d w) (hx m n θ t)
  choose a ha hu using key
  refine ⟨{
    app := fun d => ↾a d
    naturality := fun d d' θ => ConcreteCategory.hom_ext _ _ fun w =>
      (hu d' (W.map θ w) _ fun n t => ?_).symm }, fun n t => ?_, fun φ hφ => ?_⟩
  · refine (NatTrans.naturality_apply (F.map _) θ (a d w)).trans ?_
    exact (congrArg ((F.obj _).map θ) (ha d w n t)).trans
      (NatTrans.naturality_apply (x n t) θ w).symm
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_)
    exact ha d w n t
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun w => ?_)
    exact hu d w _ fun n t => congrArg (fun ψ : W ⟶ F.obj (op (Over.mk (t ≫ C.hom))) =>
      ψ.app d w) (hφ n t)

/-- Change of universe keeps the simplices of every degree glued. -/
theorem IsSheafOnSimplicesOver.uliftFunctor_levels {F : (Over B)ᵒᵖ ⥤ SSet.{v}}
    (hF : ∀ d, IsSheafOnSimplicesOver (F ⋙ (CategoryTheory.evaluation _ _).obj d))
    (d : SimplexCategoryᵒᵖ) :
    IsSheafOnSimplicesOver
      ((F ⋙ SSet.uliftFunctor.{w, v}) ⋙ (CategoryTheory.evaluation _ _).obj d) := by
  intro C x hx
  obtain ⟨a, ha, hu⟩ := hF d C (fun n t => (x n t).down)
    fun m n θ t => congrArg ULift.down (hx m n θ t)
  exact ⟨⟨a⟩, fun n t => ULift.ext _ _ (ha n t),
    fun b hb => ULift.ext _ _ (hu b.down fun n t => congrArg ULift.down (hb n t))⟩

end SSet
