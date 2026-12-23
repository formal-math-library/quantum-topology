/-
Raising the universe of a framed theory loses and adds nothing.
-/
import Canon.HigherFusion.GappedBoundary.TruncationInCatC

/-!
# Theories one universe up

A fully extended framed theory `T` with a small target gives a theory on the bordisms one universe
up. This is a bijection: each theory on the lifted bordisms, with values in the lifted target,
comes from exactly one `T`, and its value at a bordism is the value of `T`.

## Main results

* `HigherFusion.bijective_liftedTheory`: the statement.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite CobordismLurie HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

/-- The arguments one universe up that `lowerArgs` takes to given ones. -/
private def raiseArgs {n : ℕ} {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    {d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} {l : Fin n → SimplexCategory}
    {a b : SimplexCategory} {q : SimplexCategoryᵒᵖ}
    (w : ((Functor.uncurry.obj F ⊗ (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
      (NUpleSimplicialSpace.cell.{0} n).obj l)).obj d ⊗
        SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b : SSet.{0}).obj q) :
    ((Functor.uncurry.obj (liftGamma.{1} F) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{1} n).obj l)).obj d ⊗
          SSet.stdSimplex.obj a ⊗ SSet.stdSimplex.obj b : SSet.{1}).obj q :=
  ((ULift.up w.1.1, ULift.up (ULift.down w.1.2)),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv w.2.1),
    SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv w.2.2))

/-- Every theory on the lifted bordisms with values in the lifted target is the lift of exactly one
theory `T`, and at each cell of the bordisms the lift of `T` has the value of `T`. -/
theorem bijective_liftedTheory {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} :
    Function.Bijective (@liftedTheory A) ∧
      ∀ (T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) A).Obj)
        (k : (Fin 3 → SimplexCategory)ᵒᵖ)
        (p : (((HigherBord.PBordFrGamma 3 3).obj (1 : ℕ)).obj k) _⦋0⦌),
        (@symmMonoidalFun.evalAt 3 framedBordThree (liftGamma.{1} A) k (ULift.up p)).app (op ⦋0⦌)
            (liftedTheory T) =
          ULift.up ((symmMonoidalFun.evalAt A k p).app (op ⦋0⦌) T) := by
  refine ⟨⟨fun T T' h => Subtype.ext (funext fun m => funext fun σ => ?_), fun S =>
    ⟨⟨fun m σ => ⟨fun q => ↾fun w => ((S.1 m σ).app q (raiseArgs w)).down, fun q q' f => ?_⟩,
      fun k m θ σ => ?_⟩, rfl⟩⟩, fun _ _ _ => rfl⟩
  · ext q w
    exact ULift.up_injective (congrArg (fun S => (S.1 m σ).app q (raiseArgs w)) h)
  · ext w
    exact congrArg ULift.down (NatTrans.naturality_apply (S.1 m σ) f (raiseArgs w))
  · ext q w
    exact congrArg ULift.down
      (ConcreteCategory.congr_hom (congr_app (S.2 k m θ σ) q) (raiseArgs w))

end HigherFusion
