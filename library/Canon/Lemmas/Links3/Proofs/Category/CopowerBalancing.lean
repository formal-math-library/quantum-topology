import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfBalanced
import Canon.Published3.TensorCat.VectorSpaceBalancing

/-!
# Balancings over vector spaces

In a linear category with coproducts the vector spaces act by copowers.
`Canon.Copower.balanced` gives a functor of two variables that is linear and cocontinuous in each of
them a balancing for these actions.  It is the official canonical balancing.

## Main result

* `balance_balanced`: the two balancings are equal.
-/

namespace Published3.Links.CopowerBalancing

open CategoryTheory Limits MonoidalCategory BraidedDualizability PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [HasCoproducts.{u} M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [HasCoproducts.{u} N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

attribute [local instance] Canon.Copower.leftAction Canon.Copower.rightAction

omit [HasCoproducts.{u} M] in
/-- The linear functors that preserve colimits are the official ones. -/
theorem isCocontinuousLinear {F : M ⥤ L} (h : Canon.IsCocontinuousLinear k F) :
    IsCocontinuousLinear k F :=
  ⟨h.additive, h.linear, h.preservesColimits⟩

/-- The copowers of an object depend cocontinuously on the vector space. -/
theorem isCocontinuousLinear_rightAction (m : M) : IsCocontinuousLinear k
    ((MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj m) :=
  isCocontinuousLinear (Canon.Copower.isCocontinuousLinear_mapLeft m)

/-- The copowers of an object depend cocontinuously on the vector space. -/
theorem isCocontinuousLinear_leftAction (m : M) : IsCocontinuousLinear k
    ((MonoidalLeftAction.curriedAction (ModuleCat.{u} k) M).flip.obj m) :=
  isCocontinuousLinear (Canon.Copower.isCocontinuousLinear_mapLeft m)

/-- **The canonical balancing** for the actions by copowers is that of `Canon.Copower.balanced`. -/
theorem balance_balanced {F : M ⥤ N ⥤ L} (hF : Canon.IsCocontinuousBilinear k F) (m : M)
    (V : ModuleCat.{u} k) (n : N) : (Canon.Copower.balanced hF).balance m V n =
      vectorSpaceBalancing isCocontinuousLinear_rightAction isCocontinuousLinear_leftAction
        ⟨fun m => isCocontinuousLinear (hF.cocontinuousLinear_left m),
          fun n => isCocontinuousLinear (hF.cocontinuousLinear_right n)⟩ m V n := by
  have hG := (isCocontinuousLinear_rightAction (k := k) m).comp k
    (isCocontinuousLinear (hF.cocontinuousLinear_right n))
  have h := (exists_iso_app_tensorUnit hG ((isCocontinuousLinear_leftAction n).comp k
    (isCocontinuousLinear (hF.cocontinuousLinear_left m)))
    ((F.mapIso (ρᵣ m)).app n ≪≫ (F.obj m).mapIso (λₗ n).symm)).choose_spec
  let β : (MonoidalRightAction.curriedAction (ModuleCat.{u} k) M).flip.obj m ⋙ F.flip.obj n ⟶
      (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N).flip.obj n ⋙ F.obj m :=
    { app := fun V => ((Canon.Copower.balanced hF).balance m V n).hom
      naturality := fun _ _ g => (Canon.Copower.balanced hF).balance_naturality_middle m g n }
  refine Iso.ext (congrArg (fun t => t.app V)
    (natTrans_ext_at_tensorUnit (α := β) hG (Eq.trans ?_ h.symm)))
  exact (Iso.eq_comp_inv ((F.obj m).mapIso (λₗ n))).2 ((Canon.Copower.balanced hF).triangle m n)

end Published3.Links.CopowerBalancing
