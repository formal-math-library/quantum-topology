import Canon.Lemmas.HigherFusion.Ribbon.Framings.FromStraight
import Canon.Lemmas.HigherFusion.Ribbon.Framings.UnfoldedVertices

/-!
# The full part of the solidly framed bundles without folds

A solid framing of a constructible bundle has no folds if its restrictions to the fibres over the
vertices have none.  So the bundles with such framings are a full part of the simplicial space of
solidly framed bundles.

## Main definitions

* `HigherFusion.unfoldedBundles`: the solidly framed bundles without folds.

## Main results

* `HigherFusion.isFullyFaithfulAt_unfoldedBundlesι`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial
open CobordismSingularities.Pullback (isHomotopyPullback_flip_iff)
open FurtherProofs.FiniteSets (fibration_of_isComponentwiseMono isHomotopyPullback_of_fibration)

noncomputable section

namespace HigherFusion

open Region (isSmooth_simplexMap toVertexHom)

/-- The chains of isomorphisms of solidly framed bundles without folds. -/
def WalledBundle.unfoldedChains (a n : ℕ) : (solidChains a n).Subcomplex where
  obj _ := {c | ∀ d, ((SolidChain.framing c).framing d).IsUnfolded}
  map α _ hc d := SolidFraming.IsUnfolded.pull (hc d) (isSmooth_simplexMap α.unop.toOrderHom)

open ConstructibleBundle WalledBundle

/-- The part of the nerves of the groupoids of solidly framed bundles that consists of the bundles
whose framings have no folds. -/
def unfoldedBundles : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A => unfoldedChains A.unop.len N.unop.len
      map := fun β =>
        { app := fun L => TypeCat.ofHom fun c =>
            ⟨((solidBundles.obj N).map β).app L c.1, fun _ => c.2 _⟩
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun A =>
        { app := fun L => TypeCat.ofHom fun c =>
            ⟨((solidBundles.map θ).app A).app L c.1, fun d =>
              SolidFraming.IsUnfolded.reindex (c.2 d) _⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact Subtype.ext (SolidChain.reindex_id c.1)
  map_comp θ φ := by
    ext A L c : 5
    exact Subtype.ext (SolidChain.reindex_comp θ.unop.toOrderHom c.1 φ.unop.toOrderHom)

/-- The inclusion in all solidly framed bundles. -/
def unfoldedBundlesι : unfoldedBundles ⟶ solidBundles where
  app _ :=
    { app := fun A => (unfoldedChains A.unop.len _).ι
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- The solid framings of straightened bundles have no folds. -/
def straightToUnfolded : straightBundles linkedBundles ⟶ unfoldedBundles where
  app N :=
    { app := fun A =>
        { app := fun L => TypeCat.ofHom fun c => ⟨((straightToSolid.app N).app A).app L c, fun d =>
            isUnfolded_of_map_eq (fun _ => rfl) (c.1.isStraightening d).continuousOn
              (c.1.isStraightening d).det_pos⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ θ := by
    ext A L c : 5
    exact Subtype.ext (congrArg (fun t => (t.app A).app L c) (straightToSolid.naturality θ))

/-- The chains of bundles without folds are all those whose restrictions to the vertices have no
folds. -/
theorem isPullback_unfoldedBundlesι (N : SimplexCategoryᵒᵖ) :
    IsPullback ((Functor.whiskerRight unfoldedBundlesι diag).app N)
      ((toVertexObjects (unfoldedBundles ⋙ diag)).app N)
      ((toVertexObjects (solidBundles ⋙ diag)).app N)
      ((vertexPower.obj N).map ((Functor.whiskerRight unfoldedBundlesι diag).app (op ⦋0⦌))) := by
  refine .of_forall_isPullback_app fun L => (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact NatTrans.congr_app (toVertexObjects_naturality _ N) L
  · exact fun x y h => Subtype.ext h.1
  · intro c r hr
    have hv' : ∀ v, SolidChain.reindex (toVertexHom v) c = (r v).1 := fun v => congrFun hr v
    exact ⟨⟨c, fun d => SolidFraming.isUnfolded_of_reindex fun v =>
      (congrArg (fun c : SolidChain _ _ _ => (c.framing.framing d).IsUnfolded) (hv' v)).mpr
        ((r v).2 d)⟩, rfl, funext fun v => Subtype.ext (hv' v)⟩

/-- **Full faithfulness.**  The solidly framed bundles without folds are full. -/
theorem isFullyFaithfulAt_unfoldedBundlesι (N : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt (Functor.whiskerRight unfoldedBundlesι diag) N := by
  have hm : IsComponentwiseMono ((Functor.whiskerRight unfoldedBundlesι diag).app (op ⦋0⦌)) := by
    refine ⟨fun L x y h => Subtype.ext h, fun L c v ⟨r, hr⟩ => ?_⟩
    rw [SimplexCategory.eq_const_of_zero v] at hr
    exact ⟨⟨c, fun d => Chain.SolidFraming.isUnfolded_of_isUnfolded (SolidChain.framing c)
      (SolidFraming.isUnfolded_of_pull ((congrArg (fun c : SolidChain _ _ _ =>
        (c.framing.framing 0).IsUnfolded) hr).mp (r.2 0)))⟩, rfl⟩
  have := fibration_of_isComponentwiseMono (hm.vertexPower N)
  exact (isHomotopyPullback_flip_iff _ _ _ _).1
    (isHomotopyPullback_of_fibration (isPullback_unfoldedBundlesι N).flip)

end HigherFusion

end
