import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.Lemmas.ComplementaryLemmas.InftyCat.HomSpaceTruncation
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.CompleteObjects
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.TangleGeneral.Targets.Proofs.Truncation

/-!
# Truncations of completions

A fold Segal space has to be completed before it is truncated. If it is complete in the last
direction already, the order does not matter: the truncation of its completion is a completion of
its truncation.

## Main results

* `HigherCat.IsCompleteNFoldSegal.truncation`: truncation keeps complete fold Segal spaces.
* `HigherCat.IsCompletion.truncation`: truncation keeps the completions of fold Segal spaces that
  are complete in the last direction.
-/

universe u

open CategoryTheory Simplicial Opposite ComplementaryLemmas

namespace HigherCat

open NUpleSimplicialSpace

/-- The spaces of arrows are complete in each later direction in which the space is. -/
private theorem satisfiesCSS_homSpace {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {i : Fin n}
    (h : SatisfiesCSS X i.succ) (x y : X.Obj) : SatisfiesCSS (X.homSpace x y) i :=
  SatisfiesCSS.hoPullbackFunctor _ _ (h.curry_obj ⦋1⦌) ((h.curry_obj ⦋0⦌).tensor (h.curry_obj ⦋0⦌))
    (satisfiesCSS_const_point i)

/-- The truncation of a complete (n+1)-fold Segal space is a complete n-fold Segal space. -/
theorem IsCompleteNFoldSegal.truncation {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsCompleteNFoldSegal X) :
    IsCompleteNFoldSegal ((NUpleSimplicialSpace.truncation n 1).obj X) :=
  ⟨TangleGeneral.isNFoldSegal_truncation h.1, fun _ => h.2.1 _,
    fun i => TangleGeneral.satisfiesCSS_truncation (h.2.2 i.castSucc)⟩

/-- **Completing and truncating commute when the last direction is complete.** A completion of an
(n+1)-fold Segal space that is complete in its last direction is a completion of its truncation. -/
theorem IsCompletion.truncation : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y},
    IsCompletion f → SatisfiesCSS X (Fin.last n) →
      IsCompletion ((NUpleSimplicialSpace.truncation n 1).map f)
  | 0, X, Y, f, hf, hX => by
    have cX : IsCompleteNFoldSegal X := ⟨hf.1, fun k => hf.1.kanComplex_level (op k), fun i =>
      Subsingleton.elim (α := Fin 1) (Fin.last 0) i ▸ hX⟩
    exact ⟨TangleGeneral.isNFoldSegal_truncation hf.1, hf.2.1.truncation,
      hf.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal cX hf.2.1 _⟩
  | n + 1, X, Y, f, hf, hX => by
    have sX := TangleGeneral.isNFoldSegal_truncation hf.1
    have cY := hf.2.1.truncation
    have kX := hf.1.kanComplex_level
    have kY := hf.2.1.1.kanComplex_level
    refine ⟨sX, cY, fun y => ?_, fun x x' => ?_⟩
    · obtain ⟨x, hx⟩ := hf.2.2.1 (ofTruncationPt y)
      refine ⟨truncationPt x, (isEquivalentObj_iff_of_isCompleteNFoldSegal cY _ _).2 ?_⟩
      have h := congrArg (SSet.mapπ₀ (Y.map (toZero ((appendZeroFunctor (n + 1) 1).obj
        (zeroIndex (n + 1)))).op)) ((isEquivalentObj_iff_of_isCompleteNFoldSegal hf.2.1 _ _).1 hx)
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
      refine Eq.trans (congrArg SSet.π₀.mk ?_) (h.trans (congrArg SSet.π₀.mk
        (truncationPt_ofTruncationPt y)))
      exact congrArg (fun t => t.app (op ⦋0⦌) x)
        (f.naturality (toZero ((appendZeroFunctor (n + 1) 1).obj (zeroIndex (n + 1)))).op)
    · have hp (Z : NUpleSimplicialSpace.{u} (n + 1 + 1))
          (z : ((NUpleSimplicialSpace.truncation (n + 1) 1).obj Z).Obj) :
          objMap (𝟙 _) z = truncationPt (ofTruncationPt z) := (truncationPt_ofTruncationPt z).symm
      have hq (z : ((NUpleSimplicialSpace.truncation (n + 1) 1).obj X).Obj) :
          objMap f (ofTruncationPt z) =
            ofTruncationPt (objMap ((NUpleSimplicialSpace.truncation (n + 1) 1).map f) z) :=
        congrArg (fun t => t.app (op ⦋0⦌) z)
          (f.naturality (eqToHom (appendZeroFunctor_obj_zeroIndex (n + 1)).symm).op)
      have h := homSpaceToTruncation_comp
        ((Category.id_comp _).trans (Category.comp_id _).symm :
          𝟙 _ ≫ (NUpleSimplicialSpace.truncation (n + 1) 1).map f = _ ≫ 𝟙 _)
        (hp X x) (hp X x') rfl rfl (hq x) (hq x') (hp Y _) (hp Y _)
      have hc : IsCompletion (homSpaceMapOfEq f (hq x) (hq x')) :=
        ⟨hf.1.homSpace _ _, ⟨hf.2.1.1.homSpace _ _, fun K => kanComplex_homSpace_obj kY _ _ _,
          fun i => satisfiesCSS_homSpace (hf.2.1.2.2 i.succ) _ _⟩, hf.2.2.homSpaceMapOfEq _ _⟩
      have ih := IsCompletion.truncation hc (satisfiesCSS_homSpace hX _ _)
      have hw (Z : NUpleSimplicialSpace.{u} (n + 1 + 1)) (kZ : ∀ K, SSet.KanComplex (Z.obj K))
          (z z') := isWeakEquivalence_homSpaceToTruncation (n := n) (Z := Z)
        (fun _ => isWeakEquivalence_id _) (fun _ => kZ _) kZ (hp Z z) (hp Z z')
      have hk (Z : NUpleSimplicialSpace.{u} (n + 1 + 1)) (kZ : ∀ K, SSet.KanComplex (Z.obj K)) :=
        kanComplex_homSpace_obj (X := (NUpleSimplicialSpace.truncation (n + 1) 1).obj Z)
          fun _ => kZ _
      exact (isDwyerKanEquivalence_iff_of_levelwise h.symm (sX.homSpace _ _) (cY.1.homSpace _ _)
        ih.1 ih.2.1.1 (hw X kX _ _) (hw Y kY _ _)
        (hk X kX _ _) (hk Y kY _ _) (fun _ => kanComplex_homSpace_obj kX _ _ _)
        fun _ => kanComplex_homSpace_obj kY _ _ _).2 ih.2.2

end HigherCat
