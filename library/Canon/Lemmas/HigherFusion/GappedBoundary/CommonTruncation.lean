/-
The truncation of a framed theory depends on the bordisms of dimensions one to three alone.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.SameTruncation
import Canon.HigherFusion.GappedBoundary.Truncation
import Canon.Lemmas.Bordism.Higher.EmptyComponents
import Canon.Lemmas.FurtherTheory.BordismLooping.StrictModels
import Canon.Lemmas.HigherFusion.GappedBoundary.ObjectSub

/-!
# Theories with the same truncation

The bordisms of dimensions one to three are the framed bordisms all of whose objects are empty
0-manifolds. The loops at the empty manifold are the same there as in all framed bordisms. So two
theories that agree, up to equivalence, on these bordisms have the same truncation, up to
equivalence.

* `HigherFusion.isIso_loopGammaMap`: a full part has all the loops.
* `HigherFusion.exists_truncation_span`: one functor gives both truncations, by equivalences of
  targets.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open Supplements CobordismLow.DualLink

noncomputable section

universe u

namespace HigherFusion

section Loops

variable {n : ℕ} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- A part of a symmetric monoidal higher category that consists of path components, and contains
the arrows with both ends in it, has all the loops at its objects. -/
theorem isIso_loopGammaMap (f : B ⟶ A) (hf : ∀ m M, IsComponentInclusion ((f.app m).app M))
    (hmem : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
      (z : (((A.obj m).curry _⦋1⦌).obj K) _⦋0⦌),
      (∀ j : Fin 2,
        (((A.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app K).app (op ⦋0⦌) z ∈
          Set.range ((((curryMap (f.app m)).app (op ⦋0⦌)).app K).app (op ⦋0⦌))) →
      z ∈ Set.range ((((curryMap (f.app m)).app (op ⦋1⦌)).app K).app (op ⦋0⦌)))
    {e : (B.obj (0 : ℕ)).Obj} {e' : (A.obj (0 : ℕ)).Obj} (h : objMap (f.app (0 : ℕ)) e = e') :
    IsIso (loopGammaMap 1 f h) := by
  have (m : SegalGamma) : IsIso ((loopGammaMap 1 f h).app m) := by
    have (K : (Fin n → SimplexCategory)ᵒᵖ) : IsIso (((loopGammaMap 1 f h).app m).app K) :=
      FullSub.isIso_homSpaceMapOfEq (f.app m) (objMap_app_gammaBase_of_eq f h m)
        (objMap_app_gammaBase_of_eq f h m) (hf m) K (hmem m K)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The part of a symmetric monoidal higher category on a class of objects that is closed under
paths has all the loops at its objects. -/
theorem isIso_loopGammaMap_ι {p : Set (A.obj (1 : ℕ)).Obj}
    (hp : ∀ a b, SSet.π₀.mk a = SSet.π₀.mk b → a ∈ p → b ∈ p)
    {e : ((subGamma A p Set.univ).obj (0 : ℕ)).Obj} {e' : (A.obj (0 : ℕ)).Obj}
    (h : objMap ((subGamma.ι A p Set.univ).app (0 : ℕ)) e = e') :
    IsIso (loopGammaMap 1 (subGamma.ι A p Set.univ) h) :=
  isIso_loopGammaMap _ (ObjectSub.isComponentInclusion_ι A p hp) (ObjectSub.mem_range_ι_of_ends A p)
    h

end Loops

section Truncations

variable {n : ℕ} {F F' A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

private theorem loopGammaMap_comp (f : F' ⟶ F) (g : F ⟶ A) {fg : F' ⟶ A} (hfg : f ≫ g = fg)
    {e : (F'.obj (0 : ℕ)).Obj} {e' : (F.obj (0 : ℕ)).Obj} {e'' : (A.obj (0 : ℕ)).Obj}
    (h : objMap (f.app (0 : ℕ)) e = e') (h' : objMap (g.app (0 : ℕ)) e' = e'')
    (h'' : objMap (fg.app (0 : ℕ)) e = e'') :
    loopGammaMap 1 f h ≫ loopGammaMap 1 g h' = loopGammaMap 1 fg h'' := by
  subst hfg
  exact NatTrans.ext (funext fun m => (iteratedLoopingMap_comp 1 (f.app m) (g.app m)
    (objMap_app_gammaBase_of_eq f h m) (objMap_app_gammaBase_of_eq g h' m)
    (objMap_app_gammaBase_of_eq (f ≫ g) h'' m)).symm)

/-- Theories that agree, up to equivalence, on a part of the source that has all the loops at `e`
have the same truncation at `e`, up to equivalence. -/
theorem exists_truncation_span_of_isIso (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    {Z Z' : (symmMonoidalFun F A).Obj} (j : F' ⟶ F)
    (h : SSet.π₀.mk ((symmMonoidalFun.restrictAlong j A).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((symmMonoidalFun.restrictAlong j A).app (op ⦋0⦌) Z'))
    {e : (F.obj (0 : ℕ)).Obj} {e' : (F'.obj (0 : ℕ)).Obj} (he : objMap (j.app (0 : ℕ)) e' = e)
    (_ : IsIso (loopGammaMap 1 j he)) :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (t : loopGamma 1 F e ⟶ W)
      (a : W ⟶ truncationTarget e Z) (a' : W ⟶ truncationTarget e Z'),
      (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((a'.app m).app K)) ∧
          symmMonoidalFun.ofNatTrans (t ≫ a) = truncation e Z ∧
            symmMonoidalFun.ofNatTrans (t ≫ a') = truncation e Z' := by
  obtain ⟨β, h₀, h₁⟩ := FurtherTheory.exists_homotopy_strictify kA h
  have key {i : Fin 2} {g : F ⟶ symmMonoidalFun.resolution A} (hg : β ≫ pathGamma.ev _ i = j ≫ g) :
      objMap ((pathGamma.ev (symmMonoidalFun.resolution A) i).app (0 : ℕ))
        (objMap (β.app (0 : ℕ)) e') = objMap (g.app (0 : ℕ)) e :=
    (congrArg (fun t => objMap (t.app (0 : ℕ)) e') hg).trans (congrArg (objMap (g.app (0 : ℕ))) he)
  have hw {i : Fin 2} {g : F ⟶ symmMonoidalFun.resolution A} (hg : β ≫ pathGamma.ev _ i = j ≫ g)
      (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
      IsWeakEquivalence (((loopGammaMap 1 (pathGamma.ev _ i) (key hg)).app m).app K) :=
    isWeakEquivalence_iteratedLoopingMap_app 1 _ (objMap_app_gammaBase_of_eq _ (key hg) m)
      (fun _ => kanComplex_pathSpace _) (fun _ => inferInstance)
        (fun _ => isWeakEquivalence_pathSpace_ev _ i) K
  have hc {i : Fin 2} {g : F ⟶ symmMonoidalFun.resolution A} (hg : β ≫ pathGamma.ev _ i = j ≫ g) :
      (inv (loopGammaMap 1 j he) ≫ loopGammaMap 1 β rfl) ≫
          loopGammaMap 1 (pathGamma.ev _ i) (key hg) = loopGammaMap 1 g rfl := by
    rw [Category.assoc, IsIso.inv_comp_eq]
    exact (loopGammaMap_comp β _ hg rfl (key hg) (congrArg (objMap (g.app (0 : ℕ))) he)).trans
      (loopGammaMap_comp j g rfl he rfl _).symm
  have k₀ := h₀.trans (symmMonoidalFun.strictify_precomp j Z)
  have k₁ := h₁.trans (symmMonoidalFun.strictify_precomp j Z')
  exact ⟨_, _, _, _, hw k₀, hw k₁, congrArg symmMonoidalFun.ofNatTrans (hc k₀),
    congrArg symmMonoidalFun.ofNatTrans (hc k₁)⟩

end Truncations

/-- The empty 0-manifolds are closed under paths of framed bordisms. -/
theorem mem_emptyObjects_of_π₀_mk_eq (a b : Obj ((PBordFrGamma 3 3).obj (1 : ℕ)))
    (h : SSet.π₀.mk a = SSet.π₀.mk b)
    (ha : a ∈ {x : Obj ((PBordFrGamma 3 3).obj (1 : ℕ)) | x.1.2 = fun _ => ∅}) :
    b ∈ {x : Obj ((PBordFrGamma 3 3).obj (1 : ℕ)) | x.1.2 = fun _ => ∅} :=
  funext fun β => (PBordStrGamma.eq_empty_iff_of_π₀_mk_eq h β).1 (congrFun ha β)

/-- Every tuple without entries is a tuple of bordisms of dimensions one to three. -/
theorem exists_objMap_ι_emptyObjects (e : Obj ((PBordFrGamma 3 3).obj (0 : ℕ))) :
    ∃ e₀, objMap
      ((subGamma.ι (PBordFrGamma 3 3) {x | x.1.2 = fun _ => ∅} Set.univ).app (0 : ℕ)) e₀ = e :=
  (ObjectSub.mem_range_ι_iff (PBordFrGamma 3 3) {x | x.1.2 = fun _ => ∅} (0 : ℕ)
    (op (zeroIndex 3)) e).2 fun _ _ => funext fun _ => Set.iUnion_eq_empty.2 fun β => β.elim0

/-- **The truncation of a framed theory is determined by the bordisms of dimensions one to three.**
If two theories have the same truncation, one functor gives the truncations of both, by equivalences
of targets. -/
theorem exists_truncation_span {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    {T T' : (symmMonoidalFun (PBordFrGamma 3 3) A).Obj} (h : HaveSameTruncation T T')
    (e : Obj ((PBordFrGamma 3 3).obj (0 : ℕ))) :
    ∃ (W : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (t : loopGamma 1 (PBordFrGamma 3 3) e ⟶ W)
      (a : W ⟶ truncationTarget e T) (a' : W ⟶ truncationTarget e T'),
      (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((a'.app m).app K)) ∧
          symmMonoidalFun.ofNatTrans (t ≫ a) = truncation e T ∧
            symmMonoidalFun.ofNatTrans (t ≫ a') = truncation e T' := by
  obtain ⟨e₀, he⟩ := exists_objMap_ι_emptyObjects e
  exact exists_truncation_span_of_isIso kA _ h he
    (isIso_loopGammaMap_ι mem_emptyObjects_of_π₀_mk_eq he)

end HigherFusion
