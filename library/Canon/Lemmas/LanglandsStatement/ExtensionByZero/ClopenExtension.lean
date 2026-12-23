import Canon.ClassicalLanglands.DModule.ComponentShift
import Canon.LanglandsStatement.ExtensionByZero

/-!
# Extension by zero from a closed open

For an open and closed `W`, restricting to `W` and extending is taking the sections supported
in `W`.

## Main results

* `LanglandsStatement.extendFromOpenSupportedIso`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite ClassicalLanglands

namespace LanglandsStatement

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {W : Opens X}

/-- A section supported in a closed open vanishes on the complement. -/
theorem resHom_compl_eq_zero (hW : IsClosed (W : Set X)) (M : SheafOfModules.{u} R) {V : Opens X}
    {s : M.val.obj (op V)} (hs : s ∈ (supportedInSubmodule M W).obj (op V)) :
    resHom M (inf_le_right : (⟨(W : Set X)ᶜ, hW.isOpen_compl⟩ : Opens X) ⊓ V ≤ V) s = 0 := by
  choose U hU hxU hs0 using fun x : ((⟨(W : Set X)ᶜ, hW.isOpen_compl⟩ : Opens X) ⊓ V : Opens X) =>
    hs x.1 x.2.2 x.2.1
  refine TopCat.Sheaf.eq_of_locally_eq' (⟨M.val.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
    (fun x => (⟨(W : Set X)ᶜ, hW.isOpen_compl⟩ : Opens X) ⊓ U x) _
    (fun x => homOfLE (inf_le_inf_left _ (hU x))) (fun y hy => ?_) _ 0 fun x => ?_
  · exact Opens.mem_iSup.2 ⟨⟨y, hy⟩, hy.1, hxU ⟨y, hy⟩⟩
  · refine (resHom_resHom M _ inf_le_right s).trans ?_
    rw [← resHom_resHom M (inf_le_right : (⟨(W : Set X)ᶜ, _⟩ : Opens X) ⊓ U x ≤ U x) (hU x)]
    exact ((congrArg (resHom M _) (hs0 x)).trans (map_zero _)).trans (map_zero _).symm

/-- For an open and closed `W`, the extension from `W` is the subsheaf of sections supported
in `W`. -/
def extendFromOpenSupportedIso (hW : IsClosed (W : Set X)) (M : SheafOfModules.{u} R) :
    (extendFromOpen W R).obj M ≅ sectionsSupportedIn M W where
  hom := homOfApp (M := (extendFromOpen W R).obj M) (N := sectionsSupportedIn M W)
    (fun V => AddMonoidHom.mk'
      (fun s => (⟨extendByZeroApp R hW M V s, fun x hx hxW =>
        ⟨(⟨(W : Set X)ᶜ, hW.isOpen_compl⟩ : Opens X) ⊓ V, inf_le_right, ⟨hxW, hx⟩,
          res_compl_extendByZeroApp R hW M V s⟩⟩ : (sectionsSupportedIn M W).val.obj (op V)))
      fun s t => Subtype.ext (map_add _ s t))
    (fun {_ _} h s => Subtype.ext
      (PresheafOfModules.naturality_apply (extendFromClopenSection R hW M).val (homOfLE h).op s))
    (fun V r s => Subtype.ext (((extendFromClopenSection R hW M).val.app (op V)).hom.map_smul r s))
  inv := sectionsSupportedInι M W ≫ (extendFromOpenUnit W R).app M
  hom_inv_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
    LinearMap.ext fun (s : M.val.obj (op (W ⊓ V.unop))) => res_extendByZeroApp R hW M V.unop s
  inv_hom_id := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
    LinearMap.ext fun s => Subtype.ext (by
      refine sheafOfModules_ext_clopen R hW M (V := V.unop) ?_ ?_
      · exact res_extendByZeroApp R hW M V.unop _
      · exact (res_compl_extendByZeroApp R hW M V.unop _).trans
          (resHom_compl_eq_zero hW M s.2).symm)

end LanglandsStatement
