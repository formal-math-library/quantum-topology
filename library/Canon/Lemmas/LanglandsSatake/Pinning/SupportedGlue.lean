import Canon.Lemmas.LanglandsStatement.Semipurity.OpenDirectImage

/-!
# Maps of sheaves of modules given on the sections supported in the opens of a cover

For a cover by opens `U i` a map out of a sheaf of modules is the same as compatible maps out of
its sections supported in each `U i`.

## Main results

* `LanglandsSatake.hom_ext_sectionsSupportedIn`: the map is determined.
* `LanglandsSatake.exists_hom_of_sectionsSupportedIn`: it exists.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules LanglandsStatement

namespace LanglandsSatake

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {A B : SheafOfModules.{u} R} {ι : Type u} (U : ι → Opens X) (hU : ∀ x, ∃ i, x ∈ U i)

include hU in
/-- Maps that agree on the sections supported in each open of a cover are equal. -/
theorem hom_ext_sectionsSupportedIn {g g' : A ⟶ B}
    (h : ∀ i, sectionsSupportedInι A (U i) ≫ g = sectionsSupportedInι A (U i) ≫ g') : g = g' := by
  refine hom_ext_stalkAb fun x => ?_
  obtain ⟨i, hi⟩ := hU x
  have := isIso_stalkAb_sectionsSupportedInι A hi
  rw [← cancel_epi ((stalkAb R x).map (sectionsSupportedInι A (U i))), ← Functor.map_comp,
    ← Functor.map_comp, h i]

include hU in
/-- **Compatible maps out of the sections supported in the opens of a cover glue.** -/
theorem exists_hom_of_sectionsSupportedIn (φ : ∀ i, sectionsSupportedIn A (U i) ⟶ B)
    (h : ∀ i j, sectionsSupportedInOfLE A (inf_le_left : U i ⊓ U j ≤ U i) ≫ φ i =
      sectionsSupportedInOfLE A (inf_le_right : U i ⊓ U j ≤ U j) ≫ φ j) :
    ∃ g : A ⟶ B, ∀ i, sectionsSupportedInι A (U i) ≫ g = φ i := by
  let F : TopCat.Sheaf AddCommGrpCat X := ⟨_, B.isSheaf⟩
  have hcov : ∀ W : Opens X, W ≤ iSup fun i => U i ⊓ W := fun W x hx => by
    obtain ⟨i, hi⟩ := hU x
    exact Opens.mem_iSup.2 ⟨i, hi, hx⟩
  have hφ : ∀ i {V W : Opens X} (hVW : V ≤ W) (t : (sectionsSupportedIn A (U i)).val.obj (op W)),
      restrictSection B hVW ((φ i).val.app (op W) t) =
        (φ i).val.app (op V) (restrictSection (sectionsSupportedIn A (U i)) hVW t) :=
    fun i _ _ hVW t => restrictSection_app (φ i) hVW t
  have key : ∀ i j {V : Opens X} (hi : V ≤ U i) (hj : V ≤ U j) (a : A.val.obj (op V)),
      (φ i).val.app (op V) ⟨a, fun _ hx hxU => absurd (hi hx) hxU⟩ =
        (φ j).val.app (op V) ⟨a, fun _ hx hxU => absurd (hj hx) hxU⟩ := fun i j V hi hj a =>
    congrArg (fun ψ : sectionsSupportedIn A (U i ⊓ U j) ⟶ B => ψ.val.app (op V)
      ⟨a, fun _ hx hxU => absurd ⟨hi hx, hj hx⟩ hxU⟩) (h i j)
  have hglue : ∀ (W : Opens X) (s : A.val.obj (op W)), ∃! t : B.val.obj (op W),
      ∀ i, restrictSection B (inf_le_right : U i ⊓ W ≤ W) t =
        (toDirectImage (φ i)).val.app (op W) s := fun W s => by
    refine F.existsUnique_gluing' (fun i => U i ⊓ W) W (fun i => homOfLE inf_le_right) (hcov W)
      (fun i => (toDirectImage (φ i)).val.app (op W) s) fun i j => ?_
    let V := (U i ⊓ W) ⊓ (U j ⊓ W)
    change restrictSection B (inf_le_left : V ≤ U i ⊓ W) ((φ i).val.app _ (toSupported _ A s)) =
      restrictSection B (inf_le_right : V ≤ U j ⊓ W) ((φ j).val.app _ (toSupported _ A s))
    rw [hφ, hφ]
    refine Eq.trans ?_ ((key i j (inf_le_left.trans inf_le_left : V ≤ U i)
      (inf_le_right.trans inf_le_left : V ≤ U j)
        (restrictSection A (inf_le_left.trans inf_le_right : V ≤ W) s)).trans ?_)
    · exact congrArg ((φ i).val.app (op V))
        (Subtype.ext (restrictSection_restrictSection A _ _ s))
    · exact congrArg ((φ j).val.app (op V))
        (Subtype.ext (restrictSection_restrictSection A _ _ s).symm)
  choose t ht huniq using hglue
  refine ⟨⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom (AddMonoidHom.mk' (t W.unop) fun a b => ?_)
      naturality := fun W W' g => ?_ } fun W r a => ?_⟩, fun i => ?_⟩
  · refine (huniq W.unop (a + b) _ fun i => ?_).symm
    rw [map_add, ht, ht]
    exact (((toDirectImage (φ i)).val.app W).hom.map_add a b).symm
  · ext a
    refine (huniq W'.unop (restrictSection A g.unop.le a) (restrictSection B g.unop.le (t W.unop a))
      fun i => ?_).symm
    refine ((restrictSection_restrictSection B _ _ _).trans
      (restrictSection_restrictSection B (inf_le_inf_left (U i) g.unop.le)
        (inf_le_right : U i ⊓ W.unop ≤ W.unop) _).symm).trans ?_
    refine (congrArg (restrictSection B _) (ht W.unop a i)).trans ?_
    exact (PresheafOfModules.naturality_apply (toDirectImage (φ i)).val g a).symm
  · refine (huniq W.unop (r • a) _ fun i => ?_).symm
    refine (PresheafOfModules.map_smul B.val (homOfLE inf_le_right).op r (t W.unop a)).trans ?_
    exact (congrArg _ (ht W.unop a i)).trans
      ((((toDirectImage (φ i)).val.app W).hom.map_smul r a)).symm
  · refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W => ?_)
    obtain ⟨W⟩ := W
    refine ModuleCat.hom_ext (LinearMap.ext fun s => ?_)
    change t W s.1 = (φ i).val.app (op W) s
    refine (huniq W s.1 _ fun j => ?_).symm
    refine (hφ i inf_le_right s).trans ?_
    let V := U j ⊓ W
    have hs : restrictSection A (inf_le_right : V ≤ W) s.1 ∈
        (supportedInSubmodule A (U i ⊓ U j)).obj (op V) := fun x hx hxU => by
      obtain ⟨V', hV', hxV', h0⟩ := s.2 x hx.2 fun hxi => hxU ⟨hxi, hx.1⟩
      refine ⟨V' ⊓ V, inf_le_right, ⟨hxV', hx⟩, ?_⟩
      rw [restrictSection_restrictSection,
        ← restrictSection_restrictSection A (inf_le_left : V' ⊓ V ≤ V') hV', h0, map_zero]
    exact congrArg (fun ψ : sectionsSupportedIn A (U i ⊓ U j) ⟶ B => ψ.val.app (op V) ⟨_, hs⟩)
      (h i j)

end LanglandsSatake

end
