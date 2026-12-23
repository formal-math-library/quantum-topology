import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour

/-!
# Moves of recoloured diagrams

Diagrams that present isotopic ribbon graphs still do so with their colours carried along a
recolouring.

## Main results

* `LatticeConjectures.Skein.isotopicB_mapDiagram`: the moves of diagrams are carried along.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonDiagramB

universe v u v' u'

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {F : C ⥤ V} [F.Braided] {θ : 𝟭 C ≅ 𝟭 C} {θV : 𝟭 V ≅ 𝟭 V}
  (hF : IsRecolouring F θ θV)

/-- Diagrams of isotopic ribbon graphs are carried to diagrams of isotopic ribbon graphs. -/
theorem isotopicB_mapDiagram {X Y : FreeMonoidalCategory (C × Bool)} {D D' : RibbonDiagramB C X Y}
    (h : D.IsotopicB D') : (mapDiagram hF D).IsotopicB (mapDiagram hF D') := by
  induction h with
  | refl f => exact .refl _
  | symm _ h => exact h.symm
  | trans _ _ h h' => exact h.trans h'
  | comp _ _ h h' => exact h.comp h'
  | tensor _ _ h h' => exact h.tensor h'
  | id_comp f => exact .id_comp _
  | comp_id f => exact .comp_id _
  | assoc f g h => exact .assoc _ _ _
  | tensor_id X Y => exact .tensor_id _ _
  | tensor_comp f₁ g₁ f₂ g₂ => exact .tensor_comp _ _ _ _
  | struct_id X => exact IsotopicB.struct_id ((mapRow F).obj X)
  | struct_comp s s' =>
    exact (congrArg (fun s => IsotopicB (.struct s) _) ((mapRow F).map_comp s s')).mpr
      (.struct_comp _ _)
  | struct_tensor s s' =>
    exact (congrArg (fun s => IsotopicB (.struct s) _) (project_map_tensorHom
      (fun a => FreeMonoidalCategory.of (mapSigned F a)) s s')).mpr (.struct_tensor _ _)
  | alpha_naturality f g h => exact .alpha_naturality _ _ _
  | lambda_naturality f => exact .lambda_naturality _
  | rho_naturality f => exact .rho_naturality _
  | coupon_struct s f s' =>
    refine (IsotopicB.coupon_struct _ _ _).trans ?_
    refine (congrArg (fun f => IsotopicB (.coupon _ _ f) _) ?_).mpr (.refl _)
    refine (conj_eqToHom_iff_heq' _ _ _ _).2 (HEq.trans ?_ (heq_of_eq
      ((F.map_comp _ _).trans (congrArg (F.map _ ≫ ·) (F.map_comp _ _))).symm))
    exact heq_comp (hF.obj_mapRow _).symm (hF.obj_mapRow _).symm (hF.obj_mapRow _).symm
      (hF.map_project s).symm (heq_comp (hF.obj_mapRow _).symm (hF.obj_mapRow _).symm
        (hF.obj_mapRow _).symm ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))
        (hF.map_project s').symm)
  | crossing_crossingInv X Y => exact .crossing_crossingInv _ _
  | crossingInv_crossing X Y => exact .crossingInv_crossing _ _
  | crossing_naturality f g => exact .crossing_naturality _ _
  | hexagon_forward X Y Z => exact .hexagon_forward _ _ _
  | hexagon_reverse X Y Z => exact .hexagon_reverse _ _ _
  | twist_twistInv X => exact .twist_twistInv _
  | twistInv_twist X => exact .twistInv_twist _
  | twist_naturality f => exact .twist_naturality _
  | twist_tensor X Y => exact .twist_tensor _ _
  | cup_cap V => exact .cup_cap _
  | cap_cup V => exact .cap_cup _
  | twist_cup V => exact .twist_cup _

end LatticeConjectures.Skein
