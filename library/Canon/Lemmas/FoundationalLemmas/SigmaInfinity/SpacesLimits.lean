import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesProducts
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Cocomplete
import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# Small limits of spaces

The opposite of the infinity-category of spaces has coproducts, the products of spaces.  If every
cospan of spaces has a final cone, it has pushouts too, hence all small colimits (Lurie, *Higher
topos theory*, Proposition 4.4.3.2), so every small diagram of spaces has a final cone.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_of_cospans`: final cones on small
  diagrams of spaces, from those on cospans.
-/

universe w v

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

open InfinityCat (IsFinalCone HasColimitsOfShape)

variable {K X : SSet.{v}} [Quasicategory X]

/-- Final cones on the diagrams of shape `K.op` give colimits of shape `K` in the opposite. -/
theorem hasColimitsOfShape_op_of_isFinalCone
    (h : ∀ p : K.op ⟶ X, ∃ (c : K.op ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y) :
    HasColimitsOfShape K X.op := fun p => by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨k, y, k₁, k₀, hk⟩ := h (LeftExactCone.unopMap p)
  obtain ⟨c, hc, hy⟩ := InfinityCat.exists_coneCylinder_eq k y k₀ k₁
  obtain ⟨d, -, hd⟩ := LeftExactCone.exists_cocone_opMap _ c
  have e : LeftExactCone.opMap (LeftExactCone.unopMap p) = p := by
    rw [LeftExactCone.opMap, LeftExactCone.opFunctor_map_unopMap, ← Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp]
  exact ⟨coconeCylinder d, coconeApex d, (SSet.ι₀_coconeCylinder d).trans e,
    InfinityCat.isColimitCocone_of_sset
      (hd.2 ((InfinityCat.isLimitCone_iff_isFinalCone c).2 (by rw [hc, hy]; exact hk)))⟩

/-- A colimit cocone under the opposite of a diagram gives a final cone on the diagram. -/
theorem exists_isFinalCone_of_coconeSpace (p : K ⟶ X)
    (h : ∃ c : (coconeSpace (opFunctor.map p)) _⦋0⦌, SSet.IsColimitCocone c) :
    ∃ (c : K ⊗ Δ[1] ⟶ X) (y : X _⦋0⦌), ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y := by
  obtain ⟨c', hc'⟩ := h
  obtain ⟨c, rfl⟩ : ∃ c : (coneSpace p) _⦋0⦌,
      (coneOpIso K p).hom.app _ (opObjEquiv.symm c) = c' :=
    ⟨opObjEquiv ((coneOpIso K p).inv.app _ c'), by
      rw [Equiv.symm_apply_apply]
      exact ConcreteCategory.congr_hom (Iso.inv_hom_id_app (coneOpIso K p) (op ⦋0⦌)) c'⟩
  exact ⟨_, _, InfinityCat.ι₁_coneCylinder c, InfinityCat.ι₀_coneCylinder c,
    (InfinityCat.isLimitCone_iff_isFinalCone c).1
      ((SSet.isLimitCone_iff_isColimitCocone_coneOpIso K p c).2 hc')⟩

/-- **Spaces have small limits**, as soon as they have final cones on cospans. -/
theorem exists_isFinalCone_spaces_of_cospans
    (hcospan : ∀ p : (Λ[2, 2] : SSet.{w + 1}) ⟶ infinityCategoryOfSpaces.{w},
      ∃ (c : (Λ[2, 2] : SSet.{w + 1}) ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w})
        (y : infinityCategoryOfSpaces.{w} _⦋0⦌),
        ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y)
    (L : SSet.{w + 1}) (hL : ∀ n, Small.{w} (L.obj n)) (p : L ⟶ infinityCategoryOfSpaces.{w}) :
    ∃ (c : L ⊗ Δ[1] ⟶ infinityCategoryOfSpaces.{w}) (y : infinityCategoryOfSpaces.{w} _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ IsFinalCone c y := by
  have := quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory infinityCategoryOfSpaces.{w}.op := SSet.JoyalHorn.quasicategory_op
  have hpush : HasColimitsOfShape
      (pushout InfinityCat.intervalZero.{w + 1} InfinityCat.intervalZero.{w + 1})
      infinityCategoryOfSpaces.{w}.op :=
    InfinityCat.hasColimitsOfShape_of_iso_shape
      (InfinityCat.squareSpanIsoPushout ≪≫ InfinityCat.squareSpanIsoHorn ≪≫
        InfinityCat.spanOpIso)
      (hasColimitsOfShape_op_of_isFinalCone (by rw [LeftExactCone.op_op]; exact hcospan))
  refine exists_isFinalCone_of_coconeSpace p
    (InfinityCat.exists_isColimitCocone_of_small.{w} (fun J _ q => ?_) (fun q => ?_) L.op
      (fun n => small_map opObjEquiv) _)
  · obtain ⟨h, x, h₀, hh⟩ := hasColimitsOfShape_sigma_point_op_spaces J q
    exact ⟨_, (InfinityCat.isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x h₀ hh.1).1 hh⟩
  · obtain ⟨h, x, h₀, hh⟩ := hpush q
    exact ⟨_, (InfinityCat.isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x h₀ hh.1).1 hh⟩

end FoundationalLemmas.SigmaInfinity

end
