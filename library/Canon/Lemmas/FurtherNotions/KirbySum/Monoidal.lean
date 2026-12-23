/-
The braided monoidal category of relative 2-handlebodies up to 2-equivalence.
-/
import Canon.Lemmas.FurtherNotions.KirbySum.Braiding
import Canon.Lemmas.FurtherNotions.KirbySum.Value

/-!
# The boundary connected sum as a tensor product

The Kirby tangle of a boundary connected sum is the tensor product of the two Kirby tangles.  So
relative 2-handlebodies up to 2-equivalence form a braided monoidal category with the boundary
connected sum as tensor product, and this category is equivalent to `Kirby.HandlebodyCat` as a
braided monoidal category.

## Main results

* `FurtherNotions.RelativeHandlebody.kirbyTangle_beside`: the Kirby tangle of a boundary connected sum.
* `FurtherNotions.RelativeHandlebody.Genus.homMk_tensorHom_homMk`: the tensor product of morphisms is
  the boundary connected sum.
* `FurtherNotions.RelativeHandlebody.Genus.homMk_eq_braiding_hom`: the braiding is given by a crossing
  of two bundles of strands.
* `FurtherNotions.RelativeHandlebody.Genus.braided_handlebodyEquivalence`: the equivalence of relative
  2-handlebodies with Kirby tangles is one of braided monoidal categories.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat TangleB

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t s' t' : ℕ}

/-- **The Kirby tangle of a boundary connected sum** is the tensor product of the two Kirby
tangles. -/
theorem kirbyTangle_beside (W : Handlebody s t) (W' : Handlebody s' t') :
    kirbyTangle (W.beside W') = pairsTensor (kirbyTangle W) (kirbyTangle W') := by
  have h := Handlebody.HasVal.beside ((hasVal_iff_kirbyTangle W _).2 rfl)
    ((hasVal_iff_kirbyTangle W' _).2 rfl)
  rw [Combination.beside_of] at h
  exact linear_of_injective ((hasVal_iff_kirbyTangle _ _).1 h).symm

/-- Classes of relative 2-handlebodies side by side. -/
def HandlebodyClass.beside (f : HandlebodyClass s t) (g : HandlebodyClass s' t') :
    HandlebodyClass (s + s') (t + t') :=
  Quot.map₂ Handlebody.beside (fun _ _ _ h => .beside (.refl _) h)
    (fun _ _ _ h => .beside h (.refl _)) f g

namespace Genus

/-- The genera are added, and the tensor product of two morphisms is their boundary connected
sum. -/
instance : MonoidalCategoryStruct Genus where
  tensorObj s t := ⟨s.handles + t.handles⟩
  tensorUnit := ⟨0⟩
  tensorHom f g := HandlebodyClass.beside f g
  whiskerLeft s _ _ f := HandlebodyClass.beside (𝟙 s) f
  whiskerRight f t := HandlebodyClass.beside f (𝟙 t)
  associator _ _ _ := eqToIso (congrArg Genus.mk (Nat.add_assoc _ _ _))
  leftUnitor _ := eqToIso (congrArg Genus.mk (Nat.zero_add _))
  rightUnitor _ := eqToIso (congrArg Genus.mk (Nat.add_zero _))

/-- The tensor product of two morphisms is given by the boundary connected sum. -/
theorem homMk_tensorHom_homMk {s t s' t' : Genus} (W : Handlebody s.handles t.handles)
    (W' : Handlebody s'.handles t'.handles) : (homMk W ⊗ₘ homMk W') = homMk (W.beside W') :=
  rfl

/-- The equivalence with the category of Kirby tangles takes boundary connected sums to tensor
products. -/
def inducingData : Monoidal.InducingFunctorData handlebodyEquivalence.functor where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  tensorHom_eq f g := by
    obtain ⟨W, rfl⟩ := surjective_homMk f
    obtain ⟨W', rfl⟩ := surjective_homMk g
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact HandlebodyCat.hom_ext (kirbyTangle_beside W W')
  whiskerLeft_eq _ _ _ f := by
    obtain ⟨W, rfl⟩ := surjective_homMk f
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact HandlebodyCat.hom_ext ((kirbyTangle_beside _ W).trans
      (congrArg (pairsTensor · (kirbyTangle W)) (isKirbyValue_kirbyTangle.cylinder _)))
  whiskerRight_eq f _ := by
    obtain ⟨W, rfl⟩ := surjective_homMk f
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact HandlebodyCat.hom_ext ((kirbyTangle_beside W _).trans
      (congrArg (pairsTensor (kirbyTangle W)) (isKirbyValue_kirbyTangle.cylinder _)))
  associator_eq X Y Z := by
    have h (A B C : HandlebodyCat) : (((Iso.refl ((A ⊗ B) ⊗ C)).symm ≪≫
        ((Iso.refl (A ⊗ B)).symm ⊗ᵢ Iso.refl C)) ≪≫ α_ A B C ≪≫
          (Iso.refl A ⊗ᵢ Iso.refl (B ⊗ C)) ≪≫ Iso.refl (A ⊗ B ⊗ C)).hom = (α_ A B C).hom := by
      simp
    exact (eqToHom_map handlebodyEquivalence.functor
      (congrArg Genus.mk (Nat.add_assoc X.handles Y.handles Z.handles))).trans
        (h (.mk X.handles) (.mk Y.handles) (.mk Z.handles)).symm
  leftUnitor_eq X := by
    have h (A : HandlebodyCat) : (((Iso.refl (𝟙_ HandlebodyCat ⊗ A)).symm ≪≫
        ((Iso.refl (𝟙_ HandlebodyCat)).symm ⊗ᵢ Iso.refl A)) ≪≫ λ_ A).hom = (λ_ A).hom := by
      simp
    exact (eqToHom_map handlebodyEquivalence.functor
      (congrArg Genus.mk (Nat.zero_add X.handles))).trans (h (.mk X.handles)).symm
  rightUnitor_eq X := by
    have h (A : HandlebodyCat) : (((Iso.refl (A ⊗ 𝟙_ HandlebodyCat)).symm ≪≫
        (Iso.refl A ⊗ᵢ (Iso.refl (𝟙_ HandlebodyCat)).symm)) ≪≫ ρ_ A).hom = (ρ_ A).hom := by
      simp
    exact (eqToHom_map handlebodyEquivalence.functor
      (congrArg Genus.mk (Nat.add_zero X.handles))).trans (h (.mk X.handles)).symm

/-- **Relative 2-handlebodies up to 2-equivalence form a monoidal category** with the boundary
connected sum as tensor product. -/
instance : MonoidalCategory Genus :=
  Monoidal.induced handlebodyEquivalence.functor inducingData

instance monoidal_handlebodyEquivalence : handlebodyEquivalence.functor.Monoidal :=
  Monoidal.fromInducedMonoidal handlebodyEquivalence.functor inducingData

/-- **The braiding** of the category of relative 2-handlebodies up to 2-equivalence. -/
instance : BraidedCategory Genus :=
  .ofFullyFaithful handlebodyEquivalence.functor

/-- **Relative 2-handlebodies and Kirby tangles form equivalent braided monoidal categories.** -/
instance braided_handlebodyEquivalence : handlebodyEquivalence.functor.Braided where
  braided X Y := by
    rw [show handlebodyEquivalence.functor.map (β_ X Y).hom = _ from
      handlebodyEquivalence.functor.map_preimage _]
    simp

/-- **The braiding** is given by the relative 2-handlebodies without 1-handles whose 2-handles run
along a crossing of two bundles of strands, the first over the second. -/
theorem homMk_eq_braiding_hom {s t a c : ℕ} {v w : List Bool} (hv : v.length = 2 * s)
    (hw : w.length = 2 * t) {S : FramedTangleB a c}
    (hS : FT.IsMember (β_ (FT.of v) (FT.of w)).hom S) {W : Handlebody (s + t) (t + s)}
    (hW : W.IsBuiltFrom 0 (fun _ => 0) S) :
    (homMk W : Genus.mk (s + t) ⟶ ⟨t + s⟩) = (β_ (Genus.mk s) ⟨t⟩).hom := by
  apply handlebodyEquivalence.functor.map_injective
  rw [Functor.map_braiding]
  refine HandlebodyCat.hom_ext ((linear_of_injective
    ((hasVal_iff_kirbyTangle W _).1 (hW.hasVal_braiding hv hw hS))).symm.trans ?_)
  exact (congrArg HandlebodyCat.tangle ((Category.id_comp _).trans (Category.comp_id
    (β_ (HandlebodyCat.mk s) (HandlebodyCat.mk t)).hom))).symm

end Genus

end FurtherNotions.RelativeHandlebody

end
