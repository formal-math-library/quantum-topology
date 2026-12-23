import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Other.Proofs.Lemmas.Category.Karoubi.Rigid
import Canon.Published3.Category.KaroubiRibbon

/-!
# The idempotent completion of a ribbon category

The proofs have their own tensor product, braiding, duals and twists on the idempotent completion of
a ribbon category.  All of them are the official ones.

## Main definitions

* `Published3.Links.KaroubiRibbon.RibbonCategories D`: the ribbon categories with underlying
  category `D`.
* `Published3.Links.KaroubiRibbon.toRibbonStructure D`: the official ribbon structure of a ribbon
  category of the proofs.

## Main results

* `Published3.Links.KaroubiRibbon.karoubiMonoidal_eq`: the tensor products agree, with their
  associators and unitors.
* `Published3.Links.KaroubiRibbon.karoubiRibbonCategory_eq`: the ribbon categories agree.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.Idempotents

namespace Published3.Links.KaroubiRibbon

/-- The ribbon categories with underlying category `D`: a tensor product, a braiding, duals and a
ribbon structure. -/
abbrev RibbonCategories (D : Type u) [Category.{v} D] :=
  Σ (_ : MonoidalCategory D) (_ : BraidedCategory D) (_ : RightRigidCategory D),
    TensorCat.RibbonStructure D

/-- The ribbon structure, in the official sense, of a ribbon category of the proofs. -/
def toRibbonStructure (D : Type u) [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] [Canon.RibbonCategory D] : TensorCat.RibbonStructure D where
  twist := TensorCat.otherTwist D
  isRibbon := TensorCat.isRibbon_otherTwist D

section Ext

variable {D : Type u} [Category.{v} D] {M N : MonoidalCategory D}

/-- Two braidings are equal when their isomorphisms are. -/
private theorem braided_ext (h : M = N) {b : @BraidedCategory D _ M} {b' : @BraidedCategory D _ N}
    (hb : HEq (@BraidedCategory.braiding D _ M b) (@BraidedCategory.braiding D _ N b')) :
    HEq b b' := by
  subst h
  cases b
  cases b'
  cases hb
  rfl

/-- Two exact pairings are equal when their evaluations and coevaluations are. -/
private theorem exactPairing_ext (h : M = N) {X Y : D} {e : @ExactPairing D _ M X Y}
    {e' : @ExactPairing D _ N X Y}
    (hη : HEq (@ExactPairing.coevaluation' D _ M _ _ e) (@ExactPairing.coevaluation' D _ N _ _ e'))
    (hε : HEq (@ExactPairing.evaluation' D _ M _ _ e) (@ExactPairing.evaluation' D _ N _ _ e')) :
    HEq e e' := by
  subst h
  cases e
  cases e'
  cases hη
  cases hε
  rfl

/-- Two choices of duals with the same dual objects are equal when their pairings are. -/
private theorem rightRigid_ext (h : M = N) (d : D → D) {e : ∀ X, @ExactPairing D _ M X (d X)}
    {e' : ∀ X, @ExactPairing D _ N X (d X)} (he : ∀ X, HEq (e X) (e' X)) :
    HEq (@RightRigidCategory.mk D _ M fun X => @HasRightDual.mk D _ M X (d X) (e X))
      (@RightRigidCategory.mk D _ N fun X => @HasRightDual.mk D _ N X (d X) (e' X)) := by
  subst h
  rw [funext fun X => eq_of_heq (he X)]

/-- Two ribbon categories are equal when their tensor products, braidings, duals and twists are. -/
private theorem ribbon_ext (h : M = N) {b : @BraidedCategory D _ M} {b' : @BraidedCategory D _ N}
    (hb : HEq b b') {r : @RightRigidCategory D _ M} {r' : @RightRigidCategory D _ N}
    (hr : HEq r r') {θ : @TensorCat.RibbonStructure D _ M b r}
    {θ' : @TensorCat.RibbonStructure D _ N b' r'}
    (hθ : @TensorCat.RibbonStructure.twist D _ M b r θ =
      @TensorCat.RibbonStructure.twist D _ N b' r' θ') :
    (⟨M, b, r, θ⟩ : RibbonCategories D) = ⟨N, b', r', θ'⟩ := by
  subst h
  cases hb
  cases hr
  cases θ
  cases θ'
  cases hθ
  rfl

end Ext

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- **The tensor product.**  The monoidal structure of the proofs on the idempotent completion of a
monoidal category is the official one. -/
theorem karoubiMonoidal_eq : Canon.karoubiMonoidal C = Karoubi.monoidalCategory := by
  have hl : (Canon.karoubiMonoidalStruct C).leftUnitor = Karoubi.leftUnitor :=
    funext fun P => Iso.ext (Karoubi.hom_ext _ _ (leftUnitor_naturality P.p).symm)
  have hr : (Canon.karoubiMonoidalStruct C).rightUnitor = Karoubi.rightUnitor :=
    funext fun P => Iso.ext (Karoubi.hom_ext _ _ (rightUnitor_naturality P.p).symm)
  have h : Canon.karoubiMonoidalStruct C = Karoubi.monoidalCategoryStruct :=
    congrArg₂ (fun l r => { Canon.karoubiMonoidalStruct C with leftUnitor := l, rightUnitor := r })
      hl hr
  have ext : ∀ {M N : MonoidalCategory (Karoubi C)},
      M.toMonoidalCategoryStruct = N.toMonoidalCategoryStruct → M = N := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩
    rfl
  exact ext h

/-- **The idempotent completion of a ribbon category.**  For every ribbon category `C`, the ribbon
category that the proofs make of the idempotent completion of `C` is the official one: the tensor
products, the braidings, the duals and the ribbon structures agree. -/
theorem karoubiRibbonCategory_eq [BraidedCategory C] [RightRigidCategory C]
    [Canon.RibbonCategory C] :
    (⟨Canon.karoubiMonoidal C, Canon.karoubiBraidedCategory C, Canon.karoubiRightRigidCategory C,
      @toRibbonStructure (Karoubi C) _ (Canon.karoubiMonoidal C) (Canon.karoubiBraidedCategory C)
        (Canon.karoubiRightRigidCategory C) (Canon.karoubiRibbonCategory C)⟩ :
          RibbonCategories (Karoubi C)) =
      ⟨Karoubi.monoidalCategory, Karoubi.braidedCategory, Karoubi.rightRigidCategory,
        IdempotentCompletion.ribbonStructure (toRibbonStructure C)⟩ := by
  have h := karoubiMonoidal_eq C
  refine ribbon_ext h (braided_ext h HEq.rfl) (rightRigid_ext h Karoubi.rightDualObj fun P =>
    exactPairing_ext h HEq.rfl HEq.rfl) ?_
  refine Iso.ext (NatTrans.ext (funext fun P => Karoubi.hom_ext _ _ ?_))
  exact (Canon.RibbonCategory.twist_naturality P.p).symm

end Published3.Links.KaroubiRibbon
