import Canon.Lemmas.FurtherProofs.EmergentFermions.DijkgraafWitten.Comparison

/-!
# Associativity cells of graded 2-vector spaces in the delooping of a fermion

If the associator of the delooping has no charge on the image of the group, then the comparison of
tensor products respects the associators of graded 2-vector spaces with one summand.

## Main definitions and results

* `FurtherProofs.EmergentFermions.OneSummand.assocJoin`: the associativity cells.
* `FurtherProofs.EmergentFermions.OneSummand.assocJoin_natural`: they are natural.
-/

universe w v u

open CategoryTheory HigherFusion Limits
open scoped Bicategory CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions.OneSummand

open StepDelooping StepDelooping.Point FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [HasFiniteBiproducts M]
  {F : FermionLines M} (P : LineCrossing F) {K : Type w} [Group K] {c : CentralInvolution K}
  (hc : c.elt ≠ 1) {x : AssociatorCochain c} {G : Type} [Group G] {a : (Fin 4 → G) → ℂˣ}
  {ha : IsNormalizedCocycle a} {s : G →* K} (hx : ∀ g h k : G, x.charge (s g) (s h) (s k) = 0)
  {X Y Z X' Y' Z' : (oneSummand a ha).Obj}

/-- The point of an associator. -/
def linePoint (X Y Z : (oneSummand a ha).Obj) :
    Point ((tensorAssociator P x).assocApp (point s c F X) (point s c F Y) (point s c F Z)) :=
  assocPoint P x (hx _ _ _)

local instance {α β : Type} [Unique α] [Unique β] : Unique (α × β) := .mk' _

/-- The associativity cells. -/
def assocJoin (X Y Z : (oneSummand a ha).Obj) :
    (tensorAssociator P x).tensorHom (join P x s X Y) (𝟙 (point s c F Z)) ≫
        join P x s ((oneSummand a ha).tensorAssociator.tensorObj X Y) Z ≫
        copies hc s ((oneSummand a ha).tensorAssociator.assocApp X Y Z) ≅
      (tensorAssociator P x).assocApp (point s c F X) (point s c F Y) (point s c F Z) ≫
        (tensorAssociator P x).tensorHom (𝟙 (point s c F X)) (join P x s Y Z) ≫
        join P x s X ((oneSummand a ha).tensorAssociator.tensorObj Y Z) :=
  homIso (Frame.iso
    (Frame.tensor (Frame.tensor (.ofIso (Iso.refl _)) (.ofIso (Iso.refl _)))
      (Frame.tensor (.ofIso (Iso.refl _)) (Frame.sum _)))
    (Frame.tensor (.ofIso (F.unitIso (hx _ _ _))) (Frame.tensor (Frame.tensor (.ofIso (Iso.refl _))
      (.ofIso (Iso.refl _))) (.ofIso (Iso.refl _)))) (Equiv.ofUnique _ _))

@[simp] theorem push_assocJoin (X Y Z : (oneSummand a ha).Obj)
    (v : basis ((oneSummand a ha).tensorAssociator.assocApp X Y Z)) :
    ((tensorPoint P x (joinPoint P x s X Y) (one (point s c F Z))).mul
        ((joinPoint P x s _ Z).mul (vec hc s _ v))).push (assocJoin P hc hx X Y Z).hom =
      (linePoint P hx X Y Z).mul ((tensorPoint P x (one (point s c F X))
        (joinPoint P x s Y Z)).mul (joinPoint P x s X _)) :=
  (Frame.tensor (Frame.tensor (.ofIso (Iso.refl _)) (.ofIso (Iso.refl _)))
      (Frame.tensor (.ofIso (Iso.refl _)) (Frame.sum _))).pt_desc _ (((), ()), ((), v))

omit [HasFiniteBiproducts M] in
@[simp] theorem push_assocNat_linePoint {f : point s c F X ⟶ point s c F X'}
    {g : point s c F Y ⟶ point s c F Y'} {h : point s c F Z ⟶ point s c F Z'} (p : Point f)
    (q : Point g) (r : Point h) :
    ((tensorPoint P x (tensorPoint P x p q) r).mul (linePoint P hx X' Y' Z')).push
        ((tensorAssociator P x).assocNat f g h).hom =
      (linePoint P hx X Y Z).mul (tensorPoint P x p (tensorPoint P x q r)) :=
  push_assocNat P x p q r _ _

/-- The image of the naturality of the associator. -/
def copiesAssocNat (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    copies (F := F) hc s ((oneSummand a ha).tensorAssociator.tensorHom
        ((oneSummand a ha).tensorAssociator.tensorHom f g) h) ≫
        copies hc s ((oneSummand a ha).tensorAssociator.assocApp X' Y' Z') ≅
      copies hc s ((oneSummand a ha).tensorAssociator.assocApp X Y Z) ≫
        copies hc s ((oneSummand a ha).tensorAssociator.tensorHom f
          ((oneSummand a ha).tensorAssociator.tensorHom g h)) :=
  (copiesFunctor hc s).mapSquare ((oneSummand a ha).tensorAssociator.assocNat f g h)

@[simp] theorem push_copiesAssocNat (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (b : basis f)
    (d : basis g) (e : basis h) (v : basis ((oneSummand a ha).tensorAssociator.assocApp X' Y' Z')) :
    ((vec (F := F) hc s _ (pairVec (pairVec b d) e)).mul (vec hc s _ v)).push
        (copiesAssocNat hc f g h).hom =
      (vec hc s ((oneSummand a ha).tensorAssociator.assocApp X Y Z) default).mul
        (vec hc s _ (pairVec b (pairVec d e))) := by
  change ((_ : Point _).push ((copiesComp hc s _ _).inv ≫
    copiesMap hc s ((oneSummand a ha).tensorAssociator.assocNat f g h).hom ≫
      (copiesComp hc s _ _).hom)) = _
  simp only [push_comp, push_copiesComp_inv]
  rw [push_vec_of_mat (z := 1) hc s fun _ => rfl, one_smul]
  refine (push_copiesComp hc s _ _ _).trans ?_
  exact congrArg (fun v => (vec hc s ((oneSummand a ha).tensorAssociator.assocApp X Y Z) v).mul
    (vec hc s _ (pairVec b (pairVec d e)))) (Subsingleton.elim _ _)

/-- **The associativity cells are natural.** -/
theorem assocJoin_natural (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (tensorAssociator P x).tensorHom ((tensorAssociator P x).tensorHom (copies hc s f)
        (copies hc s g)) (copies hc s h) ◁ (assocJoin P hc hx X' Y' Z').hom ≫
      (Bicategory.pasteNat ((tensorAssociator P x).assocNat (copies hc s f) (copies hc s g)
        (copies hc s h)) (Bicategory.pasteNat ((tensorAssociator P x).tensorNat
          (Bicategory.idNat (copies hc s f)) (joinNat P hc x s g h)) (joinNat P hc x s f
            ((oneSummand a ha).tensorAssociator.tensorHom g h)))).hom =
    (Bicategory.pasteNat ((tensorAssociator P x).tensorNat (joinNat P hc x s f g)
      (Bicategory.idNat (copies hc s h))) (Bicategory.pasteNat (joinNat P hc x s
        ((oneSummand a ha).tensorAssociator.tensorHom f g) h) (copiesAssocNat hc f g h))).hom ≫
      (assocJoin P hc hx X Y Z).hom ▷ copies hc s ((oneSummand a ha).tensorAssociator.tensorHom f
        ((oneSummand a ha).tensorAssociator.tensorHom g h)) := by
  refine (((spans_tensorPoint P x (spans_tensorPoint P x (spans_vec hc s f) (spans_vec hc s g))
    (spans_vec hc s h)).mul ((spans_tensorPoint P x (spans_joinPoint P x s X' Y')
      (.one (point s c F Z'))).mul ((spans_joinPoint P x s _ Z').mul
        (spans_vec hc s _))))).hom_ext fun b => ?_
  simp only [Bicategory.pasteNat, Bicategory.TensorAssociator.tensorNat, Bicategory.idNat,
    Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    push_comp, push_whiskerLeft, push_whiskerRight, push_assocJoin, push_associator_inv,
    push_associator, push_assocNat_linePoint, push_tensorator, push_tensorHomIso,
    push_tensorator_inv, push_rightUnitor, push_leftUnitor_inv, push_joinNat, push_copiesAssocNat]

end FurtherProofs.EmergentFermions.OneSummand

end
