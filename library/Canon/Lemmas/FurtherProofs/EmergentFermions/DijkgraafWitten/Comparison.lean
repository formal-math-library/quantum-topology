import Canon.Lemmas.FurtherProofs.EmergentFermions.DijkgraafWitten.CopiesFunctor

/-!
# Tensor products of graded 2-vector spaces in the delooping of a fermion

The pseudofunctor from graded 2-vector spaces with one summand to the delooping of a fermion takes
tensor products to tensor products.

## Main definitions

* `FurtherProofs.EmergentFermions.OneSummand.comparison`: the comparison of the tensor products.
-/

universe w v u

open CategoryTheory HigherFusion Limits
open scoped Bicategory CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.OneSummand

open StepDelooping StepDelooping.Point FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [HasFiniteBiproducts M]
  {F : FermionLines M} (P : LineCrossing F) {K : Type w} [Group K] {c : CentralInvolution K}
  (hc : c.elt ≠ 1) (x : AssociatorCochain c) {G : Type} [Group G] {a : (Fin 4 → G) → ℂˣ}
  {ha : IsNormalizedCocycle a} (s : G →* K)
variable {X Y X' Y' X'' Y'' : (oneSummand a ha).Obj}

open MonoidalCategory in
/-- The comparison of the tensor products at two objects. -/
def join (X Y : (oneSummand a ha).Obj) :
    (tensorAssociator P x).tensorObj (point s c F X) (point s c F Y) ⟶
      point s c F ((oneSummand a ha).tensorAssociator.tensorObj X Y) :=
  (⟨𝟙_ M, by
    have h := (F.steps c).unit (s (deg X * deg Y))
    exact (congrArg (fun k => (F.steps c).IsStep k _ _) (map_mul s _ _)).mp h⟩ :
      StepDelooping.Hom _ _)

open MonoidalCategory in
/-- The point of the comparison. -/
def joinPoint (X Y : (oneSummand a ha).Obj) : Point (join P x s X Y) := 𝟙 (𝟙_ M)

omit [HasFiniteBiproducts M] in
theorem spans_joinPoint (X Y : (oneSummand a ha).Obj) :
    Spans fun _ : Unit => joinPoint P x s X Y := ⟨.ofIso (Iso.refl _), rfl⟩

/-- The naturality of the comparison. -/
def joinNat (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensorAssociator P x).tensorHom (copies hc s f) (copies hc s g) ≫ join P x s X' Y' ≅
      join P x s X Y ≫ copies hc s ((oneSummand a ha).tensorAssociator.tensorHom f g) :=
  homIso ((((Frame.sum _).tensor (Frame.sum _)).tensor (.ofIso (Iso.refl _))).iso
    (Frame.tensor (.ofIso (Iso.refl _)) (Frame.sum _)) (Equiv.prodComm _ _))

@[simp] theorem push_joinNat (f : X ⟶ X') (g : Y ⟶ Y') (b : basis f) (d : basis g) :
    ((tensorPoint P x (vec hc s f b) (vec hc s g d)).mul (joinPoint P x s X' Y')).push
        (joinNat P hc x s f g).hom =
      (joinPoint P x s X Y).mul
        (vec hc s ((oneSummand a ha).tensorAssociator.tensorHom f g) (pairVec b d)) :=
  (((Frame.sum _).tensor (Frame.sum _)).tensor (.ofIso (Iso.refl _))).pt_desc _ ((b, d), ())

theorem joinNat_naturality {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (η : f ⟶ f') (θ : g ⟶ g') :
    tensorCell P x (copiesMap hc s η) (copiesMap hc s θ) ▷ join P x s X' Y' ≫
        (joinNat P hc x s f' g').hom =
      (joinNat P hc x s f g).hom ≫ join P x s X Y ◁
        copiesMap hc s ((oneSummand a ha).tensorAssociator.tensor.map₂ (η ×ₘ θ)) := by
  refine ((spans_tensorPoint P x (spans_vec hc s f) (spans_vec hc s g)).mul
    (spans_joinPoint P x s X' Y')).hom_ext fun b => ?_
  simp only [push_comp, push_whiskerRight, push_tensorCell, push_joinNat, push_whiskerLeft,
    push_vec, sum_tensorPoint, tensorPoint_sum, smul_tensorPoint, tensorPoint_smul, Point.sum_mul,
    Point.smul_mul, sum_push, smul_push, Point.mul_sum, Point.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (Fintype.sum_prod_type fun d : basis f' × basis g' => _).symm
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ =>
    congrArg (· • _) (mul_comm _ _)

theorem joinNat_id (X Y : (oneSummand a ha).Obj) :
    (joinNat P hc x s (𝟙 X) (𝟙 Y)).hom ≫ join P x s X Y ◁
        (copiesMap hc s ((oneSummand a ha).tensorAssociator.tensorIdIso X Y).hom ≫
          (copiesId hc s _).hom) =
      (tensorCell P x (copiesId hc s X).hom (copiesId hc s Y).hom ≫
        ((tensorAssociator P x).tensorIdIso _ _).hom) ▷ join P x s X Y ≫
          (λ_ (join P x s X Y)).hom ≫ (ρ_ (join P x s X Y)).inv := by
  refine ((spans_tensorPoint P x (spans_vec hc s (𝟙 X)) (spans_vec hc s (𝟙 Y))).mul
    (spans_joinPoint P x s X Y)).hom_ext fun b => ?_
  simp only [push_comp, push_joinNat, push_whiskerLeft]
  rw [push_vec_of_mat (z := 1) hc s fun _ => rfl]
  simp only [prod_id, Equiv.coe_refl, one_smul, Bicategory.comp_whiskerRight, push_comp,
    push_whiskerRight, push_tensorCell, push_copiesId, push_tensorIdIso, push_leftUnitor,
    push_rightUnitor_inv]
  exact congrArg _ (push_copiesId hc s _ _)

theorem joinNat_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    (joinNat P hc x s (f ≫ f') (g ≫ g')).hom ≫ join P x s X Y ◁
        (copiesMap hc s (Bicategory.tensorator (oneSummand a ha).tensorAssociator.tensor f f' g
          g').inv ≫ (copiesComp hc s _ _).hom) =
      (tensorCell P x (copiesComp hc s f f').hom (copiesComp hc s g g').hom ≫
        (Bicategory.tensorator (tensorAssociator P x).tensor _ _ _ _).inv) ▷ join P x s X'' Y'' ≫
          (α_ _ _ _).hom ≫ _ ◁ (joinNat P hc x s f' g').hom ≫ (α_ _ _ _).inv ≫
            (joinNat P hc x s f g).hom ▷ _ ≫ (α_ _ _ _).hom := by
  refine ((spans_tensorPoint P x (spans_vec hc s (f ≫ f')) (spans_vec hc s (g ≫ g'))).mul
    (spans_joinPoint P x s X'' Y'')).hom_ext fun b => ?_
  simp only [push_comp, push_joinNat, push_whiskerLeft]
  rw [push_vec_of_mat (z := 1) hc s fun _ => rfl]
  simp only [prod_comp, one_smul, Bicategory.comp_whiskerRight, push_comp, push_whiskerRight,
    push_tensorCell, push_copiesComp, push_tensorator_inv, push_associator, push_whiskerLeft,
    push_joinNat, push_associator_inv]
  exact congrArg _ (push_copiesComp hc s _ _ _)

/-- **The comparison of the tensor products.** -/
def comparison :
    ((copiesFunctor (ha := ha) (F := F) hc s).prod (copiesFunctor hc s)).comp
        (tensorAssociator P x).tensor ⟶
      (oneSummand a ha).tensorAssociator.tensor.comp (copiesFunctor hc s) where
  app X := join P x s X.1 X.2
  naturality f := joinNat P hc x s f.1 f.2
  naturality_naturality η := joinNat_naturality P hc x s η.1 η.2
  naturality_id X := joinNat_id P hc x s X.1 X.2
  naturality_comp f g := joinNat_comp P hc x s f.1 g.1 f.2 g.2

open MonoidalCategory in
theorem isPseudonaturalEquivalence_comparison :
    Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence (comparison (ha := ha) P hc x s) := by
  intro X
  let g : point s c F ((oneSummand a ha).tensorAssociator.tensorObj X.1 X.2) ⟶
      (tensorAssociator P x).tensorObj (point s c F X.1) (point s c F X.2) :=
    (⟨𝟙_ M, by
      have h := (F.steps c).unit (s (deg X.1 * deg X.2))
      exact (congrArg (fun k => (F.steps c).IsStep _ k _) (map_mul s _ _)).mp h⟩ :
        StepDelooping.Hom _ _)
  let i := MonoidalCategory.leftUnitor (𝟙_ M)
  exact ⟨.mkOfAdjointifyCounit (g := g) (homIso i.symm) (homIso i), rfl⟩

end FurtherProofs.EmergentFermions.OneSummand

end
