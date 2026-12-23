import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Anisotropy.UnitAction

/-!
# The endomorphisms of the unit acting on the first factor

Let `X` be an object of a monoidal bicategory and `Y` one of a module 2-category. An endomorphism
`γ` of the unit acts on `X`, hence on the first factor of `X ▷ Y`, and it acts on the object
`X ▷ Y`. For an endomorphism `g` of `Y` the endomorphisms `(γ ▷ 𝟙) ▷ g` and `γ ▷ (𝟙 ▷ g)` of `X ▷ Y`
are isomorphic, naturally and monoidally in `γ` and `g`.

## Main definitions

* `FurtherProofs.EmergentFermions.pairAct`, `FurtherProofs.EmergentFermions.rightAct`: the
  actions `f ▷ g` and `𝟙 ▷ g` on endomorphisms.
* `FurtherProofs.EmergentFermions.orbitActIso`: the isomorphism.
-/

universe w₂ v₂ u₂ w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open Functor.LaxMonoidal
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {B : Type u} [Bicategory.{w, v} B] {M : MonoidalBicategory B} {N : Type u₂}
  [Bicategory.{w₂, v₂} N] (A : ModuleTwoCategory M N) (X : B) (Y : N)

/-- The action `(f, g) ↦ f ▷ g` on endomorphisms. -/
def pairAct : EndMonoidal X × EndMonoidal Y ⥤ EndMonoidal (A.actObj X Y) :=
  pairEnd X Y ⋙ A.act.endFunctor (X, Y)

instance pairActMonoidal : (pairAct A X Y).Monoidal :=
  inferInstanceAs (pairEnd X Y ⋙ A.act.endFunctor (X, Y)).Monoidal

/-- The constraint of the action on endomorphisms. -/
theorem pairAct_μ (p q : EndMonoidal X × EndMonoidal Y) : μ (pairAct A X Y) p q =
    μ (A.act.endFunctor (X, Y)) ((pairEnd X Y).obj p) ((pairEnd X Y).obj q) ≫
      (A.act.endFunctor (X, Y)).map (μ (pairEnd X Y) p q) :=
  rfl

/-- The action `g ↦ 𝟙 ▷ g` on endomorphisms. -/
def rightAct : EndMonoidal Y ⥤ EndMonoidal (A.actObj X Y) :=
  ((Bicategory.Prod.sectR X N).toPseudofunctor.comp A.act).endFunctor Y

instance rightActMonoidal : (rightAct A X Y).Monoidal :=
  inferInstanceAs (((Bicategory.Prod.sectR X N).toPseudofunctor.comp A.act).endFunctor Y).Monoidal

/-- The endomorphisms `(γ, 𝟙)`. -/
def leftPair : EndMonoidal M.tensorUnit.unit ⥤ EndMonoidal ((M.tensorUnit.unit, X) : B × B) :=
  (Bicategory.Prod.sectL B X).toPseudofunctor.endFunctor M.tensorUnit.unit

instance leftPairMonoidal : (leftPair (M := M) X).Monoidal :=
  inferInstanceAs ((Bicategory.Prod.sectL B X).toPseudofunctor.endFunctor
    M.tensorUnit.unit).Monoidal

/-- The endomorphisms `((γ, 𝟙), g)`. -/
abbrev splitPair : EndMonoidal M.tensorUnit.unit × EndMonoidal Y ⥤
    EndMonoidal (((M.tensorUnit.unit, X), Y) : (B × B) × N) :=
  (leftPair (M := M) X).prod (𝟭 (EndMonoidal Y)) ⋙ pairEnd (M.tensorUnit.unit, X) Y

/-- The left triangle, with the unit inverted. -/
def actUnitInvLeft : A.unit.inv.app (A.actObj X Y) ≅
    A.actHom (M.lInv X) (𝟙 Y) ≫ A.assocApp M.tensorUnit.unit X Y :=
  (λ_ _).symm ≪≫
    whiskerRightIso ((A.actIdIso X Y).symm ≪≫
      A.actHomIso (M.lInvHomId X).symm (λ_ (𝟙 Y)).symm ≪≫
      (A.actComp (M.lInv X) (M.tensorUnit.lApp X) (𝟙 Y) (𝟙 Y)).symm)
      (A.unit.inv.app (A.actObj X Y)) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (A.actHom (M.lInv X) (𝟙 Y))
      (whiskerRightIso (A.lambda X Y) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso (A.assocApp M.tensorUnit.unit X Y)
          (modAppIso A.unit.unit (A.actObj X Y)).symm ≪≫ ρ_ _)

/-- The unit action before the first factor, intertwined with the unit action on the product. -/
def orbitActIntertwiner :
    Intertwiner ((orbitFunctor (ModuleTwoCategory.regular M) X).prod (𝟭 (EndMonoidal Y)) ⋙
        pairAct A X Y)
      (((𝟭 (EndMonoidal M.tensorUnit.unit)).prod (rightAct A X Y) ⋙
        pairEnd M.tensorUnit.unit (A.actObj X Y)) ⋙
          A.act.endFunctor (M.tensorUnit.unit, A.actObj X Y))
      (leftUnitEquivalence A (A.actObj X Y)).hom := by
  let L := orbitFunctor (ModuleTwoCategory.regular M) X
  let k₀ : Intertwiner (L.prod (𝟭 (EndMonoidal Y)) ⋙ pairAct A X Y)
      ((L.prod (𝟭 (EndMonoidal Y)) ⋙ pairEnd X Y) ⋙ A.act.endFunctor (X, Y)) (𝟙 _) :=
    Intertwiner.ofEq rfl (fun _ => HEq.rfl) fun p q => heq_of_eq (by
      rw [comp_μ, pairAct_μ, comp_μ, comp_μ, Functor.map_comp]
      exact Category.assoc _ _ _)
  let k₁ := ((Intertwiner.conjugated (leftUnitEquivalence (ModuleTwoCategory.regular M) X)
    (tensorRightEnd (ModuleTwoCategory.regular M) X)).prod
      (Intertwiner.id (𝟭 (EndMonoidal Y)))).mapPseudofunctor A.act
  let k₃ : Intertwiner
      (((tensorRightEnd (ModuleTwoCategory.regular M) X).prod (𝟭 (EndMonoidal Y)) ⋙
        pairEnd ((ModuleTwoCategory.regular M).actObj M.tensorUnit.unit X) Y) ⋙
          A.act.endFunctor ((ModuleTwoCategory.regular M).actObj M.tensorUnit.unit X, Y))
      (splitPair X Y ⋙ ((M.tensor.prod (Pseudofunctor.id N)).comp A.act).endFunctor
        ((M.tensorUnit.unit, X), Y)) (𝟙 _) :=
    Intertwiner.ofEq rfl (fun _ => HEq.rfl) fun p q => heq_of_eq (by
      change (A.act.mapComp (M.tensorHom p.1 (𝟙 X) ×ₘ p.2) (M.tensorHom q.1 (𝟙 X) ×ₘ q.2)).inv ≫
          A.act.map₂ _ =
        ((A.act.mapComp (M.tensorHom p.1 (𝟙 X) ×ₘ p.2) (M.tensorHom q.1 (𝟙 X) ×ₘ q.2)).inv ≫
          A.act.map₂ _) ≫ A.act.map₂ _
      refine (congrArg (CategoryStruct.comp _) ?_).trans (Category.assoc _ _ _).symm
      refine (congrArg A.act.map₂ ?_).trans (A.act.map₂_comp _ _)
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ (M.tensor.mapComp (p.1 ×ₘ 𝟙 X) (q.1 ×ₘ 𝟙 X)).inv ≫ M.tensor.map₂ _ =
          (M.tensor.mapComp (p.1 ×ₘ 𝟙 X) (q.1 ×ₘ 𝟙 X)).inv ≫ M.tensor.map₂ (𝟙 _ ≫ _)
        exact (Category.id_comp _).trans (congrArg (fun η => _ ≫ M.tensor.map₂ η)
          (Category.id_comp _).symm)
      · change 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
        simp)
  let k₄ := (Intertwiner.ofTransformation A.assoc.hom
    ((M.tensorUnit.unit, X), Y)).precompose (splitPair (M := M) X Y)
  let k₅ : Intertwiner
      (splitPair (M := M) X Y ⋙ ((Bicategory.Prod.reassoc B B N).toPseudofunctor.comp
        (((Pseudofunctor.id B).prod A.act).comp A.act)).endFunctor
        ((M.tensorUnit.unit, X), Y))
      (((𝟭 (EndMonoidal M.tensorUnit.unit)).prod (rightAct A X Y) ⋙
        pairEnd M.tensorUnit.unit (A.actObj X Y)) ⋙
          A.act.endFunctor (M.tensorUnit.unit, A.actObj X Y)) (𝟙 _) :=
    Intertwiner.ofEq rfl (fun _ => HEq.rfl) fun p q => heq_of_eq (by
      change (((A.act.mapComp (p.1 ×ₘ A.actHom (𝟙 X) p.2)
              (q.1 ×ₘ A.actHom (𝟙 X) q.2)).inv ≫ A.act.map₂ _) ≫ A.act.map₂ _) ≫
          A.act.map₂ _ =
        (A.act.mapComp (p.1 ×ₘ A.actHom (𝟙 X) p.2)
          (q.1 ×ₘ A.actHom (𝟙 X) q.2)).inv ≫ A.act.map₂ _
      refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
        (congrArg (CategoryStruct.comp _) ?_)
      refine (congrArg (CategoryStruct.comp _) (A.act.map₂_comp _ _).symm).trans
        ((A.act.map₂_comp _ _).symm.trans (congrArg A.act.map₂ ?_))
      refine Prod.ext ?_ ?_
      · change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 (p.1 ≫ q.1) ≫ 𝟙 (p.1 ≫ q.1) = 𝟙 _ ≫ 𝟙 (p.1 ≫ q.1)
        simp
      · change (A.act.mapComp (𝟙 X ×ₘ p.2) (𝟙 X ×ₘ q.2)).inv ≫
            A.act.map₂ (𝟙 _) ≫ A.act.map₂
              (((𝟙 (𝟙 X ≫ 𝟙 X) ≫ (λ_ (𝟙 X)).hom) ×ₘ (𝟙 (p.2 ≫ q.2) ≫ 𝟙 (p.2 ≫ q.2)))) =
          𝟙 _ ≫ (A.act.mapComp (𝟙 X ×ₘ p.2) (𝟙 X ×ₘ q.2)).inv ≫
            A.act.map₂ ((ρ_ (𝟙 X)).hom ×ₘ 𝟙 (p.2 ≫ q.2))
        simp only [← PrelaxFunctor.map₂_comp, Category.id_comp, Category.comp_id, unitors_equal])
  exact (k₀.trans (k₁.trans (k₃.trans (k₄.trans k₅)))).reindex
    (λ_ _ ≪≫ whiskerLeftIso _ (λ_ _ ≪≫ ρ_ _) ≪≫ (actUnitInvLeft A X Y).symm)

/-- The unit action on the product, intertwined with its family over `I ▷ (X ▷ Y)`. -/
def unitActIntertwiner :
    Intertwiner ((𝟭 (EndMonoidal M.tensorUnit.unit)).prod (rightAct A X Y) ⋙
        unitAct A (A.actObj X Y))
      (((𝟭 (EndMonoidal M.tensorUnit.unit)).prod (rightAct A X Y) ⋙
        pairEnd M.tensorUnit.unit (A.actObj X Y)) ⋙
          A.act.endFunctor (M.tensorUnit.unit, A.actObj X Y))
      (leftUnitEquivalence A (A.actObj X Y)).hom := by
  let S := ((𝟭 (EndMonoidal M.tensorUnit.unit)).prod (rightAct A X Y) ⋙
    pairEnd M.tensorUnit.unit (A.actObj X Y)) ⋙
      A.act.endFunctor (M.tensorUnit.unit, A.actObj X Y)
  let k : Intertwiner ((𝟭 (EndMonoidal M.tensorUnit.unit)).prod (rightAct A X Y) ⋙
      unitAct A (A.actObj X Y)) (S ⋙ (leftUnitEquivalence A (A.actObj X Y)).endFunctor) (𝟙 _) :=
    Intertwiner.ofEq rfl (fun _ => HEq.rfl) fun p q => heq_of_eq (by
      have h {P Q R S T : Type _} [Category P] [MonoidalCategory P] [Category Q]
          [MonoidalCategory Q] [Category R] [MonoidalCategory R] [Category S] [MonoidalCategory S]
          [Category T] [MonoidalCategory T] (F : P ⥤ Q) (G : Q ⥤ R) (H : R ⥤ S) (K : S ⥤ T)
          [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal] [K.LaxMonoidal] (p q : P) :
          μ (F ⋙ G ⋙ H ⋙ K) p q = μ (((F ⋙ G) ⋙ H) ⋙ K) p q := by simp
      exact h _ _ _ _ p q)
  exact (k.trans (Intertwiner.conjugated (leftUnitEquivalence A (A.actObj X Y)) S)).reindex (λ_ _)

/-- The unit action before the first factor is the unit action on the product. -/
def orbitActIso (p : EndMonoidal M.tensorUnit.unit × EndMonoidal Y) :
    ((orbitFunctor (ModuleTwoCategory.regular M) X).prod (𝟭 (EndMonoidal Y)) ⋙
        pairAct A X Y).obj p ≅
      ((𝟭 (EndMonoidal M.tensorUnit.unit)).prod (rightAct A X Y) ⋙
        unitAct A (A.actObj X Y)).obj p :=
  Intertwiner.compare (leftUnitEquivalence A (A.actObj X Y)) (orbitActIntertwiner A X Y)
    (unitActIntertwiner A X Y) p

/-- The isomorphism is natural. -/
theorem orbitActIso_naturality {p q : EndMonoidal M.tensorUnit.unit × EndMonoidal Y}
    (f : p ⟶ q) :
    ((orbitFunctor (ModuleTwoCategory.regular M) X).prod (𝟭 (EndMonoidal Y)) ⋙
        pairAct A X Y).map f ≫ (orbitActIso A X Y q).hom =
      (orbitActIso A X Y p).hom ≫
        ((𝟭 (EndMonoidal M.tensorUnit.unit)).prod (rightAct A X Y) ⋙
          unitAct A (A.actObj X Y)).map f :=
  Intertwiner.compare_natural (leftUnitEquivalence A (A.actObj X Y)) (orbitActIntertwiner A X Y)
    (unitActIntertwiner A X Y) f

/-- The isomorphism is monoidal. -/
theorem orbitActIso_tensor (p q : EndMonoidal M.tensorUnit.unit × EndMonoidal Y) :
    μ ((orbitFunctor (ModuleTwoCategory.regular M) X).prod (𝟭 (EndMonoidal Y)) ⋙
        pairAct A X Y) p q ≫ (orbitActIso A X Y (MonoidalCategoryStruct.tensorObj p q)).hom =
      MonoidalCategoryStruct.tensorHom (orbitActIso A X Y p).hom (orbitActIso A X Y q).hom ≫
        μ ((𝟭 (EndMonoidal M.tensorUnit.unit)).prod (rightAct A X Y) ⋙
          unitAct A (A.actObj X Y)) p q := by
  rw [MonoidalCategory.tensorHom_def]
  exact Intertwiner.compare_comp (leftUnitEquivalence A (A.actObj X Y))
    (orbitActIntertwiner A X Y) (unitActIntertwiner A X Y) p q

/-- The unit acts on an identity as its orbit says. -/
abbrev unitOrbitIso (F : N) (γ : EndMonoidal M.tensorUnit.unit) :
    (unitAct A F).obj (γ, MonoidalCategoryStruct.tensorUnit (EndMonoidal F)) ≅
      (orbitFunctor A F).obj γ :=
  orbitIso (unitAct A F) (orbitFunctor A F) (UnitBraiding.mulFunctor M.tensorUnit)
    (UnitBraiding.mulLeftIso M.tensorUnit) (actOrbitIso A F) γ

/-- The comparison of the action with the orbit is natural. -/
theorem unitOrbitIso_naturality (F : N) {γ γ' : EndMonoidal M.tensorUnit.unit} (f : γ ⟶ γ') :
    (unitAct A F).map (Prod.mkHom f (𝟙 (MonoidalCategoryStruct.tensorUnit (EndMonoidal F)))) ≫
        (unitOrbitIso A F γ').hom =
      (unitOrbitIso A F γ).hom ≫ (orbitFunctor A F).map f :=
  orbitIso_naturality (unitAct A F) (orbitFunctor A F) _ _
    (UnitBraiding.mulLeftIso_naturality M.tensorUnit) _ (actOrbitIso_naturality A F) f

end FurtherProofs.EmergentFermions
