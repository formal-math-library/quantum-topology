import Canon.InfinityCat.SymmetricMonoidalFamily
import Canon.Lemmas.InfinityCat.FamilySheaves.ModuleFamily
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections

/-!
# Colimits of sheaves of a family of modules

Evaluation of sheaves at a vertex is a symmetric monoidal functor to the member there, and its
underlying functor is the value of a section.  For a family of modules the sheaves form a stable
infinity-category with small colimits, detected by evaluation, the tensor product preserves them
in each variable and pullback preserves them (Gaitsgory and Rozenblyum, *A study in derived
algebraic geometry*, I.3.1.2).

## Main definitions and results

* `InfinityCat.FamilySheaves.evaluation hp v c`, `FamilySheaves.isSymMonFunctor_evaluation`.
* `InfinityCat.FamilySheaves.IsModuleFamily.isStableCategory_sheaves`,
  `FamilySheaves.IsModuleFamily.hasColimitsOfShape_sheaves`,
  `FamilySheaves.IsModuleFamily.isColimitCocone_sheaves_iff`: stability and colimits.
* `InfinityCat.FamilySheaves.IsModuleFamily.isCompatibleWithColimitsOfShape_sheaves`: the tensor
  product.
* `InfinityCat.FamilySheaves.IsModuleFamily.preservesSmallColimits_pullbackFunctor`: pullback.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.FamilySheaves

open MarkedPair SymmetricMonoidalInfinityCategory

section Evaluation

variable {M S K : SSet.{u}} {p : M ⟶ S ⊗ NFin.{u}}

variable (p) in
/-- The value of sheaves at a vertex, with all finite tuples. -/
def evaluation (v : K ⟶ S) (c : K _⦋0⦌) :
    (coCartesianSections p (v ▷ NFin.{u}) : SSet.{u}) ⟶
      InfinityCat.fibre (p ≫ fst S NFin.{u}) (v.app _ c) :=
  Subcomplex.lift (coCartesianSectionsEval p (v ▷ NFin.{u}) c)
    (range_le_fibre _ _ _ (by
      rw [← Category.assoc, coCartesianSectionsEval_comp, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, SSet.const_comp]))

/-- Evaluation lies over pointed finite sets. -/
theorem evaluation_proj (v : K ⟶ S) (c : K _⦋0⦌) :
    evaluation p v c ≫ familyFibreProj p (v.app _ c) = coCartesianSectionsProj p (v ▷ NFin.{u}) := by
  refine (Subcomplex.lift_ι_assoc _ _ _).trans ?_
  rw [← Category.assoc, coCartesianSectionsEval_comp, Category.assoc, whiskerRight_snd, lift_snd]

variable [Quasicategory S]

/-- **Evaluation at a vertex is a symmetric monoidal functor.** -/
theorem isSymMonFunctor_evaluation (hp : IsCoCartesianFamily p) (v : K ⟶ S) (c : K _⦋0⦌) :
    IsSymMonFunctor (sheaves hp v).proj (familyFibreProj p (v.app _ c)) (evaluation p v c) := by
  have := quasicategory_tensor_NFin S
  refine ⟨evaluation_proj v c, fun e he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (isPullback_familyFibre p (v.app _ c)) ?_
  have h := (hp.1.isCoCartesianEdge_familiesProj_iff (g := v ▷ NFin.{u}) e).1 he c
  refine (congrArg (IsCoCartesianEdge p) ?_).mpr h
  exact congrArg (fun z => (familiesMap p _).app _ (z, e))
    (const_app_one (A := (coCartesianSections p (v ▷ NFin.{u}) : SSet.{u})) c e)

/-- **Evaluation of underlying sheaves is the value of a section.** -/
theorem sectionsIso_hom_comp_evaluation (hp : IsCoCartesianFamily p) (v : K ⟶ S) (c : K _⦋0⦌) :
    (sectionsIso hp v).hom ≫ fibreMap (evaluation p v c) (evaluation_proj v c) (NFin.pt.{u} 1) =
      sectionsOverValue (oneProj p) v c ≫
        (fibreFibreIso (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u}) (v.app _ c)
          (NFin.pt.{u} 1)).hom := by
  rw [← cancel_mono (underlying (familyFibreProj p (v.app _ c))).ι,
    ← cancel_mono (InfinityCat.fibre (p ≫ fst S NFin.{u}) (v.app _ c)).ι]
  simp only [Category.assoc]
  refine Eq.trans ?_ (congrArg (sectionsOverValue (oneProj p) v c ≫ ·)
    (fibreFibreIso_hom_ι _ _ _ _)).symm
  have he : fibreMap (evaluation p v c) (evaluation_proj v c) (NFin.pt.{u} 1) ≫
      (underlying (familyFibreProj p (v.app _ c))).ι ≫
        (InfinityCat.fibre (p ≫ fst S NFin.{u}) (v.app _ c)).ι =
      lift (SSet.const c) (𝟙 _) ≫ family p v := by
    refine (Subcomplex.lift_ι_assoc _ _ _).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _))).trans ?_
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    rfl
  rw [he, ← Category.assoc (sectionsOverValue _ _ _)]
  refine Eq.trans ?_ (congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).symm
  rw [comp_lift_assoc, SSet.comp_const, Category.comp_id, Category.assoc]
  refine Eq.trans ?_ (congrArg (lift (SSet.const c) (𝟙 _) ≫ ·)
    (whiskerLeft_sectionsIso_hom hp v))
  rw [lift_whiskerLeft_assoc, Category.id_comp]

end Evaluation

namespace IsModuleFamily

variable {M S K L : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  (hp : IsModuleFamily p)

include hp

omit [Quasicategory S] in
/-- The members over `{*, 1}` form a coCartesian fibration. -/
theorem isCoCartesianFibration_one : IsCoCartesianFibration (oneProj p) :=
  isCoCartesianFibration_oneProj hp.family.1

/-- **Sheaves have small colimits.** -/
theorem hasColimitsOfShape_sheaves (v : K ⟶ S) {T : SSet.{u + 1}}
    (hT : ∀ n, Small.{u} (T.obj n)) :
    HasColimitsOfShape T (underlying (sheaves hp.family v).proj : SSet.{u + 1}) :=
  HasColimitsOfShape.of_iso (sectionsIso hp.family v)
    (hasColimitsOfShape_sectionsOver hp.isCoCartesianFibration_one
      (fun s => hp.hasColimitsOfShape_fibre s hT) (hp.exists_transport_colimits hT) v)

/-- **Colimits of sheaves are detected by evaluation.** -/
theorem isColimitCocone_sheaves_iff (v : K ⟶ S) {T : SSet.{u + 1}}
    (hT : ∀ n, Small.{u} (T.obj n))
    (d : T ⊗ Δ[1] ⟶ (underlying (sheaves hp.family v).proj : SSet.{u + 1}))
    (x : (underlying (sheaves hp.family v).proj : SSet.{u + 1}) _⦋0⦌)
    (hx : ι₁ ≫ d = SSet.const x) :
    IsColimitCocone d x ↔ ∀ c, IsColimitCocone
      (d ≫ fibreMap (evaluation p v c) (evaluation_proj v c) (NFin.pt.{u + 1} 1))
      ((fibreMap (evaluation p v c) (evaluation_proj v c) (NFin.pt.{u + 1} 1)).app _ x) := by
  let Ψ := sectionsIso hp.family v
  rw [← isColimitCocone_comp_iso_iff Ψ.inv d x,
    isColimitCocone_sectionsOver_iff hp.isCoCartesianFibration_one
      (fun s => hp.hasColimitsOfShape_fibre s hT) (hp.exists_transport_colimits hT)
      (ι₁_comp_comp_eq_const Ψ.inv hx)]
  refine forall_congr' fun c => ?_
  rw [← isColimitCocone_comp_iso_iff (oneFibreIso p (v.app _ c)).hom]
  have e : Ψ.inv ≫ sectionsOverValue (oneProj p) v c ≫ (oneFibreIso p (v.app _ c)).hom =
      fibreMap (evaluation p v c) (evaluation_proj v c) (NFin.pt.{u + 1} 1) := by
    rw [Iso.inv_comp_eq]
    exact (sectionsIso_hom_comp_evaluation hp.family v c).symm
  refine iff_of_eq (congrArg₂ IsColimitCocone ?_ ?_)
  · rw [Category.assoc, Category.assoc, e]
  · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, e]

/-- **Sheaves form a stable infinity-category.** -/
theorem isStableCategory_sheaves (v : K ⟶ S) :
    IsStableCategory (underlying (sheaves hp.family v).proj : SSet.{u + 1}) := by
  have hsmall : ∀ (i : Fin 3) (n : SimplexCategoryᵒᵖ),
      Small.{u} ((Λ[2, i] : SSet.{u + 1}).obj n) := fun i n => by
    have : Finite ((Λ[2, i] : SSet.{u + 1}).obj n) := Subtype.finite
    exact Countable.toSmall _
  have := isIso_sectionsOver_ι (oneProj p) v
  refine isStableCategory_of_iso (sectionsIso hp.family v) (isStableCategory_of_iso
    (asIso (sectionsAt (oneProj p) (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι).symm
    (isStableCategory_coCartesianSections hp.isCoCartesianFibration_one rfl
      hp.isStableCategory_fibre
      (fun s => ?_) (fun s => hp.hasColimitsOfShape_fibre s (hsmall 0))
      fun f => ?_))
  · intro d
    have := hp.quasicategory_fibre s
    obtain ⟨c, hc⟩ := (hp.isPresentable_fibre s).hasSmallLimits _ (hsmall 2) d
    exact ⟨coneCylinder c, coneApex c, ι₁_coneCylinder c, ι₀_coneCylinder c,
      (isLimitCone_iff_isFinalCone c).1 hc⟩
  · obtain ⟨F, hF, hc, hz⟩ := hp.exists_transport f
    exact ⟨F, hF, hc _ (hsmall 0), hz⟩

/-- **The tensor product of sheaves preserves small colimits in each variable.** -/
theorem isCompatibleWithColimitsOfShape_sheaves (v : K ⟶ S) {T : SSet.{u + 1}}
    (hT : ∀ n, Small.{u} (T.obj n)) :
    IsCompatibleWithColimitsOfShape T (𝟙 NFin.{u + 1}) (sheaves hp.family v).proj :=
  isCompatibleWithColimitsOfShape_of_detects (sheaves hp.family v).isSymmetricMonoidal
    (fun _ => hp.family.2 _) (isSymMonFunctor_evaluation hp.family v)
    (hp.hasColimitsOfShape_sheaves v hT) (fun _ => hp.tensor _ T hT)
    (hp.isColimitCocone_sheaves_iff v hT)

/-- **Pullback of sheaves preserves small colimits.** -/
theorem preservesColimitsOfShape_pullbackFunctor {v : K ⟶ S} {w : L ⟶ S} (z : L ⟶ K)
    (h : z ≫ v = w) {T : SSet.{u + 1}} (hT : ∀ n, Small.{u} (T.obj n)) :
    PreservesColimitsOfShape T (pullbackFunctor hp.family z h).hom := by
  intro d x hd
  let Ψ := sectionsIso hp.family v
  let Φ := sectionsIso hp.family w
  have e : (pullbackFunctor hp.family z h).hom = Ψ.inv ≫ restriction (oneProj p) z h ≫ Φ.hom := by
    rw [← sectionsIso_hom_comp_pullback, Iso.inv_hom_id_assoc]
  rw [e, ← Category.assoc, ← Category.assoc]
  refine (isColimitCocone_comp_iso_iff Φ.hom _ _).2 ?_
  exact preservesColimitsOfShape_restriction hp.isCoCartesianFibration_one
    (fun s => hp.hasColimitsOfShape_fibre s hT) (hp.exists_transport_colimits hT) z h _ _
    ((isColimitCocone_comp_iso_iff Ψ.inv d x).2 hd)

/-- Pullback of sheaves preserves all small colimits. -/
theorem preservesSmallColimits_pullbackFunctor {v : K ⟶ S} {w : L ⟶ S} (z : L ⟶ K)
    (h : z ≫ v = w) : PreservesSmallColimits.{u} (pullbackFunctor hp.family z h).hom := by
  have := (underlyingQCat (sheaves hp.family v)).property
  have := (underlyingQCat (sheaves hp.family w)).property
  exact (preservesSmallColimits_iff _).2 fun T hT =>
    hp.preservesColimitsOfShape_pullbackFunctor z h hT

end IsModuleFamily

end InfinityCat.FamilySheaves

end
