/-
Naturality of the comparison of free module 2-functors along a module 2-functor.
-/
import Canon.Lemmas.Bicategory.OverTriangle
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerAxioms
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Evaluation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FreeMaps

/-!
# Naturality of evaluation

A module 2-functor `F` from `A` to `B` and an object `x` of `A` give a module transformation
`F.evalHom x` from the free module 2-functor of `F x` to the composite of the free module 2-functor
of `x` with `F`. Its components are the 1-morphisms `c ▷ F x ⟶ F (c ▷ x)`. It is natural in `x` and
in `F`.

## Main definitions

* `HigherFusion.ModuleTwoFunctor.evalHomMap`: the naturality in the object.
* `HigherFusion.ModuleTwoFunctor.evalHomNat`: the naturality in the module 2-functor.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory FarTopology.Fusion SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B)

/-- The cells `ω` are natural in the object. -/
theorem ω_naturality_id (c d : C) {x x' : M} (g : x ⟶ x') :
    SquareComm
      (pasteNat (F.χNat (𝟙 (MC.tensorObj c d)) g)
        (F.toPseudofunctor.mapSquare (A.assocIdNat c d g)))
      (pasteNat (B.assocIdNat c d (F.map g)) (pasteNat (B.actNat (idNat (𝟙 c)) (F.χNat (𝟙 d) g))
        (F.χNat (𝟙 c) (A.actHom (𝟙 d) g))))
      (F.ω c d x).hom (F.ω c d x').hom :=
  aux2_congr (χNat_tensorId_leg F c d g) (pasteNat_changeLeg _ _ _)
    (isoNat_changeLeg (B.actHomIso (MC.tensorIdIso c d).symm (Iso.refl (F.map g)))
      (F.ω_naturality (𝟙 c) (𝟙 d) g))

/-- The inverse squares of `ω` are natural in the object. -/
theorem evalSquare_naturality_id (c d : C) {x x' : M} (g : x ⟶ x') :
    SquareComm
      (pasteNat (pasteNat (B.actNat (idNat (𝟙 c)) (F.χNat (𝟙 d) g))
          (F.χNat (𝟙 c) (A.actHom (𝟙 d) g)))
        (F.toPseudofunctor.mapSquare (assocInvIdNat A c d g)))
      (pasteNat (assocInvIdNat B c d (F.map g)) (F.χNat (𝟙 (MC.tensorObj c d)) g))
      (F.evalSquare x c d).hom (F.evalSquare x' c d).hom :=
  IsInverseSquare.cube (B.isEquivalence_assocApp c d (F.obj x)) (F.evalSquare_spec x c d)
    (F.evalSquare_spec x' c d) (isInverseSquare_assocInvIdNat B c d (F.map g))
    ((isInverseSquare_assocInvIdNat A c d g).map F.toPseudofunctor)
    (F.ω_naturality_id c d g)

/-- The unit constraint carries identity squares to one another. -/
private theorem mapSquare_idNat_symm {D E : Type*} [Bicategory D] [Bicategory E] (T : D ⥤ᵖ E)
    {a b : D} (g : a ⟶ b) :
    whiskerRightIso (T.mapId a).symm _ ≪≫ T.mapSquare (idNat g).symm =
      (idNat (T.map g)).symm ≪≫ whiskerLeftIso _ (T.mapId b).symm := by
  have h := aux2_mapId T g
  unfold aux2_IsoNat at h
  rw [Pseudofunctor.mapSquare_symm]
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [Iso.comp_inv_eq, Category.assoc, h]
  simp

/-- The squares of `χ` at the two sides of a square. -/
theorem evalNat_natural {c d : C} (f : c ⟶ d) {x x' : M} (g : x ⟶ x') :
    SquareComm (pasteNat (B.actNat (idNat f) (idNat (F.map g)).symm) (F.evalNat x' f))
      (pasteNat (F.evalNat x f) (F.toPseudofunctor.mapSquare (A.actNat (idNat f) (idNat g).symm)))
      (F.χNat (𝟙 c) g).hom (F.χNat (𝟙 d) g).hom := by
  let Q : (f ×ₘ 𝟙 x : (c, x) ⟶ (d, x)) ≫ (𝟙 d ×ₘ g) ≅ (𝟙 c ×ₘ g) ≫ (f ×ₘ 𝟙 x') :=
    Iso.prod (idNat f) (idNat g).symm
  have h := isoNat_changeLeg (F.evalLeg x f) (aux2_strongNat F.χ Q)
  refine aux2_congr ?_ ?_ h
  · have e : (((Pseudofunctor.id C).prod F.toPseudofunctor).comp B.act).mapSquare Q =
        B.actNat (idNat f) (F.toPseudofunctor.mapSquare (idNat g).symm) := by
      refine (Pseudofunctor.mapSquare_comp _ _ Q).trans (congrArg B.act.mapSquare ?_)
      refine Iso.ext (Prod.ext ?_ rfl)
      change 𝟙 _ ≫ (idNat f).hom ≫ 𝟙 _ = _
      simp
    have e' : whiskerRightIso (F.evalLeg x f) _ ≪≫
        B.actNat (idNat f) (F.toPseudofunctor.mapSquare (idNat g).symm) =
      B.actNat (idNat f) (idNat (F.map g)).symm ≪≫ whiskerLeftIso _ (F.evalLeg x' f) := by
      refine (B.toActionData.actNat_firstLegRight (F.mapId x).symm (idNat f)
        (F.toPseudofunctor.mapSquare (idNat g).symm)).trans ?_
      rw [mapSquare_idNat_symm]
      refine Eq.trans ?_ (B.toActionData.actNat_lastLeg (Iso.refl f) (F.mapId x').symm (idNat f)
        (idNat (F.map g)).symm).symm
      exact congrArg (fun t => B.actNat t _) (Iso.ext (by simp))
    rw [e]
    exact (pasteNat_changeLeg _ _ _).trans ((congrArg (fun t => (pasteNat t _).hom) e').trans
      (congrArg Iso.hom (pasteNat_middleLeg _ _ _)))
  · have e : (A.act.comp F.toPseudofunctor).mapSquare Q =
        F.toPseudofunctor.mapSquare (A.actNat (idNat f) (idNat g).symm) :=
      Pseudofunctor.mapSquare_comp _ _ Q
    rw [e]
    exact pasteNat_changeLeg _ _ _

/-- Conjugating back. -/
private theorem conj_iso {D : Type*} [Category D] {a b p q : D} (i : a ≅ b) (j : p ≅ q)
    (t : b ⟶ q) : i.inv ≫ (i.hom ≫ t ≫ j.inv) ≫ j.hom = t := by
  simp

/-- Merging around the action of an identity on a square. -/
private theorem actNat_idNat_hom (c : C) {p q r s : N} {u : p ⟶ q} {x' : q ⟶ s} {x : p ⟶ r}
    {v : r ⟶ s} (τ : u ≫ x' ≅ x ≫ v) : (B.actNat (idNat (𝟙 c)) τ).hom =
      (B.mergeRight c u x').hom ≫ (B.actBy c).map₂ τ.hom ≫ (B.mergeRight c x v).inv := by
  rw [← B.actBy_mapSquare, ← B.actBy_mapComp, ← B.actBy_mapComp]
  rfl

/-- The comparison of free module 2-functors along `F` is natural in the object. -/
def evalHomMap {x x' : M} (g : x ⟶ x') : B.freeMap (F.map g) ≫ F.evalHom x' ≅
    F.evalHom x ≫ postTransformation (A.freeMap g) F :=
  isoMk (Pseudofunctor.StrongTrans.isoMk (fun c => F.χNat (𝟙 c) g) fun {c d} f => by
      have h := F.evalNat_natural f g
      have e₁ := naturality_comp_eq_pasteNat (B.freeMapTrans (F.map g)) (F.evalTrans x') f
      have e₂ := naturality_comp_eq_pasteNat (F.evalTrans x)
        (postTransformation (A.freeMap g) F).trans f
      exact aux2_congr (congrArg Iso.hom e₁.symm) (congrArg Iso.hom e₂.symm) h)
    (isModuleModification_of_legsComm (θ := B.freeMap (F.map g) ≫ F.evalHom x')
      (θ' := F.evalHom x ≫ postTransformation (A.freeMap g) F) _ fun c d => by
        have h := LegsComm.of_cube (w := F.evalComparison x c d) (w' := F.evalComparison x' c d)
          ((SquareComm.inv (F.evalSquare x c d) (F.evalSquare x' c d)
            (F.evalSquare_naturality_id c d g)).comp (SquareComm.associator_hom _ _ _))
        have h₁ := legsComm_compSquare (B.freeMap (F.map g)) (F.evalHom x') c d
        have h₂ := legsComm_compSquare (F.evalHom x) (postTransformation (A.freeMap g) F) c d
        rw [postSquare_eq] at h₂
        refine LegsComm.of_eq (h₁.comp (h.comp
          (LegsComm.inv (B.mergeRight c _ _).symm (Iso.refl _) h₂))) ?_ ?_
        · rw [actNat_idNat_hom]
          exact conj_iso (B.mergeRight c _ _) (B.mergeRight c _ _) _
        · exact (Category.id_comp _).trans (Category.comp_id _))

variable {F} {F' : ModuleTwoFunctor A B} (θ : F ⟶ F')

/-- The square of a transformation at an identity, with the unit constraints moved away. -/
private theorem naturality_id_square {D E : Type*} [Bicategory D] [Bicategory E] {S T : D ⥤ᵖ E}
    (t : S ⟶ T) (a : D) : whiskerRightIso (S.mapId a).symm _ ≪≫ t.naturality (𝟙 a) =
      (idNat (t.app a)).symm ≪≫ whiskerLeftIso _ (T.mapId a).symm := by
  ext
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, whiskerLeftIso_hom]
  rw [← cancel_mono (t.app a ◁ (T.mapId a).hom), Category.assoc, t.naturality_id]
  simp [idNat]

/-- The comparisons of a module transformation commute with 1-morphisms that act. -/
theorem comparison_evalNat {c d : C} (f : c ⟶ d) (x : M) :
    SquareComm (pasteNat (B.actNat (idNat f) (idNat (θ.trans.app x)).symm) (F'.evalNat x f))
      (pasteNat (F.evalNat x f) (θ.trans.naturality (A.actHom f (𝟙 x))))
      (θ.comparison c x).inv (θ.comparison d x).inv := by
  have h := isoNat_changeLeg (F.evalLeg x f) (SquareComm.inv (θ.comparison c x) (θ.comparison d x)
    (θ.comparison_naturality f (𝟙 x)))
  have e : whiskerRightIso (F.evalLeg x f) _ ≪≫ B.actNat (idNat f) (θ.trans.naturality (𝟙 x)) =
      B.actNat (idNat f) (idNat (θ.trans.app x)).symm ≪≫ whiskerLeftIso _ (F'.evalLeg x f) := by
    refine (B.toActionData.actNat_firstLegRight (F.mapId x).symm (idNat f)
      (θ.trans.naturality (𝟙 x))).trans ?_
    rw [naturality_id_square]
    refine Eq.trans ?_ (B.toActionData.actNat_lastLeg (Iso.refl f) (F'.mapId x).symm (idNat f)
      (idNat (θ.trans.app x)).symm).symm
    exact congrArg (fun t => B.actNat t _) (Iso.ext (by simp))
  exact aux2_congr ((pasteNat_changeLeg _ _ _).trans ((congrArg (fun t => (pasteNat t _).hom)
    e).trans (congrArg Iso.hom (pasteNat_middleLeg _ _ _)))) (pasteNat_changeLeg _ _ _) h

/-- The inverse squares of `ω` are natural in the module 2-functor. -/
theorem evalSquare_comparison (c d : C) (x : M) :
    SquareComm
      (pasteNat (pasteNat (B.actNat (idNat (𝟙 c)) (θ.comparison d x).symm)
          (θ.comparison c (A.actObj d x)).symm)
        (θ.trans.naturality (A.assoc.inv.app ((c, d), x))).symm)
      (pasteNat (assocInvIdNat B c d (θ.trans.app x)) (θ.comparison (MC.tensorObj c d) x).symm)
      (F.evalSquare x c d).hom (F'.evalSquare x c d).hom := by
  have h := isoNat_of_assocPrism (F.ω c d x) (F'.ω c d x)
    (θ.trans.naturality (A.assocApp c d x)) (θ.comparison (MC.tensorObj c d) x)
    (θ.comparison c (A.actObj d x)) (B.actNat (Iso.refl (𝟙 c ≫ 𝟙 c)) (θ.comparison d x))
    (B.assocIdNat c d (θ.trans.app x)) (θ.assoc_axiom c d x)
  have e : (B.actNat (Iso.refl (𝟙 c ≫ 𝟙 c)) (θ.comparison d x)).symm =
      B.actNat (idNat (𝟙 c)) (θ.comparison d x).symm := by
    rw [idNat_id_eq_refl]
    exact B.toActionData.actNat_symm _ _
  rw [e] at h
  exact IsInverseSquare.cube (B.isEquivalence_assocApp c d (F.obj x)) (F.evalSquare_spec x c d)
    (F'.evalSquare_spec x c d) (isInverseSquare_assocInvIdNat B c d (θ.trans.app x))
    (isInverseSquare_naturality θ.trans (A.assocUnit c d x)) h

/-- The comparison of free module 2-functors along `F` is natural in `F`. -/
def evalHomNat (x : M) : B.freeMap (θ.trans.app x) ≫ F'.evalHom x ≅
    F.evalHom x ≫ preTransformation (A.freeFunctor x) θ :=
  isoMk (Pseudofunctor.StrongTrans.isoMk (fun c => (θ.comparison c x).symm) fun {c d} f => by
      have h := comparison_evalNat θ f x
      have e₁ := naturality_comp_eq_pasteNat (B.freeMapTrans (θ.trans.app x)) (F'.evalTrans x) f
      have e₂ := naturality_comp_eq_pasteNat (F.evalTrans x)
        (preTransformation (A.freeFunctor x) θ).trans f
      exact aux2_congr (congrArg Iso.hom e₁.symm) (congrArg Iso.hom e₂.symm) h)
    (isModuleModification_of_legsComm (θ := B.freeMap (θ.trans.app x) ≫ F'.evalHom x)
      (θ' := F.evalHom x ≫ preTransformation (A.freeFunctor x) θ) _ fun c d => by
        have h := LegsComm.of_cube (w := F.evalComparison x c d) (w' := F'.evalComparison x c d)
          ((SquareComm.inv (F.evalSquare x c d) (F'.evalSquare x c d)
            (evalSquare_comparison θ c d x)).comp (SquareComm.associator_hom _ _ _))
        have h₁ := legsComm_compSquare (B.freeMap (θ.trans.app x)) (F'.evalHom x) c d
        have h₂ := legsComm_compSquare (F.evalHom x) (preTransformation (A.freeFunctor x) θ) c d
        rw [preSquare_eq] at h₂
        refine LegsComm.of_eq (h₁.comp (h.comp
          (LegsComm.inv (B.mergeRight c _ _).symm (Iso.refl _) h₂))) ?_ ?_
        · rw [actNat_idNat_hom]
          exact conj_iso (B.mergeRight c _ _) (B.mergeRight c _ _) _
        · exact (Category.id_comp _).trans (Category.comp_id _))

end HigherFusion.ModuleTwoFunctor
