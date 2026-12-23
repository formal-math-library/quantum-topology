/-
The vector spaces of all field theories form symmetric monoidal functors in one way up to a scalar.
-/
import Canon.Lemmas.HigherCat.ResolutionEvaluation
import Canon.Lemmas.FurtherNotions.HoTensorStructure.Braided
import Canon.Lemmas.FurtherNotions.HoTensorStructure.UnitLoops

/-!
# Uniqueness of the symmetric monoidal structures on the values of field theories

The vector spaces of a field theory with values in a model `A` of the Morita 4-category form a
symmetric monoidal functor.  The structures for all theories that agree under restriction of
theories are unique up to one scalar: every theory is a restriction of one theory on the resolution
of `A`.

## Main results

* `FurtherNotions.exists_smul_eq_of_forall_precomp`: the uniqueness.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat PrTensor BrTensPresentation
open NUpleSimplicialSpace Checks.StateSpaceProduct

noncomputable section

namespace FurtherNotions

section Scalar

variable {k : Type v} [Field k]

/-- Multiplication by a nonzero scalar, as an automorphism of a functor to vector spaces. -/
def scalarNatIso {D : Type*} [Category* D] (W : D ⥤ ModuleCat.{v} k) {c : k} (hc : c ≠ 0) : W ≅ W :=
  NatIso.ofComponents (fun X => (LinearEquiv.smulOfNeZero k (W.obj X) c hc).toModuleIso)
    fun {X Y} f => by
      ext x
      exact (map_smul (W.map f).hom c x).symm

/-- Its components. -/
theorem scalarNatIso_hom_app {D : Type*} [Category* D] (W : D ⥤ ModuleCat.{v} k) {c : k}
    (hc : c ≠ 0) (X : D) : (scalarNatIso W hc).hom.app X = c • 𝟙 _ :=
  rfl

namespace HoTensorStructure

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {V : hoCat (A.obj (1 : ℕ)) ⥤ ModuleCat.{v} k}

/-- The structure with the isomorphism for the unit multiplied by a scalar, and those for tensor
products divided by it. -/
def rescale (S : HoTensorStructure A V) {c : k} (hc : c ≠ 0) : HoTensorStructure A V where
  tensorIso := S.tensorIso ≪≫ scalarNatIso _ (inv_ne_zero hc)
  unitIso := S.unitIso ≪≫ scalarNatIso _ hc
  associativity T := by
    have h := S.associativity T
    simp only [tensorIsoAt, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, scalarNatIso_hom_app,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, MonoidalLinear.whiskerLeft_smul,
      MonoidalLinear.smul_whiskerRight] at h ⊢
    rw [h]
  braiding T := by
    have h := S.braiding T
    simp only [tensorIsoAt, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, scalarNatIso_hom_app,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id] at h ⊢
    rw [h]
  unitality X := by
    have h := S.unitality X
    simp only [tensorIsoAt, Iso.trans_hom, Iso.app_hom, NatTrans.comp_app, scalarNatIso_hom_app,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.assoc,
      MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, smul_smul,
      inv_mul_cancel₀ hc, one_smul] at h ⊢
    exact h

/-- If the isomorphisms for tensor products differ by a scalar, then those for the unit differ by its
inverse: multiplication by a scalar is an isomorphism of symmetric monoidal functors. -/
theorem unitIso_eq_smul {S S' : HoTensorStructure A V} {c : k} (hc : c ≠ 0)
    (h : ∀ T, c • S'.tensorIso.hom.app T = S.tensorIso.hom.app T) (p : hoCat (A.obj (0 : ℕ))) :
    S'.unitIso.hom.app p = c • S.unitIso.hom.app p := by
  have e : S'.rescale (inv_ne_zero hc) = S := eq_of_tensorIso_eq (Iso.ext (NatTrans.ext
    (funext fun T => by simpa [rescale, scalarNatIso_hom_app] using h T)))
  simp [← e, rescale, scalarNatIso_hom_app, smul_smul, hc]

end HoTensorStructure

end Scalar

/-- Structures that agree with two carried back ones differ by the same scalar as these. -/
theorem HoTensorStructure.smul_hom_app_of_heq {k : Type v} [Field k] {n : ℕ}
    {E E' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (α : E ⟶ E')
    {V : hoCat (E'.obj (1 : ℕ)) ⥤ ModuleCat.{v} k} {W : hoCat (E.obj (1 : ℕ)) ⥤ ModuleCat.{v} k}
    (hW : W = hoCat.map (α.app (1 : ℕ)) ⋙ V) {T T' : HoTensorStructure E' V}
    {S S' : HoTensorStructure E W} {c : k}
    (h : ∀ X, c • T'.tensorIso.hom.app X = T.tensorIso.hom.app X) (X : hoCat (E.obj (2 : ℕ)))
    (hS : HEq (S.tensorIso.hom.app X)
      (T.tensorIso.hom.app ((hoCat.map (α.app (2 : ℕ))).obj X)))
    (hS' : HEq (S'.tensorIso.hom.app X)
      (T'.tensorIso.hom.app ((hoCat.map (α.app (2 : ℕ))).obj X))) :
    c • S'.tensorIso.hom.app X = S.tensorIso.hom.app X := by
  subst hW
  rw [eq_of_heq (hS.trans (compTensorIso_heq α T.tensorIso X).symm),
    eq_of_heq (hS'.trans (compTensorIso_heq α T'.tensorIso X).symm)]
  exact smul_compTensorIso α h X

/-- A theory on the resolution of `A` that is the identity on `A` gives an equivalence of closed
cells, and an equivalent reading of them one of its values. -/
theorem isEquivalence_closedCellsValue {d : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj) {E : (symmMonoidalFun (symmMonoidalFun.resolution A) A).Obj}
    (hE : symmMonoidalFun.resolutionUnit A ≫ symmMonoidalFun.strictify E =
      symmMonoidalFun.resolutionUnit A) {C : Type*} [Category* C]
    (V : hoCat (closedCells d (n := 1) (symmMonoidalFun.resolution A)) ⥤ C) [hV : V.IsEquivalence] :
    (onClosedCells
      (hoCat.map (symmMonoidalFun.closedCellsValue d (n := 1) E) ⋙ V)).IsEquivalence := by
  let f := closedCellsGammaMap d (n := 1) (symmMonoidalFun.strictify E)
  have hs : loopToResolution A e ≫ f = loopToResolution A e := by
    rw [loopToResolution, Category.assoc, ← closedCellsGammaMap_comp, hE]
  have h₁ := isEquivalence_loopToResolution e hA (1 : ℕ)
  have h : hoCat.map ((loopToResolution A e).app (1 : ℕ)) ⋙ hoCat.map (f.app (1 : ℕ)) =
      hoCat.map ((loopToResolution A e).app (1 : ℕ)) := by
    rw [← hoCat.map_comp, ← NatTrans.comp_app, hs]
  have h₂ : (hoCat.map (f.app (1 : ℕ))).IsEquivalence :=
    @Functor.isEquivalence_of_comp_left _ _ _ _ _ _
      (hoCat.map ((loopToResolution A e).app (1 : ℕ))) _ h₁
      ((congrArg (fun F => F.IsEquivalence) h).mpr h₁)
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ (hoCat.map (f.app (1 : ℕ))) (onClosedCells V) h₂ hV

/-- The values of a restricted theory are those of the theory at the images. -/
theorem closedCellsValue_precomp_comp {d : ℕ}
    {A F F' : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (a : F ⟶ F')
    (Z : (symmMonoidalFun F' A).Obj) {C : Type*} [Category* C]
    (V : hoCat (closedCells d (n := 1) (symmMonoidalFun.resolution A)) ⥤ C) :
    onClosedCells (hoCat.map (symmMonoidalFun.closedCellsValue d (n := 1)
        (objMap (symmMonoidalFun.precomp a A) Z)) ⋙ V) =
      hoCat.map ((closedCellsGammaMap d (n := 1) a).app (1 : ℕ)) ⋙
        onClosedCells (hoCat.map (symmMonoidalFun.closedCellsValue d (n := 1) Z) ⋙ V) := by
  unfold symmMonoidalFun.closedCellsValue
  rw [symmMonoidalFun.closedCellsMap_strictify_precomp, hoCat.map_comp]
  rfl

/-- Let `V` read the closed cells of the resolution of `A` as endofunctors of the vector spaces, an
equivalence that sends products to composites.  The symmetric monoidal structures on the vector
spaces of all theories that agree under restriction are unique up to one scalar. -/
theorem exists_smul_eq_of_isMultiplicative {k : Type u} [Field k] {S : SubBrTens k} {d : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (hA : IsSymmetricMonoidal A)
    (e : (A.obj (0 : ℕ)).Obj)
    {V : hoCat (closedCells d (n := 1) (symmMonoidalFun.resolution A)) ⥤ UnitEndofunctor S}
    [V.IsEquivalence] (hV : IsMultiplicative (closedCellsGamma d (symmMonoidalFun.resolution A))
      (onClosedCells V) (endofunctorComp S))
    (T T' : ∀ {F : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (Z : (symmMonoidalFun F A).Obj),
      HoTensorStructure (closedCellsGamma d (n := 1) F) (onClosedCells
        ((hoCat.map (symmMonoidalFun.closedCellsValue d (n := 1) Z) ⋙ V) ⋙ evalAtField)))
    (hT : ∀ {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (a : F ⟶ F')
      (Z : (symmMonoidalFun F' A).Obj) (X : hoCat ((closedCellsGamma d (n := 1) F).obj (2 : ℕ))),
      HEq ((T (objMap (symmMonoidalFun.precomp a A) Z)).tensorIso.hom.app X)
        ((T Z).tensorIso.hom.app
          ((hoCat.map ((closedCellsGammaMap d (n := 1) a).app (2 : ℕ))).obj X)))
    (hT' : ∀ {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)} (a : F ⟶ F')
      (Z : (symmMonoidalFun F' A).Obj) (X : hoCat ((closedCellsGamma d (n := 1) F).obj (2 : ℕ))),
      HEq ((T' (objMap (symmMonoidalFun.precomp a A) Z)).tensorIso.hom.app X)
        ((T' Z).tensorIso.hom.app
          ((hoCat.map ((closedCellsGammaMap d (n := 1) a).app (2 : ℕ))).obj X))) :
    ∃ c : k, c ≠ 0 ∧ ∀ {F : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + d)}
      (Z : (symmMonoidalFun F A).Obj) (X : hoCat ((closedCellsGamma d (n := 1) F).obj (2 : ℕ))),
      c • (T' Z).tensorIso.hom.app X = (T Z).tensorIso.hom.app X := by
  obtain ⟨E, hE⟩ := symmMonoidalFun.exists_forall_objMap_precomp_strictify (A := A) fun m l =>
    (hA.1 m).1.kanComplex_obj ⟨0, by omega⟩ l.unop
  have hu : symmMonoidalFun.resolutionUnit A ≫ symmMonoidalFun.strictify E =
      symmMonoidalFun.resolutionUnit A := by
    have h := congrArg symmMonoidalFun.strictify (hE (symmMonoidalFun.ofNatTrans (𝟙 A)))
    rwa [symmMonoidalFun.strictify_precomp, symmMonoidalFun.strictify_ofNatTrans,
      Category.id_comp] at h
  have := isEquivalence_closedCellsValue hA e hu V
  obtain ⟨c, hc, h⟩ := exists_smul_eq_comp_evalAtField
    (segalDiagram_closedCellsGamma_resolution d hA e) (hV.closedCellsValue E)
    (onClosedCells_comp _ _) (T E) (T' E)
  refine ⟨c, hc, fun Z X => ?_⟩
  rw [← hE Z]
  exact HoTensorStructure.smul_hom_app_of_heq
    (closedCellsGammaMap d (n := 1) (symmMonoidalFun.strictify Z))
    (closedCellsValue_precomp_comp _ E (V ⋙ evalAtField)) h X (hT _ E X) (hT' _ E X)

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {e : (A.obj (0 : ℕ)).Obj}

/-- The symmetric monoidal structures on the vector spaces of all field theories with values in `A`
that agree when a theory is restricted along a map of its source are unique up to one scalar. -/
theorem exists_smul_eq_of_forall_precomp (hP : IsStrictAtUnitTwo P e)
    (T T' : ∀ {F : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (Z : (symmMonoidalFun F A).Obj),
      HoTensorStructure (closedCellsGamma 3 (n := 1) F) (valueEndofunctor hP Z ⋙ evalAtField))
    (hT : ∀ {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (a : F ⟶ F')
      (Z : (symmMonoidalFun F' A).Obj) (X : hoCat ((closedCellsGamma 3 (n := 1) F).obj (2 : ℕ))),
      HEq ((T (objMap (symmMonoidalFun.precomp a A) Z)).tensorIso.hom.app X)
        ((T Z).tensorIso.hom.app
          ((hoCat.map ((closedCellsGammaMap 3 (n := 1) a).app (2 : ℕ))).obj X)))
    (hT' : ∀ {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4} (a : F ⟶ F')
      (Z : (symmMonoidalFun F' A).Obj) (X : hoCat ((closedCellsGamma 3 (n := 1) F).obj (2 : ℕ))),
      HEq ((T' (objMap (symmMonoidalFun.precomp a A) Z)).tensorIso.hom.app X)
        ((T' Z).tensorIso.hom.app
          ((hoCat.map ((closedCellsGammaMap 3 (n := 1) a).app (2 : ℕ))).obj X))) :
    ∃ c : k, c ≠ 0 ∧ ∀ {F : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
      (Z : (symmMonoidalFun F A).Obj) (X : hoCat ((closedCellsGamma 3 (n := 1) F).obj (2 : ℕ))),
      c • (T' Z).tensorIso.hom.app X = (T Z).tensorIso.hom.app X :=
  exists_smul_eq_of_isMultiplicative (d := 3) P.symmetricMonoidal e
    (isMultiplicative_unitLoops_inv_three hP) T T' hT hT'

end FurtherNotions
