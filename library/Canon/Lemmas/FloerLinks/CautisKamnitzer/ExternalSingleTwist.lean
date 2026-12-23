/-
The total external product with a module in degree zero, and twists.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalTwistShift
import Canon.Lemmas.Algebra.Homology.TotalisationDerivedComposite
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorTransform
import Canon.Lemmas.FloerLinks.CautisKamnitzer.PullTensorDiagonalTwist

/-!
# The total external product with a module in degree zero, and twists

The identification of the total external product with a module `P` in degree zero with the
external product with `P`, taken term by term, carries the twist of the first complex to the twist
of each term.

## Main definitions and results

* `CategoryTheory.Functor.mapBifunctorTotalTransportLeftIso_hom_comp_of_single`
* `FloerLinks.externalTwistComplexAt`
* `FloerLinks.externalTotalModuleIso_twist`
-/

open CategoryTheory Category Limits ComplexShape

noncomputable section

namespace CategoryTheory.Functor

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] {F : C₁ ⥤ C₂ ⥤ D} [F.Additive] [∀ X, (F.obj X).Additive]
  {G₁ : C₁ ⥤ C₁} [G₁.Additive] {G₂ : C₂ ⥤ C₂} [G₂.Additive] {H : D ⥤ D} [H.Additive]
  (e : G₁ ⋙ F ⋙ (whiskeringLeft _ _ _).obj G₂ ≅ F ⋙ (whiskeringRight _ _ _).obj H)
  (z : G₂ ≅ 𝟭 C₂) [∀ L : HomologicalComplex₂ D (up ℤ) (up ℤ), L.HasTotal (up ℤ)]
  [∀ J : Type, PreservesColimitsOfShape (Discrete J) H]

/-- A transported total complex with a complex in degree zero is the transported bifunctor. -/
theorem mapBifunctorTotalTransportLeftIso_hom_comp_of_single (K : CochainComplex C₁ ℤ)
    (L : CochainComplex C₂ ℤ) {P : C₂} (s : L.X 0 ⟶ P) (hL : ∀ q, q ≠ 0 → IsZero (L.X q)) (n : ℤ)
    (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (n, 0) = n)
    (φ : ((((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L).total (up ℤ)).X n ⟶
      (F.obj (K.X n)).obj P)
    (hφ : HomologicalComplex₂.ιTotal
        (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj L) (up ℤ) n 0 n h ≫ φ =
      (F.obj (K.X n)).map s)
    (φ' : ((((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
        ((G₁.mapHomologicalComplex (up ℤ)).obj K)).obj L).total (up ℤ)).X n ⟶
      (F.obj (G₁.obj (K.X n))).obj P)
    (hφ' : HomologicalComplex₂.ιTotal
        (((F.mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
          ((G₁.mapHomologicalComplex (up ℤ)).obj K)).obj L) (up ℤ) n 0 n h ≫ φ' =
      (F.obj (G₁.obj (K.X n))).map s) :
    (((mapBifunctorTotalTransportLeftIso e z).hom.app K).app L).f n ≫ H.map φ =
      φ' ≫ (F.obj (G₁.obj (K.X n))).map (z.inv.app P) ≫ (e.hom.app (K.X n)).app P := by
  refine HomologicalComplex₂.total.hom_ext _ fun p q hpq => ?_
  by_cases hq : q = 0
  · subst hq
    change p + 0 = n at hpq
    obtain rfl : p = n := by omega
    refine (ι_mapBifunctorTotalTransportLeftIso_hom_assoc e z K L p 0 p hpq (H.map φ)).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (F.obj (G₁.obj (K.X p))).map (z.inv.app P) ≫ (e.hom.app (K.X p)).app P)
        hφ')).symm
    have he := (e.hom.app (K.X p)).naturality s
    dsimp only [comp_obj, comp_map, whiskeringLeft_obj_obj, whiskeringRight_obj_obj] at he
    refine (congrArg (fun g => (F.obj (G₁.obj (K.X p))).map (z.inv.app (L.X 0)) ≫
      (e.hom.app (K.X p)).app (L.X 0) ≫ g)
      ((H.map_comp _ _).symm.trans (congrArg H.map hφ))).trans ?_
    erw [← he]
    rw [← Functor.map_comp_assoc]
    exact (congrArg (fun f => (F.obj (G₁.obj (K.X p))).map f ≫ (e.hom.app (K.X p)).app P)
      (z.inv.naturality s).symm).trans (Functor.map_comp_assoc _ _ _ _)
  · exact ((F.obj (G₁.obj (K.X p))).map_isZero (hL q hq)).eq_of_src _ _

end CategoryTheory.Functor

namespace FloerLinks

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

variable {P' : Type} [Preorder P'] {Z : GradedRingDiagram P'}

/-- The external product with `P` commutes with twists of complexes, term by term. -/
def externalTwistComplexAt (P : Z.Modules) (m : ℤ) :
    (Z.twist m).mapHomologicalComplex (up ℤ) ⋙
        ((externalProduct Z Z).flip.obj P).mapHomologicalComplex (up ℤ) ⟶
      ((externalProduct Z Z).flip.obj P).mapHomologicalComplex (up ℤ) ⋙
        ((Z.prod Z).twist m).mapHomologicalComplex (up ℤ) :=
  NatTrans.mapHomologicalComplex (externalTwistAt P m) (up ℤ)

/-- On the summands the total external product with a module in degree zero is the external
product. -/
theorem ι_externalTotalModuleIso_hom (P : Z.Modules) (K : CochainComplex Z.Modules ℤ) (n : ℤ)
    (h : ComplexShape.π (up ℤ) (up ℤ) (up ℤ) (n, 0) = n) :
    HomologicalComplex₂.ιTotal
        ((((externalProduct Z Z).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj K).obj
          ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P)) (up ℤ) n 0 n h ≫
      ((externalTotalModuleIso P).hom.app K).f n =
    ((externalProduct Z Z).obj (K.X n)).map
      (HomologicalComplex.singleObjXSelf (up ℤ) 0 P).hom := by
  show _ ≫ (𝟙 _ ≫ (HomologicalComplex₂.total.map
      ((NatTrans.mapHomologicalComplex (externalRowSingleIso P 0).hom (up ℤ)).app K) (up ℤ)).f n ≫
    (HomologicalComplex₂.totalOfRowIsoX
      ((((externalProduct Z Z).flip.obj P).mapHomologicalComplex (up ℤ)).obj K) n).hom) = _
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (HomologicalComplex₂.ιTotal_map _ _ _ (up ℤ) n 0 n h))).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (HomologicalComplex₂.ι_totalOfRowIso_hom_f
      ((((externalProduct Z Z).flip.obj P).mapHomologicalComplex (up ℤ)).obj K) n))).trans ?_
  refine (congrArg (· ≫ _) (HomologicalComplex.singleMapHomologicalComplex_hom_app_self
    ((externalProduct Z Z).obj (K.X n)) (up ℤ) 0 P)).trans ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-- **The total external product with a module in degree zero keeps twists.** -/
theorem externalTotalModuleIso_twist (P : Z.Modules) (m : ℤ) (K : CochainComplex Z.Modules ℤ) :
    ((externalTotalTwistLeftIso Z Z m).hom.app K).app
        ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P) ≫
      (((Z.prod Z).twist m).mapHomologicalComplex (up ℤ)).map
        ((externalTotalModuleIso P).hom.app K) =
    (externalTotalModuleIso P).hom.app (((Z.twist m).mapHomologicalComplex (up ℤ)).obj K) ≫
      (externalTwistComplexAt P m).app K := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  exact Functor.mapBifunctorTotalTransportLeftIso_hom_comp_of_single
    (externalProductTwistIso Z Z (add_zero m)) twistZeroFunctorIso K
    ((HomologicalComplex.single Z.Modules (up ℤ) 0).obj P)
    (HomologicalComplex.singleObjXSelf (up ℤ) 0 P).hom
    (fun q hq => HomologicalComplex.isZero_single_obj_X (up ℤ) 0 P q hq) n (add_zero n) _
    (ι_externalTotalModuleIso_hom P K n _) _ (ι_externalTotalModuleIso_hom P _ n _)

end FloerLinks

end
