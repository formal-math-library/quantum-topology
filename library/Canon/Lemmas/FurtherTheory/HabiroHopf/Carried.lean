/-
Braided functors that carry Hopf algebras with more structure to each other.
-/
import Canon.Lemmas.FurtherTheory.HabiroHopf.Duality
import Canon.Lemmas.FurtherTheory.HabiroHopf.RibbonMorphism
import Canon.Lemmas.FurtherTheory.HabiroHopf.Squares
import Canon.Lemmas.FurtherTheory.HabiroHopf.Universal
import Canon.StatementNotions.FreeHabiroHopf

/-!
# Functors that carry Habiro Hopf algebras

A braided functor carries one Habiro Hopf algebra to another along an isomorphism if the structure
morphisms correspond in the squares `Sq`.

## Main definitions

* `StatementNotions.CarriesHabiro F e A B`: the functor `F` carries one Habiro Hopf algebra to the
  other.

## Main results

* `StatementNotions.carriesHabiro_liftOfInterp`: the functor from the free category on a Habiro Hopf
  algebra.
* `StatementNotions.CarriesHabiro.exists_iso`: its uniqueness.
-/

universe v u v' u' v'' u''

open CategoryTheory MonoidalCategory BPHopfObj.Transfer
open RibbonCopairing (comp_mulL)
open scoped MonObj ComonObj HopfObj

noncomputable section

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u''} [Category.{v''} E] [MonoidalCategory E] [BraidedCategory E]
  (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided]
  {X : C} {Y : D} {Z : E} (e : F.obj X ≅ Y) (e' : G.obj Y ≅ Z)

/-- The functor `F` carries the Habiro Hopf algebra `A` to the Habiro Hopf algebra `B`. -/
structure CarriesHabiro (A : HabiroHopfObj X) (B : HabiroHopfObj Y) : Prop where
  hopf : letI := A.hopf; letI := B.hopf; CarriesHopf F e
  copairing : Sq F (unitIso F) (tensorIso' F e e) A.copairing B.copairing
  ribbon : Sq F (unitIso F) e A.ribbon B.ribbon

variable {F G e e'} in
/-- The composite of functors that carry Habiro Hopf algebras. -/
theorem CarriesHabiro.comp {A : HabiroHopfObj X} {B : HabiroHopfObj Y} {K : HabiroHopfObj Z}
    (h : CarriesHabiro F e A B) (h' : CarriesHabiro G e' B K) :
    CarriesHabiro (F ⋙ G) (G.mapIso e ≪≫ e') A K where
  hopf := letI := A.hopf; letI := B.hopf; letI := K.hopf; h.hopf.comp h'.hopf
  copairing := by rw [unitIso_comp, tensorIso'_comp]; exact sq_comp h.copairing h'.copairing
  ribbon := by rw [unitIso_comp]; exact sq_comp h.ribbon h'.ribbon

variable {F e}

/-- Pairings inverse to corresponding copairings correspond. -/
theorem CarriesHabiro.pairing {A : HabiroHopfObj X} {B : HabiroHopfObj Y}
    (h : CarriesHabiro F e A B) : Sq F (tensorIso' F e e) (unitIso F) A.pairing B.pairing := by
  have hp : Sq F (tensorIso' F e e) (unitIso F) A.pairing
    (tr F (tensorIso' F e e) (unitIso F) A.pairing) := Sq.mk F _
  have hz := Sq.comp F (Sq.rightUnitorInv F) (Sq.comp F (Sq.whiskerLeft F (a := e) h.copairing)
    (Sq.comp F (Sq.associatorInv F) (Sq.comp F (Sq.whiskerRight F (a₁ := e) hp)
      (Sq.leftUnitor F))))
  rwa [pairing_unique (Sq.eq F hz (Sq.id F) A.pairing_copairing) B.copairing_pairing] at hp

/-- The inverses of corresponding ribbon elements correspond. -/
theorem CarriesHabiro.ribbonInv {A : HabiroHopfObj X} {B : HabiroHopfObj Y}
    (h : CarriesHabiro F e A B) : Sq F (unitIso F) e A.ribbonInv B.ribbonInv := by
  let := A.hopf
  let := B.hopf
  have hr : Sq F (unitIso F) e A.ribbonInv (tr F (unitIso F) e A.ribbonInv) := Sq.mk F _
  have hz := Sq.eq F (Sq.comp F (Sq.leftUnitorInv F) (Sq.comp F (Sq.tensor F h.ribbon hr)
    h.hopf.mul)) h.hopf.one A.ribbon_ribbonInv
  have : tr F (unitIso F) e A.ribbonInv = B.ribbonInv := by
    rw [← cancel_mono B.ribbonIso.inv, B.ribbonIso_inv, comp_mulL, comp_mulL, B.pmul_ribbon]
    exact hz
  rwa [this] at hr

section Free

open PROB PROB.Presented FreeHabiroHopfCat

/-- The left unitor of the generator is an identity. -/
theorem leftUnitor_gen_comp {B : FreeHabiroHopfCat} (f : gen ⟶ B) :
    (λ_ gen).hom ≫ f = (f : 𝟙_ FreeHabiroHopfCat ⊗ gen ⟶ B) := by
  rw [leftUnitor_eq]
  exact Category.id_comp _

/-- The inverse left unitor of the generator is an identity. -/
theorem comp_leftUnitor_inv_gen {B : FreeHabiroHopfCat} (f : B ⟶ gen) :
    f ≫ (λ_ gen).inv = (f : B ⟶ 𝟙_ FreeHabiroHopfCat ⊗ gen) := by
  rw [leftUnitor_eq]
  exact Category.comp_id _

/-- The left unitor of the generator beside another factor is an identity. -/
theorem leftUnitor_gen_whiskerRight_comp {B : FreeHabiroHopfCat} (f : gen ⊗ gen ⟶ B) :
    (λ_ gen).hom ▷ gen ≫ f = (f : (𝟙_ FreeHabiroHopfCat ⊗ gen) ⊗ gen ⟶ B) := by
  rw [leftUnitor_eq]
  exact (congrArg (· ≫ f) (id_whiskerRight gen gen)).trans (Category.id_comp _)

/-- The inverse left unitor of the generator beside another factor is an identity. -/
theorem comp_leftUnitor_inv_gen_whiskerRight {B : FreeHabiroHopfCat} (f : B ⟶ gen ⊗ gen) :
    f ≫ (λ_ gen).inv ▷ gen = (f : B ⟶ (𝟙_ FreeHabiroHopfCat ⊗ gen) ⊗ gen) := by
  rw [leftUnitor_eq]
  exact (congrArg (f ≫ ·) (id_whiskerRight gen gen)).trans (Category.comp_id _)

/-- **Uniqueness.**  A functor from the free category that carries the generating Habiro Hopf
algebra to `A` is monoidally isomorphic to the interpretation of words in `A`. -/
theorem CarriesHabiro.exists_iso {F : FreeHabiroHopfCat ⥤ D} [F.Braided]
    {e : F.obj FreeHabiroHopfCat.gen ≅ Y} {A : HabiroHopfObj Y}
    (h : CarriesHabiro F e habiroHopfObj A) :
    ∃ φ : liftOfInterp A.interp_relation ≅ F, NatTrans.IsMonoidal φ.hom := by
  refine exists_iso_liftOfInterp _ F e.symm fun a b g => ?_
  let := A.hopf
  let := hopfObj
  have key : Sq F (tpowCompare F e.symm a).symm (tpowCompare F e.symm b).symm
      (homMk (.op g)) (A.opInterp a b g) := by
    have l := Sq.leftUnitor F (a := e)
    have l' := Sq.leftUnitorInv F (a := e)
    have r := Sq.whiskerRight F (a₁ := e) l
    have r' := Sq.whiskerRight F (a₁ := e) l'
    cases g with
    | mul =>
      have := Sq.comp F r (Sq.comp F h.hopf.mul l')
      rw [comp_leftUnitor_inv_gen, leftUnitor_gen_whiskerRight_comp] at this
      exact this
    | unit =>
      have := Sq.comp F h.hopf.one l'
      rw [comp_leftUnitor_inv_gen] at this
      exact this
    | comul =>
      have := Sq.comp F l (Sq.comp F h.hopf.comul r')
      rw [comp_leftUnitor_inv_gen_whiskerRight, leftUnitor_gen_comp] at this
      exact this
    | counit =>
      have := Sq.comp F l h.hopf.counit
      rw [leftUnitor_gen_comp] at this
      exact this
    | antipode =>
      have := Sq.comp F l (Sq.comp F h.hopf.antipode l')
      rw [comp_leftUnitor_inv_gen, leftUnitor_gen_comp] at this
      exact this
    | antipodeInv =>
      have := Sq.comp F l (Sq.comp F (Sq.symm F (f := ⟨𝒮[gen], habiroHopfObj.antipodeInv,
        habiroHopfObj.antipode_antipodeInv, habiroHopfObj.antipodeInv_antipode⟩) (g := ⟨𝒮[Y],
        A.antipodeInv, A.antipode_antipodeInv, A.antipodeInv_antipode⟩) h.hopf.antipode) l')
      rw [comp_leftUnitor_inv_gen, leftUnitor_gen_comp] at this
      exact this
    | copairing =>
      have := Sq.comp F h.copairing r'
      rw [comp_leftUnitor_inv_gen_whiskerRight] at this
      exact this
    | pairing =>
      have := Sq.comp F r h.pairing
      rw [leftUnitor_gen_whiskerRight_comp] at this
      exact this
    | ribbon =>
      have := Sq.comp F h.ribbon l'
      rw [comp_leftUnitor_inv_gen] at this
      exact this
    | ribbonInv =>
      have := Sq.comp F h.ribbonInv l'
      rw [comp_leftUnitor_inv_gen] at this
      exact this
  rw [Sq, Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp] at key
  rw [← key, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Existence.**  The interpretation of words in `A` carries the generating Habiro Hopf algebra to
`A`. -/
theorem carriesHabiro_liftOfInterp (A : HabiroHopfObj Y) :
    CarriesHabiro (liftOfInterp A.interp_relation)
      (show (liftOfInterp A.interp_relation).obj gen ≅ Y from λ_ Y) habiroHopfObj A := by
  let := A.hopf
  let := hopfObj
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change Word.interp Y A.opInterp μw ≫ (λ_ Y).hom =
      ((tpowAdd Y 1 1).inv ≫ ((λ_ Y).hom ⊗ₘ (λ_ Y).hom)) ≫ μ[Y]
    simp only [Word.interp, HabiroHopfObj.opInterp, tpowAdd, tpow, Iso.trans_inv, Iso.symm_inv,
      whiskerRightIso_inv]
    monoidal
  · change Word.interp Y A.opInterp ηw ≫ (λ_ Y).hom = 𝟙 (𝟙_ D) ≫ η[Y]
    simp only [Word.interp, HabiroHopfObj.opInterp]
    monoidal
  · change Word.interp Y A.opInterp Δw ≫ (tpowAdd Y 1 1).inv ≫ ((λ_ Y).hom ⊗ₘ (λ_ Y).hom) =
      (λ_ Y).hom ≫ Δ[Y]
    simp only [Word.interp, HabiroHopfObj.opInterp, tpowAdd, tpow, Iso.trans_inv, Iso.symm_inv,
      whiskerRightIso_inv]
    monoidal
  · change Word.interp Y A.opInterp εw ≫ 𝟙 (𝟙_ D) = (λ_ Y).hom ≫ ε[Y]
    simp only [Word.interp, HabiroHopfObj.opInterp]
    monoidal
  · change Word.interp Y A.opInterp Sw ≫ (λ_ Y).hom = (λ_ Y).hom ≫ 𝒮[Y]
    simp only [Word.interp, HabiroHopfObj.opInterp]
    monoidal
  · change Word.interp Y A.opInterp ww ≫ (tpowAdd Y 1 1).inv ≫ ((λ_ Y).hom ⊗ₘ (λ_ Y).hom) =
      𝟙 (𝟙_ D) ≫ A.copairing
    simp only [Word.interp, HabiroHopfObj.opInterp, tpowAdd, tpow, Iso.trans_inv, Iso.symm_inv,
      whiskerRightIso_inv]
    monoidal
  · change Word.interp Y A.opInterp vw ≫ (λ_ Y).hom = 𝟙 (𝟙_ D) ≫ A.ribbon
    simp only [Word.interp, HabiroHopfObj.opInterp]
    monoidal

end Free

end StatementNotions
