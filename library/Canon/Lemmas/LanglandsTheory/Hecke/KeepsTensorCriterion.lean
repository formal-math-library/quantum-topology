import Canon.Lemmas.LanglandsTheory.Family.HomotopyColours
import Canon.Lemmas.LanglandsTheory.Hecke.TensorBaseChangeOne

/-!
# A criterion for keeping universal arrows under tensoring

An index of a family of changes keeps universal arrows under tensoring as soon as its square comes
from a strict square with base change by an equivalence into the corner and a homotopy of a side
to a map through an equivalence, and the changed map satisfies the projection formula.

## Main results

* `LanglandsTheory.Hecke.ChangeFamily.isUniversalArrowTo_of_square`
* `LanglandsTheory.Hecke.ChangeFamily.keepsTensor_of_square`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

/-- The isomorphisms of factors through equal composites agree up to identifications. -/
theorem factorsIso_app_congr {A C D T : Type*} [Category* A] [Category* C] [Category* D]
    [Category* T] (F : C ⥤ D) [F.IsEquivalence] {G G' : D ⥤ T} {U U' V V' : A ⥤ T} (R : A ⥤ D)
    (h : F ⋙ G = F ⋙ G') (hU : R ⋙ G = U) (hU' : R ⋙ G' = U') (hV : R ⋙ G = V)
    (hV' : R ⋙ G' = V') (Z : A) (e₀ : U.obj Z = V.obj Z) (e₁ : V'.obj Z = U'.obj Z) :
    (factorsIso F R h hU hU').hom.app Z =
      eqToHom e₀ ≫ (factorsIso F R h hV hV').hom.app Z ≫ eqToHom e₁ := by
  subst hU hU' hV hV'
  simp

variable {B K M E : SSet.{w}} {k : K ⟶ B} {m : M ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  [Quasicategory (B ⊗ NFin.{w})] {n : ℕ} (F : ChangeFamily k m n) (i : Fin n)

/-- The comparison of a family of changes is the isomorphism of its homotopy. -/
theorem ChangeFamily.compare_eq_homotopyIso (hp : IsCoCartesianFibration p)
    (h₀ : (F.left i ≫ F.push i) ≫ F.tgtBase i = k)
    (h₁ : (F.base ≫ F.right i) ≫ F.tgtBase i = k) (z : SectionsHo p (F.tgtBase i)) :
    F.compare hp i z =
      eqToHom (sectionsFunctor_obj_comp (F.push_over i) (F.left_over i) rfl h₀ z) ≫
        (homotopyIso hp (F.path i) (F.path_over i) (F.ι₀_path i) (F.ι₁_path i) h₀ h₁).hom.app z ≫
        eqToHom (sectionsFunctor_obj_comp (F.right_over i) F.base_over rfl h₁ z).symm := by
  have := isEquivalence_sectionsFunctor_fst hp k
  rw [ChangeFamily.compare, homotopyIso_def, F.iso_def hp i]
  exact factorsIso_app_congr _ _ _ _ _ _ _ z _ _

variable [Quasicategory B] {hq : IsCoCartesianFamily p} {P Q : SSet.{w}} {aP : P ⟶ B}
  {aQ : Q ⟶ B}

/-- **Universal arrows stay universal** at an index whose square comes from a strict one with base
change. -/
theorem ChangeFamily.isUniversalArrowTo_of_square {c : P ⟶ F.src i} (hc : c ≫ F.srcBase i = aP)
    {t : P ⟶ Q} (ht : t ≫ aQ = aP) {q : Q ⟶ F.tgt i} (hqb : q ≫ F.tgtBase i = aQ)
    (hs : c ≫ F.push i = t ≫ q) {pr : Q ⟶ M} (hpr : pr ≫ m = aQ)
    (r₀ : Q ⊗ (Δ[1] : SSet.{w}) ⟶ F.tgt i) (hr₀ : r₀ ≫ F.tgtBase i = fst _ _ ≫ aQ)
    (q₀ : ι₀ ≫ r₀ = q) (q₁ : ι₁ ≫ r₀ = pr ≫ F.right i) {l : K ⟶ P} (hl : l ≫ aP = k)
    (hlE : (colourSections hq l hl).IsEquivalence)
    (hprE : (colourSections hq pr hpr).IsEquivalence) (hlc : l ≫ c = F.left i)
    (hlt : (l ≫ t) ≫ pr = F.base) (hlr : (l ≫ t) ▷ (Δ[1] : SSet.{w}) ≫ r₀ = F.path i)
    (hBC : ∀ (A : Colours (isOperatorCategory_sectionsIndex hq (F.srcBase i)))
      (Z : Colours (isOperatorCategory_sectionsIndex hq (F.tgtBase i)))
      (η : A ⟶ (colourSections hq (F.push i) (F.push_over i)).obj Z),
      (colourSections hq (F.push i) (F.push_over i)).IsUniversalArrowTo η →
        ∃ e : (colourSections hq c hc).obj ((colourSections hq (F.push i) (F.push_over i)).obj Z) =
            (colourSections hq t ht).obj ((colourSections hq q hqb).obj Z),
          (colourSections hq t ht).IsUniversalArrowTo
            ((colourSections hq c hc).map η ≫ eqToHom e))
    (A : Colour (sectionsIndex p (F.srcBase i))) (Z : Colour (sectionsIndex p (F.tgtBase i)))
    (η : A ⟶ (sectionsOperatorMap hq (F.push i) (F.push_over i)).colour Z)
    (hη : (colourSections hq (F.push i) (F.push_over i)).IsUniversalArrowTo (M := A) (N := Z) η)
    (η' : (sectionsOperatorMap hq (F.left i) (F.left_over i)).colour A ⟶
      (sectionsOperatorMap hq F.base F.base_over).colour
        ((sectionsOperatorMap hq (F.right i) (F.right_over i)).colour Z))
    (hη' : η'.1 = (sectionsFunctor p (F.left i) (F.left_over i)).map η.1 ≫ F.compare hq.1 i Z.1) :
    (colourSections hq F.base F.base_over).IsUniversalArrowTo η' := by
  obtain ⟨e, he⟩ := hBC A Z η hη
  have h₀ : (F.left i ≫ F.push i) ≫ F.tgtBase i = k := by
    rw [Category.assoc, F.push_over, F.left_over]
  have h₁ : (F.base ≫ F.right i) ≫ F.tgtBase i = k := by
    rw [Category.assoc, F.right_over, F.base_over]
  have hu := isUniversalArrowTo_colourSquare hq hq.1 (F.push_over i) (F.right_over i) hc ht hqb hs
    hpr r₀ hr₀ q₀ q₁ hl (F.left_over i) hlc F.base_over hlt (F.path i) (F.path_over i)
    (F.ι₀_path i) (F.ι₁_path i) hlr η e he
  refine (congrArg (colourSections hq F.base F.base_over).IsUniversalArrowTo
    (Subtype.ext ?_)).mpr hu
  rw [hη', F.compare_eq_homotopyIso i hq.1 h₀ h₁]
  erw [colourHom_comp_val hq, colourSections_map_val hq, colourSquareApp_val hq]
  exact rfl

/-- **Universal arrows stay universal under tensoring** at an index whose square comes from a
strict one with base change, if the changed map satisfies the projection formula. -/
theorem ChangeFamily.keepsTensor_of_square {c : P ⟶ F.src i} (hc : c ≫ F.srcBase i = aP)
    {t : P ⟶ Q} (ht : t ≫ aQ = aP) {q : Q ⟶ F.tgt i} (hqb : q ≫ F.tgtBase i = aQ)
    (hs : c ≫ F.push i = t ≫ q) {pr : Q ⟶ M} (hpr : pr ≫ m = aQ)
    (r₀ : Q ⊗ (Δ[1] : SSet.{w}) ⟶ F.tgt i) (hr₀ : r₀ ≫ F.tgtBase i = fst _ _ ≫ aQ)
    (q₀ : ι₀ ≫ r₀ = q) (q₁ : ι₁ ≫ r₀ = pr ≫ F.right i) {l : K ⟶ P} (hl : l ≫ aP = k)
    (hlE : (colourSections hq l hl).IsEquivalence)
    (hprE : (colourSections hq pr hpr).IsEquivalence) (hlc : l ≫ c = F.left i)
    (hlt : (l ≫ t) ≫ pr = F.base) (hlr : (l ≫ t) ▷ (Δ[1] : SSet.{w}) ≫ r₀ = F.path i)
    (hBC : ∀ (A : Colours (isOperatorCategory_sectionsIndex hq (F.srcBase i)))
      (Z : Colours (isOperatorCategory_sectionsIndex hq (F.tgtBase i)))
      (η : A ⟶ (colourSections hq (F.push i) (F.push_over i)).obj Z),
      (colourSections hq (F.push i) (F.push_over i)).IsUniversalArrowTo η →
        ∃ e : (colourSections hq c hc).obj ((colourSections hq (F.push i) (F.push_over i)).obj Z) =
            (colourSections hq t ht).obj ((colourSections hq q hqb).obj Z),
          (colourSections hq t ht).IsUniversalArrowTo
            ((colourSections hq c hc).map η ≫ eqToHom e))
    (hPF : ∀ (A : Colours (isOperatorCategory_sectionsIndex hq k))
      (R : Colours (isOperatorCategory_sectionsIndex hq m))
      (v : A ⟶ (colourSections hq F.base F.base_over).obj R),
      (colourSections hq F.base F.base_over).IsUniversalArrowTo v →
        ∀ W, (colourSections hq F.base F.base_over).IsUniversalArrowTo
          (v ▷ (colourSections hq F.base F.base_over).obj W ≫
            Functor.LaxMonoidal.μ (colourSections hq F.base F.base_over) R W)) :
    F.KeepsTensor hq i := by
  intro A Z η hη η' hη' W
  exact hPF _ ((colourSections hq (F.right i) (F.right_over i)).obj Z) η'
    (F.isUniversalArrowTo_of_square i hc ht hqb hs hpr r₀ hr₀ q₀ q₁ hl hlE hprE hlc hlt hlr hBC
      A Z η hη η' hη') W

end LanglandsTheory.Hecke
