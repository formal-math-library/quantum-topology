import Canon.Lemmas.LanglandsTheory.Family.SectionPushes
import Canon.Lemmas.LanglandsTheory.Family.RestrictedValues
import Canon.Lemmas.LanglandsTheory.Family.UniversalFromSections

/-!
# Universal values read on models of the spaces of parts

When the map of a transport is isomorphic over the base to a map of spaces, the arrow of a value
pulls back to an arrow to a pullback along that map, universal over the same maps of pointed sets.

## Main results

* `LanglandsTheory.exists_pulledValue`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory

/-- In a commutative square of simplicial sets an edge into the image of one corner has a universal
class when the image of the edge it comes from does. -/
theorem isUniversalOver_of_square_edge {X Y Z Z' : SSet.{w}} {D : Type*} [Category* D]
    {P : ((truncation 2).obj X).HomotopyCategory ⥤ D}
    {P' : ((truncation 2).obj Z).HomotopyCategory ⥤ D} {a b c : D} {φ : a ⟶ b} {ψ : b ⟶ c}
    (r : Y ⟶ X) (q : Z ⟶ Y) (J : Z ⟶ Z') (t : Z' ⟶ X) (hsq : q ≫ r = J ≫ t) {y : Y _⦋0⦌}
    {z : Z _⦋0⦌} (e : Edge y (q.app _ z)) (g : Edge (r.app _ y) (t.app _ (J.app _ z)))
    (hg : r.app _ e.edge = g.edge)
    (h : IsUniversalOver P P'
      (mapHomotopyCategory ((truncation 2).map q) ⋙ mapHomotopyCategory ((truncation 2).map r))
      (x := HomotopyCategory.mk (r.app _ y)) (y := HomotopyCategory.mk z) φ ψ
      ((mapHomotopyCategory ((truncation 2).map r)).map (HomotopyCategory.homMk e.toTruncated))) :
    IsUniversalOver P P'
      (mapHomotopyCategory ((truncation 2).map J) ⋙ mapHomotopyCategory ((truncation 2).map t))
      (x := HomotopyCategory.mk (r.app _ y)) (y := HomotopyCategory.mk z) φ ψ
      (HomotopyCategory.homMk g.toTruncated) := by
  refine (isUniversalOver_congr ?_ rfl (homMk_heq_of_edge_eq r e g hg).symm).1 h
  exact ((congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp J t)).symm.trans
    (congrArg (fun F => mapHomotopyCategory ((truncation 2).map F)) hsq.symm)).trans
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp q r))

variable {B E K K' W : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B}
  {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {s : partPoints ω σ ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) {v v' : SubOperation π σ} {f : v ⟶ v'}
  {c : FinPtd.{w}} {ψ : (SubOperation.toFinPtd σ).obj v' ⟶ c}

/-- **The pulled-back arrow of a universal value is universal**, for any name of pullback along
the map. -/
theorem exists_pulledValue (T : PartTransport ω β f)
    (hu : IsUniversalOver (PartSections.index ω β p v) (PartSections.index ω β p v')
      (T.pullFunctor p) ((SubOperation.toFinPtd σ).map f) ψ (T.valueHom hs))
    (i : K ≅ partSpace ω v) (hi : i.hom ≫ partSpace.base ω β v = a)
    (j : K' ≅ partSpace ω v') (hj : j.hom ≫ partSpace.base ω β v' = a') (t : K ⟶ K')
    (ht : t ≫ a' = a) (hT : i.hom ≫ T.target = t ≫ j.hom)
    (F : sectionsOn p a' ⟶ sectionsOn p a) (hF : sectionsPullback p t ht = F) :
    ∃ g : Edge ((sectionsPullback p i.hom hi).app _ (SSet.yonedaEquiv (partValue v hs)))
        (F.app _ ((sectionsPullback p j.hom hj).app _ (SSet.yonedaEquiv (partValue v' hs)))),
      g.edge = (sectionsPullback p i.hom hi).app _ (T.valueEdge hs).edge ∧
      (coCartesianSectionsProj p (a ▷ NFin.{w})).app _ g.edge =
        ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map f) ∧
      IsUniversalOver (sectionsIndex p a) (sectionsIndex p a')
        (mapHomotopyCategory ((truncation 2).map F))
        (y := HomotopyCategory.mk
          ((sectionsPullback p j.hom hj).app _ (SSet.yonedaEquiv (partValue v' hs))))
        ((SubOperation.toFinPtd σ).map f) ψ (HomotopyCategory.homMk g.toTruncated) := by
  subst hF
  let EI := sectionsFunctor p i.hom hi
  let EJ := sectionsFunctor p j.hom hj
  have : EI.IsEquivalence := Hecke.isEquivalence_sectionsFunctor_of_iso p i hi
  have : EJ.IsEquivalence := Hecke.isEquivalence_sectionsFunctor_of_iso p j hj
  have hpull : T.restrict p ≫ sectionsPullback p i.hom hi =
      sectionsPullback p j.hom hj ≫ sectionsPullback p t ht := by
    refine (sectionsPullback_comp p _ T.target_base _ _).trans
      (Eq.trans ?_ (sectionsPullback_comp p _ _ _ _).symm)
    congr 1
  have htgt : (sectionsPullback p i.hom hi).app _
      ((T.restrict p).app _ (SSet.yonedaEquiv (partValue v' hs))) =
      (sectionsPullback p t ht).app _
        ((sectionsPullback p j.hom hj).app _ (SSet.yonedaEquiv (partValue v' hs))) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hpull (op ⦋0⦌)) _
  let g₀ := (T.valueEdge hs).map (sectionsPullback p i.hom hi)
  let g := Edge.mk g₀.edge g₀.src_eq (g₀.tgt_eq.trans htgt)
  refine ⟨g, rfl, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionsPullback_proj p i.hom hi) _) _).trans
        ((proj_valueEdge hs T).trans (yonedaEquiv_partsPositions _))
  · have hI : EI ⋙ sectionsIndex p a = PartSections.index ω β p v := sectionsFunctor_index p _ _
    have hJ : EJ ⋙ sectionsIndex p a' = PartSections.index ω β p v' := sectionsFunctor_index p _ _
    have h₁ : IsUniversalOver (sectionsIndex p a) (PartSections.index ω β p v')
        (T.pullFunctor p ⋙ EI) ((SubOperation.toFinPtd σ).map f) ψ (EI.map (T.valueHom hs)) :=
      (IsUniversalOver.map_iff hI).2 hu
    have h₂ : IsUniversalOver (sectionsIndex p a) (PartSections.index ω β p v')
        (EJ ⋙ sectionsFunctor p t ht) ((SubOperation.toFinPtd σ).map f) ψ
        (x := EI.obj (valueObj hs v)) (y := valueObj hs v')
        (HomotopyCategory.homMk g.toTruncated) :=
      isUniversalOver_of_square_edge (sectionsPullback p i.hom hi) (T.restrict p)
        (sectionsPullback p j.hom hj) (sectionsPullback p t ht) hpull (T.valueEdge hs) g rfl h₁
    exact isUniversalOver_of_precomp (P := sectionsIndex p a) (P' := sectionsIndex p a')
      (P'' := PartSections.index ω β p v') (R := sectionsFunctor p t ht)
      (x := EI.obj (valueObj hs v)) (z := valueObj hs v')
      (θ := HomotopyCategory.homMk g.toTruncated) EJ
      (Hecke.surjective_sectionsFunctor_of_iso p j hj) hJ h₂

end LanglandsTheory

end
