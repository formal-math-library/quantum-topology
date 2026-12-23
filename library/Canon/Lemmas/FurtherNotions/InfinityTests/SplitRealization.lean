import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.InfinityCat.BotDelta
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.Monadicity.OppositeCones
import Canon.Lemmas.InfinityCat.Monadicity.OppositeSplit
import Mathlib.CategoryTheory.Adjunction.Opposites

/-!
# Split objects have a colimit or limit that every functor preserves

A diagram on a category with a terminal object has its value there as colimit.  So a split
simplicial object of an infinity-category has a geometric realisation, which every functor
preserves (Lurie, *Higher algebra*, Remark 4.7.2.4), and dually for split cosimplicial objects.

* `InfinityCat.IsSplitSimplicialObject.exists_isColimitCocone`
* `InfinityCat.IsSplitCosimplicialObject.exists_isLimitOfDiagram`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {J : Type u} [Category.{0} J] {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- The colimit of a diagram on a category with a terminal object is its value there. -/
theorem isColimitCocone_toTerminal {t : J} (ht : IsTerminal t)
    (α : 𝟭 J ⟶ (Functor.const J).obj t) (D : nerve J ⟶ X) :
    IsColimitCocone (nerveHomotopy α ≫ D) (D.app _ (nerveEquiv.symm t)) := by
  let P := ULift.{u} (Discrete PUnit.{1})
  let : Category.{0} P := uliftCategory _
  let pt : P := ⟨⟨PUnit.unit⟩⟩
  let G : P ⥤ J := (Functor.const P).obj t
  let L : J ⥤ P := (Functor.const J).obj pt
  have hP (a b : P) : Subsingleton (a ⟶ b) := inferInstanceAs (Subsingleton (a.down ⟶ b.down))
  let adj : L ⊣ G := Adjunction.mkOfHomEquiv
    { homEquiv := fun a b =>
        { toFun := fun _ => ht.from a
          invFun := fun _ => 𝟙 pt
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => ht.hom_ext _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => ht.hom_ext _ _ }
  have hk : ι₁ ≫ nerveHomotopy α ≫ D = SSet.const (D.app _ (nerveEquiv.symm t)) := by
    rw [← Category.assoc, ι₁_nerveHomotopy, nerveMap_const]
    exact SSet.const_comp _ _
  refine (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal
    (isCofinal_nerveMap_of_adjunction adj) hk).1 ?_
  have hα : Functor.whiskerLeft G α = 𝟙 G := NatTrans.ext (funext fun _ => ht.hom_ext _ _)
  have e : nerveMap G ▷ Δ[1] ≫ nerveHomotopy α ≫ D =
      SSet.const (D.app _ (nerveEquiv.symm t)) := by
    have e' : nerveHomotopy (Functor.whiskerLeft G α) = fst _ _ ≫ nerveMap G :=
      (congrArg (nerveHomotopy (F := G) (F' := G)) hα).trans (nerveHomotopy_id G)
    rw [← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy, e', nerveMap_const]
    exact (congrArg (· ≫ D) (SSet.comp_const _ _)).trans (SSet.const_comp _ _)
  rw [e]
  have : Nonempty P := ⟨pt⟩
  exact FoundationalLemmas.isColimitCocone_const_of_isSifted (isSifted_nerve_of_adjunction_diag
    (L := CategoryTheory.Prod.fst P P) (Adjunction.mkOfHomEquiv
      { homEquiv := fun a b =>
          { toFun := fun _ => (𝟙 pt, 𝟙 pt)
            invFun := fun _ => 𝟙 pt
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
        homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
        homEquiv_naturality_right := fun _ _ =>
          Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) })) _

/-- **A split simplicial object of an infinity-category has a geometric realisation that every
functor preserves.** -/
theorem IsSplitSimplicialObject.exists_isColimitCocone {V : SimplicialObjectIn X}
    (hV : IsSplitSimplicialObject V) :
    ∃ (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌), ι₀ ≫ h = V ∧ IsColimitCocone h x ∧
      ∀ (Y : SSet.{u}) [Quasicategory Y] (G : X ⟶ Y), IsColimitCocone (h ≫ G) (G.app _ x) := by
  obtain ⟨W, rfl⟩ := hV
  let t : BotDelta.{u}ᵒᵖ := op BotDelta.augmentation
  have ht : IsTerminal t := terminalOpOfInitial BotDelta.isInitialAugmentation
  let α : 𝟭 BotDelta.{u}ᵒᵖ ⟶ (Functor.const _).obj t :=
    { app := fun _ => ht.from _
      naturality := fun _ _ _ => ht.hom_ext _ _ }
  have key (Y : SSet.{u}) [Quasicategory Y] (D : nerve BotDelta.{u}ᵒᵖ ⟶ Y) :
      IsColimitCocone (nerveMap BotDelta.addBot.{u}.op ▷ Δ[1] ≫ nerveHomotopy α ≫ D)
        (D.app _ (nerveEquiv.symm t)) := by
    have h := isColimitCocone_toTerminal ht α D
    exact (FoundationalLemmas.isColimitCocone_whiskerRight_iff_of_isCofinal
      (isCofinal_nerveMap_of_adjunction BotDelta.adjunction.op) h.1).2 h
  refine ⟨_, _, ?_, key X W, fun Y _ G => ?_⟩
  · refine (ι₀_comp_assoc _ _).trans ?_
    rw [ι₀_nerveHomotopy_assoc]
    rfl
  · exact (iff_of_eq (congrArg (IsColimitCocone · _) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).2 (key Y (W ≫ G))

/-- **A split cosimplicial object of an infinity-category has a totalisation that every functor
preserves.** -/
theorem IsSplitCosimplicialObject.exists_isLimitOfDiagram {V : CosimplicialObjectIn X}
    (hV : IsSplitCosimplicialObject V) (F : X ⟶ Y) :
    ∃ c : ConeOver V, IsLimitOfDiagram V c ∧ MapsToLimit F c := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  have h := (isGSplit_opSimplicialObject_iff (𝟙 X) V).2 (by rwa [IsFSplit, Category.comp_id])
  rw [IsGSplit, CategoryTheory.Functor.map_id, Category.comp_id] at h
  obtain ⟨g, x, h₀, hg, hG⟩ := h.exists_isColimitCocone
  exact (exists_limitCone_iff_opposite F V).2 ⟨g, x, h₀, hg, hG _ _⟩

end InfinityCat
