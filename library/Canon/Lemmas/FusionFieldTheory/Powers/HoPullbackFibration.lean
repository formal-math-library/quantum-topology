/-
Maps of homotopy fibre products of fibrations.
-/
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Maps of homotopy fibre products of fibrations

A map of cospans by three Kan fibrations induces a Kan fibration of homotopy fibre products: the
two points lift by the outer maps, and the path between their images lifts as the prism on a horn
together with its two ends is anodyne.

* `FusionFieldTheory.fibration_hoPullback_map`: the fibration.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- A map out of the product with the boundary of the interval composes in both components. -/
theorem boundaryOneTensorDesc_comp {K : SSet.{u}} (b₀ b₁ : K ⟶ Z) (γ : Z ⟶ Z') :
    boundaryOneTensorDesc b₀ b₁ ≫ γ = boundaryOneTensorDesc (b₀ ≫ γ) (b₁ ≫ γ) := by
  ext n s
  change γ.app n (if _ then _ else _) = if _ then _ else _
  split_ifs <;> rfl

/-- **A map of cospans by fibrations gives a fibration of homotopy fibre products.** -/
theorem fibration_hoPullback_map (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') [Fibration α]
    [Fibration β] [Fibration γ] (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    Fibration (hoPullback.map α β γ hf hg) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  constructor
  intro a b sq
  have hh : ∀ {E B : SSet.{u}} (p : E ⟶ B) [Fibration p], HasLiftingProperty Λ[m + 1, k].ι p :=
    fun p _ ↦ (SSet.anodyneExtensions.horn_ι k) _ ((HomotopicalAlgebra.fibration_iff p).1 ‹_›)
  have hX := hh α
  have hY := hh β
  have sX : CommSq (a ≫ hoPullback.fst f g) Λ[m + 1, k].ι α (b ≫ hoPullback.fst f' g') :=
    ⟨by simpa using congrArg (· ≫ hoPullback.fst f' g') sq.w⟩
  have sY : CommSq (a ≫ hoPullback.snd f g) Λ[m + 1, k].ι β (b ≫ hoPullback.snd f' g') :=
    ⟨by simpa using congrArg (· ≫ hoPullback.snd f' g') sq.w⟩
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (Λ[m + 1, k].ι)
  have han := SSet.anodyneExtensions_pushoutObjObjι sq₁₂ (SSet.anodyneExtensions.horn_ι k)
  have hW : HasLiftingProperty sq₁₂.ι γ := han _ ((HomotopicalAlgebra.fibration_iff γ).1 ‹_›)
  have w₀ : (a ≫ hoPullback.path f g) ≫ pathSpace.ev Z 0 =
      Λ[m + 1, k].ι ≫ sX.lift ≫ f := by
    rw [Category.assoc, ← hoPullback.condition₀, sX.fac_left_assoc, Category.assoc]
  have w₁ : (a ≫ hoPullback.path f g) ≫ pathSpace.ev Z 1 =
      Λ[m + 1, k].ι ≫ sY.lift ≫ g := by
    rw [Category.assoc, ← hoPullback.condition₁, sY.fac_left_assoc, Category.assoc]
  let top : sq₁₂.pt ⟶ Z := sq₁₂.isPushout.desc (uncurry (a ≫ hoPullback.path f g))
    (boundaryOneTensorDesc (sX.lift ≫ f) (sY.lift ≫ g)) (by
      change (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ _ ≫ uncurry _ =
        (∂Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ _
      rw [boundary_ι_whiskerRight_comp, whiskerLeft_boundaryOneTensorDesc, ← pathSpace.comp_ev,
        ← pathSpace.comp_ev, w₀, w₁])
  have hinl : sq₁₂.inl ≫ top = uncurry (a ≫ hoPullback.path f g) :=
    sq₁₂.isPushout.inl_desc _ _ _
  have hinr : sq₁₂.inr ≫ top = boundaryOneTensorDesc (sX.lift ≫ f) (sY.lift ≫ g) :=
    sq₁₂.isPushout.inr_desc _ _ _
  have e₁ : (Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι = sq₁₂.inl ≫ sq₁₂.ι := by
    rw [sq₁₂.inl_ι]
    rfl
  have e₂ : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (Δ[m + 1] : SSet.{u}) =
      sq₁₂.inr ≫ sq₁₂.ι := by
    rw [sq₁₂.inr_ι]
    rfl
  have sW : CommSq top sq₁₂.ι γ (uncurry (b ≫ hoPullback.path f' g')) := ⟨by
    refine sq₁₂.isPushout.hom_ext ?_ ?_
    · rw [reassoc_of% hinl, ← Category.assoc]
      refine Eq.trans ?_ (congrArg (· ≫ uncurry _) e₁)
      rw [← uncurry_natural_left, ← uncurry_natural_right]
      exact congrArg uncurry (by simpa using congrArg (· ≫ hoPullback.path f' g') sq.w)
    · rw [reassoc_of% hinr, ← Category.assoc]
      refine Eq.trans ?_ (congrArg (· ≫ uncurry _) e₂)
      rw [boundary_ι_whiskerRight_comp, ← pathSpace.comp_ev, ← pathSpace.comp_ev,
        Category.assoc, Category.assoc, ← hoPullback.condition₀, ← hoPullback.condition₁]
      rw [boundaryOneTensorDesc_comp, Category.assoc, Category.assoc, hf, hg]
      exact congrArg₂ boundaryOneTensorDesc
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f') sX.fac_right)).trans
          (Category.assoc _ _ _))
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g') sY.fac_right)).trans
          (Category.assoc _ _ _))⟩
  have h₁ : (Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ sW.lift = uncurry (a ≫ hoPullback.path f g) := by
    rw [e₁, Category.assoc, sW.fac_left, hinl]
  have h₂ : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ _ ≫ sW.lift =
      boundaryOneTensorDesc (sX.lift ≫ f) (sY.lift ≫ g) := by
    rw [e₂, Category.assoc, sW.fac_left, hinr]
  obtain ⟨e₀', e₁'⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq h₂
  refine ⟨⟨{ l := hoPullback.mk sX.lift sY.lift (curry sW.lift)
                    (by rw [pathSpace.comp_ev, uncurry_curry, e₀'])
                    (by rw [pathSpace.comp_ev, uncurry_curry, e₁'])
             fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst, sX.fac_left]
    · rw [Category.assoc, hoPullback.mk_snd, sY.fac_left]
    · rw [Category.assoc, hoPullback.mk_path]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry, h₁]
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, sX.fac_right]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, sY.fac_right]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, sW.fac_right]

end FusionFieldTheory
