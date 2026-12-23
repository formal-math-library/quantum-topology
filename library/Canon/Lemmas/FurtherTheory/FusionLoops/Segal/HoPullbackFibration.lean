import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# Fibrations of homotopy fibre products

* `isWeakEquivalence_map_of_globular`: in a globular space a change of indices which is invertible
  before a place where both indices are points is a weak homotopy equivalence.
* `fibration_hoPullback_map`: Kan fibrations in every variable give one of the homotopy fibre
  products.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismGeneral.DualPart

variable {N : ℕ} {X : NUpleSimplicialSpace.{u} N}

/-- In a globular space a change of indices which is invertible before a place where both
indices are points is a weak homotopy equivalence. -/
theorem isWeakEquivalence_map_of_globular {i : Fin N}
    (h : ∀ k, IsEssentiallyConstant ((freezeFunctor i k).op ⋙ X)) {K L : Fin N → SimplexCategory}
    (f : K ⟶ L) (hf : ∀ m, m < i → IsIso (f m)) (hK : K i = ⦋0⦌) (hL : L i = ⦋0⦌) :
    IsWeakEquivalence (X.map f.op) := by
  let P := freezeFunctor i L
  have hlt : ∀ (M : Fin N → SimplexCategory) m, m < i → P.obj M m = L m := fun M m hm => by
    simp [P, freezeFunctor, hm]
  have heq : ∀ M : Fin N → SimplexCategory, P.obj M i = ⦋0⦌ := fun M => by
    simp [P, freezeFunctor]
  have hgt : ∀ (M : Fin N → SimplexCategory) m, i < m → P.obj M m = M m := fun M m hm => by
    simp [P, freezeFunctor, not_lt.2 hm.le, hm.ne']
  let α : K ⟶ P.obj K := fun m =>
    if hm : m < i then f m ≫ eqToHom (hlt K m hm).symm
    else if he : m = i then eqToHom (he ▸ hK.trans (heq K).symm)
    else eqToHom (hgt K m (lt_of_le_of_ne (not_lt.1 hm) (Ne.symm he))).symm
  let β : P.obj L ⟶ L := fun m =>
    if hm : m < i then eqToHom (hlt L m hm)
    else if he : m = i then eqToHom (he ▸ (heq L).trans hL.symm)
    else eqToHom (hgt L m (lt_of_le_of_ne (not_lt.1 hm) (Ne.symm he)))
  have : IsIso α := by
    have : ∀ m, IsIso (α m) := fun m => by
      dsimp only [α]
      split_ifs with hm he
      · have := hf m hm
        infer_instance
      all_goals infer_instance
    exact (Pi.isoMk fun m => asIso (α m)).isIso_hom
  have : IsIso β := by
    have : ∀ m, IsIso (β m) := fun m => by
      dsimp only [β]
      split_ifs <;> infer_instance
    exact (Pi.isoMk fun m => asIso (β m)).isIso_hom
  have e : f = α ≫ P.map f ≫ β := funext fun m => by
    rcases lt_trichotomy m i with hm | rfl | hm
    · have e' : P ⋙ Pi.eval (fun _ : Fin N => SimplexCategory) m =
          (Functor.const _).obj (L m) := by
        simp [P, freezeFunctor, Functor.pi'_eval, hm]
      have hP : (P.map f) m = _ := Functor.congr_hom e' f
      simp only [α, β, hm, dif_pos, Pi.comp_apply, hP, Category.assoc, Functor.const_obj_map]
      exact ((congrArg (f m ≫ ·)
        ((congrArg (fun x ↦ eqToHom _ ≫ x ≫ eqToHom _)
          ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))).trans
          ((congrArg (eqToHom _ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)))).trans
        (Category.comp_id _)).symm
    · exact (SimplexCategory.isTerminalZero.ofIso (eqToIso hL.symm)).hom_ext _ _
    · have e' : P ⋙ Pi.eval (fun _ : Fin N => SimplexCategory) m = Pi.eval _ m := by
        simp [P, freezeFunctor, Functor.pi'_eval, not_lt.2 hm.le, hm.ne']
      have hP : (P.map f) m = _ := Functor.congr_hom e' f
      simp only [α, β, Pi.comp_apply, dif_neg (not_lt.2 hm.le), dif_neg hm.ne']
      exact (conj_eqToHom_iff_heq _ _ (hgt K m hm).symm (hgt L m hm).symm).2
        (Functor.hcongr_hom e' f).symm
  rw [e, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
  exact ((isWeakEquivalence_of_isIso _).comp ((h L).isWeakEquivalence_map_op f)).comp
    (isWeakEquivalence_of_isIso _)

/-! ### Replacing one index -/

end CobordismGeneral.DualPart

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat

namespace CobordismGeneral.Values

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- The map out of the two ends of a cylinder followed by a map. -/
theorem boundaryOneTensorDesc_comp {K : SSet.{u}} (b₀ b₁ : K ⟶ Z) (γ : Z ⟶ Z') :
    boundaryOneTensorDesc b₀ b₁ ≫ γ = boundaryOneTensorDesc (b₀ ≫ γ) (b₁ ≫ γ) := by
  ext n s
  exact apply_ite (γ.app n) _ _ _

/-- **Kan fibrations in every variable give one of the homotopy fibre products.** -/
theorem fibration_hoPullback_map (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z') (h₁ : f ≫ γ = α ≫ f')
    (h₂ : g ≫ γ = β ≫ g') [Fibration α] [Fibration β] [Fibration γ] :
    Fibration (hoPullback.map α β γ h₁ h₂) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨m, ⟨k⟩⟩ := hj
  constructor
  intro a b sq
  have hlift : ∀ {P Q : SSet.{u}} (p : P ⟶ Q) [Fibration p],
      HasLiftingProperty (Λ[m + 1, k].ι) p := fun p _ =>
    SSet.anodyneExtensions.horn_ι k p ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have := hlift α
  have := hlift β
  have sqX : CommSq (a ≫ hoPullback.fst f g) (Λ[m + 1, k].ι) α (b ≫ hoPullback.fst f' g') :=
    ⟨by rw [Category.assoc, ← hoPullback.map_fst α β γ h₁ h₂, sq.w_assoc]⟩
  have sqY : CommSq (a ≫ hoPullback.snd f g) (Λ[m + 1, k].ι) β (b ≫ hoPullback.snd f' g') :=
    ⟨by rw [Category.assoc, ← hoPullback.map_snd α β γ h₁ h₂, sq.w_assoc]⟩
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι (Λ[m + 1, k].ι)
  have han := SSet.anodyneExtensions_pushoutObjObjι sq₁₂ (SSet.anodyneExtensions.horn_ι k)
  let top : sq₁₂.pt ⟶ Z := sq₁₂.isPushout.desc (uncurry (a ≫ hoPullback.path f g))
    (boundaryOneTensorDesc (sqX.lift ≫ f) (sqY.lift ≫ g)) (by
      change (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ _ ≫ uncurry (a ≫ hoPullback.path f g) =
        (∂Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ _
      rw [boundary_ι_whiskerRight_comp, whiskerLeft_boundaryOneTensorDesc, ← pathSpace.comp_ev,
        ← pathSpace.comp_ev]
      simp only [Category.assoc]
      rw [← hoPullback.condition₀, ← hoPullback.condition₁]
      exact congrArg₂ boundaryOneTensorDesc
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) sqX.fac_left.symm).trans
          (Category.assoc _ _ _)))
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) sqY.fac_left.symm).trans
          (Category.assoc _ _ _))))
  let bottom := uncurry (b ≫ hoPullback.path f' g')
  have e₀ : sqX.lift ≫ f ≫ γ = pathSpace.incl (Δ[m + 1] : SSet.{u}) 0 ≫ bottom := by
    rw [← pathSpace.comp_ev, h₁, ← Category.assoc, sqX.fac_right, Category.assoc, Category.assoc,
      hoPullback.condition₀]
  have e₁ : sqY.lift ≫ g ≫ γ = pathSpace.incl (Δ[m + 1] : SSet.{u}) 1 ≫ bottom := by
    rw [← pathSpace.comp_ev, h₂, ← Category.assoc, sqY.fac_right, Category.assoc, Category.assoc,
      hoPullback.condition₁]
  have w : CommSq top sq₁₂.ι γ bottom := ⟨sq₁₂.isPushout.hom_ext (by
      rw [sq₁₂.isPushout.inl_desc_assoc, ← Category.assoc, sq₁₂.inl_ι]
      change _ = (Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ bottom
      rw [← uncurry_natural_left, ← uncurry_natural_right, Category.assoc,
        ← hoPullback.map_path α β γ h₁ h₂, sq.w_assoc])
    (by
      rw [sq₁₂.isPushout.inr_desc_assoc, ← Category.assoc, sq₁₂.inr_ι, boundaryOneTensorDesc_comp,
        Category.assoc, Category.assoc, e₀, e₁]
      exact (boundary_ι_whiskerRight_comp bottom).symm)⟩
  have : HasLiftingProperty sq₁₂.ι γ :=
    han γ ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)
  have hl : (Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ w.lift = uncurry (a ≫ hoPullback.path f g) := by
    have h : (Δ[1] : SSet.{u}) ◁ Λ[m + 1, k].ι = sq₁₂.inl ≫ sq₁₂.ι := by
      rw [sq₁₂.inl_ι]
      rfl
    rw [h, Category.assoc, w.fac_left]
    exact sq₁₂.isPushout.inl_desc _ _ _
  have hr : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (Δ[m + 1] : SSet.{u}) ≫ w.lift =
      boundaryOneTensorDesc (sqX.lift ≫ f) (sqY.lift ≫ g) := by
    have h : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ (Δ[m + 1] : SSet.{u}) =
        sq₁₂.inr ≫ sq₁₂.ι := by
      rw [sq₁₂.inr_ι]
      rfl
    rw [h, Category.assoc, w.fac_left]
    exact sq₁₂.isPushout.inr_desc _ _ _
  obtain ⟨p₀, p₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hr
  refine CommSq.HasLift.mk' ⟨hoPullback.mk sqX.lift sqY.lift (curry w.lift)
    (by rw [pathSpace.comp_ev, uncurry_curry, p₀]) (by rw [pathSpace.comp_ev, uncurry_curry, p₁]),
    ?_, ?_⟩
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst, sqX.fac_left]
    · rw [Category.assoc, hoPullback.mk_snd, sqY.fac_left]
    · rw [Category.assoc, hoPullback.mk_path, ← curry_natural_left]
      exact (congrArg curry hl).trans (curry_uncurry _)
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, sqX.fac_right]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, sqY.fac_right]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, ← curry_natural_right,
        w.fac_right, curry_uncurry]

end CobordismGeneral.Values

end FurtherTheory.FusionLoops
