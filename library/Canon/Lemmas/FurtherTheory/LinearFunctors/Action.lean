import Canon.Lemmas.FurtherTheory.EnvelopingAlgebra.StableAlgebra
import Canon.Lemmas.InfinityCat.TensorExchange
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored

/-!
# Linear functors and the action

A linear functor between infinity-categories tensored over `A` respects the actions: `F (a ⊗ m)` is
`a ⊗ F m`.  An endofunctor of a monoidal infinity-category that is linear over `A`, acting through a
monoidal functor `f`, is on objects a functor `φ` with `φ (f a ⊗ b) = f a ⊗ φ b`.

## Main results

* `FurtherTheory.areNaturallyEquivalent_of_isLinearFunctor`: linear functors respect the actions.
* `FurtherTheory.exists_areNaturallyEquivalent_of_isLinearFunctor`: linear endofunctors of a
  monoidal infinity-category.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherTheory

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A}

/-- **Linear functors respect the action**: `F (a ⊗ m)` is `a ⊗ F m`, naturally. -/
theorem areNaturallyEquivalent_of_isLinearFunctor (hr : IsLeftTensored p r)
    (hr' : IsLeftTensored p r') {F : M ⟶ N} (hF : IsLinearFunctor p r r' F)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
      tensoredUnderlying p r} (hT : IsActionFunctor p r T)
    {T' : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r' : SSet.{u}) ⟶
      tensoredUnderlying p r'} (hT' : IsActionFunctor p r' T') :
    AreNaturallyEquivalent (T ≫ hF.underlying) ((𝟙 _ ⊗ₘ hF.underlying) ≫ T') := by
  obtain ⟨G, D, hG, hD, e⟩ := hT
  obtain ⟨G', D', hG', hD', e'⟩ := hT'
  have hq := hr'.isCoCartesianFibration
  have := hq.1
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_fibre (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
  have hFp : F ≫ r' ≫ p = r ≫ p := by rw [← Category.assoc, hF.1]
  let F₁ : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶
    fibre (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) := fibreMap F hFp _
  have h₁ : AreNaturallyEquivalent (F₁ ≫ G') (G ≫ hF.underlying) :=
    hG.areNaturallyEquivalent_fibreMap hq F hFp hF.2 hG'
  have h₂ : AreNaturallyEquivalent (F₁ ≫ D') (D ≫ hF.underlying) :=
    hD.areNaturallyEquivalent_fibreMap hq F hFp hF.2 hD'
  let P : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶
    deltaUnderlying 1 p := fibreMap r rfl _
  let P' : (fibre (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶
    deltaUnderlying 1 p := fibreMap r' rfl _
  have h₀ : F₁ ≫ P' = P := by
    refine (cancel_mono (deltaUnderlying 1 p).ι).1 ?_
    exact congrArg ((fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι ≫ ·) hF.1
  obtain ⟨G₀, hG₀, hE⟩ := hr.segal 1
  have hGG : AreNaturallyEquivalent G₀ G :=
    hG₀.areNaturallyEquivalent hr.isCoCartesianFibration (by rw [ModuleAlong.edgeOf_δ_zero]) hG
  refine (hE.of_areNaturallyEquivalent (hGG.lift _)).cancel_left ?_
  have h₃ : AreNaturallyEquivalent (lift P G ≫ T ≫ hF.underlying) (D ≫ hF.underlying) :=
    (AreNaturallyEquivalent.comp_right e hF.underlying).symm
  have h₄ : AreNaturallyEquivalent (F₁ ≫ D') (F₁ ≫ lift P' G' ≫ T') := e'.comp_left F₁
  have h₅ : AreNaturallyEquivalent (F₁ ≫ lift P' G') (lift P G ≫ (𝟙 _ ⊗ₘ hF.underlying)) := by
    rw [comp_lift, h₀, lift_map, Category.comp_id]
    exact (areNaturallyEquivalent_refl P).prod_lift h₁
  exact h₃.trans (h₂.symm.trans (h₄.trans (h₅.comp_right T')))

section Module

variable {B : SSet.{u}} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- **Linear endofunctors of `B` through a monoidal functor `f : A ⟶ B`.**  On objects of `B` such a
functor is some `φ` with `φ (f a ⊗ b) = f a ⊗ φ b`, naturally, and `φ` preserves small colimits if
the underlying functor does. -/
theorem exists_areNaturallyEquivalent_of_isLinearFunctor (hp : IsDeltaMonoidal 1 p)
    (hf : IsMonoidalFunctor p q f)
    {F : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q f}
    (hF : IsLinearFunctor p (leftModuleOfFunctor.toAlgebra q f)
      (leftModuleOfFunctor.toAlgebra q f) F)
    {S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
      deltaUnderlying 1 q}
    (hS : S ≫ (deltaUnderlying 1 q).ι =
      (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source q f)
    {T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      deltaUnderlying 1 q} (hT : IsMonoidalProduct q T) :
    ∃ φ : (deltaUnderlying 1 q : SSet.{u}) ⟶ deltaUnderlying 1 q,
      (SSet.PreservesSmallColimits.{w} hF.underlying → SSet.PreservesSmallColimits.{w} φ) ∧
        AreNaturallyEquivalent (hF.underlying ≫ S) (S ≫ φ) ∧
        AreNaturallyEquivalent ((fibreMap f hf.1 (NDelta.corolla 1) ⊗ₘ 𝟙 _) ≫ T ≫ φ)
          ((fibreMap f hf.1 (NDelta.corolla 1) ⊗ₘ φ) ≫ T) := by
  have hX := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hT.1 hf
  obtain rfl : S = ModuleAlong.fibreSource hf.1 0 :=
    (cancel_mono (deltaUnderlying 1 q).ι).1 (hS.trans (ModuleAlong.fibreSource_ι hf.1 0).symm)
  obtain ⟨a, ha⟩ := ModuleAlong.exists_isActionFunctor hX
  have h₁ := areNaturallyEquivalent_of_isLinearFunctor hX hX hF ha ha
  have h₂ := ModuleAlong.areNaturallyEquivalent_action hp hf ha hT
  have hSe := ModuleAlong.isEquivalence_fibreSource_zero hp hT.1 hf.1
  generalize (ModuleAlong.fibreSource hf.1 0 : (tensoredUnderlying p _ : SSet.{u}) ⟶
    deltaUnderlying 1 q) = S at h₂ hSe ⊢
  obtain ⟨k, k', S', hS₁, hS₂⟩ := id hSe
  have hSe' : InfinityCat.IsEquivalence S' := ⟨k', k, S, hS₂.symm, hS₁.symm⟩
  generalize fibreMap f hf.1 (NDelta.corolla 1) = f₀ at h₂ ⊢
  generalize hF.underlying = F₀ at h₁ ⊢
  have h₃ : AreNaturallyEquivalent (F₀ ≫ S) (S ≫ S' ≫ F₀ ≫ S) := by
    have h := hS₁.comp_right (F₀ ≫ S)
    rwa [Category.id_comp, Category.assoc] at h
  refine ⟨S' ≫ F₀ ≫ S, fun h => PresentableObj.preservesSmallColimits_comp
    hSe'.preservesSmallColimits (PresentableObj.preservesSmallColimits_comp h
      hSe.preservesSmallColimits), h₃, ?_⟩
  have h₄ := ((AreNaturallyEquivalent.tensorHom (areNaturallyEquivalent_refl f₀) hS₂).comp_right
    (T ≫ S' ≫ F₀ ≫ S)).symm
  have h₅ := ((h₂.comp_right (S' ≫ F₀ ≫ S)).symm.trans (h₃.symm.comp_left a)).comp_left (𝟙 _ ⊗ₘ S')
  have h₆ := (h₁.comp_right S).comp_left (𝟙 _ ⊗ₘ S')
  have h₇ := h₂.comp_left (𝟙 _ ⊗ₘ S' ≫ F₀)
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp] at h₄ h₅ h₆ h₇
  exact h₄.trans (h₅.trans (h₆.trans h₇))

end Module

end FurtherTheory
