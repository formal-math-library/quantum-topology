import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LinearTransform.Inverse
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleMap
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored
import Canon.Lemmas.LanglandsTheory.Tori.IsofibrationBaseChange

/-!
# Equivalences of bar constructions

Let `h : B ⟶ E` be a monoidal equivalence.  For a monoidal functor `f : A ⟶ B` it gives an
equivalence from `B`, as tensored over `A`, to `E`, as tensored over `A`, and so an equivalence of
the bar constructions of these two with any infinity-category that is tensored from the right.

## Main results

* `FurtherTheory.isEquivalence_moduleMap`: the equivalence of tensored infinity-categories.
* `FurtherTheory.isEquivalence_barMap`: the equivalence of bar constructions.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  InfinityCat

namespace FurtherTheory

/-- Functors out of an infinity-category agree if they do after an equivalence. -/
theorem areNaturallyEquivalent_of_comp_left {A B C : SSet.{u}} [Quasicategory C] {J : A ⟶ B}
    (hJ : InfinityCat.IsEquivalence J) {a b : B ⟶ C} (h : AreNaturallyEquivalent (J ≫ a) (J ≫ b)) :
    AreNaturallyEquivalent a b := by
  obtain ⟨-, -, K, -, hK⟩ := hJ
  have h₁ := h.comp_left K
  have h₂ := hK.comp_right a
  have h₃ := hK.comp_right b
  simp only [Category.assoc, Category.id_comp] at h₁ h₂ h₃
  exact h₂.symm.trans (h₁.trans h₃)

variable {A B E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {h : B ⟶ E}

/-- A monoidal equivalence `h : B ⟶ E` is an equivalence from `B`, as tensored over `A`, to `E`, as
tensored over `A`. -/
theorem isEquivalence_moduleMap (hp : IsDeltaMonoidal 1 p) (hB : IsDeltaMonoidal 1 qB)
    (hE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f) (hh : IsMonoidalFunctor qB qE h)
    (he : InfinityCat.IsEquivalence h) {g : A ⟶ E} (hg : f ≫ h = g)
    {φ : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor qE g}
    (hφ : φ ≫ leftModuleOfFunctor.toAlgebra qE g = leftModuleOfFunctor.toAlgebra qB f)
    (hφa : φ ≫ leftModuleOfFunctor.arrow qE g =
      leftModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map h) :
    InfinityCat.IsEquivalence φ := by
  subst hg
  have := quasicategory_nDelta_one.{u}
  have hfh : IsMonoidalFunctor p qE (f ≫ h) :=
    ⟨by rw [Category.assoc, hh.1, hf.1], fun e he => hh.2 _ (hf.2 e he)⟩
  have hF : IsLinearFunctor p (leftModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qE (f ≫ h)) φ :=
    ⟨hφ, fun e he => IsMonoidalFunctor.isCoCartesianEdge_moduleMap hφ hφa hh hf
      hp.isCoCartesianFibration hB.isCoCartesianFibration hE.isCoCartesianFibration he⟩
  have hBt := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hB hf
  have hEt := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hE hfh
  refine hF.isEquivalence hBt hEt ?_
  obtain ⟨S, hS, hSe⟩ := exists_isEquivalence_tensoredUnderlying_source hp hB hf.1
  obtain ⟨S', hS', hSe'⟩ := exists_isEquivalence_tensoredUnderlying_source hp hE hfh.1
  have := hB.isCoCartesianFibration.1
  have := hE.isCoCartesianFibration.1
  have h₁ := (he.isEquivalenceOver hB.isCoCartesianFibration hE.isCoCartesianFibration
    hh.1).isEquivalence_fibreMap (NDelta.corolla 1)
  have e : hF.underlying ≫ S' = S ≫ fibreMap h hh.1 (NDelta.corolla 1) := by
    have e₁ : hF.underlying ≫ (tensoredUnderlying p _).ι = (tensoredUnderlying p _).ι ≫ φ := by
      rw [IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
    have e₂ : fibreMap h hh.1 (NDelta.corolla 1) ≫ (deltaUnderlying 1 qE).ι =
      (deltaUnderlying 1 qB).ι ≫ h := Subcomplex.lift_ι _ _
    rw [← cancel_mono (deltaUnderlying 1 qE).ι, Category.assoc, hS', reassoc_of% e₁,
      IsMonoidalFunctor.moduleMap_source hφa, Category.assoc, e₂, reassoc_of% hS]
  have := (hEt.isCoCartesianFibration).1
  have : Quasicategory (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra qE (f ≫ h)) :
      SSet.{u}) := quasicategory_fibre _ _
  exact hSe'.of_comp_right (e ▸ hSe.comp h₁)

/-- **Equivalent modules have equivalent bar constructions.** -/
theorem isEquivalence_barMap {M N N' : SSet.{u}} {r : M ⟶ A} {l : N ⟶ A} {l' : N' ⟶ A} {φ : N ⟶ N'}
    (hr : InfinityCat.IsIsofibration r) (hφ : InfinityCat.IsEquivalence φ) (hl : φ ≫ l' = l)
    {J : pullback r l ⟶ pullback r l'} (h₁ : J ≫ pullback.fst r l' = pullback.fst r l)
    (h₂ : J ≫ pullback.snd r l' = pullback.snd r l ≫ φ) : InfinityCat.IsEquivalence J :=
  LanglandsTheory.isEquivalence_of_isPullback_precomp
    (LanglandsTheory.isEquivalence_pullbackPrecomp hr hφ l') (IsPullback.of_hasPullback r l)
    (IsPullback.of_hasPullback r l') hl.symm J h₁ h₂

end FurtherTheory
