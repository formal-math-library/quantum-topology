import Canon.Lemmas.IntegralTransform.CofreeSimple
import Canon.LanglandsStatement.RankOne.Transform

/-!
# The objects at which the maps of comonads of one component are compared

On one component of the Fourier transform in rank one take the objects over the shifts of the
skyscrapers at which the image of the unit does not split, as happens when the universal local
system is a nontrivial deformation.  A skyscraper has only invertible non-zero endomorphisms, so
the map of comonads is invertible at these objects as soon as objects over lower shifts of it
receive no non-zero maps from objects over higher ones.

## Main results

* `LanglandsStatement.RankOne.exists_comonad_points`: the set of objects and its two properties,
  in the form `LanglandsStatement.RankOne.isEquivalence_of_component` asks for.
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  DerivedGeometry DerivedGeometry.Prestack InfinityCat
open SSet.Truncated.HomotopyCategory (mk)

noncomputable section

namespace LanglandsStatement.RankOne

attribute [local instance] DivisionRing.toRatAlgebra InfinityCat.TwoCells.homCategoryQCat

variable {k : Type u} [Field k] [CharZero k] {U : Prestack k}
  [Preadditive (hoFunctor.obj (QCoh U : SSet.{u + 1}))] {C D E : SSet.QCat.{u + 1}} {l : D ⟶ E}
  {f : D ⟶ C} {g : C ⟶ D} {f' : E ⟶ C} {g' : C ⟶ E} {h : C ⟶ D}

/-- **The objects over the skyscrapers.**  Objects over the shifts of the skyscrapers where the
image of the unit does not split form a set at which the map of comonads is invertible. -/
theorem exists_comonad_points (adj₀ : Bicategory.Adjunction h f)
    (adj₁ : Bicategory.Adjunction f g) (adj₂ : Bicategory.Adjunction f' g')
    (β : l ≫ f' ⟶ f ≫ 𝟙 C) [IsIso β] (hf' : IsConservative f'.hom)
    [Preadditive ((truncation 2).obj C.obj).HomotopyCategory]
    [HasZeroObject ((truncation 2).obj C.obj).HomotopyCategory]
    [HasShift ((truncation 2).obj C.obj).HomotopyCategory ℤ]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C.obj).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj C.obj).HomotopyCategory]
    [(InfinityCat.HoCat.functor (𝟙 C)).Additive] [(InfinityCat.HoCat.functor (h ≫ f)).Additive]
    [Preadditive ((truncation 2).obj E.obj).HomotopyCategory]
    [HasZeroObject ((truncation 2).obj E.obj).HomotopyCategory]
    [HasShift ((truncation 2).obj E.obj).HomotopyCategory ℤ]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj E.obj).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj E.obj).HomotopyCategory]
    [(InfinityCat.HoCat.functor f').CommShift ℤ] [(InfinityCat.HoCat.functor f').IsTriangulated]
    (N : ((truncation 2).obj C.obj).HomotopyCategory ≌ ((truncation 2).obj C.obj).HomotopyCategory)
    [N.functor.Additive] (hN₁ : ∀ x, Nonempty (N.functor.obj x ≅ x⟦(1 : ℤ)⟧))
    {M' : ((truncation 2).obj C.obj).HomotopyCategory ⥤
      ((truncation 2).obj C.obj).HomotopyCategory}
    (hM₁ : ∀ x, Nonempty (M'.obj x ≅ x⟦(-1 : ℤ)⟧))
    (q : TwoCells.toHo.obj (h ≫ f) ⟶ N.functor)
    (hq : ∀ a, (TwoCells.toHo.map adj₀.unit).app a ≫ q.app a = 0)
    (hN : ∀ a, Nonempty (ShortComplex.mk _ _ (hq a)).Splitting)
    {ι' : M' ⟶ TwoCells.toHo.obj (g' ≫ f')}
    (hι' : ∀ x, ι'.app x ≫ (TwoCells.toHo.map adj₂.counit).app x = 0)
    (hM' : ∀ x, Nonempty (ShortComplex.mk _ _ (hι' x)).Splitting)
    (T : hoFunctor.obj (QCoh U : SSet.{u + 1}) ⥤ ((truncation 2).obj C.obj).HomotopyCategory)
    [T.IsEquivalence]
    (hsimple : ∀ σ s, IsSkyscraper σ s → ∀ θ : hoObj s ⟶ hoObj (X := (QCoh U : SSet.{u + 1})) s,
      θ ≠ 0 → IsIso θ)
    (hneg : ∀ σ s, IsSkyscraper σ s → ∀ (a b : ((truncation 2).obj E.obj).HomotopyCategory)
      (i i' : ℤ), i' < i →
      Nonempty ((InfinityCat.HoCat.functor f').obj a ≅ (T.obj (hoObj s))⟦i⟧) →
      Nonempty ((InfinityCat.HoCat.functor f').obj b ≅ (T.obj (hoObj s))⟦i'⟧) →
        ∀ φ : a ⟶ b, φ = 0)
    (hns : ∀ σ s, IsSkyscraper σ s → ∀ m : ℤ, ∃ d : D.obj _⦋0⦌,
      Nonempty (mk (f.hom.app _ d) ≅ (T.obj (hoObj s))⟦m⟧) ∧
      ¬IsSplitMono ((InfinityCat.HoCat.functor l).map
        ((TwoCells.toHo.map adj₁.unit).app (mk d)))) :
    ∃ P : Set (D.obj _⦋0⦌),
      (∀ d ∈ P, IsIso ((TwoCells.toHo.map (Bicategory.comonadMap adj₁ adj₂ β)).app
        (mk (f.hom.app _ d)))) ∧
      ∀ σ s, IsSkyscraper σ s → ∀ m : ℤ,
        ∃ d ∈ P, Nonempty (mk (f.hom.app _ d) ≅ (T.obj (hoObj s))⟦m⟧) := by
  refine ⟨{d | ∃ σ s, IsSkyscraper σ s ∧ ∃ m : ℤ,
    Nonempty (mk (f.hom.app _ d) ≅ (T.obj (hoObj s))⟦m⟧) ∧
    ¬IsSplitMono ((InfinityCat.HoCat.functor l).map
      ((TwoCells.toHo.map adj₁.unit).app (mk d)))}, fun d hd => ?_, fun σ s hs m => ?_⟩
  swap
  · obtain ⟨d, hd, hd'⟩ := hns σ s hs m
    exact ⟨d, ⟨σ, s, hs, m, hd, hd'⟩, hd⟩
  obtain ⟨σ, s, hs, m, ⟨e⟩, hd⟩ := hd
  obtain ⟨ι, hι, hsplit⟩ := TwoCells.exists_splitting_counit adj₀ adj₁ N.toAdjunction q hq hN
  have hM : ∀ x, Nonempty (N.inverse.obj x ≅ x⟦(-1 : ℤ)⟧) := fun x => by
    obtain ⟨e⟩ := hN₁ (N.inverse.obj x)
    exact ⟨(shiftFunctorCompIsoId _ (1 : ℤ) (-1) (add_neg_cancel 1)).symm.app _ ≪≫
      (shiftFunctor _ (-1 : ℤ)).mapIso (e.symm ≪≫ N.counitIso.app x)⟩
  let J := T ⋙ shiftFunctor ((truncation 2).obj C.obj).HomotopyCategory m
  refine TwoCells.isIso_comonadMap_app_of_negative adj₁ adj₂ β hf' hM hM₁ hι hsplit hι' hM' d hd
    (fun θ hθ => ?_) fun a b i i' hii ha hb => ?_
  · obtain ⟨v, hv⟩ := J.map_surjective (e.inv ≫ θ ≫ e.hom)
    have : IsIso v := hsimple σ s hs v fun h₀ => hθ (by
      rw [← cancel_mono e.hom, ← cancel_epi e.inv, ← hv, h₀, J.map_zero, zero_comp, comp_zero])
    rw [show θ = e.hom ≫ J.map v ≫ e.inv by simp [hv]]
    infer_instance
  · exact hneg σ s hs a b (m + i) (m + i') (by omega)
      (ha.map fun c => c ≪≫ (shiftFunctor _ i).mapIso e ≪≫
        ((shiftFunctorAdd _ m i).app _).symm)
      (hb.map fun c => c ≪≫ (shiftFunctor _ i').mapIso e ≪≫
        ((shiftFunctorAdd _ m i').app _).symm)

end LanglandsStatement.RankOne

end
