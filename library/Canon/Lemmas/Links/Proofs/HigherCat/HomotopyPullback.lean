import Canon.Bridge.Proofs.HigherCat.HomotopyPullback
import Canon.Bridge.Proofs.InfinityCat.LeftBaseChange.SmoothFibres
import Canon.Lemmas.FoundationalLemmas.Cofinal.RightFibrationBaseChange
import Canon.Lemmas.InfinityCat.LeftAnodyneFactorisation
import Canon.Lemmas.InfinityCat.ObjectRestriction

/-!
# Homotopy pullback squares of simplicial sets

The predicate `HigherCat.IsHomotopyPullback` replaces the two sides of a square by maps of Kan
complexes before it forms the homotopy fibre product.  The predicate `Canon.IsHomotopyPullback`
concerns commuting squares over a Kan complex and forms the homotopy fibre product without a
replacement.  The two agree for all commuting squares over a Kan complex: the replacement can be
chosen so that it changes the homotopy fibre product by a weak equivalence only, because Kan
fibrations pull left anodyne maps back to left anodyne maps.

## Main results

* `Published.Links.HomotopyPullback.isHomotopyPullback_iff`: the two predicates agree.
-/

universe u

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory CartesianMonoidalCategory Simplicial
open HigherCat SSet.modelCategoryQuillen

namespace Published.Links.HomotopyPullback

variable {W X X' Y Y' Z : SSet.{u}}

/-- The product of two left anodyne maps is left anodyne. -/
theorem leftAnodyne_tensorHom {α : X ⟶ X'} {β : Y ⟶ Y'} (hα : SSet.leftAnodyne α)
    (hβ : SSet.leftAnodyne β) : SSet.leftAnodyne (α ⊗ₘ β) := by
  have h : SSet.leftAnodyne (X' ◁ β) :=
    (SSet.leftAnodyne.arrow_mk_iso_iff (Arrow.isoMk (β_ _ _) (β_ _ _))).1
      (SSet.leftAnodyne_whiskerRight hβ X')
  rw [MonoidalCategory.tensorHom_def]
  exact SSet.leftAnodyne.comp_mem _ _ (SSet.leftAnodyne_whiskerRight hα Y) h

/-- A Kan fibration is a right fibration. -/
theorem isRightFibration_of_fibration (p : X ⟶ Y) [Fibration p] :
    InfinityCat.IsRightFibration p := by
  intro n i _ σ₀ τ w
  have sq : CommSq σ₀ Λ[n + 1, i].ι p τ := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- The homotopy fibre product of `α ≫ f` and `β ≫ g` is the pullback of that of `f` and `g`. -/
theorem isPullback_hoPullback_map (α : X ⟶ X') (β : Y ⟶ Y') (f : X' ⟶ Z) (g : Y' ⟶ Z) :
    IsPullback
      (hoPullback.map (f := α ≫ f) (g := β ≫ g) α β (𝟙 Z) (Category.comp_id _) (Category.comp_id _))
      (lift (hoPullback.fst _ _) (hoPullback.snd _ _))
      (lift (hoPullback.fst f g) (hoPullback.snd f g)) (α ⊗ₘ β) := by
  have key : ∀ {A B : SSet.{u}} (a : A ⟶ Z) (b : B ⟶ Z), IsPullback (hoPullback.path a b)
      (lift (hoPullback.fst a b) (hoPullback.snd a b))
      (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) (a ⊗ₘ b) := by
    intro A B a b
    have h : lift (hoPullback.fst a b) (hoPullback.snd a b) = pullback.fst
        (lift (fst A B ≫ a) (snd A B ≫ b)) (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) := by
      ext : 1
      · exact lift_fst _ _
      · exact lift_snd _ _
    rw [h, ← lift_fst_comp_snd_comp]
    exact (IsPullback.of_hasPullback _ _).flip
  refine IsPullback.of_right ?_ (by ext : 1 <;> simp) (key f g)
  rw [hoPullback.map_path, (ihom _).map_id, Category.comp_id, tensorHom_comp_tensorHom]
  exact key (α ≫ f) (β ≫ g)

/-- **Homotopy pullback squares.**  For a commuting square of simplicial sets over a Kan complex,
`Canon.IsHomotopyPullback` and `HigherCat.IsHomotopyPullback` are the same condition. -/
theorem isHomotopyPullback_iff [SSet.KanComplex Z] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (w : a ≫ f = b ≫ g) :
    Canon.IsHomotopyPullback a b w ↔ HigherCat.IsHomotopyPullback a b f g := by
  obtain ⟨X', α, f', -, hα, hf', rfl⟩ := SSet.exists_leftAnodyne_comp_leftFibration f
  obtain ⟨Y', β, g', -, hβ, hg', rfl⟩ := SSet.exists_leftAnodyne_comp_leftFibration g
  have := hf'.fibration_of_kanComplex
  have := hg'.fibration_of_kanComplex
  have : SSet.KanComplex X' := isFibrant_of_fibration f'
  have : SSet.KanComplex Y' := isFibrant_of_fibration g'
  have := fibration_hoPullback_fst_snd f' g'
  have hmap := SSet.isWeakEquivalence_of_leftAnodyne
    (FoundationalLemmas.Cofinal.leftAnodyne_of_isPullback (leftAnodyne_tensorHom hα hβ)
      (isRightFibration_of_fibration _) (isPullback_hoPullback_map α β f' g'))
  have := Bridge.isIso_fibreProductComparison (α ≫ f') (β ≫ g')
  have hiso := isWeakEquivalence_of_isIso (Bridge.fibreProductComparison (α ≫ f') (β ≫ g'))
  rw [isHomotopyPullback_iff_of_replacement w (SSet.isWeakEquivalence_of_leftAnodyne hα)
      (SSet.isWeakEquivalence_of_leftAnodyne hβ) (isWeakEquivalence_id Z) (Category.comp_id _)
      (Category.comp_id _) (by simpa using w),
    ← hoPullback.lift_map w α β (𝟙 Z) (Category.comp_id _) (Category.comp_id _),
    ← Bridge.lift_fibreProductComparison a b w, Canon.IsHomotopyPullback,
    Bridge.isWeakEquivalence_iff]
  exact ⟨fun h => (h.comp hiso).comp hmap, fun h => hiso.of_comp_right (hmap.of_comp_right h)⟩

end Published.Links.HomotopyPullback
