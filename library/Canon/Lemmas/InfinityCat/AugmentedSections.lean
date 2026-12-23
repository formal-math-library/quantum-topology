import Canon.InfinityCat.BeckChevalleyDescent
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The comparison map of an augmented cosimplicial infinity-category

The nerve of the augmented simplex category contracts onto its initial object, so evaluation
there of the coCartesian sections of a coCartesian fibration over it is a trivial fibration onto
the fibre.  Hence a comparison map exists and any two are naturally equivalent.

## Main results

* `InfinityCat.isEquivalence_evalPoint`
* `InfinityCat.exists_isTotalizationComparison`
* `InfinityCat.IsTotalizationComparison.areNaturallyEquivalent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

/-- The nerve of the augmented simplex category contracts onto its initial object. -/
theorem AugDelta.exists_contraction :
    ∃ c : nerve (AsSmall.{u} AugmentedSimplexCategory) ⊗ Δ[1] ⟶
        nerve (AsSmall.{u} AugmentedSimplexCategory),
      ι₀ ≫ c = SSet.const (nerveEquiv.symm AugDelta.point) ∧ ι₁ ≫ c = 𝟙 _ ∧
        lift (SSet.const (nerveEquiv.symm AugDelta.point)) (𝟙 Δ[1]) ≫ c =
          SSet.const (nerveEquiv.symm AugDelta.point) := by
  let θ : (Functor.const (AsSmall.{u} AugmentedSimplexCategory)).obj AugDelta.point ⟶ 𝟭 _ :=
    { app := fun x => AsSmall.up.map (WithInitial.starInitial.to (AsSmall.down.obj x))
      naturality := fun x y f => ULift.ext _ _ (WithInitial.starInitial.hom_ext _ _) }
  refine ⟨nerveHomotopy θ, (ι₀_nerveHomotopy θ).trans (nerveMap_const _), ι₁_nerveHomotopy θ,
    SSet.yonedaEquiv.injective ?_⟩
  refine ComposableArrows.ext₁ rfl rfl (ULift.ext _ _ ?_)
  exact WithInitial.starInitial.hom_ext _ _

variable {X : SSet.{u}}

/-- A fibre is the pullback to a point. -/
theorem isPullback_fibre_point {S : SSet.{u}} (q : X ⟶ S) (s : S _⦋0⦌) :
    IsPullback (fibre q s).ι (stdSimplex.isTerminalObj₀.from (fibre q s : SSet.{u})) q
      (SSet.const s) :=
  ⟨⟨by rw [fibre_ι_comp, comp_const]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c => Subcomplex.lift c.fst (range_le_fibre q s _ (by rw [c.condition, comp_const])))
    (fun c => Subcomplex.lift_ι _ _) (fun c => stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun c m h₁ _ => by rw [← cancel_mono (fibre q s).ι, Subcomplex.lift_ι]; exact h₁)⟩⟩

variable (p : X ⟶ nerve (AsSmall.{u} AugmentedSimplexCategory)) [InnerFibration p]

/-- Evaluation of coCartesian sections at the augmentation is an equivalence. -/
theorem isEquivalence_evalPoint (hp : IsCoCartesianFibration p) :
    IsEquivalence (evalPoint p).hom := by
  let v : (nerve (AsSmall.{u} AugmentedSimplexCategory)) _⦋0⦌ :=
    nerveEquiv.symm AugDelta.point
  obtain ⟨c, hc₀, hc₁, hcv⟩ := AugDelta.exists_contraction.{u}
  have hb : lift (SSet.const v) (𝟙 (Δ[0] : SSet.{u})) ≫ fst (nerve _) Δ[0] = SSet.const v :=
    lift_fst _ _
  have sq : IsPullback (fibre p v).ι (stdSimplex.isTerminalObj₀.from (fibre p v : SSet.{u})) p
      (lift (SSet.const v) (𝟙 (Δ[0] : SSet.{u})) ≫ fst _ _) := by
    rw [hb]
    exact isPullback_fibre_point p v
  obtain ⟨e, -, he, hr⟩ := hp.exists_evaluation_trivialFibration_of_contraction hc₀ hc₁ hcv sq
  obtain rfl : e = (evalPoint p).hom :=
    (cancel_mono (fibre p v).ι).1 (he.trans (Subcomplex.lift_ι _
      (range_le_fibre p v _ ((coCartesianSectionsEval_comp p _ _).trans (lift_fst _ _)))).symm)
  have : Quasicategory (augmentedSections p).obj := (augmentedSections p).property
  have : Quasicategory (augmentationCategory p).obj := (augmentationCategory p).property
  exact isEquivalence_of_trivialFibration _ fun n =>
    hr _ (MorphismProperty.monomorphisms.infer_property _)

/-- A coCartesian fibration over the augmented simplex category has a comparison map. -/
theorem exists_isTotalizationComparison (hp : IsCoCartesianFibration p) :
    ∃ θ, IsTotalizationComparison p θ := by
  obtain ⟨hA, -, g, h₁, -⟩ := isEquivalence_evalPoint p hp
  have : Quasicategory (augmentedSections p).obj := hA
  have : Quasicategory (totalization p).obj := (totalization p).property
  refine ⟨ObjectProperty.homMk (g ≫ (restrictToTotalization p).hom), ?_⟩
  have h := AreNaturallyEquivalent.symm (h₁.comp_right (restrictToTotalization p).hom)
  rw [Category.id_comp, Category.assoc] at h
  exact h

variable {p} in
/-- Two comparison maps are naturally equivalent. -/
theorem IsTotalizationComparison.areNaturallyEquivalent
    (hp : IsCoCartesianFibration p) {θ θ' : augmentationCategory p ⟶ totalization p}
    (h : IsTotalizationComparison p θ) (h' : IsTotalizationComparison p θ') :
    AreNaturallyEquivalent θ.hom θ'.hom := by
  obtain ⟨-, hB, g, -, h₂⟩ := isEquivalence_evalPoint p hp
  have : Quasicategory (augmentationCategory p).obj := hB
  have : Quasicategory (totalization p).obj := (totalization p).property
  have key : ∀ t : augmentationCategory p ⟶ totalization p, IsTotalizationComparison p t →
      AreNaturallyEquivalent t.hom (g ≫ (restrictToTotalization p).hom) := fun t ht => by
    have a := h₂.symm.comp_right t.hom
    rw [Category.id_comp, Category.assoc] at a
    exact a.trans (AreNaturallyEquivalent.comp_left ht g)
  exact AreNaturallyEquivalent.trans (key θ h) (AreNaturallyEquivalent.symm (key θ' h'))

end InfinityCat
