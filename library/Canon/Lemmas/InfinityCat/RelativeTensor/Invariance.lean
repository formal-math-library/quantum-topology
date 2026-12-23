import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness

/-!
# Invariance of relative tensor products

Balanced functors and universal balanced functors are invariant under natural equivalence, and
a universal balanced functor stays universal after composition with an equivalence of its target.

## Main results

* `InfinityCat.IsBalancedCocontinuous.of_areNaturallyEquivalent`
* `InfinityCat.IsStableRelativeTensor.of_areNaturallyEquivalent`
* `InfinityCat.IsStableRelativeTensor.comp_equivalence`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite

namespace InfinityCat

open LocalizationExistence CobordismGeneral.Localisation

/-- For maps from any simplicial set into a quasicategory, natural equivalence given by a
homotopy agrees with isomorphism in the homotopy category of maps. -/
theorem areNaturallyEquivalent_iff_natEquiv {K D : SSet.{u}} [Quasicategory D] {f g : K ⟶ D} :
    AreNaturallyEquivalent f g ↔ NatEquiv f g :=
  areNaturallyEquivalent_iff_vertexIso

/-- A composite of equivalences of quasicategories is an equivalence. -/
theorem IsEquivalence.comp_isEquivalence {X Y Z : SSet.{u}} {F : X ⟶ Y} {G : Y ⟶ Z}
    (hF : IsEquivalence F) (hG : IsEquivalence G) : IsEquivalence (F ≫ G) := by
  obtain ⟨hX, hY, F', h₁, h₂⟩ := hF
  obtain ⟨-, hZ, G', h₃, h₄⟩ := hG
  rw [areNaturallyEquivalent_iff_natEquiv] at h₁ h₂ h₃ h₄
  refine ⟨hX, hZ, G' ≫ F', areNaturallyEquivalent_iff_natEquiv.2 ?_,
    areNaturallyEquivalent_iff_natEquiv.2 ?_⟩
  · have e := natEquiv_comp_left F (natEquiv_comp_right h₃ F')
    simp only [Category.id_comp, Category.assoc] at e ⊢
    exact natEquiv_trans h₁ e
  · have e := natEquiv_comp_left G' (natEquiv_comp_right h₂ G)
    simp only [Category.id_comp, Category.assoc] at e ⊢
    exact natEquiv_trans e h₄

/-- Naturally equivalent maps give naturally equivalent restriction functors. -/
theorem natEquiv_pre_app {A B E : SSet.{u}} {f g : A ⟶ B} (h : NatEquiv f g) :
    NatEquiv ((MonoidalClosed.pre f).app E) ((MonoidalClosed.pre g).app E) := by
  have key : ∀ k : A ⟶ B, (MonoidalClosed.pre k).app E =
      swapVariables (k ≫ swapVariables (𝟙 ((ihom B).obj E))) := fun k => by
    rw [← swapVariables_comp_pre, Category.id_comp, swapVariables_swapVariables]
  rw [key f, key g]
  exact natEquiv_swapVariables (natEquiv_comp_right h _)

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- A functor naturally equivalent to a balanced one is balanced. -/
theorem IsBalancedCocontinuous.of_areNaturallyEquivalent {E : SSet.{u}} [Quasicategory E]
    {P P' : pullback r l ⟶ E} (hP : IsBalancedCocontinuous.{w} p r l P)
    (h : AreNaturallyEquivalent P P') : IsBalancedCocontinuous.{w} p r l P' := by
  obtain ⟨hinv, H, hH, heq⟩ := hP
  refine ⟨fun e he => ?_, H, hH, ?_⟩
  · obtain ⟨m⟩ := areNaturallyEquivalent_iff_natEquiv.1 h
    refine isInvertibleEdge_mk' (homOfVertex_diagramVertex_eq P' ▸
      invertsEdges_of_iso (S := fun e => IsCoCartesianEdge (barToBase p r l) e)
        (G := diagramVertex P) (G' := diagramVertex P') m ?_ e he)
    intro e he
    rw [homOfVertex_diagramVertex_eq]
    obtain ⟨g, k, ⟨s⟩, ⟨t⟩⟩ := hinv e he
    exact isInvertibleEdge_of_left_right _ s t
  · rw [areNaturallyEquivalent_iff_natEquiv] at h heq ⊢
    exact natEquiv_trans (natEquiv_comp_left _ (natEquiv_symm h)) heq

namespace IsStableRelativeTensor

variable {T T' : SSet.{u}} {P P' : pullback r l ⟶ T}

/-- A functor naturally equivalent to a universal balanced one is universal. -/
theorem of_areNaturallyEquivalent (hP : IsStableRelativeTensor.{w} p r l P)
    (h : AreNaturallyEquivalent P P') : IsStableRelativeTensor.{w} p r l P' := by
  obtain ⟨hT, hs, hR⟩ := (isStableRelativeTensor_iff hP.2.2.1).1 hP
  obtain ⟨hT', -⟩ := id hT
  have hb := hP.2.2.1.of_areNaturallyEquivalent h
  refine (isStableRelativeTensor_iff hb).2 ⟨hT, hs, fun E hE hEp hEs => ?_⟩
  refine (hR E hE hEp hEs).of_areNaturallyEquivalent (areNaturallyEquivalent_of_comp_ι ?_)
  change AreNaturallyEquivalent
    (balancedRestriction hP.2.2.1 E ≫ (balancedFunctors.{w} p r l E).ι)
    (balancedRestriction hb E ≫ (balancedFunctors.{w} p r l E).ι)
  rw [balancedRestriction_ι, balancedRestriction_ι, areNaturallyEquivalent_iff_natEquiv]
  exact natEquiv_comp_left _ (natEquiv_pre_app (areNaturallyEquivalent_iff_natEquiv.1 h))

/-- A universal balanced functor followed by an equivalence onto a presentable stable
infinity-category is universal. -/
theorem comp_equivalence (hP : IsStableRelativeTensor.{w} p r l P) {e : T ⟶ T'} {e' : T' ⟶ T}
    [Quasicategory T'] (hTp : IsPresentable.{w} T') (hTs : SSet.IsStableCategory T')
    (he : SSet.PreservesSmallColimits.{w} e) (he' : SSet.PreservesSmallColimits.{w} e')
    (h₁ : AreNaturallyEquivalent (𝟙 T) (e ≫ e')) (h₂ : AreNaturallyEquivalent (e' ≫ e) (𝟙 T')) :
    IsStableRelativeTensor.{w} p r l (P ≫ e) := by
  obtain ⟨⟨hT, -⟩, -, hR⟩ := (isStableRelativeTensor_iff hP.2.2.1).1 hP
  refine (isStableRelativeTensor_iff (hP.2.2.1.comp he)).2
    ⟨⟨inferInstance, hTp⟩, hTs, fun E hE hEp hEs => ?_⟩
  have key : ∀ {X Y : SSet.{u}} (k : X ⟶ Y), SSet.PreservesSmallColimits.{w} k →
      ∃ R : (cocontinuousFunctors.{w} Y E : SSet.{u}) ⟶ cocontinuousFunctors.{w} X E,
        R ≫ (cocontinuousFunctors.{w} X E).ι =
          (cocontinuousFunctors.{w} Y E).ι ≫ (MonoidalClosed.pre k).app E := by
    intro X Y k hk
    refine ⟨Subcomplex.lift ((cocontinuousFunctors.{w} Y E).ι ≫ (MonoidalClosed.pre k).app E)
      (range_le_fullSubcomplex _ fun x => ?_), rfl⟩
    refine (vertex_mem_fullSubcomplex_iff _).1 ((mem_cocontinuousFunctors_iff _).2 ?_)
    convert PresentableObj.preservesSmallColimits_comp hk
      ((mem_cocontinuousFunctors_iff x.1).1 x.2)
    rw [Equiv.symm_apply_eq]
    exact congrArg (((MonoidalClosed.pre k).app E).app _)
      ((homVertexEquiv Y E).apply_symm_apply x.1).symm
  obtain ⟨S, hS⟩ := key e he
  obtain ⟨S', hS'⟩ := key e' he'
  have hSS : ∀ {X Y : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ X), NatEquiv (𝟙 X) (a ≫ b) →
      NatEquiv (𝟙 ((ihom X).obj E))
        ((MonoidalClosed.pre b).app E ≫ (MonoidalClosed.pre a).app E) := fun a b h => by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    simpa using natEquiv_pre_app (E := E) h
  rw [areNaturallyEquivalent_iff_natEquiv] at h₁ h₂
  have hSe : IsEquivalence S := by
    refine ⟨inferInstance, inferInstance, S', areNaturallyEquivalent_of_comp_ι ?_,
      areNaturallyEquivalent_of_comp_ι ?_⟩
    · change AreNaturallyEquivalent (𝟙 _ ≫ (cocontinuousFunctors.{w} T' E).ι)
        ((S ≫ S') ≫ (cocontinuousFunctors.{w} T' E).ι)
      rw [Category.assoc, hS', reassoc_of% hS, areNaturallyEquivalent_iff_natEquiv]
      simpa using natEquiv_comp_left (cocontinuousFunctors.{w} T' E).ι
        (hSS e' e (natEquiv_symm h₂))
    · change AreNaturallyEquivalent ((S' ≫ S) ≫ (cocontinuousFunctors.{w} T E).ι)
        (𝟙 _ ≫ (cocontinuousFunctors.{w} T E).ι)
      rw [Category.assoc, hS, reassoc_of% hS', areNaturallyEquivalent_iff_natEquiv]
      simpa using natEquiv_comp_left (cocontinuousFunctors.{w} T E).ι
        (natEquiv_symm (hSS e e' h₁))
  rw [show balancedRestriction (hP.2.2.1.comp he) E = S ≫ balancedRestriction hP.2.2.1 E from
    (cancel_mono (balancedFunctors.{w} p r l E).ι).1 (by
      rw [balancedRestriction_ι, Category.assoc, balancedRestriction_ι, reassoc_of% hS,
        MonoidalClosed.pre_map, NatTrans.comp_app])]
  exact hSe.comp_isEquivalence (hR E hE hEp hEs)

end IsStableRelativeTensor

end InfinityCat
