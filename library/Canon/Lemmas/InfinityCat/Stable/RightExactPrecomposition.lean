import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors

/-!
# Precomposition of right exact functors

Right exact maps compose, and equivalences are right exact.  So precomposition with an
autoequivalence is an autoequivalence of the quasicategory of right exact maps.

## Main results

* `InfinityCat.IsEquivalence.isRightExact`: equivalences are right exact.
* `InfinityCat.AreNaturallyEquivalent.pre`: precomposition preserves natural equivalences.
* `InfinityCat.rightExactPrecomp`: precomposition with a right exact map.
* `InfinityCat.isEquivalence_rightExactPrecomp`: precomposition with an equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {A B E : SSet.{u}}

/-- An equivalence of quasicategories is right exact. -/
theorem IsEquivalence.isRightExact [Quasicategory A] [Quasicategory B] {F : A ⟶ B}
    (hF : IsEquivalence F) : SSet.IsRightExact F :=
  fun K _ p c hc => (IsEquivalence.preservesSmallColimits.{u} hF) K (fun _ => inferInstance) p c hc

/-- Precomposition preserves natural equivalences. -/
theorem AreNaturallyEquivalent.pre [Quasicategory E] {f g : A ⟶ B}
    (h : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalent ((MonoidalClosed.pre f).app E) ((MonoidalClosed.pre g).app E) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let P : SSet.{u} := (ihom B).obj E
  let G : A ⊗ (P ⊗ Δ[1]) ⟶ E :=
    lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ H) (snd _ _ ≫ fst _ _) ≫ (ihom.ev B).app E
  refine ⟨curry G, ?_, ?_, fun v => ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, MonoidalClosed.uncurry_pre]
    ext d ⟨a, φ⟩
    exact congrArg (fun b => ((ihom.ev B).app E).app d (b, φ))
      (congrArg (fun ψ : A ⟶ B => ψ.app d a) h₀)
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, MonoidalClosed.uncurry_pre]
    ext d ⟨a, φ⟩
    exact congrArg (fun b => ((ihom.ev B).app E).app d (b, φ))
      (congrArg (fun ψ : A ⟶ B => ψ.app d a) h₁)
  · refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun a => ?_)
    have hv := (isInvertibleEdge_iff_edge _).1 ((hH a).map (homOfVertex v))
    refine (congrArg E.IsInvertibleEdge ?_).mpr hv
    change (evalAt E a).app _ (SSet.yonedaEquiv _) =
      (homOfVertex v).app _ (SSet.yonedaEquiv _)
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    congr 1
    rw [Category.assoc, comp_evalAt, uncurry_curry]
    have e : homOfVertex v = lift (𝟙 B) (SSet.const v) ≫ (ihom.ev B).app E :=
      (homOfVertex_app_eq (𝟙 P) v).trans (congrArg (lift (𝟙 B) (SSet.const v) ≫ ·)
        ((uncurry_eq _).trans (by rw [MonoidalCategory.whiskerLeft_id, Category.id_comp])))
    rw [e]
    simp only [G, ← Category.assoc]
    congr 1

variable [Quasicategory A] [Quasicategory B] [Quasicategory E]

/-- Right exact maps compose. -/
theorem isRightExact_comp {F : A ⟶ B} {G : B ⟶ E} (hF : SSet.IsRightExact F)
    (hG : SSet.IsRightExact G) : SSet.IsRightExact (F ≫ G) := by
  rw [isRightExact_iff_isColimitCocone] at *
  intro K _ h x hh
  exact (Category.assoc h F G) ▸ hG K _ _ (hF K h x hh)

/-- Precomposition with a right exact map carries right exact maps to right exact maps. -/
theorem range_pre_le_rightExactFunctors {S : A ⟶ B} (hS : SSet.IsRightExact S) :
    Subcomplex.range ((rightExactFunctors B E).ι ≫ (MonoidalClosed.pre S).app E) ≤
      rightExactFunctors A E :=
  range_le_fullSubcomplex _ fun G => by
    change SSet.IsRightExact (homOfVertex _)
    rw [NatTrans.comp_app_apply, homOfVertex_pre_app_vertex]
    exact isRightExact_comp hS ((vertex_mem_fullSubcomplex_iff G.1).1 G.2)

/-- Precomposition with a right exact map, on right exact maps. -/
noncomputable def rightExactPrecomp (S : A ⟶ B) (hS : SSet.IsRightExact S) :
    (rightExactFunctors B E : SSet.{u}) ⟶ (rightExactFunctors A E : SSet.{u}) :=
  Subcomplex.lift _ (range_pre_le_rightExactFunctors hS)

/-- Precomposition with a right exact map is the restriction. -/
theorem rightExactPrecomp_ι (S : A ⟶ B) (hS : SSet.IsRightExact S) :
    rightExactPrecomp (E := E) S hS ≫ (rightExactFunctors A E).ι =
      (rightExactFunctors B E).ι ≫ (MonoidalClosed.pre S).app E :=
  Subcomplex.lift_ι _ _

/-- **Precomposition with an equivalence is an equivalence of right exact maps.** -/
theorem isEquivalence_rightExactPrecomp {S : A ⟶ B} (hS : IsEquivalence S) :
    IsEquivalence (rightExactPrecomp (E := E) S hS.isRightExact) := by
  obtain ⟨hA, hB, T, h₁, h₂⟩ := id hS
  have hT : IsEquivalence T := ⟨hB, hA, S, h₂.symm, h₁.symm⟩
  refine ⟨inferInstance, inferInstance, rightExactPrecomp T hT.isRightExact,
    areNaturallyEquivalent_of_comp_ι ?_, areNaturallyEquivalent_of_comp_ι ?_⟩
  · rw [Category.id_comp, Category.assoc, rightExactPrecomp_ι, reassoc_of% rightExactPrecomp_ι,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    have e := (h₂.pre (E := E)).symm.comp_left (rightExactFunctors B E).ι
    rwa [MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id] at e
  · rw [Category.id_comp, Category.assoc, rightExactPrecomp_ι, reassoc_of% rightExactPrecomp_ι,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    have e := (h₁.pre (E := E)).symm.comp_left (rightExactFunctors A E).ι
    rwa [MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id] at e

end InfinityCat
