import Canon.Lemmas.InfinityCat.ModuleExteriorProduct.Existence
import Canon.Lemmas.InfinityCat.ModuleUnit.Action
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Uniqueness

/-!
# Actions by coCartesian edges of families

A map out of the pairs of an object of `q`, as a module over itself, and an object of a module is
an action exactly when there are families in which the first object is an ordinary point, with
coCartesian edges that forget that point, to the second object, and that let it act, to the value.

See more: Lurie, *Higher algebra*, Definition 4.5.1.3.

## Main results

* `InfinityCat.isSelfAction_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (h : IsCommutativeModule q s r)

/-- The edge in the algebra of a promoted lift is the edge of the first variable. -/
theorem promotedLifts.toSelf_arrow :
    toSelf h ≫ selfModule.arrow q =
      TransformationArrows.arrow s MarkedFin.forgetPromoted ≫
        (ihom (Δ[1] : SSet.{u})).map r := by
  refine (TransformationArrows.mk_arrow _ _ _ _).trans ?_
  change curry (lift (snd _ _) (fst _ _) ≫
    arrowHomotopy (TransformationArrows.arrow s MarkedFin.forgetPromoted) ≫ r) = _
  rw [arrowHomotopy_comp, curry_arrowHomotopy]

/-- The edges of a section of the lifts of pairs have those of the first variable as images. -/
theorem IsSelfAction.section_arrow {σ : selfDomain q s r ⟶ promotedLifts s}
    (hσ : σ ≫ promotedLifts.toDomain h = 𝟙 _) :
    (σ ≫ TransformationArrows.arrow s MarkedFin.forgetPromoted) ≫ (ihom (Δ[1] : SSet.{u})).map r =
      selfDomain.fstVar q s r ≫ selfModule.arrow q := by
  rw [Category.assoc, ← promotedLifts.toSelf_arrow h, ← promotedLifts.toDomain_fstVar h,
    Category.assoc, reassoc_of% hσ]

/-- A section of the lifts of pairs is given by natural coCartesian edges that forget the promoted
point. -/
theorem IsSelfAction.hasCoCartesianEdges_section {σ : selfDomain q s r ⟶ promotedLifts s}
    (hσ : σ ≫ promotedLifts.toDomain h = 𝟙 _) :
    HasCoCartesianEdges s r (σ ≫ ι₀ ≫ promotedLifts.homotopy s) (selfDomain.sndVar q s r)
      (selfDomain.toBase q s r ≫ NMarked.forgetPromotedArrow)
      (selfDomain.fstVar q s r ≫ selfModule.arrow q) := by
  refine ⟨σ ≫ TransformationArrows.arrow s MarkedFin.forgetPromoted, fun x =>
    (vertex_mem_fullSubcomplex_iff _).1 ((pullback.fst ((coCartesianArrows s).ι ≫
      (ihom (Δ[1] : SSet.{u})).map s) (transformationArrow MarkedFin.forgetPromoted)).app _
        (σ.app _ x)).2, ?_, ?_, ?_, IsSelfAction.section_arrow h hσ⟩
  · exact (Category.assoc _ _ _).trans (congrArg (σ ≫ ·)
      (TransformationArrows.ι₀_homotopy s MarkedFin.forgetPromoted).symm)
  · exact ((Category.assoc _ _ _).trans (congrArg (σ ≫ ·)
      (TransformationArrows.ι₁_homotopy s MarkedFin.forgetPromoted).symm)).trans
      (IsSelfAction.section_sndVar hσ)
  · refine ((Category.assoc _ _ _).trans
      (congrArg (σ ≫ ·) (TransformationArrows.arrow_comp s MarkedFin.forgetPromoted))).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (IsSelfAction.section_toBase hσ))

/-- **A map is an action exactly when it has the coCartesian edges of one.** -/
theorem isSelfAction_iff {act : selfDomain q s r ⟶ M} :
    IsSelfAction h act ↔ ∃ S : selfDomain q s r ⟶ M,
      HasCoCartesianEdges s r S (selfDomain.sndVar q s r)
          (selfDomain.toBase q s r ≫ NMarked.forgetPromotedArrow)
          (selfDomain.fstVar q s r ≫ selfModule.arrow q) ∧
        HasCoCartesianEdges s r S act (selfDomain.toBase q s r ≫ NMarked.mergePromotedArrow)
          (selfDomain.fstVar q s r ≫ selfModule.arrow q) := by
  have hs : arrowHomotopy (selfDomain.toBase q s r ≫ NMarked.mergePromotedArrow) =
      selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy MarkedFin.mergePromoted :=
    (whiskerRight_arrowHomotopy _ _).symm.trans
      (congrArg (_ ≫ ·) (arrowHomotopy_transformationArrow MarkedFin.mergePromoted))
  have hr : ∀ {σ : selfDomain q s r ⟶ promotedLifts s}, σ ≫ promotedLifts.toDomain h = 𝟙 _ →
      arrowHomotopy (selfDomain.fstVar q s r ≫ selfModule.arrow q) =
        σ ▷ Δ[1] ≫ promotedLifts.homotopy s ≫ r := fun {σ} hσ => by
    rw [← IsSelfAction.section_arrow h hσ, ← arrowHomotopy_comp, ← whiskerRight_arrowHomotopy,
      Category.assoc]
    rfl
  constructor
  · rintro ⟨σ, hσ, ζ, hζs, hζr, hζ₀, hζc, hact⟩
    exact ⟨_, IsSelfAction.hasCoCartesianEdges_section h hσ,
      hasCoCartesianEdges_iff.2 ⟨ζ, hζc, hζ₀, hact, hζs.trans hs.symm, hζr.trans (hr hσ).symm⟩⟩
  · rintro ⟨S, hS, hact⟩
    have := h.isIsofibration.1
    have := h.isIsofibration.2.2.1
    have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
    obtain ⟨σ, hσ⟩ := promotedLifts.exists_section h
    obtain ⟨ζ, hζc, hζ₀, hζ₁, hζs, hζr⟩ := hasCoCartesianEdges_iff.1
      (hact.of_areNaturallyEquivalentOver h
        ((IsSelfAction.hasCoCartesianEdges_section h hσ).areNaturallyEquivalentOver_start h
          NMarked.forgetPromotedArrow_ne_marked hS
          (AreNaturallyEquivalentOver.refl _ _)))
    exact ⟨σ, hσ, ζ, hζs.trans hs, hζr.trans (hr hσ), hζ₀, hζc, hζ₁⟩

end InfinityCat
