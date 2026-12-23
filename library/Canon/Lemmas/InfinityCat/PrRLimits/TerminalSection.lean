import Canon.InfinityCat.PrR
import Canon.Lemmas.InfinityCat.AdjointCriteria
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.PrRLimits.RightMapPullback
import Canon.Lemmas.InfinityCat.PrRLimits.TerminalPart
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.Presentable
import Canon.Lemmas.InfinityCat.Transport.Equivalence
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The terminal arrows as a presentable model of the right adjoint

For a functor `f : C ⟶ D` between presentable infinity-categories with terminal arrows the
terminal arrows form a presentable infinity-category, equivalent to `D` by their targets; their
objects give a functor to `C` that is accessible and preserves small limits, and after a section
of the targets it is right adjoint to `f` (Lurie, *Higher topos theory*, Corollary 5.5.2.9).

## Main results

* `InfinityCat.exists_section_terminalPart`: the section and the adjunction.
* `InfinityCat.isPresentable_terminalPart`: presentability.
* `InfinityCat.isRightMap_terminalPart_base`: the objects give a morphism of `PrR`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Being accessible and preserving small limits is invariant under natural equivalence. -/
theorem IsRightMap.of_areNaturallyEquivalent {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {F G : X ⟶ Y} (h : AreNaturallyEquivalent F G) (hF : IsRightMap.{w} F) :
    IsRightMap.{w} G := by
  obtain ⟨κ, hκ, hFκ⟩ := isAccessibleFunctor_iff.1 hF.1
  have := SSet.JoyalHorn.quasicategory_op (S := Y)
  refine ⟨isAccessibleFunctor_iff.2 ⟨κ, hκ, fun K hK hf e x he => ?_⟩,
    preservesSmallLimits_iff_op.2 fun K hK e x he => ?_⟩
  · exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h he.choose).1 (hFκ K hK hf e x he)
  · exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent h.op he.choose).2
      (preservesSmallLimits_iff_op.1 hF.2 K hK e x he)

/-- An equivalence is accessible and preserves small limits. -/
theorem IsEquivalence.isRightMap {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {F : X ⟶ Y} (hF : IsEquivalence F) : IsRightMap.{w} F :=
  ⟨isAccessibleFunctor_iff.2 ⟨Cardinal.aleph0, Cardinal.isRegular_aleph0,
      fun _ _ _ _ _ he => (hF.isColimitCocone_comp_iff he.choose).2 he⟩,
    preservesSmallLimits_iff_op.2
      fun _ _ _ _ he => (hF.op.isColimitCocone_comp_iff he.choose).2 he⟩

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {f : C ⟶ D}
  (hex : ∀ d : D _⦋0⦌, ∃ c α, D.δ 1 α = f.app _ c ∧ D.δ 0 α = d ∧ IsTerminalArrow f c α)

/-- The terminal arrows form a quasicategory. -/
instance quasicategory_terminalPart : Quasicategory (terminalPart f : SSet.{u}) :=
  have : Quasicategory (arrowsFrom f) := (isIsofibration_base f).1
  inferInstance

omit [Quasicategory C] in
include hex in
/-- The targets of the terminal arrows form a trivial fibration. -/
theorem trivialFibrations_terminalPart_π :
    trivialFibrations ((terminalPart f).ι ≫ arrowsFrom.π f) :=
  by
    rw [trivialFibrations, rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hasLiftingProperty_terminalPart_π hex n

include hex in
/-- A section of the targets of the terminal arrows, followed by their objects, is right adjoint
to `f`. -/
theorem exists_section_terminalPart :
    ∃ s : D ⟶ (terminalPart f : SSet.{u}), s ≫ (terminalPart f).ι ≫ arrowsFrom.π f = 𝟙 D ∧
      Nonempty (Adjunction
        (ObjectProperty.homMk f : (⟨C, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨D, inferInstance⟩)
        (ObjectProperty.homMk (s ≫ (terminalPart f).ι ≫ arrowsFrom.base f))) := by
  obtain ⟨s, hs⟩ := exists_section_of_trivialFibrations (trivialFibrations_terminalPart_π hex)
  refine ⟨s, hs, nonempty_adjunction_of_section (s := s ≫ (terminalPart f).ι)
    ((Category.assoc _ _ _).trans hs) (fun d => ?_) (Category.assoc _ _ _).symm⟩
  exact isFinalOver_π_of_isTerminalArrow
    ((vertex_mem_fullSubcomplex_iff (P := terminalVertices f) _).1 (s.app _ d).2)

variable (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)

include hex hD in
/-- The terminal arrows form a presentable infinity-category. -/
theorem isPresentable_terminalPart : IsPresentable.{w} (terminalPart f : SSet.{u}) :=
  (isPresentable_iff_of_trivialFibration (trivialFibrations_terminalPart_π hex)).2 hD

include hex hC hD in
/-- The objects of the terminal arrows give an accessible functor that preserves small limits. -/
theorem isRightMap_terminalPart_base :
    IsRightMap.{w} ((terminalPart f).ι ≫ arrowsFrom.base f) := by
  obtain ⟨s, hs, ⟨adj⟩⟩ := exists_section_terminalPart hex
  have hr : IsRightMap.{w} (s ≫ (terminalPart f).ι ≫ arrowsFrom.base f) :=
    ⟨isAccessibleFunctor_of_isLeftAdjoint hD hC adj.isLeftAdjoint, adj.preservesSmallLimits⟩
  have hπ := isEquivalence_of_trivialFibration ((terminalPart f).ι ≫ arrowsFrom.π f)
    (hasLiftingProperty_terminalPart_π hex)
  have h := isRightMap_comp (IsEquivalence.isRightMap.{w} hπ) hr
  refine h.of_areNaturallyEquivalent ?_
  have e := (areNaturallyEquivalent_of_comp_eq (trivialFibrations_terminalPart_π hex)
    (f := ((terminalPart f).ι ≫ arrowsFrom.π f) ≫ s) (g := 𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])).comp_right
      ((terminalPart f).ι ≫ arrowsFrom.base f)
  rwa [Category.id_comp, Category.assoc] at e

end InfinityCat
