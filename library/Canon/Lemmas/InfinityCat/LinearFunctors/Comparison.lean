import Canon.Lemmas.InfinityCat.LinearFunctors.Arrows.Equivalence
import Canon.Lemmas.InfinityCat.LinearFunctors.CylinderFunctors
import Canon.Lemmas.InfinityCat.LinearFunctors.TensoredArrows

/-!
# Linear functors over `LM^⊗` and over `N(Δᵒᵖ)`

Let `M^⊗` and `N^⊗` be left tensored infinity-categories, as families over the operad `LM^⊗` of left
modules, and `φ` a monoidal functor of the monoidal infinity-categories that act on them.  The
linear functors `M^⊗ ⟶ N^⊗` over `LM^⊗` (Lurie, *Higher algebra*, Definition 4.6.2.7) are equivalent
to the linear functors `M^⊛ ⟶ N^⊛` of the tensored infinity-categories over `N(Δᵒᵖ)`.

## Main results

* `InfinityCat.exists_isEquivalence_linearFunctors`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Limits
open MonoidalClosed (uncurry)

noncomputable section

attribute [local instance] uliftCategory

namespace InfinityCat

open coCartesianArrowsOver

namespace LinearFunctors

variable {M N : SSet.{u}} {q : M ⟶ lmNerve.{u}} {q' : N ⟶ lmNerve.{u}}
  {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} (hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q)

/-- The map of the parts over the end of the cylinder that is given by `φ`. -/
def lastMap : last (q ≫ lmNerveIso.hom) gammaArrows ⟶ last (q' ≫ lmNerveIso.hom) gammaArrows :=
  (isPullback_lastToAlgebra q').lift (lastToAlgebra q ≫ φ) (pullback.snd _ _)
    (by rw [Category.assoc, hφ, (isPullback_lastToAlgebra q).w])

theorem lastMap_lastToAlgebra : lastMap hφ ≫ lastToAlgebra q' = lastToAlgebra q ≫ φ :=
  IsPullback.lift_fst _ _ _ _

theorem lastMap_snd : lastMap hφ ≫ pullback.snd _ _ = pullback.snd _ _ :=
  IsPullback.lift_snd _ _ _ _

theorem lastMap_fst : lastMap hφ ≫ pullback.fst _ _ =
    lastToAlgebra q ≫ φ ≫ pullback.fst q' assToLM := by
  rw [← Category.assoc, ← lastMap_lastToAlgebra, Category.assoc, lastToAlgebra_fst]

/-- It is the map `C^⊛ ⟶ D^⊛`. -/
theorem lastIso_operadicMonoidalMap : (lastIso q).hom ≫ operadicMonoidalMap φ hφ =
    lastMap hφ ≫ (lastIso q').hom := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, operadicMonoidalMap, pullback.lift_fst, ← Category.assoc, lastIso_fst,
      Category.assoc, lastIso_fst, lastMap_lastToAlgebra]
  · rw [Category.assoc, operadicMonoidalMap, pullback.lift_snd, Category.comp_id, lastIso_snd,
      Category.assoc, lastIso_snd, ← Category.assoc, lastMap_snd]

theorem operadicMonoidalMap_operadicMonoidal :
    operadicMonoidalMap φ hφ ≫ operadicMonoidal q' = operadicMonoidal q :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _)))

/-- Linear functors over `N(Δᵒᵖ)` are sections with a property. -/
theorem linearFunctors_eq {A M N : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (r' : N ⟶ A) :
    linearFunctors p r r' = sectionsWith r' r (fun F => ∀ e, IsCoCartesianEdge (r ≫ p) e →
      IsCoCartesianEdge (r' ≫ p) (F.app _ e)) :=
  le_antisymm (fun Δ x hx => ⟨hx.1, fun v => (hx.2 v).2⟩) fun Δ x hx => ⟨hx.1, fun v => ⟨by
    rw [← homVertexEquiv_symm_ihom_map, (vertex_mem_fibre_iff _ _ _).1
      ((fibre _ _).map v.op hx.1), Equiv.symm_apply_apply], hx.2 v⟩⟩

end LinearFunctors

open LinearFunctors

/-- **Linear functors over `LM^⊗` and over `N(Δᵒᵖ)` agree.**  For left tensored infinity-categories
`q : M^⊗ ⟶ LM^⊗` and `q' : N^⊗ ⟶ LM^⊗` and a monoidal functor `φ : C^⊗ ⟶ D^⊗` of the monoidal
infinity-categories that act, the infinity-category of linear functors `M^⊗ ⟶ N^⊗` over `LM^⊗` that
restrict to `φ` is equivalent to that of linear functors `M^⊛ ⟶ N^⊛` over `D^⊛`, by the functor that
applies `F` to the inert edges that form `M^⊛`.  In the source `φ` identifies the monoidal
infinity-categories that act, so that it carries coCartesian edges to coCartesian edges. -/
theorem exists_isEquivalence_linearFunctors {M N : SSet.{u}} {q : M ⟶ lmNerve.{u}}
    {q' : N ⟶ lmNerve.{u}} (hq : SSet.IsLeftTensored q) (hq' : SSet.IsLeftTensored q')
    {φ : lmAlgebraPart q ⟶ lmAlgebraPart q'} (hφ : φ ≫ lmAlgebraProj q' = lmAlgebraProj q)
    (hφ' : ∀ e, IsCoCartesianEdge (lmAlgebraProj q) e →
      IsCoCartesianEdge (lmAlgebraProj q') (φ.app _ e)) :
    ∃ R : (operadicLinearFunctors q q' φ : SSet.{u}) ⟶
        linearFunctors (operadicMonoidal q') (operadicTensored q ≫ operadicMonoidalMap φ hφ)
          (operadicTensored q'),
      uncurry (uncurry (R ≫ Subcomplex.ι _) ≫ inertArrow q') =
        (α_ _ _ _).inv ≫ uncurry (inertArrow q) ▷ _ ≫ uncurry (Subcomplex.ι _) ∧
      IsEquivalence R := by
  have hqc : IsCoCartesianFibration q := (ComplementaryLemmas.isCocartesianFibration_iff q).1 hq.1
  have hqc' : IsCoCartesianFibration q' := (ComplementaryLemmas.isCocartesianFibration_iff q').1 hq'.1
  have hA := hqc.of_isPullback (IsPullback.of_hasPullback q assToLM)
  have hA' := hqc'.of_isPullback (IsPullback.of_hasPullback q' assToLM)
  have h₀ := exists_isEquivalence_cylinder hqc hq' hφ hφ'
  rw [← lastMap_fst hφ] at h₀
  obtain ⟨R₀, hR₀, hR₀'⟩ := h₀
  obtain ⟨R₁, hR₁, hR₁'⟩ := exists_isEquivalence_sectionsWith_target (g := gammaArrows)
    (isCoCartesianFibration_comp_lmNerveIso hqc) (isCoCartesianFibration_comp_lmNerveIso hqc')
    (lastMap_snd hφ) (fun e he => by
      rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback hA' (isPullback_lastToAlgebra q'),
        ← NatTrans.comp_app_apply, lastMap_lastToAlgebra, NatTrans.comp_app_apply]
      exact hφ' _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hA
        (isPullback_lastToAlgebra q) e).2 he))
  rw [linearFunctors_eq]
  obtain ⟨e, he⟩ := exists_sectionsWith_iso (π := target (q' ≫ lmNerveIso.hom) gammaArrows)
    (m := target (q ≫ lmNerveIso.hom) gammaArrows ≫ lastMap hφ)
    (Q := fun F => ∀ e, IsCoCartesianEdge (proj _ gammaArrows) e →
      IsCoCartesianEdge (proj _ gammaArrows) (F.app _ e))
    (m' := operadicTensored q ≫ operadicMonoidalMap φ hφ)
    (Q' := fun F => ∀ e, IsCoCartesianEdge ((operadicTensored q ≫ operadicMonoidalMap φ hφ) ≫
      operadicMonoidal q') e → IsCoCartesianEdge (operadicTensored q' ≫ operadicMonoidal q')
        (F.app _ e)) (arrowsIso q) (arrowsIso q') (lastIso q')
    (by rw [← Category.assoc, arrowsIso_operadicTensored, Category.assoc, Category.assoc,
      lastIso_operadicMonoidalMap]) (arrowsIso_operadicTensored q') (fun F => by
        rw [Category.assoc, operadicMonoidalMap_operadicMonoidal]
        refine ⟨fun h e he => ?_, fun h e he => ?_⟩
        · rw [← (arrowsIso q).inv_hom_id_app_apply _ e, isCoCartesianEdge_arrowsIso_iff] at he
          exact (isCoCartesianEdge_arrowsIso_iff _).2 (h _ he)
        · have h' := h _ ((isCoCartesianEdge_arrowsIso_iff e).2 he)
          rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, Iso.hom_inv_id_app_apply] at h'
          exact (isCoCartesianEdge_arrowsIso_iff _).1 h')
  refine ⟨R₀ ≫ R₁ ≫ e.hom, ?_, ?_⟩
  · have h₁ : uncurry ((R₀ ≫ R₁ ≫ e.hom) ≫ Subcomplex.ι _) ≫ inertArrow q' =
        ((arrowsIso q).inv ▷ _ ≫ _ ◁ R₀) ≫ uncurry (R₁ ≫ Subcomplex.ι _) ≫
          arrow _ gammaArrows := by
      rw [Category.assoc, Category.assoc, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_natural_left, he, MonoidalClosed.uncurry_natural_left]
      simp only [Category.assoc, arrowsIso_inertArrow, whisker_exchange_assoc]
    rw [h₁, MonoidalClosed.uncurry_natural_left, hR₁, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, associator_inv_naturality_right_assoc,
      associator_inv_naturality_middle_assoc, whisker_exchange_assoc,
      ← MonoidalClosed.uncurry_natural_left, hR₀, MonoidalClosed.uncurry_pre_app,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, evaluation_fst,
      ← MonoidalClosed.uncurry_natural_left, ← arrowsIso_inertArrow, Iso.inv_hom_id_assoc]
  · have := hR₁'.2.1
    exact hR₀'.comp (hR₁'.comp (isEquivalence_of_isIso e.hom))

end InfinityCat
