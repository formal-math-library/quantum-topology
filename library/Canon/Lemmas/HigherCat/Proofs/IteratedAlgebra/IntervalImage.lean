import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Operations
import Canon.Bridge.Proofs.InfinityCat.SectionsFullyFaithfulFibrewise
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.IntervalFibres
import Canon.Lemmas.InfinityCat.EquivalenceFactors

/-!
# The objects of a Cartesian structure as product diagrams

Let `ϖ : Y ⟶ X` be a Cartesian structure on the `Δⁿ`-monoidal infinity-category `q`.  The objects
of `Y` over `I` are the families of objects of `X` that are indexed by the cells of `I`, and so the
diagrams on the intervals of `I` that are products of their values at the cells.

## Main results

* `InfinityCat.IsCartesianFamily.isFullyFaithful_fibreMap_values`: the diagrams determine the
  objects;
* `InfinityCat.IsCartesianFamily.mem_fibrewiseImage`: every product diagram comes from an object.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  SatakeTheory
open MonoidalClosed (curry uncurry)

noncomputable section

namespace InfinityCat.IsCartesianFamily

open InertArrow

variable {n : ℕ} {Y X : SSet.{u}} {q : Y ⟶ nerve (DeltaN.{u} n)ᵒᵖ} {ϖ : Y ⟶ X}
  [Quasicategory X] (h : IsCartesianFamily q ϖ) (hq : IsCoCartesianFibration q)
  (I : Fin n → SimplexCategory)

include h

/-- The objects of a Cartesian structure over `I` are the families of objects of `X`, one for each
cell of `I`. -/
theorem isEquivalence_valuesAtCells :
    IsEquivalence (curry (fibrePush hq I ≫ ϖ) ≫ valuesAtCells (cell I) X) := by
  obtain ⟨F, hF, hF'⟩ := h.isDeltaMonoidal.segal I
  have := hF'.1
  have hl : curry (fibrePush hq I ≫ ϖ) ≫ valuesAtCells (cell I) X =
      piSSetLift fun c => (lift (SSet.const (nerveEquiv.symm (cell I c))) (𝟙 _) ≫
        fibrePush hq I) ≫ ϖ := by
    refine piSSet_hom_ext fun c => ?_
    rw [piSSetLift_proj, Category.assoc, Category.assoc, valuesAtCells, piSSetLift_proj]
    exact (comp_evalAt _ _).trans (by rw [MonoidalClosed.uncurry_curry])
  rw [hl]
  refine isEquivalence_piSSetLift_of_pi_lift (isEquivalence_of_factors (T := ∏ᶜ fun _ => X)
    (F := Pi.lift _) hF' (isEquivalence_piLift_π _) (Equiv.refl _)
    (fun _ => (deltaUnderlying n q).ι ≫ ϖ) (fun _ => h.isEquivalence) fun c => ?_)
  rw [Pi.lift_π]
  exact (areNaturallyEquivalentOver_fibrePush hq c (hF c)).areNaturallyEquivalent.comp_right ϖ

omit [Quasicategory X] h in
/-- The functors from the intervals of `I` that the objects of `Y` over `I` give. -/
theorem fibreMap_values :
    fibreMap (values hq ϖ) (ofValues_comp _) (nerveEquiv.symm (op (DeltaN.of I))) =
      curry (fibrePush hq I ≫ ϖ) ≫
        (SectionFamily.fiberFunctors X (source n) (op (DeltaN.of I))).inv := by
  rw [Iso.eq_comp_inv, fibrePush, Category.assoc]
  exact SectionFamily.fibreMap_lift_fiberFunctors (push hq ≫ ϖ)

/-- The objects of a Cartesian structure over `I` are the product diagrams on the intervals
of `I`. -/
theorem exists_isEquivalence_productDiagrams :
    ∃ L : over q I ⟶ productDiagrams (cell I) X, IsEquivalence L ∧
      L ≫ (productDiagrams (cell I) X).ι ≫
        (SectionFamily.fiberFunctors X (source n) (op (DeltaN.of I))).inv =
          fibreMap (values hq ϖ) (ofValues_comp _) (nerveEquiv.symm (op (DeltaN.of I))) := by
  let L : over q I ⟶ productDiagrams (cell I) X :=
    Subcomplex.lift (curry (fibrePush hq I ≫ ϖ)) (range_le_fullSubcomplex _
      fun y => isProductDiagram_fibrePush hq h.sendsCellsToProducts y)
  have hL : IsEquivalence (L ≫ (productDiagrams (cell I) X).ι ≫ valuesAtCells (cell I) X) :=
    h.isEquivalence_valuesAtCells hq I
  have := hL.1
  have := hL.2.1
  refine ⟨L, .of_comp_right (isEquivalence_of_isFullyFaithful_of_essSurj
    (isFullyFaithful_valuesAtCells fun _ _ => eq_of_hom_cell) fun d => ?_) hL,
      (fibreMap_values hq I).symm⟩
  obtain ⟨-, -, G, -, hG⟩ := hL
  obtain ⟨e, he⟩ := hG.exists_edge d
  exact ⟨L.app _ (G.app _ d), e, he⟩

/-- An object of `Y` is determined by the values at its restrictions to intervals. -/
theorem isFullyFaithful_fibreMap_values (s) :
    IsFullyFaithful (fibreMap (values hq ϖ) (ofValues_comp _) s) := by
  obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective s
  obtain ⟨L, hL, hL'⟩ := h.exists_isEquivalence_productDiagrams hq I
  have := (SectionFamily.isCoCartesianFibration_proj (π := source n)
    (isCoCartesianFibration_snd X (nerve (InertArrow.{u} n)))).1
  have := quasicategory_fibre (functorsProj n X) (nerveEquiv.symm (op (DeltaN.of I)))
  have := hL.1
  have := hL.2.1
  exact hL' ▸ isFullyFaithful_comp_of_quasicategory hL.isFullyFaithful_mapSpace
    (isFullyFaithful_comp_of_quasicategory (isFullyFaithful_fullSubcomplex_ι _)
      (isEquivalence_of_isIso_map _).isFullyFaithful_mapSpace)

/-- The product diagrams are the functors that objects of `Y` give. -/
theorem mem_fibrewiseImage (d : (productDiagrams (cell I) X : SSet.{u}) _⦋0⦌) :
    ((SectionFamily.fiberFunctors X (source n) (op (DeltaN.of I))).inv.app _ d.1).1 ∈
      fibrewiseImage (functorsProj n X) (values hq ϖ) := by
  obtain ⟨L, ⟨-, _, G, -, hG⟩, hL⟩ := h.exists_isEquivalence_productDiagrams hq I
  obtain ⟨e, he⟩ := hG.exists_edge d
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  exact ⟨_, _, G.app _ d, rfl, (congrArg (fun f : over q I ⟶ fibre (functorsProj n X) _ =>
    VertexIso _ (f.app _ (G.app _ d)) _) hL).mp (nonempty_hoIso_map
      ((productDiagrams (cell I) X).ι ≫
        (SectionFamily.fiberFunctors X (source n) (op (DeltaN.of I))).inv)
          ⟨@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk e.toTruncated) this⟩)⟩

end InfinityCat.IsCartesianFamily

end
