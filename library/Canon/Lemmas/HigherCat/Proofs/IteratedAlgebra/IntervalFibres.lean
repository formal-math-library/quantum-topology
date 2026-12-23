import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.FiberFunctors
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.IntervalProducts
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.IntervalValues

/-!
# Restricting the objects over `I` to the intervals of `I`

Let `q : Y ⟶ N((Δⁿ)ᵒᵖ)` be a coCartesian fibration. The objects of `Y` over `I`, restricted to all
intervals of `I`, form a family of coCartesian lifts of the diagram of the intervals.

## Main results

* `InfinityCat.InertArrow.isProductDiagram_fibrePush`: composed with a Cartesian structure, each of
  these lifts is a product diagram;
* `InfinityCat.InertArrow.areNaturallyEquivalentOver_fibrePush`: at a cell the family is transport
  along the edge of the cell.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  SatakeTheory

noncomputable section

namespace InfinityCat

namespace InertArrow

variable {n : ℕ} {Y X : SSet.{u}} {q : Y ⟶ nerve (DeltaN.{u} n)ᵒᵖ} {ϖ : Y ⟶ X}
  {I : Fin n → SimplexCategory}

/-- The objects of `Y` over `I`. -/
abbrev over (q : Y ⟶ nerve (DeltaN.{u} n)ᵒᵖ) (I : Fin n → SimplexCategory) : SSet.{u} :=
  (fibre q (nerveEquiv.symm (op (DeltaN.of I))) : SSet.{u})

/-- The restrictions of the objects of `Y` over `I` to the intervals of `I`. -/
def fibrePush (hq : IsCoCartesianFibration q) (I : Fin n → SimplexCategory) :
    nerve (Intervals.{u} I) ⊗ over q I ⟶ Y :=
  SectionFamily.fiberPairs (π := source n) (𝟙 (over q I)) ≫ push hq

/-- The restriction to an interval lies over its object. -/
theorem fibrePush_comp (hq : IsCoCartesianFibration q) :
    fibrePush hq I ≫ q = fst _ _ ≫ nerveMap (Functor.Fiber.fiberInclusion ⋙ target n) := by
  rw [fibrePush, Category.assoc, (isTransportOf_push hq).comp_eq]
  rfl

/-- The restrictions of an object are joined by coCartesian edges. -/
theorem isCoCartesianEdge_fibrePush (hq : IsCoCartesianFibration q)
    (e : (nerve (Intervals.{u} I)) _⦋1⦌) (y : (over q I) _⦋0⦌) :
    IsCoCartesianEdge q ((fibrePush hq I).app _ (e, (over q I).σ 0 y)) :=
  isCoCartesianEdge_push hq (isCoCartesianEdge_σ hq.1 y.1)

/-- The restrictions of an object go to a product diagram. -/
theorem isProductDiagram_fibrePush (hq : IsCoCartesianFibration q) (hϖ : SendsCellsToProducts q ϖ)
    (y : (over q I) _⦋0⦌) : IsProductDiagram (cell I)
      (homOfVertex ((MonoidalClosed.curry (fibrePush hq I ≫ ϖ)).app _ y)) := by
  have key : (lift (𝟙 _) (SSet.const y) ≫ fibrePush hq I) ≫ q =
      nerveMap (Functor.Fiber.fiberInclusion ⋙ target n) := by
    rw [Category.assoc, fibrePush_comp, lift_fst_assoc, Category.id_comp]
  rw [homOfVertex_curry_app, ← Category.assoc]
  refine hϖ.isProductDiagram key fun e => ?_
  have he : (SSet.const y : nerve (Intervals.{u} I) ⟶ over q I).app _ e = (over q I).σ 0 y :=
    congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (over q I).map θ.op y) (Subsingleton.elim _ _)
  exact (congrArg (fun z => IsCoCartesianEdge q ((fibrePush hq I).app _ (e, z))) he).mpr
    (isCoCartesianEdge_fibrePush hq e y)

/-- The restriction to a cell is transport along the edge of the cell. -/
theorem areNaturallyEquivalentOver_fibrePush (hq : IsCoCartesianFibration q) (c : DeltaN.Cell I)
    {F : over q I ⟶ over q fun _ => ⦋1⦌}
    (hF : IsAssociatedFunctor q (nerve.edgeMk (DeltaN.cellHom I c).op) F) :
    AreNaturallyEquivalentOver q
      (lift (SSet.const (nerveEquiv.symm (cell I c))) (𝟙 _) ≫ fibrePush hq I)
      (F ≫ (fibre q _).ι) := by
  obtain ⟨H, hH, h₀, h₁, hHe⟩ := (isTransportOf_push hq).comp_left
    (lift (SSet.const (nerveEquiv.symm (cell I c))) (𝟙 _) ≫
      SectionFamily.fiberPairs (π := source n) (𝟙 (over q I)))
  obtain ⟨H', ⟨hH', hHe'⟩, h₀', h₁'⟩ := hF
  have hv : (lift (SSet.const (nerveEquiv.symm (cell I c))) (𝟙 (over q I)) ≫
      SectionFamily.fiberPairs (π := source n) (𝟙 (over q I))) ≫ pairs.snd q =
        SSet.const (nerveEquiv.symm (cell I c).1) := by
    rw [Category.assoc, SectionFamily.fiberPairs, matchedPair_snd, lift_fst_assoc]
    exact const_comp (nerveEquiv.symm (cell I c)) (nerveMap Functor.Fiber.fiberInclusion)
  have hb : H ≫ q = H' ≫ q := by
    rw [hH, hH', hv]
    have h₂ : (SSet.const (nerveEquiv.symm (cell I c).1) : over q I ⟶ nerve (InertArrow.{u} n)) ▷
        Δ[1] = snd _ _ ≫ lift (SSet.const (nerveEquiv.symm (cell I c).1)) (𝟙 Δ[1]) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [whiskerRight_fst, Category.assoc, lift_fst]
        exact (comp_const _ _).trans (comp_const _ _).symm
      · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
    rw [h₂, Category.assoc]
    refine congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [component_nerveHomotopy, Equiv.apply_symm_apply]
    rfl
  have := hq.areNaturallyEquivalentOver_ends H H' hb hHe hHe' (by
    rw [h₀, h₀']
    have := hq.1
    exact .refl q _)
  rwa [h₁, h₁', Category.assoc] at this

end InertArrow

end InfinityCat
