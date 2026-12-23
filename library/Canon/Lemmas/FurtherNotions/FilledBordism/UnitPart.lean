/-
Compact 4-manifolds with coloured boundary between closed 3-morphisms without points.
-/
import Canon.Lemmas.HigherCat.ClosedValueUnit
import Canon.Lemmas.FurtherNotions.FilledBordism.ClosedManifoldCell
import Canon.Lemmas.PrTensor.ScalarArrow

/-!
# Closed 3-morphisms without points

Among the bordisms with coloured boundary, a closed 3-morphism without points is one of the unit
part, and a compact 4-manifold with its boundary coloured is an arrow between two of these.  So the
results on scalars at closed 4-morphisms apply to the numbers that a theory gives to such
4-manifolds.

## Main results

* `FurtherNotions.isUnitPart_obj_of_eq_empty`: closed 3-morphisms without points.
* `FurtherNotions.isTotal_loopCell`: a 4-manifold is closed in all four directions.
-/

open Bundle Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace PrTensor PrTensor.BrTensPresentation.IsScalarValue
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]

/-- A closed 3-morphism without points is one of the unit part. -/
theorem isUnitPart_obj_of_eq_empty
    {q : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}
    (hq : closedCells.HasUnitFaces 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1) q) (h : q.1.2 0 = ∅) :
    ClosedArrow.IsUnitPart (k := 3) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (ClosedCells.obj hq) := by
  have e : q = (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).map
      (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex 3 (zeroIndex 1)))).app (op ⦋0⦌)
        (StableStrTuple.empty (EuclideanSpace ℝ (Fin 4)) E 4 0 q.1.1).toBdry :=
    (StableBdryTuple.eq_toBdry_empty_of_eq_empty q h).trans
      ((StableStrTuple.toBdry_gamma _ _).symm.trans
        (congrArg StableStrTuple.toBdry (StableStrTuple.empty_gamma 4 q.1.1 _))).symm
  have hq' := e ▸ hq
  exact ⟨_, (closedCells.ofCell_congr 3 _ _ _ _ e).trans (closedCells.ofCell_unitHom 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (zeroIndex 1) _ hq')⟩

variable {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ}
  {J : W → (Fin r → ℝ) × (Fin 4 → ℝ)} {φ : P → OrthonormalFrameB 4 E}

/-- The cell of a 4-manifold is closed in all four directions. -/
theorem isTotal_loopCell (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o J) :
    ClosedArrow.IsTotal (k := 3) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)) p) := by
  have key : closedCells.HasUnitFaces 4 (n := 0)
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) (zeroIndex 0)
      (loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)) p) := by
    refine closedCells.hasUnitFaces_of_haveSameFaces 4 (n := 0)
      (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) _ _ _
      (PBordStrBdryGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 4)) E 4 4 _ _
        fun L ψ i hi hψ => ?_)
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have hbox := hz.2 i
    rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at hbox
    refine not_le_of_mem_loopCell h hz.1 i ((ψ i).toOrderHom 0) hbox.1.le
      (hbox.2.le.trans_eq ?_)
    exact congrArg (fun t => ((loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4
      4).obj (1 : ℕ)) p).1.1 i).b t (ExtSimplex.vertex 0)) (hψ _ _)
  exact fun L ψ i hψ => key L ψ i i.2 hψ

end FurtherNotions
