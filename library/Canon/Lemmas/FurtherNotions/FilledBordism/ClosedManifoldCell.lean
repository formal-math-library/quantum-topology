import Canon.Bordism.Higher.BoundedManifold
import Canon.Lemmas.Bordism.Higher.ColouredBoundaryCell
import Canon.Lemmas.FurtherNotions.ClosedCells
import Canon.PrTensor.Scalar

/-!
# A compact 4-manifold with coloured boundary as a closed cell

An embedded compact 4-manifold with coloured boundary lies outside all its intervals: it is a cell
whose faces are all empty.  Hence it is closed in the first three directions, and its two ends in
the last direction are empty.

## Main results

* `FurtherNotions.isClosed_loopCell`: the cell is closed in the first three directions.
* `FurtherNotions.map_loopCell_eq_empty`: its two ends are empty.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace PrTensor.BrTensPresentation.IsScalarValue
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}

/-- A cell of multi-index `(1, 1, 1, 1)` does not change when its multi-index is written in another
way. -/
theorem map_eqToHom_eq {K : Fin 4 → SimplexCategory} (e : K = fun _ => SimplexCategory.mk 1) :
    let q := (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
      (eqToHom e).op).app (op ⦋0⦌) p
    q.1.2 = p.1.2 ∧ ∀ (i : Fin 4) (t : Fin ((K i).len + 1)), t = 0 ∧ (q.1.1 i).a t = (p.1.1 i).a 0 ∧
        (q.1.1 i).b t = (p.1.1 i).b 0 ∨
      t = Fin.last _ ∧ (q.1.1 i).a t = (p.1.1 i).a 1 ∧ (q.1.1 i).b t = (p.1.1 i).b 1 := by
  subst e
  intro q
  have hq : q = p := by
    change (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
      (𝟙 _)).app (op ⦋0⦌) p = p
    rw [CategoryTheory.Functor.map_id]
    rfl
  rw [hq]
  refine ⟨rfl, fun i => ?_⟩
  change ∀ t : Fin 2, _
  intro t
  fin_cases t
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl, rfl⟩

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ}
  {J : W → (Fin r → ℝ) × (Fin 4 → ℝ)} {φ : P → OrthonormalFrameB 4 E}
  (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o J)

include h

/-- The 4-manifold of a cell lies outside its intervals. -/
theorem not_le_of_mem_loopCell {z : GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0}
    (hz : z ∈ (loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ))
      p).1.2 0) (i : Fin 4) (t)
    (ht : ((loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ))
      p).1.1 i).a t (ExtSimplex.vertex 0) ≤ z.1.1.2.1 i) :
    ¬z.1.1.2.1 i ≤ ((loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj
      (1 : ℕ)) p).1.1 i).b t (ExtSimplex.vertex 0) := by
  obtain ⟨-, -, -, hsupp, -, hbtw, -⟩ := h
  obtain ⟨hgr, hint⟩ := map_eqToHom_eq (p := p) (loopIndex_zeroIndex 4)
  obtain ⟨w, hw⟩ := hsupp.subset ⟨z, (congrFun hgr 0).subset hz, rfl⟩
  have hi : (J w).2 i = z.1.1.2.1 i := congrArg (fun y : TotalInf 4 0 => y.2.1 i) hw
  obtain ⟨-, ha, hb⟩ | ⟨-, ha, hb⟩ := hint i t
  · exact not_le.2 ((congrFun hb _).trans_lt ((hbtw w i).1.trans_eq hi))
  · exact absurd ht (not_le.2 ((hi.symm.trans_lt (hbtw w i).2).trans_eq (congrFun ha _).symm))

/-- The 4-manifold of a cell lies between its first and its last interval. -/
theorem mem_Icc_of_mem_loopCell {z : GraphInf (EuclideanSpace ℝ (Fin 4)) E 4 0}
    (hz : z ∈ (loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ))
      p).1.2 0) (i : Fin 4) :
    let I := (loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ))
      p).1.1 i
    z.1.1.2.1 i ∈ Icc (I.b 0 (ExtSimplex.vertex 0)) (I.a (Fin.last _) (ExtSimplex.vertex 0)) := by
  intro I
  have hbox := StableBdryTuple.subset_box _ 0 hz i
  rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at hbox
  exact ⟨(not_le.1 (not_le_of_mem_loopCell h hz i 0 hbox.1.le)).le, (not_le.1 fun ht =>
    not_le_of_mem_loopCell h hz i (Fin.last _) ht hbox.2.le).le⟩

/-- The cell of a 4-manifold is closed in the first three directions. -/
theorem isClosed_loopCell :
    ClosedCells.IsClosed 3 (K := ⦋1⦌) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)) p) := by
  refine closedCells.hasUnitFaces_of_haveSameFaces 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) _ _ _
    (PBordStrBdryGamma.haveSameFaces_empty (EuclideanSpace ℝ (Fin 4)) E 4 3 _ _
      fun L ψ i hi hψ => ?_)
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have hbox := hz.2 i
  rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at hbox
  refine not_le_of_mem_loopCell h hz.1 i ((ψ i).toOrderHom 0) hbox.1.le (hbox.2.le.trans_eq ?_)
  exact congrArg (fun t => ((loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4
    4).obj (1 : ℕ)) p).1.1 i).b t (ExtSimplex.vertex 0)) (hψ _ _)

/-- The two ends of the cell of a 4-manifold are empty. -/
theorem map_loopCell_eq_empty
    (ψ : zeroIndex 1 ⟶ (consFunctor 0).obj ((⦋1⦌ : SimplexCategory), zeroIndex 0)) :
    ((((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).map
      (loopIndexMap 3 ψ).op).app (op ⦋0⦌) (loopCell (X := (PBordStrBdryGamma
        (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)) p)).1.2 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have hbox := hz.2 3
  rw [Subsingleton.elim z.1.1.2.2 (ExtSimplex.vertex 0)] at hbox
  exact not_le_of_mem_loopCell h hz.1 3 ((loopIndexMap 3 ψ 3).toOrderHom 0) hbox.1.le hbox.2.le

end FurtherNotions
