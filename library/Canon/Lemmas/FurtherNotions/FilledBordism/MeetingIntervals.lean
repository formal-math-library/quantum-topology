import Canon.Lemmas.FurtherNotions.ClosedCellPaths
import Canon.Lemmas.FurtherNotions.ColouredBoundaryFamily
import Canon.Lemmas.FurtherNotions.FilledBordism.MovingIntervals

/-!
# Bordisms whose intervals meet are isomorphisms

When the first and the last interval of a bordism meet, the last one can be moved to the first: the
bordism is joined to a degenerate one.

## Main results

* `FurtherNotions.isIso_hom_of_le`: the statement for closed cells of bordisms with coloured boundary.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace Bundle HigherBord
  FusionFieldTheory Set

namespace FurtherNotions

variable {X : Type} {F : Type} {E : X → Type} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ}

/-- **A bordism whose two intervals meet is an isomorphism.** -/
theorem isIso_hom_of_le
    {q : (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).obj (op (ClosedCells.index 3 ⦋1⦌))) _⦋0⦌}
    (hq : ClosedCells.IsClosed 3 (PBordStrBdryGamma F E n 4) q)
    (hle : (q.1.1 3).a (Fin.last 1) (ExtSimplex.vertex 0) ≤ (q.1.1 3).b 0 (ExtSimplex.vertex 0))
    {x y : (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).Obj}
    (hs : edgeSource (ClosedCells.space 3 (PBordStrBdryGamma F E n 4)) (ClosedCells.cell hq) =
      (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero x)
    (ht : edgeTarget (ClosedCells.space 3 (PBordStrBdryGamma F E n 4)) (ClosedCells.cell hq) =
      (closedCells 3 (n := 1) (PBordStrBdryGamma F E n 4)).objZero y) :
    IsIso (ClosedCells.hom hq hs ht) := by
  let ψ : ClosedCells.index 3 ⦋1⦌ ⟶ ClosedCells.index 3 ⦋1⦌ :=
    ClosedCells.indexMap 3 (SimplexCategory.σ 0) ≫ ClosedCells.indexMap 3 (SimplexCategory.δ 1)
  have h0 : ∀ j : Fin 2, (ψ 3).toOrderHom j = (0 : Fin 2) := fun j => by
    fin_cases j <;> rfl
  have h1 : ∀ (i : Fin 4) j, (ψ i).toOrderHom j ≤ j := fun i j => by
    fin_cases i
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact (h0 j).trans_le (Fin.zero_le (n := 2) j)
  have h2 : ∀ (i : Fin 4) j, (q.1.1 i).a j (ExtSimplex.vertex 0) ≤
      (q.1.1 i).b ((ψ i).toOrderHom j) (ExtSimplex.vertex 0) := fun i j => by
    fin_cases i
    · exact ((q.1.1 0).lt _ _).le
    · exact ((q.1.1 1).lt _ _).le
    · exact ((q.1.1 2).lt _ _).le
    · exact ((q.1.1 3).a_mono _ _ (Fin.le_last _) _).trans (hle.trans_eq
        (congrArg (fun t => (q.1.1 3).b t (ExtSimplex.vertex 0)) (h0 j).symm))
  obtain ⟨p₀, e, hp₀, he⟩ := exists_edge_movingIntervals q
    (fun i => (q.1.1 i).reindex (ψ i).toOrderHom) (liesOver_movingIntervals q _ h1 h2)
  have hp₀' : p₀ = (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
      (ClosedCells.indexMap 3 (SimplexCategory.σ 0)).op).app (op ⦋0⦌)
        ((((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map
          (ClosedCells.indexMap 3 (SimplexCategory.δ 1)).op).app (op ⦋0⦌) q) :=
    (Subtype.ext hp₀ : p₀ = (((PBordStrBdryGamma F E n 4).obj (1 : ℕ)).map ψ.op).app (op ⦋0⦌)
      q).trans (congrArg (fun f => f.app (op ⦋0⦌) q) (((PBordStrBdryGamma F E n 4).obj
        (1 : ℕ)).map_comp (ClosedCells.indexMap 3 (SimplexCategory.δ 1)).op
          (ClosedCells.indexMap 3 (SimplexCategory.σ 0)).op))
  subst hp₀'
  refine ClosedCells.isIso_hom_of_edge hq hs ht (hq.map (SimplexCategory.δ 1)) e
    (hasUnitFaceFamily_of_eq_empty _ fun L χ i hi hχ => eq_empty_of_forall_notMem fun z hz => ?_)
  have hi' : ∀ i : Fin 4, (i : ℕ) < 3 → movingIntervals q
      (fun i => (q.1.1 i).reindex (ψ i).toOrderHom) i = (q.1.1 i).spatial fun _ => 0 := by
    intro i hi
    fin_cases i
    · exact IntSimplex.conv_self _ _
    · exact IntSimplex.conv_self _ _
    · exact IntSimplex.conv_self _ _
    · exact absurd hi (lt_irrefl 3)
  have hz1 := (congrFun (congrArg Prod.snd he) 0).subset hz.1
  have hI : e.edge.1.1 i = (q.1.1 i).spatial fun _ => 0 :=
    (congrFun (congrArg Prod.fst he) i).trans (hi' i hi)
  have hz2 : z.1.1.2.1 i ∈ Ioo ((e.edge.1.1 i).a ((χ i).toOrderHom 0) z.1.1.2.2)
      ((e.edge.1.1 i).b ((χ i).toOrderHom (Fin.last _)) z.1.1.2.2) := hz.2 i
  rw [hI, hχ (Fin.last _) 0] at hz2
  exact notMem_Ioo_of_hasUnitFaces hq hz1.1 hi ((χ i).toOrderHom 0) hz2

end FurtherNotions
