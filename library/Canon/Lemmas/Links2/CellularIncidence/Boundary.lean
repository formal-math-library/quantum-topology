/-
The cellular boundary of a cell of a CW complex.
-/
import Canon.Lemmas.CWComplex.CellBallMap
import Canon.Lemmas.CWComplex.CellCarrier
import Canon.Lemmas.CWComplex.CellSupport
import Canon.Lemmas.CWComplex.SimplexBoundary
import Canon.Lemmas.Topology.SimplexToClosedBall

/-!
# The cellular boundary of a cell

* `Published2.CellularIncidence.d_cellClass_of_faces`: the boundary of a cell that is a simplex with
  cells as faces is the alternating sum of the faces.
* `Published2.CellularIncidence.d_cellClass_one`: the boundary of an edge is its end point minus its
  starting point.
* `Published2.CellularIncidence.repr_d_cellClass_eq_zero`: the boundary of a cell has no coefficient
  at an open cell that it does not meet.
-/

open AlgebraicTopology Metric Set Topology Topology.RelCWComplex

namespace Published2.CellularIncidence

universe u

variable {X : Type u} [TopologicalSpace X] [T2Space X]

section Faces

variable {C D : Set X} [RelCWComplex C D]

/-- The boundary of a cell that is a simplex with cells as faces: the alternating sum of the
faces. -/
theorem d_cellClass_of_faces {n : ℕ} (e : cell C (n + 1)) (f : Fin (n + 2) → cell C n)
    (h : ∀ i x, map (n + 1) e (stdSimplex.toClosedBall (n + 1) (stdFace i x)) =
      map n (f i) (stdSimplex.toClosedBall n x)) :
    ((cellularChainComplexB ℤ (id : X → X) C).d (n + 1) n).hom
        (cellClass ℤ (id : X → X) C (n + 1) (cellBallMap (n + 1) e)) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        cellClass ℤ (id : X → X) C n (cellBallMap n (f i)) := by
  have h1 : ∀ i, ((cellBallMap (n + 1) e).comp (stdSimplex.toClosedBall (n + 1))).comp (stdFace i) =
      (cellBallMap n (f i)).comp (stdSimplex.toClosedBall n) := fun i => ContinuousMap.ext (h i)
  have h2 : ∀ i x, ((cellBallMap (n + 1) e).comp (stdSimplex.toClosedBall (n + 1))) (stdFace i x) ∈
      liftedSkeletonLT (id : X → X) C (n + 1) := fun i x =>
    Set.mem_of_eq_of_mem (h i x) (cellBallMap_mem_liftedSkeletonLT_succ n (f i) _)
  refine (cellularChainComplex_d_ofSimplex ℤ (id : X → X) C n _
    (fun x => cellBallMap_mem_liftedSkeletonLT_succ (n + 1) e _) h2 fun i => ?_).trans
    (Finset.sum_congr rfl fun i _ => by rw [h1]; rfl)
  refine isCycle_toRelativeChainComplex_ofSimplex_of_boundary ℤ _ n _ (h2 i) fun x hx => ?_
  rw [h1]
  exact cellBallMap_mem_liftedSkeletonLT n (f i) _
    ((stdSimplex.norm_toClosedBall_eq_one_iff n x).2 hx)

/-- The boundary of an edge: its end point minus its starting point. -/
theorem d_cellClass_one {e : cell C 1} {v w : cell C 0} (hv : map 1 e (fun _ => 1) = map 0 v ![])
    (hw : map 1 e (fun _ => -1) = map 0 w ![]) :
    ((cellularChainComplexB ℤ (id : X → X) C).d 1 0).hom
        (cellClass ℤ (id : X → X) C 1 (cellBallMap 1 e)) =
      cellClass ℤ (id : X → X) C 0 (cellBallMap 0 v) -
        cellClass ℤ (id : X → X) C 0 (cellBallMap 0 w) := by
  refine (d_cellClass_of_faces e ![v, w] fun i x => ?_).trans (by simp [sub_eq_add_neg])
  have h0 : (stdSimplex.toClosedBall 0 x : Fin 0 → ℝ) = ![] := Subsingleton.elim _ _
  rw [stdFace_zero_apply, h0]
  fin_cases i
  · exact (congrArg (map 1 e) stdSimplex.coe_toClosedBall_one_vertex_one).trans hv
  · exact (congrArg (map 1 e) stdSimplex.coe_toClosedBall_one_vertex_zero).trans hw

end Faces

/-- The boundary of a cell has no coefficient at an open cell that it does not meet. -/
theorem repr_d_cellClass_eq_zero [CWComplex (univ : Set X)] {n : ℕ}
    (b : Module.Basis (cell (univ : Set X) n) ℤ
      ((cellularChainComplexB ℤ (id : X → X) (univ : Set X)).X n))
    (hb : ∀ f, b f = cellClass ℤ (id : X → X) univ n (cellBallMap n f))
    {e : cell (univ : Set X) (n + 1)} {f : cell (univ : Set X) n}
    (h : Disjoint (cellFrontier (n + 1) e) (openCell n f)) :
    b.repr (((cellularChainComplexB ℤ (id : X → X) (univ : Set X)).d (n + 1) n).hom
      (cellClass ℤ (id : X → X) univ (n + 1) (cellBallMap (n + 1) e))) f = 0 := by
  let : MulAction Unit X :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hp : IsQuotientCoveringMap (id : X → X) Unit :=
    { toIsQuotientMap := .id
      continuous_const_smul := fun _ => continuous_id
      apply_eq_iff_mem_orbit := ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
      disjoint := fun _ => ⟨univ, Filter.univ_mem, fun _ _ => rfl⟩ }
  have := hp.toContinuousConstSMul
  obtain ⟨y, hy⟩ := exists_cellularDifferential_cellClass_eq_map ℤ (id : X → X) (univ : Set X) n
    (cellBallMap (n + 1) e) (cellBallMap_mem_liftedSkeletonLT_succ (n + 1) e)
    (cellBallMap_mem_liftedSkeletonLT (n + 1) e)
  rw [cellularChainComplex_dB]
  refine (congrArg (fun z => b.repr z f) hy).trans ?_
  have h1 := repr_map_eq_zero_of_disjoint ℤ hp
    (.mk hp.isCoveringMap (fun n i => cellBallMap n i) fun _ _ _ => rfl) n
    (b.reindex (Equiv.prodPUnit _).symm) (fun i _ => ?_) (empty_subset _)
    (mapsTo_id_image_liftedSkeletonLT id univ (cellBallMap_mem_liftedSkeletonLT (n + 1) e))
    (mapsTo_empty _ _) f () (fun v hv => ?_) y
  · exact (b.repr_reindex_apply _ _ (f, ())).symm.trans h1
  · rw [Module.Basis.reindex_apply]
    exact hb i
  · rintro ⟨x, hx, hxv⟩
    exact disjoint_left.1 h ⟨x, mem_sphere_zero_iff_norm.2 hx, hxv⟩
      ⟨v, mem_ball_zero_iff.2 hv, rfl⟩

end Published2.CellularIncidence
