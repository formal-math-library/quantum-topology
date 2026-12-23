/-
The transitions of a flat connection between regular cells.
-/
import Canon.Lemmas.Gauge.CellTorsion.Flags
import Canon.Lemmas.Gauge.CellTorsion.PotentialFrames
import Canon.Lemmas.Topology.RegularCells.Triangulation
import Mathlib.Analysis.Convex.Contractible

/-!
# Transitions between regular cells

A closed regular cell is simply connected, so a flat `SU(2)`-connection transports from the centre
of a cell below it to its centre in one way inside it.  The adjoint matrices of these transports
form a cocycle on the order of the cells, and some system of frames on the triangulation by flags
has them, read at the top cells of the flags, as transition matrices.

* `Topology.RegularCells.isSimplyConnected_image_closedBall`: closed cells are simply connected.
* `Gauge.IsTransport.exists_cellTransition`: the cocycle and the system of frames.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set Metric

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Topology.RegularCells

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C : Type*} (R : RegularCells X C)

/-- A closed cell is simply connected. -/
theorem isSimplyConnected_image_closedBall (c : C) :
    IsSimplyConnected (R.cell c '' closedBall 0 1) := by
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : Fin (R.dim c) → ℝ) 1)
  have := ((convex_closedBall (0 : Fin (R.dim c) → ℝ) 1).starConvex
    (mem_closedBall_self zero_le_one)).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let φ := ((continuousOn_iff_continuous_domRestrict.1 (R.continuousOn_cell c)).isClosedEmbedding
    (R.injOn_cell c).injective).isEmbedding.toHomeomorph
  have : ContractibleSpace (range ((closedBall (0 : Fin (R.dim c) → ℝ) 1).domRestrict
      (R.cell c))) := φ.symm.contractibleSpace
  rw [← range_domRestrict]
  exact inferInstanceAs (SimplyConnectedSpace _)

variable {R} [DecidableEq C]

/-- Along an edge of the triangulation between cells one below the other the points stay in the
closed upper cell. -/
theorem edgePath_mem_image_closedBall [Fintype C] [CompactSpace X] {n : ℕ} {e : C ≃ Fin n}
    {v w : Fin n} (hvw : {v, w} ∈ (R.triangulation e).complex.faces)
    (h : e.symm v = e.symm w ∨ R.Below (e.symm v) (e.symm w)) (t : unitInterval) :
    (R.triangulation e).edgePath hvw t ∈ R.cell (e.symm w) '' closedBall 0 1 := by
  set x := (R.triangulation e).edgePath hvw t
  have hy : (fun i : Fin n => R.bary x (e.symm i)) ∈
      AbstractSimplicialComplex.closedFace ({v, w} : Finset (Fin n)) := by
    have hxe : Subtype.val ((R.triangulation e).toHomeomorph.symm x) = _ :=
      congrArg Subtype.val ((R.triangulation e).toHomeomorph.symm_apply_apply _)
    rw [← R.coe_symm_triangulation e x, hxe]
    exact (R.triangulation e).linePath_vertex_mem_closedFace _ (Finset.mem_insert_self v _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)) t
  have hc : e (R.carrier x) ∈ ({v, w} : Finset (Fin n)) := by
    by_contra hn
    have := hy.2 _ hn
    simp only [Equiv.symm_apply_apply] at this
    exact (R.bary_nonneg_pos x).2.ne' this
  rcases Finset.mem_insert.1 hc with hv | hw
  · rw [← e.eq_symm_apply] at hv
    have hmem := hv ▸ R.mem_carrier x
    rcases h with heq | hlow
    · exact image_mono ball_subset_closedBall (heq ▸ hmem)
    · exact image_mono sphere_subset_closedBall (hlow hmem)
  · rw [Finset.mem_singleton, ← e.eq_symm_apply] at hw
    exact image_mono ball_subset_closedBall (hw ▸ R.mem_carrier x)

/-- The vertices of the triangulation are the centres of the cells. -/
theorem vertex_triangulation [Fintype C] [CompactSpace X] {n : ℕ} (e : C ≃ Fin n) (v : Fin n) :
    (R.triangulation e).vertex v = R.cell (e.symm v) 0 := by
  refine ((R.triangulation e).toHomeomorph.symm_apply_eq.1 (Subtype.ext ?_)).symm
  refine Eq.trans ?_ (AbstractSimplicialComplex.coe_vertex _ v).symm
  rw [R.coe_symm_triangulation, R.bary_centre]
  funext i
  simp [Pi.single_apply, e.symm.injective.eq_iff]

end Topology.RegularCells

namespace Gauge

open IsReidemeisterTorsion Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)}
  {C : Type} [Fintype C] [DecidableEq C]

/-- **The cocycle of a flat connection on regular cells.**  The adjoint matrices `u a c` of the
inverse transports from the centre of `a` to that of `c` inside the closed cell `c` form a
cocycle, and are the transition matrices of a system of frames on the triangulation by flags,
read at the top cells of the flags. -/
theorem IsTransport.exists_cellTransition (hA : A.IsFlat) (hτ : IsTransport A τ)
    (hB : IsInvariantInnerProduct (specialUnitaryGroup (Fin 2) ℂ) B) (R : RegularCells M C)
    {n : ℕ} (e : C ≃ Fin n) (he : ∀ a c, R.dim a < R.dim c → e a < e c) :
    ∃ (fr : Finset (Fin (R.triangulation e).numVertices) → Fin 3 → M → Matrix (Fin 2) (Fin 2) ℂ)
      (g : Finset (Fin (R.triangulation e).numVertices) →
        Finset (Fin (R.triangulation e).numVertices) → Matrix (Fin 3) (Fin 3) ℝ)
      (u : C → C → Matrix (Fin 3) (Fin 3) ℝ),
      IsFrameSystem A B (R.triangulation e) fr g ∧ (∀ a, u a a = 1) ∧
      (∀ a c, (u a c)ᵀ * u a c = 1) ∧
      (∀ a b c, R.Below a b → R.Below b c → u b c * u a b = u a c) ∧
      (∀ a c, a = c ∨ R.Below a c → ∀ p : Path (R.cell a 0) (R.cell c 0),
        (∀ t, p t ∈ R.cell c '' closedBall 0 1) →
          u a c = adjointMatrix ((τ.toFun p)⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) ∧
      ∀ s ∈ faces (R.triangulation e), ∀ s' ∈ faces (R.triangulation e), s ⊆ s' →
        ∀ (hs : s.Nonempty) (hs' : s'.Nonempty),
          g s s' = u (e.symm (s.max' hs)) (e.symm (s'.max' hs')) := by
  classical
  have hpot : ∀ c, ∃ w : M → specialUnitaryGroup (Fin 2) ℂ,
      τ.IsPotentialOn (R.cell c '' closedBall 0 1) w ∧ w (R.cell c 0) = 1 := fun c => by
    have : SimplyConnectedSpace (R.cell c '' closedBall 0 1) :=
      R.isSimplyConnected_image_closedBall c
    obtain ⟨f, hf⟩ := τ.exists_isPotentialOn (R.cell c '' closedBall 0 1)
    exact ⟨_, hf.const_mul (f (R.cell c 0))⁻¹, inv_mul_cancel _⟩
  choose w hw hw1 using hpot
  let u : C → C → Matrix (Fin 3) (Fin 3) ℝ := fun a c =>
    adjointMatrix (w c (R.cell a 0) : Matrix (Fin 2) (Fin 2) ℂ)
  have hone : ∀ a, u a a = 1 := fun a => by simp [u, hw1, adjointMatrix_one]
  have horth : ∀ a c, (u a c)ᵀ * u a c = 1 := fun a c =>
    mul_eq_one_comm.1 (adjointMatrix_mul_transpose _)
  have hcoc : ∀ a b c, R.Below a b → R.Below b c → u b c * u a b = u a c := by
    intro a b c hab hbc
    obtain ⟨k, hk⟩ := (hw b).exists_const_mul ((hw c).mono
      (hbc.image_closedBall_subset.trans (image_mono sphere_subset_closedBall)))
      (R.isSimplyConnected_image_closedBall b).isPathConnected
    have hb := hk _ ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    rw [hw1, mul_one] at hb
    have ha := hk _ (image_mono sphere_subset_closedBall (hab ⟨0, mem_ball_self one_pos, rfl⟩))
    simp only [u]
    rw [ha, hb, adjointMatrix_mul]
  have hpath : ∀ a c, a = c ∨ R.Below a c → ∀ p : Path (R.cell a 0) (R.cell c 0),
      (∀ t, p t ∈ R.cell c '' closedBall 0 1) →
        u a c = adjointMatrix ((τ.toFun p)⁻¹ : specialUnitaryGroup (Fin 2) ℂ) := by
    intro a c _ p hp
    rw [hw c p hp, hw1, mul_one, inv_inv]
  rcases isEmpty_or_nonempty (Fin (R.triangulation e).numVertices) with hn | hn
  · have hno : ∀ s, s ∉ faces (R.triangulation e) := fun s hs =>
      isEmptyElim ((R.triangulation e).nonempty_of_mem s (mem_faces.1 hs)).choose
    exact ⟨0, 0, u, ⟨fun s hs => absurd hs (hno s), fun s hs => absurd hs (hno s)⟩, hone, horth,
      hcoc, hpath, fun s hs => absurd hs (hno s)⟩
  let top : Finset (Fin (R.triangulation e).numVertices) → Fin (R.triangulation e).numVertices :=
    fun s => if hs : s.Nonempty then s.max' hs else hn.some
  have htop : ∀ s ∈ faces (R.triangulation e), top s ∈ s := fun s hs => by
    simp only [top, dif_pos ((R.triangulation e).nonempty_of_mem s (mem_faces.1 hs))]
    exact Finset.max'_mem _ _
  obtain ⟨fr, g, hFS, hg⟩ := hτ.exists_isFrameSystem_edgePath hA hB (R.triangulation e) top htop
  refine ⟨fr, g, u, hFS, hone, horth, hcoc, hpath, fun s hs s' hs' hss hne hne' => ?_⟩
  have hf : {top s, top s'} ∈ (R.triangulation e).complex.faces :=
    (R.triangulation e).down_closed s' (mem_faces.1 hs') _ (Finset.insert_subset
      (hss (htop s hs)) (Finset.singleton_subset_iff.2 (htop s' hs'))) (Finset.insert_nonempty _ _)
  have hcmp : e.symm (s.max' hne) = e.symm (s'.max' hne') ∨
      R.Below (e.symm (s.max' hne)) (e.symm (s'.max' hne')) :=
    or_iff_not_imp_left.2 fun hne'' => below_max' he ((mem_faces_triangulation R e s').1 hs') hne'
      (hss (Finset.max'_mem s hne)) fun h => hne'' (congrArg e.symm h)
  rw [← show top s = s.max' hne from dif_pos hne,
    ← show top s' = s'.max' hne' from dif_pos hne'] at hcmp ⊢
  rw [hg s s' hf, hpath _ _ hcmp (((R.triangulation e).edgePath hf).cast
      (R.vertex_triangulation e _).symm
    (R.vertex_triangulation e _).symm) fun t =>
      R.edgePath_mem_image_closedBall hf hcmp t, PathTransport.map_cast]

end Gauge
