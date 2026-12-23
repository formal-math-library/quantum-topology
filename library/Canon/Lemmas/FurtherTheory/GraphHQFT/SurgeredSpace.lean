/-
G-graphs in manifolds presented by surgery.
-/
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.Lemmas.Clasper.TubeSurgery

/-!
# `G`-graphs in manifolds presented by surgery

The result of surgery on a link in the 3-sphere is connected and has no boundary.  So a `G`-graph in
it has at most one base point.  This point can be moved along a path with trivial image.

## Main results

* `FurtherTheory.GraphHQFT.boundary_eq_empty_of_isSurgeryMap`: surgery gives no boundary.
* `FurtherTheory.GraphHQFT.preconnectedSpace_of_isSurgeryMap`: surgery gives a connected manifold.
* `FurtherTheory.GraphHQFT.GGraph.eq_of_boundary_eq_empty`: there is at most one base point.
* `FurtherTheory.GraphHQFT.homotopic_of_line`: a track and a line give a path with trivial image.
-/

open Set
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

section Surgery

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
  {oY : Manifold.Orientation (𝓡 3) Y} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {oM : Manifold.Orientation I' M}
  {g : Y → M}

/-- The result of surgery on a link has no boundary. -/
theorem boundary_eq_empty_of_isSurgeryMap (h : Manifold3.IsSurgeryMap oY T p q oM g) :
    I'.boundary M = ∅ := by
  obtain ⟨-, -, h, r, s, -, hg, ⟨oU, -, hgo⟩, hh, hho, hcov, -⟩ := h
  refine eq_empty_of_forall_notMem fun w hw => ?_
  rw [← ModelWithCorners.compl_interior] at hw
  refine hw ?_
  rcases hcov.ge (mem_univ w) with ⟨y, rfl⟩ | hw
  · obtain ⟨A, hA, -⟩ := hgo y
    exact MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv (f := fun y : L.complement => g y)
      (hg.mdifferentiable (by simp) y)
      (fun v => ⟨A.symm v, (hA _).symm.trans (A.apply_symm_apply v)⟩)
      BoundarylessManifold.isInteriorPoint
  · obtain ⟨i, y, rfl⟩ := mem_iUnion.1 hw
    obtain ⟨A, hA, -⟩ := hho i y
    exact MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
      ((hh i).mdifferentiable (by simp) y)
      (fun v => ⟨A.symm v, (hA _).symm.trans (A.apply_symm_apply v)⟩)
      BoundarylessManifold.isInteriorPoint

end Surgery

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A manifold presented by surgery on a link in the 3-sphere is connected. -/
theorem preconnectedSpace_of_isSurgeryMap {W : HQFT.Cobordism.{0} 2} {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L.toSphere}
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → W.W}
    (h : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 W.orientation.toOrientation
      g) : PreconnectedSpace W.W := by
  have : PreconnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) _ _)
  obtain ⟨-, -, h, r, s, hg, -, -, hh, -, hcov, -, hglue, -⟩ := h
  have : PreconnectedSpace L.toSphere.complement := isPreconnected_iff_preconnectedSpace.1
    ((Clasper.preconnectedSpace_iff_isPreconnected_complement T).1 inferInstance)
  refine Clasper.preconnectedSpace_of_cover hcov (isPreconnected_range hg.continuous)
    (fun i => isPreconnected_range (hh i).continuous) fun i => ⟨_, mem_range_self (0, 1), ?_⟩
  refine ⟨⟨_, T.mem_complement i 0 one_ne_zero⟩, ?_⟩
  simpa using hglue i ⟨_, T.mem_complement i 0 one_ne_zero⟩ 0 0 0 (by simp)

/-- A graph in a closed connected manifold has at most one base point, and none if it is empty. -/
theorem GGraph.eq_of_boundary_eq_empty {P : GGraph X x}
    (hb : (𝓡∂ (2 + 1)).boundary P.space.W = ∅) [PreconnectedSpace P.space.W] (p : P.Point) :
    P.graph.support.Nonempty ∧ ∀ q : P.Point, q = p := by
  have hb' : boundaryPoints P.space = ∅ := eq_empty_of_forall_notMem fun w hw => by
    refine (hb ▸ P.space.range_union.subset ?_ : w ∈ (∅ : Set P.space.W))
    rcases hw with ⟨m, -, rfl⟩ | ⟨m, -, rfl⟩
    exacts [.inl (mem_range_self m), .inr (mem_range_self m)]
  have hp (p : P.Point) : (p : P.space.W) ∈ P.points :=
    p.2.resolve_left fun h => notMem_empty _ (hb'.subset h)
  have hc (a b : P.space.W) : a ∈ connectedComponent b :=
    PreconnectedSpace.connectedComponent_eq_univ b ▸ mem_univ a
  obtain ⟨-, -, w, -, hw⟩ := P.point_mem p (hp p)
  refine ⟨⟨w, hw⟩, fun q => Subtype.ext (Subtype.ext ?_)⟩
  exact (P.existsUnique_point w hw (hb ▸ disjoint_empty _)).unique ⟨hp q, hc _ _⟩ ⟨hp p, hc _ _⟩

/-- If a track `γ` has the image of a line `w` from the point `q`, up to a homotopy of maps, then
the track and the line back join the base point to `q` along a path with trivial image. -/
theorem homotopic_of_line {Y : Type*} [TopologicalSpace Y] {F V : C(Y, X)} (H : F.Homotopy V)
    {p q c : Y} (γ : Path p c) (w : Path q c) (hp : F p = x) (hq : V q = x) {l : Path x (V c)}
    (hl : ((w.map V.continuous).cast hq.symm rfl).Homotopic l)
    (he : ((Path.Homotopic.Quotient.mk γ).map F).cast hp.symm rfl =
      .mk (l.trans (H.evalAt c).symm)) :
    (((γ.trans w.symm).map F.continuous).trans (H.evalAt q)).Homotopic
      ((Path.refl x).cast hp hq) := by
  subst hp
  have hn := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H w)
  have hl := Path.Homotopic.Quotient.eq.2 hl
  have aux : ∀ {a b : X} (h : b = a) (r : Path.Homotopic.Quotient b (V c)),
      (r.cast h.symm rfl).trans r.symm = (Path.Homotopic.Quotient.refl a).cast rfl h := by
    rintro a _ rfl r
    simp
  have aux' : ∀ {a b c d e : X} {g : Path.Homotopic.Quotient a b} {u : Path.Homotopic.Quotient c b}
      {h : Path.Homotopic.Quotient b d} {k : Path.Homotopic.Quotient c e}
      {v : Path.Homotopic.Quotient e d} {l : Path.Homotopic.Quotient a d},
      u.trans h = k.trans v → g = l.trans h.symm → (g.trans u.symm).trans k = l.trans v.symm := by
    rintro a b c d e _ u h k v l hk rfl
    have hk' : k = (u.trans h).trans v.symm := by
      rw [hk, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]
    rw [hk', Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc l,
      Path.Homotopic.Quotient.trans_assoc u, ← Path.Homotopic.Quotient.trans_assoc u.symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.trans_assoc h.symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at he
  refine Path.Homotopic.Quotient.eq.1 ?_
  have hm : Path.Homotopic.Quotient.mk ((γ.trans w.symm).map F.continuous) =
      ((Path.Homotopic.Quotient.mk γ).map F).trans ((Path.Homotopic.Quotient.mk w).map F).symm := by
    rw [Path.map_trans]
    rfl
  have h := aux' (u := .mk _) (h := .mk _) (k := .mk _) (v := .mk _) (l := .mk _) hn he
  refine Eq.trans (congrArg (fun r => Path.Homotopic.Quotient.trans r (.mk (H.evalAt q))) hm)
    (h.trans ?_)
  rw [← hl]
  exact aux hq _

end FurtherTheory.GraphHQFT
