/-
The corners at the special points, and the rotation of the framing along them.
-/
import Canon.Cluster.MTriangulationQuiver
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.CornerSystems
import Canon.Lemmas.Surface.CornerCycle

/-!
# The corners at special points

A marked point lies on the boundary exactly when a boundary interval ends there.  Then the chain of
glued corners from any of its corners stops at a boundary interval that starts there, and the
rotation of the special points is the framing that carries the flag at the far end of this interval
back along the chain.

## Main statements

* `GarsideBaxter.DonaldsonThomas.cornerPoint_mem_boundary`: the ends of a boundary interval.
* `GarsideBaxter.DonaldsonThomas.surjective_innerVertex_val_of_boundary_eq_empty`: without
  boundary every vertex is inner.
* `GarsideBaxter.DonaldsonThomas.exists_boundaryEdge_end`,
  `GarsideBaxter.DonaldsonThomas.exists_boundaryEdge_start`,
  `GarsideBaxter.DonaldsonThomas.wellFounded_boundaryStep`: the chains at a special point.
* `GarsideBaxter.DonaldsonThomas.exists_isRotationImage`: every system has a rotation image.
-/

open Surface Filter Topology FockGoncharov
open scoped MatrixGroups Manifold

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  {F E : Type*} {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- A boundary edge has one side. -/
theorem isBoundaryEdge_side_iff {f : F} {k : Fin 3} :
    T.IsBoundaryEdge (T.side f k) ↔ ¬ ∃ q', T.IsMate (f, k) q' := by
  refine ⟨fun ⟨q, _, hq⟩ ⟨q', hne, hs⟩ => hne ((hq (f, k) rfl).trans (hq q' hs.symm).symm),
    fun h => ⟨(f, k), rfl, fun q hq => ?_⟩⟩
  by_contra hne
  exact h ⟨q, fun e => hne e.symm, hq.symm⟩

variable [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- **Both ends of a boundary interval are special points.** -/
theorem cornerPoint_mem_boundary {f : F} {k : Fin 3} (hb : T.IsBoundaryEdge (T.side f k)) :
    (cornerPoint T (f, k) : M) ∈ TopManifold.boundary 2 M ∧
      (cornerPoint T (f, k + 1) : M) ∈ TopManifold.boundary 2 M := by
  have hb' : ∀ q : F × Fin 3, T.side q.1 q.2 = T.side f k → q = (f, k) := fun q hq => by
    obtain ⟨p, -, hp⟩ := hb
    exact (hp q hq).trans (hp (f, k) rfl).symm
  refine ⟨mem_boundary_of_cornerTendsto (tendsto_cornerPoint T f k)
    fun g l h => hb' (g, l) h, ?_⟩
  have : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  have hj := isOpenEmbedding_toHomeomorph T
  have ht := IdealRealization.one_div_add_one_div_two_mem
  let a : ℕ → idealTriangle := fun n =>
    ⟨sideAt k (1 - 1 / ((n : ℝ) + 1) / 2),
      sideAt_mem k (by linarith [(ht n).2]) (by linarith [(ht n).1])⟩
  rw [TopManifold.boundary_eq_modelBoundary]
  refine IsClosed.mem_of_tendsto isClosed_boundary
    (IdealRealization.tendsto_sideAt_cornerLimit P.finite_toSet hj (range_toHomeomorph T) f
      (k + 1) a fun n => sideAt_add_one k _) (Eventually.of_forall fun n => ?_)
  exact (IdealRealization.apply_mem_boundary_iff hj _).2
    ((IdealRealization.mk_mem_boundary_iff f (a n)).2 ⟨k, sideAt_add_two k _, hb'⟩)

/-- **Without boundary every vertex is inner**: there are no boundary intervals. -/
theorem surjective_innerVertex_val_of_boundary_eq_empty (hb : TopManifold.boundary 2 M = ∅) :
    Function.Surjective fun v : Cluster.InnerVertex T.side m => v.1 := fun j => by
  refine ⟨⟨j, fun a _ k _ => ?_⟩, rfl⟩
  obtain ⟨q', hne, hs⟩ := not_not.1 fun h : ¬ ∃ q', T.IsMate (a.1, k) q' =>
    Set.notMem_empty _ (hb ▸ (cornerPoint_mem_boundary (isBoundaryEdge_side_iff.2 h)).1)
  exact ⟨q', fun h => hne h.symm, hs.symm⟩

/-- **A special point is an end of a boundary interval.** -/
theorem exists_boundaryEdge_end {p : P} (hp : (p : M) ∈ TopManifold.boundary 2 M) :
    ∃ f k, T.IsBoundaryEdge (T.side f k) ∧
      (cornerPoint T (f, k) = p ∨ cornerPoint T (f, k + 1) = p) := by
  have : Fact (SideLeTwo T.side) := ⟨T.sideLeTwo⟩
  obtain ⟨W, hW, hWz⟩ := mem_comap.1 (eventually_exists_corner T p
    (s := fun _ i => {x | 1 / 2 < (x : Fin 3 → ℝ) i}) fun f i => preimage_mem_comap
      ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds (by norm_num)))
  obtain ⟨y, ⟨hyW, hyP⟩, hyp, hy⟩ := exists_mem_ne_and_mem_boundary_iff (p : M)
    (inter_mem hW ((P.finite_toSet.subset
      (Set.sdiff_subset (t := {(p : M)}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  obtain ⟨f, i, x, hx, hxy, hi⟩ := hWz (show (⟨y, fun h => hyP ⟨h, hyp⟩⟩ : ↥((P : Set M)ᶜ)) ∈
    Subtype.val ⁻¹' W from hyW)
  rw [← TopManifold.boundary_eq_modelBoundary] at hy
  have hyb : (T.faceMap f x : M) ∈ (𝓡∂ 2).boundary M := by
    rw [hxy, ← TopManifold.boundary_eq_modelBoundary]
    exact hy.2 hp
  obtain ⟨k, hk, hkb⟩ := (IdealRealization.mk_mem_boundary_iff f x).1
    ((IdealRealization.apply_mem_boundary_iff (isOpenEmbedding_toHomeomorph T) _).1 hyb)
  refine ⟨f, k, ⟨(f, k), rfl, fun q hq => hkb q hq⟩, ?_⟩
  rw [eq_comm, eq_comm (b := p)]
  rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
  · exact .inl (eq_cornerPoint hi)
  · exact .inr (eq_cornerPoint hi)
  · have h2 : 1 / 2 < (x : Fin 3 → ℝ) (k + 2) := hx
    rw [hk] at h2
    norm_num at h2

variable (T) in
/-- The step from a corner at a special point to the next one. -/
def BoundaryStep (q' q : F × Fin 3) : Prop :=
  CornerGlued T.side q q' ∧ (cornerPoint T q : M) ∈ TopManifold.boundary 2 M

/-- **The chains of corners at special points stop.** -/
theorem wellFounded_boundaryStep : WellFounded (BoundaryStep T) := by
  have := T.finite_faces
  have hirr : Std.Irrefl (Relation.TransGen (BoundaryStep T)) := by
    refine ⟨fun q hc => ?_⟩
    have hq : (cornerPoint T q : M) ∈ TopManifold.boundary 2 M :=
      (Relation.TransGen.tail'_iff.1 hc).choose_spec.2.2
    obtain ⟨f, k, hb, hend⟩ := exists_boundaryEdge_end (T := T) hq
    refine T.not_transGen_cornerGlued_self ⟨f, k, hb, hend.imp (fun h => ?_) fun h => ?_⟩
      (Relation.TransGen.mono (fun a b h => h.1) _ _ hc)
    all_goals
      have e : CornerTendsto T f _ (cornerPoint T q : M) := h ▸ tendsto_cornerPoint T f _
      exact vertex_eq_of_cornerTendsto e (tendsto_cornerPoint T q.1 q.2)
  exact Subrelation.wf Relation.TransGen.single
    (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen (BoundaryStep T)))

/-- **A boundary interval starts at every special point**, at the end of the chain from any of its
corners. -/
theorem exists_boundaryEdge_start {p : P} (hp : (p : M) ∈ TopManifold.boundary 2 M) :
    ∃ f k, T.IsBoundaryEdge (T.side f k) ∧ cornerPoint T (f, k) = p := by
  obtain ⟨f, k, h⟩ := exists_cornerTendsto_eq T p.2
  suffices H : ∀ q, cornerPoint T q = p →
      ∃ f k, T.IsBoundaryEdge (T.side f k) ∧ cornerPoint T (f, k) = p from
    H (f, k) (eq_cornerPoint (p := p) h).symm
  intro q
  induction q using wellFounded_boundaryStep.induction (r := BoundaryStep T) with
  | h q ih =>
    obtain ⟨f, k⟩ := q
    intro hq
    by_cases hm : ∃ q', T.IsMate (f, k) q'
    · obtain ⟨⟨g, l⟩, hm⟩ := hm
      exact ih (g, l + 1) ⟨⟨by simpa [add_assoc] using hm.1, by simpa [add_assoc] using hm.2⟩,
        hq ▸ hp⟩ ((cornerPoint_eq_of_isMate hm).1.symm.trans hq)
    · exact ⟨f, k, isBoundaryEdge_side_iff.2 hm, hq⟩

variable {L L₁ L₂ : FramedLocalSystem K m P}

/-- **Every system has a rotation image.** -/
theorem exists_isRotationImage (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (L : FramedLocalSystem K m P) : ∃ L', IsRotationImage T L L' := by
  classical
  choose G hG using fun f i => exists_isCornerFlag T L f i triangleCentre
  have hstep : ∀ {q q' : F × Fin 3}, T.IsMate q q' →
      (cornerPoint T q : M) ∈ TopManifold.boundary 2 M → BoundaryStep T (q'.1, q'.2 + 1) q :=
    fun {q q'} h hp => ⟨⟨by simpa [add_assoc] using h.1, by simpa [add_assoc] using h.2⟩, hp⟩
  let G' : F × Fin 3 → Flag K m := wellFounded_boundaryStep.fix fun q rec =>
    if hp : (cornerPoint T q : M) ∈ TopManifold.boundary 2 M then
      if h : ∃ q', T.IsMate q q' then
        centreCrossing T L h.choose q •
          rec (h.choose.1, h.choose.2 + 1) (hstep h.choose_spec hp)
      else G q.1 (q.2 + 1)
    else G q.1 q.2
  have hG' : ∀ q, G' q = if (cornerPoint T q : M) ∈ TopManifold.boundary 2 M then
      if h : ∃ q', T.IsMate q q' then
        centreCrossing T L h.choose q • G' (h.choose.1, h.choose.2 + 1)
      else G q.1 (q.2 + 1) else G q.1 q.2 := fun q => by
    refine (wellFounded_boundaryStep.fix_eq _ q).trans ?_
    split_ifs <;> rfl
  obtain ⟨L', hls, hL'⟩ := exists_system_with_flags (T := T) L (G := fun f i => G' (f, i))
    fun f g k l hq => by
      have hpt := (cornerPoint_eq_of_isMate hq).1
      have hex : ∃ q', T.IsMate (f, k) q' := ⟨_, hq⟩
      rw [hG' (f, k)]
      by_cases hp : (cornerPoint T (f, k) : M) ∈ TopManifold.boundary 2 M
      · rw [if_pos hp, dif_pos hex, ← hq.unique hex.choose_spec,
          centreCrossing_inv (f, k) (g, l), smul_inv_smul]
      · rw [if_neg hp, hG' (g, l + 1), if_neg (hpt ▸ hp)]
        exact centreCrossing_smul hG hq
  refine ⟨L', (isRotationImage_iff hG hL').2 ⟨hls, fun f i hp => ?_, fun f k hb => ?_⟩⟩
  · rw [hG', if_neg hp]
  · rw [hG', if_pos (cornerPoint_mem_boundary hb).1, dif_neg (isBoundaryEdge_side_iff.1 hb)]

end GarsideBaxter.DonaldsonThomas
