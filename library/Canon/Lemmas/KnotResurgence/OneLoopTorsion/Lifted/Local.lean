/-
The local structure of the charts of the universal covering of a space glued from tetrahedra.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.FlagLabels
import Canon.Lemmas.KnotResurgence.PointStar
import Canon.Lemmas.SpineCalculus.TruncatedSpace
import Mathlib.Topology.Subpath

/-!
# The local structure of lifted charts

A space glued from tetrahedra is locally simply connected and Hausdorff.  So near a point a sorted
chart is the continuation of a sorted chart over the point, and whatever respects the gluings of the
lifted tetrahedra is constant along paths.  Hence the loops through the faces generate the
fundamental group, and the faces connect the tetrahedra.

* `TuraevViro.GluedTetrahedra.exists_nhds_chartLabel_trans`: the charts near a point.
* `TuraevViro.GluedTetrahedra.hasLocalCharts`: the charts are local.
* `TuraevViro.GluedTetrahedra.closure_range_crossingLoop`: generation by the loops through faces.
* `TuraevViro.GluedTetrahedra.eqvGen_face`: the faces connect the tetrahedra.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {x₀ : M}
  (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))

/-- **Near a point the sorted charts continue those over the point.** -/
theorem exists_nhds_chartLabel_trans (y₀ : M) :
    ∃ W, IsOpen W ∧ y₀ ∈ W ∧ ∀ {y : M} (q : Path y₀ y), (∀ s, q s ∈ W) →
      ∀ (t : T.Tet) (p : truncatedTetrahedron (T.ideal t)) (h : T.tetMap t p = y)
        (π : Equiv.Perm (Fin 4)), IsSorted π p.1 →
        ∃ (p₀ : truncatedTetrahedron (T.ideal t)) (h₀ : T.tetMap t p₀ = y₀),
          IsSorted π p₀.1 ∧ ∀ c : Path.Homotopic.Quotient x₀ y₀,
            T.chartLabel γ (c.trans (Path.Homotopic.Quotient.mk q)) t p h =
              T.chartLabel γ c t p₀ h₀ := by
  classical
  have := SpineCalculus.t2Space T
  obtain ⟨V, hV, hyV, hhom⟩ := T.exists_nhds_homotopic y₀
  -- the points joined to the point by a short segment
  let K : ∀ i : T.Tet × Equiv.Perm (Fin 4), Set (truncatedTetrahedron (T.ideal i.1)) :=
    fun i => {p | IsSorted i.2 p.1}
  let N : ∀ i : T.Tet × Equiv.Perm (Fin 4), Set (truncatedTetrahedron (T.ideal i.1)) := fun i =>
    {p | ∃ p₀, T.tetMap i.1 p₀ = y₀ ∧ p₀ ∈ K i ∧ ∀ s,
      T.tetMap i.1 (TriangulationB.segmentPath (convex_truncatedTetrahedron _) p₀ p s) ∈ V}
  have hN : ∀ i, ∀ p₀ ∈ K i, T.tetMap i.1 p₀ = y₀ → N i ∈ 𝓝 p₀ := by
    intro i p₀ hp₀ h₀
    obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 (hV.preimage (T.tetMap i.1).continuous)
    have hmem : (p₀ : Fin 4 → ℝ) ∈ O := by
      have : p₀ ∈ Subtype.val ⁻¹' O := by
        rw [hOV, Set.mem_preimage, h₀]
        exact hyV
      exact this
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hmem
    refine Filter.mem_of_superset ((continuous_subtype_val.tendsto p₀).eventually
      (Metric.ball_mem_nhds _ hr)) fun p hp => ⟨p₀, h₀, hp₀, fun s => ?_⟩
    show TriangulationB.segmentPath _ p₀ p s ∈ T.tetMap i.1 ⁻¹' V
    rw [← hOV]
    refine hball ((convex_ball (p₀ : Fin 4 → ℝ) r).segment_subset (Metric.mem_ball_self hr) hp ?_)
    exact segment_eq_image_lineMap ℝ (p₀ : Fin 4 → ℝ) p ▸ ⟨s, s.2, rfl⟩
  have hclosed : ∀ i, IsClosed (T.tetMap i.1 '' (K i \ interior (N i))) := by
    intro i
    have hK : IsClosed (K i) := by
      simp only [K, IsSorted, Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_le
        ((continuous_apply _).comp continuous_subtype_val)
        ((continuous_apply _).comp continuous_subtype_val)
    have hcpt : CompactSpace (truncatedTetrahedron (T.ideal i.1)) := by
      refine isCompact_iff_compactSpace.1 ((isCompact_stdSimplex ℝ (Fin 4)).of_isClosed_subset ?_
        fun x hx => hx.1)
      simp only [truncatedTetrahedron, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_stdSimplex ℝ (Fin 4)).inter (isClosed_iInter fun a =>
        isClosed_iInter fun _ => isClosed_le (continuous_apply a) continuous_const)
    exact ((hK.sdiff isOpen_interior).isCompact.image (T.tetMap i.1).continuous).isClosed
  refine ⟨V ∩ ⋂ i, (T.tetMap i.1 '' (K i \ interior (N i)))ᶜ,
    hV.inter (isOpen_iInter_of_finite fun i => (hclosed i).isOpen_compl), ⟨hyV, ?_⟩, ?_⟩
  · refine mem_iInter.2 fun i => ?_
    rintro ⟨p₀, ⟨hK, hn⟩, h₀⟩
    exact hn (mem_interior_iff_mem_nhds.2 (hN i p₀ hK h₀))
  intro y q hq t p h π hπ
  subst h
  have h1 := (hq 1).2
  rw [q.target] at h1
  have hp : p ∈ N (t, π) := interior_subset (by_contra fun hn =>
    mem_iInter.1 h1 (t, π) ⟨p, ⟨hπ, hn⟩, rfl⟩)
  obtain ⟨p₀, h₀, hp₀, hseg⟩ := hp
  subst h₀
  refine ⟨p₀, rfl, hp₀, fun c => ?_⟩
  have hqσ : Path.Homotopic.Quotient.mk q = Path.Homotopic.Quotient.mk
      ((TriangulationB.segmentPath (convex_truncatedTetrahedron _) p₀ p).map
        (T.tetMap t).continuous) :=
    Path.Homotopic.Quotient.eq.2 (hhom _ _ (fun s => (hq s).1) hseg)
  simp only [chartLabel, Path.Homotopic.Quotient.cast_rfl_rfl,
    Path.Homotopic.Quotient.trans_assoc, hqσ]
  rw [← Path.Homotopic.Quotient.trans_assoc _ (T.centreClass t p)]
  refine congrArg (fun a => FundamentalGroup.fromPath (c.trans
    (Path.Homotopic.Quotient.trans a (γ t).symm))) ?_
  show Path.Homotopic.Quotient.mk
    (((TriangulationB.segmentPath _ p₀ p).map (T.tetMap t).continuous).trans
      ((TriangulationB.segmentPath _ p (T.centrePoint t)).map (T.tetMap t).continuous)) = _
  rw [← Path.map_trans]
  exact Path.Homotopic.Quotient.eq.2 (T.homotopic_map_tetMap t _ _)

/-- **The charts of a space glued from tetrahedra are local.** -/
theorem hasLocalCharts : T.HasLocalCharts γ := fun y₀ => by
  obtain ⟨W, hW, hy₀, hWq⟩ := exists_nhds_chartLabel_trans γ y₀
  exact ⟨W, hW.mem_nhds hy₀, fun y q hq t p π hπ hp => hWq q hq t p hp π hπ⟩

/-- **What respects the gluings of the lifted tetrahedra is constant along paths.** -/
theorem eq_of_path {α : Type*} (F : T.Tet → FundamentalGroup M x₀ → α)
    (hF : ∀ f g, F (T.side (f, true)).1 (T.crossingLoop γ f * g) = F (T.side (f, false)).1 g)
    {y y' : M} (c : Path.Homotopic.Quotient x₀ y) (q : Path y y') {t t' : T.Tet}
    (p : truncatedTetrahedron (T.ideal t)) (p' : truncatedTetrahedron (T.ideal t'))
    (h : T.tetMap t p = y) (h' : T.tetMap t' p' = y') :
    F t (T.chartLabel γ c t p h) =
      F t' (T.chartLabel γ (c.trans (Path.Homotopic.Quotient.mk q)) t' p' h') := by
  have hinv : ∀ {y : M} (c : Path.Homotopic.Quotient x₀ y) {t t' : T.Tet}
      (p : truncatedTetrahedron (T.ideal t)) (p' : truncatedTetrahedron (T.ideal t'))
      (h : T.tetMap t p = y) (h' : T.tetMap t' p' = y),
      F t (T.chartLabel γ c t p h) = F t' (T.chartLabel γ c t' p' h') := fun c _ _ p p' h h' =>
    T.eq_of_tetMap_eq γ (fun t _ g => F t g) (fun f _ _ _ _ g => hF f g) c p p' h h'
  choose t₁ p₁ h₁ using T.exists_tetMap
  let val : ∀ {y : M}, Path.Homotopic.Quotient x₀ y → α := fun {y} c =>
    F (t₁ y) (T.chartLabel γ c (t₁ y) (p₁ y) (h₁ y))
  have hlocal : ∀ y₀ : M, ∃ W, IsOpen W ∧ y₀ ∈ W ∧ ∀ {y : M} (r : Path y₀ y), (∀ s, r s ∈ W) →
      ∀ c : Path.Homotopic.Quotient x₀ y₀,
        val (c.trans (Path.Homotopic.Quotient.mk r)) = val c := by
    intro y₀
    obtain ⟨W, hW, hy₀, hWr⟩ := exists_nhds_chartLabel_trans γ y₀
    refine ⟨W, hW, hy₀, fun {y} r hr c => ?_⟩
    obtain ⟨π, hπ⟩ := exists_isSorted (p₁ y).1
    obtain ⟨p₀, h₀, -, hl⟩ := hWr r hr _ _ (h₁ y) π hπ
    show F _ _ = _
    rw [hl c]
    exact hinv c p₀ (p₁ y₀) h₀ (h₁ y₀)
  let W : I → α := fun s =>
    val ((c.cast rfl q.source).trans (Path.Homotopic.Quotient.mk (q.subpath 0 s)))
  have hconst : IsLocallyConstant W := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun s₀ => ?_
    obtain ⟨V, hV, hyV, hVr⟩ := hlocal (q s₀)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hV.preimage q.continuous) s₀ hyV
    refine ⟨Metric.ball s₀ ε, Metric.isOpen_ball, Metric.mem_ball_self hε, fun s hs => ?_⟩
    have hsub : ∀ u, q.subpath s₀ s u ∈ V := fun u => by
      obtain ⟨v, hv, hvu⟩ : q.subpath s₀ s u ∈ q '' uIcc s₀ s :=
        q.range_subpath s₀ s ▸ mem_range_self u
      rw [← hvu]
      refine hball ?_
      rw [Metric.mem_ball] at hs ⊢
      refine lt_of_le_of_lt ?_ hs
      have hv' : (v : ℝ) ∈ uIcc (s₀ : ℝ) s := by
        rcases le_total s₀ s with h | h
        · rw [uIcc_of_le h] at hv
          rw [uIcc_of_le (show (s₀ : ℝ) ≤ s from h)]
          exact ⟨hv.1, hv.2⟩
        · rw [uIcc_of_ge h] at hv
          rw [uIcc_of_ge (show (s : ℝ) ≤ s₀ from h)]
          exact ⟨hv.1, hv.2⟩
      exact Real.dist_left_le_of_mem_uIcc hv' |>.trans_eq' (dist_comm _ _) |>.trans_eq
        (dist_comm _ _)
    show val _ = val _
    rw [← Path.Homotopic.Quotient.eq.2 ⟨Path.Homotopy.subpathTransSubpath q 0 s₀ s⟩,
      Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc]
    exact hVr _ hsub _
  have hends := hconst.apply_eq_of_preconnectedSpace 0 1
  have hcongr : ∀ {y y' : M} (_ : y = y') (c : Path.Homotopic.Quotient x₀ y)
      (c' : Path.Homotopic.Quotient x₀ y'), HEq c c' → val c = val c' := by
    rintro y y' rfl c c' hc
    rw [eq_of_heq hc]
  have h0 : W 0 = val c := by
    refine hcongr q.source _ _ ?_
    rw [Path.subpath_self, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl]
    have cast_heq : ∀ {z w : M} (e : z = w) (c : Path.Homotopic.Quotient x₀ w),
        HEq (c.cast rfl e) c := by
      rintro z w rfl c
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact cast_heq q.source c
  have h1 : W 1 = val (c.trans (Path.Homotopic.Quotient.mk q)) := by
    refine hcongr q.target _ _ ?_
    rw [Path.subpath_zero_one]
    have cast_heq : ∀ {y z w w' : M} (e : y = z) (e' : w' = w) (c : Path.Homotopic.Quotient x₀ z)
        (r : Path.Homotopic.Quotient z w),
        HEq ((c.cast rfl e).trans (r.cast e e')) (c.trans r) := by
      rintro y z w w' rfl rfl c r
      rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
    exact cast_heq q.source q.target c (Path.Homotopic.Quotient.mk q)
  calc F t (T.chartLabel γ c t p h) = val c := hinv c p (p₁ y) h (h₁ y)
    _ = val (c.trans (Path.Homotopic.Quotient.mk q)) := h0.symm.trans (hends.trans h1)
    _ = _ := hinv _ (p₁ y') p' (h₁ y') h'

/-- **The loops through the faces generate the fundamental group.** -/
theorem closure_range_crossingLoop : Subgroup.closure (Set.range (T.crossingLoop γ)) = ⊤ := by
  set H := Subgroup.closure (Set.range (T.crossingLoop γ))
  obtain ⟨t, p, h⟩ := T.exists_tetMap x₀
  have key : ∀ (r : Path x₀ x₀) (c : Path.Homotopic.Quotient x₀ x₀),
      T.chartLabel γ (c.trans (Path.Homotopic.Quotient.mk r)) t p h *
        (T.chartLabel γ c t p h)⁻¹ ∈ H := fun r c => by
    have hF := eq_of_path γ (fun _ g => {g' | g' * g⁻¹ ∈ H}) (fun f g => Set.ext fun g' => by
      show g' * (T.crossingLoop γ f * g)⁻¹ ∈ H ↔ g' * g⁻¹ ∈ H
      rw [mul_inv_rev, ← mul_assoc]
      exact H.mul_mem_cancel_right (H.inv_mem (Subgroup.subset_closure ⟨f, rfl⟩))) c r p p h h
    have h1 : T.chartLabel γ (c.trans (Path.Homotopic.Quotient.mk r)) t p h ∈
        {g' | g' * (T.chartLabel γ (c.trans (Path.Homotopic.Quotient.mk r)) t p h)⁻¹ ∈ H} := by
      show _ * _⁻¹ ∈ H
      rw [mul_inv_cancel]
      exact H.one_mem
    rw [← hF] at h1
    exact h1
  set L := T.chartLabel γ (Path.Homotopic.Quotient.refl x₀) t p h
  have hconj : ∀ g : FundamentalGroup M x₀, L * g * L⁻¹ ∈ H := fun g => by
    induction g using Path.Homotopic.Quotient.ind with | _ r => ?_
    have h2 := key r (Path.Homotopic.Quotient.refl x₀)
    rw [show (Path.Homotopic.Quotient.refl x₀).trans (Path.Homotopic.Quotient.mk r) =
      (FundamentalGroup.toPath (Path.Homotopic.Quotient.mk r)).trans
        (Path.Homotopic.Quotient.refl x₀) by
      rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl],
      T.chartLabel_trans] at h2
    exact h2
  refine eq_top_iff.2 fun g _ => ?_
  have h := hconj (L⁻¹ * g * L)
  rwa [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] at h

include γ in
/-- **The faces connect the tetrahedra.** -/
theorem eqvGen_face (t t' : T.Tet) : Relation.EqvGen
    (fun a b => ∃ f, a = (T.side (f, false)).1 ∧ b = (T.side (f, true)).1) t t' := by
  have hq : ∀ t', ∃ r : Path x₀ (T.centre t'), γ t' = Path.Homotopic.Quotient.mk r := fun t' =>
    Path.Homotopic.Quotient.ind (motive := fun c => ∃ r, c = Path.Homotopic.Quotient.mk r)
      (fun r => ⟨r, rfl⟩) (γ t')
  obtain ⟨r, -⟩ := hq t
  obtain ⟨r', -⟩ := hq t'
  have h := eq_of_path γ
    (fun u _ => Quot.mk (fun a b => ∃ f, a = (T.side (f, false)).1 ∧ b = (T.side (f, true)).1) u)
    (fun f _ => (Quot.sound ⟨f, rfl, rfl⟩).symm) (γ t) (r.symm.trans r')
    (T.centrePoint t) (T.centrePoint t') rfl rfl
  exact Quot.eqvGen_exact h

end TuraevViro.GluedTetrahedra

end
