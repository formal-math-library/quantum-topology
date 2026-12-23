/-
The image of a singular string link and the space around it.
-/
import Canon.Lemmas.FundamentalGroup.CocycleExtension
import Canon.Lemmas.Tangle.IsotopyExtension
import Canon.Lemmas.Tangle.ResolutionIsotopy
import Canon.Tangle.Longitude
import Canon.Tangle.SingularStringLink

/-!
# The graph of a singular string link and its complement

The strands of a singular string link form a graph in the closed box; its complement in the box
is the space in which loops are compared when the double points are resolved. A cocycle on the
paths of this space is trivial near a parameter of a strand when it is trivial on the loops of
some open neighbourhood of the point.

## Main definitions and results

* `TangleB.SingularStringLink.graph`, `TangleB.SingularStringLink.space`.
* `TangleB.SingularStringLink.IsTrivialNear`: a cocycle is trivial near a point of a strand.
* `TangleB.SingularStringLink.eq_one_of_isTrivialNear`: a cocycle trivial near every point of
  the strands other than the ends and the double points is trivial on the loops of the open box.
* `TangleB.SingularStringLink.joinedIn_space`: the space is path-connected.
* `TangleB.IsStringLink.exists_space_eq_complement`: the case without double points.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace TangleB

namespace SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ} (K : SingularStringLink p k) {H : Type*} [Group H]

/-- The union of the strands of a singular string link. -/
def graph : Set (ℝ × ℝ × ℝ) :=
  ⋃ i, K.strand i '' Icc (0 : ℝ) 1

/-- The complement of the graph in the closed box. -/
def space : Set (ℝ × ℝ × ℝ) :=
  closedBox 1 K.height \ K.graph

/-- A point of a strand lies on the graph. -/
theorem strand_mem_graph (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : K.strand i t ∈ K.graph :=
  mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩

/-- The graph is closed. -/
theorem isClosed_graph : IsClosed K.graph :=
  isClosed_iUnion_of_finite fun i =>
    (isCompact_Icc.image (K.strand_contDiff i).continuous).isClosed

/-- The function on paths is trivial on the loops of some open neighbourhood, in the open box,
of the point `t` of the `i`-th strand. -/
def IsTrivialNear (Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → H) (i : Fin n) (t : ℝ) : Prop :=
  ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ K.strand i t ∈ U ∧
    ∀ (a : ℝ × ℝ × ℝ) (q : Path a a), (∀ s, q s ∈ (openBox 1 K.height ∩ U) \ K.graph) →
      Φ _ _ q = 1

variable {K}

/-- Being trivial near a point is an open condition on the parameter. -/
theorem IsTrivialNear.eventually {Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → H} {i : Fin n} {t : ℝ}
    (h : K.IsTrivialNear Φ i t) : ∀ᶠ s in 𝓝 t, K.IsTrivialNear Φ i s := by
  obtain ⟨U, hU, htU, hl⟩ := h
  filter_upwards [(K.strand_contDiff i).continuous.continuousAt.preimage_mem_nhds
    (hU.mem_nhds htU)] with s hs
  exact ⟨U, hU, hs, hl⟩

/-- A point of the graph in the open box is an interior point of a strand. -/
theorem exists_strand_eq_of_mem_openBox {x : ℝ × ℝ × ℝ} (hx : x ∈ openBox 1 K.height)
    (hxK : x ∈ K.graph) : ∃ i, ∃ t ∈ Ioo (0 : ℝ) 1, K.strand i t = x := by
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hxK
  refine ⟨i, t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, rfl⟩
  · rintro rfl
    rw [K.strand_zero] at hx
    exact lt_irrefl _ hx.2.2.2.2.2
  · rintro rfl
    rw [K.strand_one] at hx
    exact lt_irrefl _ hx.2.2.2.2.1

/-- A convex combination of a point of the closed box and one of the open box lies in the open
box, unless it is the first point. -/
theorem combo_mem_openBox {w h t : ℝ} {x y : ℝ × ℝ × ℝ} (hx : x ∈ closedBox w h)
    (hy : y ∈ openBox w h) (ht : t ∈ Ioc (0 : ℝ) 1) : (1 - t) • x + t • y ∈ openBox w h := by
  rw [mem_closedBox] at hx
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hx
  obtain ⟨hy1, hy2, hy3, hy4, hy5, hy6⟩ := hy
  obtain ⟨ht0, ht1⟩ := ht
  simp only [openBox, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

variable (K)

/-- The open box is open. -/
theorem isOpen_openBox : IsOpen (openBox 1 K.height) := by
  rw [← interior_closedBox]
  exact isOpen_interior

/-- The open box is convex. -/
theorem convex_openBox : Convex ℝ (openBox 1 K.height) := fun x hx y hy s t hs ht hst => by
  have := openBox_convex (s := t) hx hy ⟨ht, by linarith⟩
  obtain rfl : s = 1 - t := by linarith
  exact this

/-- The open box minus the graph is path-connected. -/
theorem isPathConnected_openBox_diff : IsPathConnected (openBox 1 K.height \ K.graph) :=
  isPathConnected_diff_of_subset_curves (γ := K.strand) (by simp)
    (fun i => (K.strand_contDiff i).of_le (by simp)) K.isClosed_graph
    (iUnion_mono fun i => image_subset_range _ _) K.isOpen_openBox K.convex_openBox
    ⟨(1 / 2, 0, K.height / 2), by norm_num, by norm_num, by norm_num, by norm_num,
      by linarith [K.height_pos], by linarith [K.height_pos]⟩

/-- Any two points of the space around the graph are joined in it. -/
theorem joinedIn_space {x y : ℝ × ℝ × ℝ} (hx : x ∈ K.space) (hy : y ∈ K.space) :
    JoinedIn K.space x y := by
  have hsub : openBox 1 K.height \ K.graph ⊆ K.space :=
    sdiff_subset_sdiff_left (openBox_subset_closedBox _ _)
  have key : ∀ z ∈ K.space, ∃ z' ∈ openBox 1 K.height \ K.graph, JoinedIn K.space z z' := by
    intro z hz
    obtain ⟨c, hc⟩ := K.isPathConnected_openBox_diff.nonempty
    have hcont : Continuous fun s : ℝ => (1 - s) • z + s • c := by fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds
      (K.isClosed_graph.isOpen_compl.mem_nhds (show (1 - (0 : ℝ)) • z + (0 : ℝ) • c ∈ K.graphᶜ by
        simpa using hz.2)))
    set ε := min (δ / 2) 1 with hε
    have hε0 : 0 < ε := lt_min (by linarith) one_pos
    have hmem : ∀ s ∈ Ioc (0 : ℝ) ε, (1 - s) • z + s • c ∈ openBox 1 K.height \ K.graph :=
      fun s hs => ⟨combo_mem_openBox hz.1 hc.1 ⟨hs.1, hs.2.trans (min_le_right _ _)⟩,
        hball (by
          rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hs.1]
          have := hs.2.trans (min_le_left _ _)
          linarith)⟩
    refine ⟨_, hmem ε ⟨hε0, le_rfl⟩, ?_⟩
    refine JoinedIn.of_segment_subset fun w hw => ?_
    rw [segment_eq_image] at hw
    obtain ⟨a, ha, rfl⟩ := hw
    have e : (1 - a) • z + a • ((1 - ε) • z + ε • c) = (1 - a * ε) • z + (a * ε) • c := by
      module
    change (1 - a) • z + a • ((1 - ε) • z + ε • c) ∈ K.space
    rw [e]
    rcases eq_or_lt_of_le ha.1 with rfl | ha'
    · simpa using hz
    · exact hsub (hmem _ ⟨mul_pos ha' hε0, mul_le_of_le_one_left hε0.le ha.2⟩)
  obtain ⟨x', hx', hxx'⟩ := key x hx
  obtain ⟨y', hy', hyy'⟩ := key y hy
  exact (hxx'.trans ((K.isPathConnected_openBox_diff.joinedIn x' hx' y' hy').mono hsub)).trans
    hyy'.symm

variable {K}

/-- **Generation by small loops.** A cocycle on the open box minus the graph that is trivial
near every point of the strands other than the ends and the double points is trivial on every
loop there. -/
theorem eq_one_of_isTrivialNear {Φ : ∀ a b : ℝ × ℝ × ℝ, Path a b → H}
    (hΦ : VanKampen.IsCocycleOn (openBox 1 K.height \ K.graph) Φ)
    (hnear : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (∀ j b, (i, t) ≠ K.branch j b) → K.IsTrivialNear Φ i t)
    {a : ℝ × ℝ × ℝ} (q : Path a a) (hq : ∀ s, q s ∈ openBox 1 K.height \ K.graph) :
    Φ _ _ q = 1 := by
  have hfin : (⋃ j, ⋃ b, {K.strand (K.branch j b).1 (K.branch j b).2} :
      Set (ℝ × ℝ × ℝ)).Finite :=
    finite_iUnion fun j => finite_iUnion fun b => finite_singleton _
  refine hΦ.eq_one_of_forall_small (by simp) (γ := K.strand)
    (fun i => (K.strand_contDiff i).of_le (by simp)) K.isOpen_openBox K.convex_openBox
    K.isClosed_graph (iUnion_mono fun i => image_subset_range _ _) hfin ?_ q hq ?_
  · rintro x ⟨⟨hxB, hxK⟩, hxD⟩
    obtain ⟨i, t, ht, rfl⟩ := exists_strand_eq_of_mem_openBox hxB hxK
    refine hnear i t ht fun j b h => hxD (mem_iUnion₂.2 ⟨j, b, ?_⟩)
    rw [← h]
    rfl
  · intro s h
    obtain ⟨j, b, hjb⟩ := mem_iUnion₂.1 h
    refine (hq s).2 ?_
    rw [mem_singleton_iff.1 hjb]
    exact K.strand_mem_graph _ (Ioo_subset_Icc_self (K.branch_mem j b))

end SingularStringLink

/-- A string link is, as a space, the complement of a singular string link without double
points that has its arcs as strands. -/
theorem IsStringLink.exists_space_eq_complement {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) :
    ∃ K : SingularStringLink p 0, K.height = T.height ∧ (∀ i, K.strand i = T.arc i) ∧
      K.space = T.complement := by
  have hmem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, T.arc i t ∈ openBox 1 T.height := fun i t ht => by
    have := T.arc_mem_openBox i t ht
    rwa [hT.1] at this
  let K : SingularStringLink p 0 :=
    { height := T.height
      strand := T.arc
      branch := fun j => j.elim0
      height_pos := T.height_pos
      strand_zero := fun i => (hT.2 i).1
      strand_one := fun i => (hT.2 i).2
      point_mem := hT.point_mem
      strand_contDiff := T.arc_contDiff
      strand_deriv_ne_zero := T.arc_deriv_ne_zero
      strand_mem_openBox := hmem
      branch_mem := fun j => j.elim0
      strand_eq_iff := fun q q' hq hq' => by
        refine ⟨fun h => Or.inl (Prod.ext (T.arc_injective _ _ _ hq _ hq' h).1
          (T.arc_injective _ _ _ hq _ hq' h).2), ?_⟩
        rintro (rfl | ⟨j, -⟩)
        · rfl
        · exact j.elim0
      branch_injective := fun j => j.elim0
      transversal := fun j => j.elim0 }
  refine ⟨K, rfl, fun i => rfl, ?_⟩
  have h0 : (⋃ j, range (T.circle j)) = (∅ : Set (ℝ × ℝ × ℝ)) := iUnion_of_empty _
  simp only [SingularStringLink.space, SingularStringLink.graph, K, complement, carrier, h0,
    union_empty, closedBox, hT.1]

end TangleB
