/-
Counting the vertices of a knotted trivalent graph from its vertex discs.
-/
import Canon.Lemmas.Knot.TrivalentGraph.Basic
import Canon.Lemmas.Topology.DisjointConnectedFamilies
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Counting vertices from the vertex discs

The vertex discs of a knotted trivalent graph are pairwise disjoint, closed and connected, so
their union determines their number.

* `Knot.KTG.nV_eq_of_iUnion_eq`: two graphs with the same union of vertex discs have the same
  number of vertices.
* `Knot.KTG.nV_eq_add_two`: a graph whose vertex discs are those of another graph and two
  further disjoint closed connected sets has two more vertices.
* `Knot.KTG.nV_eq_add_two_of_rectangles`: the same when the two further sets are the images
  under a chart of two disjoint rectangles of the unit square at the height `0`, and the vertex
  discs of the other graph miss the image of the box `[0, 1] × [0, 1] × [-1, 1]`.
* `Knot.KTG.isConnected_image_annulus`: the image under a chart of the flat square annulus is
  connected.
-/

open Set Metric Topology

namespace Knot.KTG

variable (Γ : Knot.KnottedTrivalentGraph)

/-- The disc of a vertex is a connected set. -/
theorem isConnected_range_disc (v : Fin Γ.nV) : IsConnected (range (Γ.disc v)) := by
  have hball : IsConnected (closedBall (0 : ℝ × ℝ) 1) :=
    (convex_closedBall (0 : ℝ × ℝ) 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩
  have := isConnected_iff_connectedSpace.1 hball
  exact isConnected_range (Γ.disc v).continuous

/-- The disc of a vertex is a closed set. -/
theorem isClosed_range_disc (v : Fin Γ.nV) : IsClosed (range (Γ.disc v)) :=
  (isClosedEmbedding_disc Γ v).isClosed_range

variable {Γ} {Γ' : Knot.KnottedTrivalentGraph}

/-- Two graphs with the same union of vertex discs have the same number of vertices. -/
theorem nV_eq_of_iUnion_eq (h : ⋃ v, range (Γ'.disc v) = ⋃ v, range (Γ.disc v)) :
    Γ'.nV = Γ.nV := by
  have hcard := Nat.card_eq_of_iUnion_eq_iUnion (isConnected_range_disc Γ')
    (isConnected_range_disc Γ) (isClosed_range_disc Γ') (isClosed_range_disc Γ)
    (fun v w hvw => disjoint_range_disc Γ' hvw) (fun v w hvw => disjoint_range_disc Γ hvw) h
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
    at hcard

/-- A graph whose vertex discs are those of another graph together with two further closed
connected sets, disjoint from each other and from the discs of the other graph, has two more
vertices. -/
theorem nV_eq_add_two {Q₁ Q₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hQ₁ : IsConnected Q₁) (hQ₂ : IsConnected Q₂) (hc₁ : IsClosed Q₁) (hc₂ : IsClosed Q₂)
    (h₁₂ : Disjoint Q₁ Q₂) (hd₁ : Disjoint (⋃ v, range (Γ.disc v)) Q₁)
    (hd₂ : Disjoint (⋃ v, range (Γ.disc v)) Q₂)
    (h : ⋃ v, range (Γ'.disc v) = (⋃ v, range (Γ.disc v)) ∪ Q₁ ∪ Q₂) : Γ'.nV = Γ.nV + 2 := by
  have hunion : (⋃ k : Fin Γ.nV ⊕ Bool,
      Sum.elim (fun v => range (Γ.disc v)) (fun b => cond b Q₁ Q₂) k) =
      (⋃ v, range (Γ.disc v)) ∪ Q₁ ∪ Q₂ := by
    rw [iUnion_sum]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← union_eq_iUnion, union_assoc]
  have hcard := Nat.card_eq_of_iUnion_eq_iUnion (ι := Fin Γ'.nV) (κ := Fin Γ.nV ⊕ Bool)
    (F := fun v => range (Γ'.disc v))
    (G := Sum.elim (fun v => range (Γ.disc v)) (fun b => cond b Q₁ Q₂))
    (isConnected_range_disc Γ') ?_ (isClosed_range_disc Γ') ?_
    (fun v w hvw => disjoint_range_disc Γ' hvw) ?_ (h.trans hunion.symm)
  · rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hcard
  · rintro (v | b)
    · exact isConnected_range_disc Γ v
    · cases b
      · exact hQ₂
      · exact hQ₁
  · rintro (v | b)
    · exact isClosed_range_disc Γ v
    · cases b
      · exact hc₂
      · exact hc₁
  · have hsub : ∀ v, range (Γ.disc v) ⊆ ⋃ v, range (Γ.disc v) := fun v =>
      subset_iUnion (fun v => range (Γ.disc v)) v
    rintro (v | b) (w | b') hne
    · exact disjoint_range_disc Γ fun hvw => hne (congrArg Sum.inl hvw)
    · cases b'
      · exact hd₂.mono_left (hsub v)
      · exact hd₁.mono_left (hsub v)
    · cases b
      · exact (hd₂.mono_left (hsub w)).symm
      · exact (hd₁.mono_left (hsub w)).symm
    · cases b <;> cases b'
      · exact absurd rfl hne
      · exact h₁₂.symm
      · exact h₁₂
      · exact absurd rfl hne

/-- The image under a continuous map of a rectangle at the height `0` is connected. -/
theorem isConnected_image_rectangle {Z : Type*} [TopologicalSpace Z] {e : (ℝ × ℝ) × ℝ → Z}
    (he : Continuous e) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IsConnected (e '' ((Icc a b ×ˢ Icc c d) ×ˢ {0})) := by
  refine IsConnected.image ?_ e he.continuousOn
  exact (((convex_Icc a b).prod (convex_Icc c d)).prod (convex_singleton (0 : ℝ))).isConnected
    ⟨((a, c), 0), ⟨⟨left_mem_Icc.2 hab, left_mem_Icc.2 hcd⟩, rfl⟩⟩

/-- The image under a continuous map to a Hausdorff space of a rectangle at the height `0` is
closed. -/
theorem isClosed_image_rectangle {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {e : (ℝ × ℝ) × ℝ → Z} (he : Continuous e) (a b c d : ℝ) :
    IsClosed (e '' ((Icc a b ×ˢ Icc c d) ×ˢ {0})) :=
  (((isCompact_Icc.prod isCompact_Icc).prod isCompact_singleton).image he).isClosed

/-- A graph whose vertex discs are those of another graph together with the images under a
chart of two disjoint rectangles of the unit square at the height `0` has two more vertices,
when the vertex discs of the other graph miss the image of the box. -/
theorem nV_eq_add_two_of_rectangles {e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (he : IsOpenEmbedding e) {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hcd₁ : c₁ ≤ d₁)
    (hab₂ : a₂ ≤ b₂) (hcd₂ : c₂ ≤ d₂)
    (hsub₁ : Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hsub₂ : Icc a₂ b₂ ×ˢ Icc c₂ d₂ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hdisj : Disjoint (Icc a₁ b₁ ×ˢ Icc c₁ d₁) (Icc a₂ b₂ ×ˢ Icc c₂ d₂))
    (h₀ : (⋃ v, range (Γ.disc v)) ∩ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) = ∅)
    (h : ⋃ v, range (Γ'.disc v) = (⋃ v, range (Γ.disc v)) ∪
      e '' ((Icc a₁ b₁ ×ˢ Icc c₁ d₁ ∪ Icc a₂ b₂ ×ˢ Icc c₂ d₂) ×ˢ {0})) : Γ'.nV = Γ.nV + 2 := by
  have hbox : ∀ R : Set (ℝ × ℝ), R ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      Disjoint (⋃ v, range (Γ.disc v)) (e '' (R ×ˢ {0})) := by
    intro R hR
    rw [disjoint_iff_inter_eq_empty, ← subset_empty_iff, ← h₀]
    refine inter_subset_inter_right _ (image_mono ?_)
    rintro ⟨p, z⟩ ⟨hp, hz⟩
    exact ⟨hR hp, by rw [mem_singleton_iff.1 hz]; norm_num⟩
  refine nV_eq_add_two (isConnected_image_rectangle he.continuous hab₁ hcd₁)
    (isConnected_image_rectangle he.continuous hab₂ hcd₂)
    (isClosed_image_rectangle he.continuous _ _ _ _)
    (isClosed_image_rectangle he.continuous _ _ _ _) ?_ (hbox _ hsub₁) (hbox _ hsub₂) ?_
  · refine (disjoint_image_iff he.injective).2 (disjoint_left.2 ?_)
    rintro ⟨p, z⟩ ⟨hp₁, -⟩ ⟨hp₂, -⟩
    exact disjoint_left.1 hdisj hp₁ hp₂
  · rw [h, union_prod, image_union, union_assoc]

/-- The vertex count across a replacement inside a box that puts in two new vertex discs: when
the vertex discs of the first graph miss the image of the box, those of the second graph meet
it in the images of two disjoint rectangles of the unit square at the height `0`, and the two
graphs have the same vertex discs outside, the second graph has two more vertices. -/
theorem nV_eq_add_two_of_replaces {e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (he : IsOpenEmbedding e) {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ} (hab₁ : a₁ ≤ b₁) (hcd₁ : c₁ ≤ d₁)
    (hab₂ : a₂ ≤ b₂) (hcd₂ : c₂ ≤ d₂)
    (hsub₁ : Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hsub₂ : Icc a₂ b₂ ×ˢ Icc c₂ d₂ ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hdisj : Disjoint (Icc a₁ b₁ ×ˢ Icc c₁ d₁) (Icc a₂ b₂ ×ˢ Icc c₂ d₂)) {D' : Set (ℝ × ℝ)}
    (hD' : D' = Icc a₁ b₁ ×ˢ Icc c₁ d₁ ∪ Icc a₂ b₂ ×ˢ Icc c₂ d₂)
    (h₀ : (⋃ v, range (Γ.disc v)) ∩ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
      e '' ((∅ : Set (ℝ × ℝ)) ×ˢ {0}))
    (h₁ : (⋃ v, range (Γ'.disc v)) ∩ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
      e '' (D' ×ˢ {0}))
    (h₂ : (⋃ v, range (Γ.disc v)) \ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
      (⋃ v, range (Γ'.disc v)) \ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1)) :
    Γ'.nV = Γ.nV + 2 := by
  rw [empty_prod, image_empty] at h₀
  refine nV_eq_add_two_of_rectangles he hab₁ hcd₁ hab₂ hcd₂ hsub₁ hsub₂ hdisj h₀ ?_
  rw [← hD', ← h₁, ← sdiff_eq_left.2 (disjoint_iff_inter_eq_empty.2 h₀), h₂, union_comm,
    inter_union_sdiff]

/-- The vertex count across a replacement inside a box that puts in the two bars
`[1/8, 7/8] × [1/4, 3/8]` and `[1/8, 7/8] × [5/8, 3/4]` as new vertex discs. -/
theorem nV_eq_add_two_of_replaces_bars
    {e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (he : IsOpenEmbedding e)
    (h₀ : (⋃ v, range (Γ.disc v)) ∩ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
      e '' ((∅ : Set (ℝ × ℝ)) ×ˢ {0}))
    (h₁ : (⋃ v, range (Γ'.disc v)) ∩ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
      e '' ((Icc (1 / 8) (7 / 8) ×ˢ (Icc (1 / 4) (3 / 8) ∪ Icc (5 / 8) (3 / 4))) ×ˢ {0}))
    (h₂ : (⋃ v, range (Γ.disc v)) \ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
      (⋃ v, range (Γ'.disc v)) \ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1)) :
    Γ'.nV = Γ.nV + 2 := by
  refine nV_eq_add_two_of_replaces he (a₁ := 1 / 8) (b₁ := 7 / 8) (c₁ := 1 / 4) (d₁ := 3 / 8)
    (a₂ := 1 / 8) (b₂ := 7 / 8) (c₂ := 5 / 8) (d₂ := 3 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ prod_union h₀ h₁ h₂
  · exact prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num))
  · exact prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num))
  · refine disjoint_left.2 ?_
    rintro ⟨x, y⟩ ⟨-, -, hy⟩ ⟨-, hy', -⟩
    norm_num at hy hy'
    linarith

/-- The vertex count across a replacement inside a box that puts in the two squares
`[1/8, 3/8] × [3/8, 5/8]` and `[5/8, 7/8] × [3/8, 5/8]` as new vertex discs. -/
theorem nV_eq_add_two_of_replaces_squares
    {e : (ℝ × ℝ) × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (he : IsOpenEmbedding e)
    (h₀ : (⋃ v, range (Γ.disc v)) ∩ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
      e '' ((∅ : Set (ℝ × ℝ)) ×ˢ {0}))
    (h₁ : (⋃ v, range (Γ'.disc v)) ∩ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
      e '' (((Icc (1 / 8) (3 / 8) ∪ Icc (5 / 8) (7 / 8)) ×ˢ Icc (3 / 8) (5 / 8)) ×ˢ {0}))
    (h₂ : (⋃ v, range (Γ.disc v)) \ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1) =
      (⋃ v, range (Γ'.disc v)) \ e '' ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Icc (-1) 1)) :
    Γ'.nV = Γ.nV + 2 := by
  refine nV_eq_add_two_of_replaces he (a₁ := 1 / 8) (b₁ := 3 / 8) (c₁ := 3 / 8) (d₁ := 5 / 8)
    (a₂ := 5 / 8) (b₂ := 7 / 8) (c₂ := 3 / 8) (d₂ := 5 / 8) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_ ?_ ?_ union_prod h₀ h₁ h₂
  · exact prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num))
  · exact prod_mono (Icc_subset_Icc (by norm_num) (by norm_num))
      (Icc_subset_Icc (by norm_num) (by norm_num))
  · refine disjoint_left.2 ?_
    rintro ⟨x, y⟩ ⟨⟨-, hx⟩, -⟩ ⟨⟨hx', -⟩, -⟩
    norm_num at hx hx'
    linarith

/-! ### Closed bands -/

/-- A closed band is a connected set. -/
theorem isConnected_range_ring (Γ : Knot.KnottedTrivalentGraph) (j : Fin Γ.nC) :
    IsConnected (range (Γ.ring j)) := by
  have := isConnected_iff_connectedSpace.1 (isConnected_Icc (show (-1 : ℝ) ≤ 1 by norm_num))
  exact isConnected_range (Γ.ring j).continuous

/-- A graph without vertices whose closed bands have a connected union has exactly one closed
component. -/
theorem nC_eq_one_of_isConnected (Γ : Knot.KnottedTrivalentGraph)
    (h : IsConnected (⋃ j, range (Γ.ring j))) : Γ.nC = 1 := by
  have hcard := Nat.card_eq_of_iUnion_eq_iUnion (ι := Fin Γ.nC) (κ := Unit)
    (F := fun j => range (Γ.ring j)) (G := fun _ => ⋃ j, range (Γ.ring j))
    (isConnected_range_ring Γ) (fun _ => h) (fun j => (isCompact_range_ring Γ j).isClosed)
    (fun _ => isClosed_iUnion_of_finite fun j => (isCompact_range_ring Γ j).isClosed)
    (fun j k hjk => disjoint_range_ring Γ hjk) (fun a b hab => absurd rfl hab)
    (iUnion_const _).symm
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_unit]
    at hcard

/-- The image under a continuous map of the flat square annulus, the square
`[1/8, 7/8] × [1/8, 7/8]` without the open square `(1/4, 3/4) × (1/4, 3/4)` at the height `0`,
is connected: the annulus is the union of four rectangles, each of which meets the next. -/
theorem isConnected_image_annulus {Z : Type*} [TopologicalSpace Z] {e : (ℝ × ℝ) × ℝ → Z}
    (he : Continuous e) :
    IsConnected (e '' ((Icc (1 / 8) (7 / 8) ×ˢ Icc (1 / 8) (7 / 8) \
      Ioo (1 / 4) (3 / 4) ×ˢ Ioo (1 / 4) (3 / 4)) ×ˢ {0})) := by
  have hsplit : Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Icc (1 / 8 : ℝ) (7 / 8) \
      Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Ioo (1 / 4 : ℝ) (3 / 4) =
      Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Icc (1 / 8 : ℝ) (1 / 4) ∪
        Icc (1 / 8 : ℝ) (1 / 4) ×ˢ Icc (1 / 8 : ℝ) (7 / 8) ∪
        Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Icc (3 / 4 : ℝ) (7 / 8) ∪
        Icc (3 / 4 : ℝ) (7 / 8) ×ˢ Icc (1 / 8 : ℝ) (7 / 8) := by
    ext ⟨x, y⟩
    simp only [mem_sdiff, mem_prod, mem_Icc, mem_Ioo, mem_union, not_and, not_lt]
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, hy1, hy2⟩, hout⟩
      by_cases h1 : y ≤ 1 / 4
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hx1, hx2⟩, hy1, h1⟩))
      by_cases h2 : x ≤ 1 / 4
      · exact Or.inl (Or.inl (Or.inr ⟨⟨hx1, h2⟩, hy1, hy2⟩))
      by_cases h3 : 3 / 4 ≤ y
      · exact Or.inl (Or.inr ⟨⟨hx1, hx2⟩, h3, hy2⟩)
      · have h4 : 3 / 4 ≤ x := by
          by_contra hx
          exact h3 (hout ⟨lt_of_not_ge h2, lt_of_not_ge hx⟩ (lt_of_not_ge h1))
        exact Or.inr ⟨⟨h4, hx2⟩, hy1, hy2⟩
    · rintro (((⟨⟨hx1, hx2⟩, hy1, hy2⟩ | ⟨⟨hx1, hx2⟩, hy1, hy2⟩) | ⟨⟨hx1, hx2⟩, hy1, hy2⟩) |
        ⟨⟨hx1, hx2⟩, hy1, hy2⟩)
      · exact ⟨⟨⟨hx1, hx2⟩, hy1, by linarith⟩, fun _ h => absurd h (by linarith)⟩
      · exact ⟨⟨⟨hx1, by linarith⟩, hy1, hy2⟩, fun h _ => absurd h.1 (by linarith)⟩
      · exact ⟨⟨⟨hx1, hx2⟩, by linarith, hy2⟩, fun _ _ => hy1⟩
      · exact ⟨⟨⟨by linarith, hx2⟩, hy1, hy2⟩, fun h _ => absurd h.2 (by linarith)⟩
  have hrect : ∀ a b c d : ℝ, a ≤ b → c ≤ d →
      IsConnected (e '' ((Icc a b ×ˢ Icc c d) ×ˢ {0})) := fun a b c d hab hcd =>
    isConnected_image_rectangle he hab hcd
  have hmem : ∀ (x y a b c d : ℝ), a ≤ x → x ≤ b → c ≤ y → y ≤ d →
      e ((x, y), 0) ∈ e '' ((Icc a b ×ˢ Icc c d) ×ˢ {0}) := fun x y a b c d h1 h2 h3 h4 =>
    mem_image_of_mem e ⟨⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩
  rw [hsplit, union_prod, union_prod, union_prod, image_union, image_union, image_union]
  refine IsConnected.union ⟨e ((7 / 8, 1 / 8), 0), Or.inl (Or.inl ?_), ?_⟩
    (IsConnected.union ⟨e ((1 / 8, 7 / 8), 0), Or.inr ?_, ?_⟩
      (IsConnected.union ⟨e ((1 / 8, 1 / 8), 0), ?_, ?_⟩ (hrect _ _ _ _ (by norm_num)
        (by norm_num)) (hrect _ _ _ _ (by norm_num) (by norm_num)))
      (hrect _ _ _ _ (by norm_num) (by norm_num)))
    (hrect _ _ _ _ (by norm_num) (by norm_num))
  all_goals exact hmem _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Knot.KTG
