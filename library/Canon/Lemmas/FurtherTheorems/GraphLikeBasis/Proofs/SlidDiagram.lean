/-
A diagram on an edge of a fork slides to the third edge.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.CellWalk
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedSystems
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ContractionStates

/-!
# A diagram slides along the strands of a fork

One edge of a fork has colour zero.  So the strands of the other edge to a univalent vertex go on in
the third edge.  A state with a diagram on the one and a state with the same diagram on the other
join the same ends of strands, seen from outside.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.forkCells`: the cells along these strands.
* `FurtherTheorems.GraphLikeBasis.forkMarks`: the ends of strands on their boundary.
* `FurtherTheorems.GraphLikeBasis.slide`: the boundary points of the diagrams on the two edges.

## Main results

* `FurtherTheorems.GraphLikeBasis.component_inter_forkMarks`: the two states join the same ends.
* `FurtherTheorems.GraphLikeBasis.exists_pair_forkCells`: they join them in pairs.
-/

open scoped Manifold ContDiff
open Set Function Skein Skein.StripGraph FurtherTheory.ColouredRelUnique
open TemperleyLiebB (Diagram)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {σ : Fin nE → ℕ} {C : Set F} {h₁ h₂ h₃ : Fin nE × Bool}

/-- The end of the strand `k` at the beginning or the end of an edge, as a boundary point of the
diagrams there. -/
def strandEnd {n : ℕ} (b : Bool) (k : Fin n) : Fin n ⊕ Fin n := bif b then .inr k else .inl k

theorem diagramPoint_strandEnd (e : Fin nE) (b : Bool) (k : Fin (σ e)) :
    G.diagramPoint σ e (strandEnd b k) = G.endPoint σ e b k := by
  cases b <;> rfl

theorem exists_strandEnd {n : ℕ} (b : Bool) (c : Fin n ⊕ Fin n) :
    ∃ k, c = strandEnd b k ∨ c = strandEnd (!b) k := by
  cases b <;> rcases c with k | k
  exacts [⟨k, .inl rfl⟩, ⟨k, .inr rfl⟩, ⟨k, .inr rfl⟩, ⟨k, .inl rfl⟩]

/-- The cells from the vertex next to a fork to the univalent vertex of its first edge. -/
def forkCells (G : StripGraph F nV nE) (h₁ h₃ : Fin nE × Bool) : Set (Fin nV ⊕ Fin nE) :=
  {.inl (G.ends h₃.1 !h₃.2), .inr h₃.1, .inl (G.ends h₃.1 h₃.2), .inr h₁.1}

/-- The boundary points of a diagram on the edge of `h₃` moved to that of `h₁`. -/
def slide (h₁ h₃ : Fin nE × Bool) (θ : Fin (σ h₃.1) → Fin (σ h₁.1)) :
    Fin (σ h₃.1) ⊕ Fin (σ h₃.1) → Fin (σ h₁.1) ⊕ Fin (σ h₁.1) :=
  (bif h₁.2 == h₃.2 then Sum.swap else id) ∘ Sum.map θ θ

theorem slide_strandEnd (θ : Fin (σ h₃.1) → Fin (σ h₁.1)) (k : Fin (σ h₃.1)) :
    slide h₁ h₃ θ (strandEnd h₃.2 k) = strandEnd (!h₁.2) (θ k) ∧
      slide h₁ h₃ θ (strandEnd (!h₃.2) k) = strandEnd h₁.2 (θ k) := by
  unfold slide
  cases h₁.2 <;> cases h₃.2 <;> exact ⟨rfl, rfl⟩

theorem slide_surjective {θ : Fin (σ h₃.1) → Fin (σ h₁.1)} (hθ : Surjective θ) :
    Surjective (slide h₁ h₃ θ) := fun c => by
  obtain ⟨k, rfl | rfl⟩ := exists_strandEnd h₁.2 c <;> obtain ⟨k, rfl⟩ := hθ k
  exacts [⟨_, (slide_strandEnd θ k).2⟩, ⟨_, (slide_strandEnd θ k).1⟩]

theorem id_strandEnd {n : ℕ} {b : Bool} {k : Fin n} {c : Fin n ⊕ Fin n}
    (h : c = strandEnd b k ∨ c = strandEnd (!b) k) :
    (Diagram.id n).1 c = strandEnd b k ∨ (Diagram.id n).1 c = strandEnd (!b) k := by
  rcases h with rfl | rfl <;> cases b
  exacts [Or.inr rfl, Or.inr rfl, Or.inl rfl, Or.inl rfl]

/-- The ends of strands on the boundary of the cells of a fork. -/
def forkMarks (G : StripGraph F nV nE) (σ : Fin nE → ℕ) (h₁ h₃ : Fin nE × Bool) : Set F :=
  {x | ∃ h ∈ G.halfEdges (G.ends h₃.1 !h₃.2), h ≠ (h₃.1, !h₃.2) ∧ ∃ k,
    G.endPoint σ h.1 h.2 k = x} ∪ range (G.endPoint σ h₁.1 !h₁.2)

/-- The end of a strand lies in the disc of its vertex only. -/
theorem endPoint_mem_disc_iff {e : Fin nE} {b : Bool} {k : Fin (σ e)} {v : Fin nV} :
    G.endPoint σ e b k ∈ G.disc v ↔ G.ends e b = v := by
  have h1 := G.strip_end_mem_disc e b (Ioo_subset_Icc_self (cableCentre_mem_Ioo k))
  refine ⟨fun h => ?_, fun h => h ▸ h1⟩
  by_contra hne
  exact disjoint_left.1 (G.disjoint_disc _ _ hne) h1 h

/-- The end of a strand lies in the strip of its edge only. -/
theorem endPoint_mem_strip_iff {e e' : Fin nE} {b : Bool} {k : Fin (σ e)} :
    G.endPoint σ e b k ∈ G.strip e' '' (Icc 0 1 ×ˢ Icc (-1) 1) ↔ e = e' := by
  have h1 := G.endPoint_mem_strip σ e b k
  refine ⟨fun h => ?_, fun h => h ▸ h1⟩
  by_contra hne
  exact disjoint_left.1 (disjoint_strip_strip G hne) h1 h

variable [T2Space F]

/-- **Ends of strands joined in a union of cells** are joined elsewhere, if those joined in the
cells are. -/
theorem map_mem_of_isCellSystem (hC : IsCellSystem G σ C) (hCc : IsCompact C)
    {Q : Set (Fin nV ⊕ Fin nE)} (hQ : ∀ c ∈ Q, InSurface G c) {Y : Type*} [TopologicalSpace Y]
    {C' : Set Y} {Θ : F → Y}
    (h : ∀ c ∈ Q, ∀ p ∈ cellMarks G σ c, ∀ q ∈ connectedComponentIn (C ∩ closedCell G c) p ∩
      cellMarks G σ c, Θ q ∈ connectedComponentIn C' (Θ p)) {p q : F} (hp : p ∈ marks G σ)
    (hq : q ∈ marks G σ) (hpq : q ∈ connectedComponentIn (C ∩ ⋃ c ∈ Q, closedCell G c) p) :
    Θ q ∈ connectedComponentIn C' (Θ p) := by
  have hcell : ∀ {x c}, x ∈ C ∩ closedCell G c ∩ marks G σ → x ∈ cellMarks G σ c :=
    fun h => mem_cellMarks h.2 h.1.2
  refine map_mem_connectedComponentIn (A := fun c : Q => C ∩ closedCell G c)
    (fun c => (hCc.inter (isCompact_closedCell _)).isClosed) finite_marks (fun c c' hcc x hx => ?_)
    (fun c x hx => ?_) (fun c x hx y hy => h c c.2 x (hcell hx) y
      ⟨hy.1, hcell ⟨connectedComponentIn_subset _ _ hy.1, hy.2⟩⟩) hp hq ?_
  · by_contra hxm
    exact hcc (Subtype.ext (cell_unique hC hx.1.1 hxm hx.1.2 hx.2.2))
  · obtain ⟨p, q, -, he⟩ := hC.pair c (hQ c c.2) x hx
    obtain ⟨h1, h2⟩ := he.superset (mem_insert p _)
    exact ⟨p, h1, cellMarks_subset _ h2⟩
  · rwa [← inter_iUnion, ← biUnion_eq_iUnion (t := fun c _ => closedCell G c)]

/-- **A diagram slides along the strands of a fork.**  If the diagram on the third edge of the fork
is moved to the first one, the ends of strands around are joined as before. -/
theorem component_inter_forkMarks {C₁ C₂ : Set F} {D₁ D₂ : ∀ e, Diagram (σ e) (σ e)}
    (hf : IsFork G h₁ h₂ h₃) (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1)
    (hC₁ : G.IsTangleState σ D₁ C₁) (hC₂ : G.IsTangleState σ D₂ C₂) (hc₁ : IsCompact C₁)
    (hc₂ : IsCompact C₂) (hσ₂ : σ h₂.1 = 0) (hD₁ : D₁ h₁.1 = Diagram.id _)
    (hD₂ : D₂ h₃.1 = Diagram.id _) {θ : Fin (σ h₃.1) → Fin (σ h₁.1)} (hθ : Bijective θ)
    (hv₁ : ∀ k, connectedComponentIn (C₁ ∩ G.disc (G.ends h₃.1 h₃.2)) (G.endPoint σ h₃.1 h₃.2 k) ∩
      G.vertexPoints σ (G.ends h₃.1 h₃.2) =
        {G.endPoint σ h₃.1 h₃.2 k, G.endPoint σ h₁.1 h₁.2 (θ k)})
    (hv₂ : ∀ k, connectedComponentIn (C₂ ∩ G.disc (G.ends h₃.1 h₃.2)) (G.endPoint σ h₃.1 h₃.2 k) ∩
      G.vertexPoints σ (G.ends h₃.1 h₃.2) =
        {G.endPoint σ h₃.1 h₃.2 k, G.endPoint σ h₁.1 h₁.2 (θ k)})
    (hD : ∀ c, (D₂ h₁.1).1 (slide h₁ h₃ θ c) = slide h₁ h₃ θ ((D₁ h₃.1).1 c))
    (hpair : ∀ x ∈ C₁ ∩ ⋃ c ∈ forkCells G h₁ h₃, closedCell G c, ∃ p q, p ≠ q ∧
      connectedComponentIn (C₁ ∩ ⋃ c ∈ forkCells G h₁ h₃, closedCell G c) x ∩
        forkMarks G σ h₁ h₃ = {p, q}) :
    (∀ x ∈ C₂ ∩ ⋃ c ∈ forkCells G h₁ h₃, closedCell G c, ∃ p q, p ≠ q ∧
      connectedComponentIn (C₂ ∩ ⋃ c ∈ forkCells G h₁ h₃, closedCell G c) x ∩
        forkMarks G σ h₁ h₃ = {p, q}) ∧ ∀ p ∈ forkMarks G σ h₁ h₃,
      connectedComponentIn (C₁ ∩ ⋃ c ∈ forkCells G h₁ h₃, closedCell G c) p ∩
        forkMarks G σ h₁ h₃ =
      connectedComponentIn (C₂ ∩ ⋃ c ∈ forkCells G h₁ h₃, closedCell G c) p ∩
        forkMarks G σ h₁ h₃ := by
  set Q : Set F := ⋃ c ∈ forkCells G h₁ h₃, closedCell G c with hQ
  have hcell : ∀ c ∈ forkCells G h₁ h₃, closedCell G c ⊆ Q := fun c hc =>
    subset_biUnion_of_mem (u := fun c => closedCell G c) hc
  have hsurf : ∀ c ∈ forkCells G h₁ h₃, InSurface G c := by
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [hw, trivial, by rw [InSurface, Sum.elim_inl, hf.card]; norm_num, trivial]
  -- points joined in a cell are joined
  have hmono : ∀ {C : Set F} {c} (_ : c ∈ forkCells G h₁ h₃) {p q : F},
      q ∈ connectedComponentIn (C ∩ closedCell G c) p →
        connectedComponentIn (C ∩ Q) p = connectedComponentIn (C ∩ Q) q :=
    fun hc _ _ h => connectedComponentIn_eq
      (connectedComponentIn_mono _ (inter_subset_inter_right _ (hcell _ hc)) h)
  let a := G.endPoint σ h₃.1 !h₃.2
  let b := G.endPoint σ h₃.1 h₃.2
  let g := G.endPoint σ h₁.1 h₁.2
  let d := G.endPoint σ h₁.1 !h₁.2
  have c₁ : Sum.inl (G.ends h₃.1 !h₃.2) ∈ forkCells G h₁ h₃ := by simp [forkCells]
  have c₂ : Sum.inr h₃.1 ∈ forkCells G h₁ h₃ := by simp [forkCells]
  have c₃ : Sum.inl (G.ends h₃.1 h₃.2) ∈ forkCells G h₁ h₃ := by simp [forkCells]
  have c₄ : Sum.inr h₁.1 ∈ forkCells G h₁ h₃ := by simp [forkCells]
  have hvw := hf.ends_ne_ends
  -- the marks of the fork are different
  have hne : ∀ {h h' : Fin nE × Bool} (_ : h ≠ h') {k : Fin (σ h.1)} {k' : Fin (σ h'.1)},
      G.endPoint σ h.1 h.2 k ≠ G.endPoint σ h'.1 h'.2 k' :=
    fun h _ _ he => h ((G.endPoint_eq_iff σ).1 he).1
  have hinj : ∀ h : Fin nE × Bool, Injective (G.endPoint σ h.1 h.2) := fun h k k' he =>
    Fin.ext ((G.endPoint_eq_iff σ).1 he).2
  -- the strands of the two states
  have hv : ∀ k, connectedComponentIn (C₁ ∩ Q) (b k) = connectedComponentIn (C₁ ∩ Q) (g (θ k)) ∧
      connectedComponentIn (C₂ ∩ Q) (b k) = connectedComponentIn (C₂ ∩ Q) (g (θ k)) := fun k =>
    ⟨hmono c₃ ((hv₁ k).superset (Or.inr rfl)).1, hmono c₃ ((hv₂ k).superset (Or.inr rfl)).1⟩
  have hstrip : ∀ {C : Set F} {D : ∀ e, Diagram (σ e) (σ e)} (_ : G.IsTangleState σ D C) {e}
      (_ : Sum.inr e ∈ forkCells G h₁ h₃) (c), connectedComponentIn (C ∩ Q) (G.diagramPoint σ e c) =
        connectedComponentIn (C ∩ Q) (G.diagramPoint σ e ((D e).1 c)) := fun hC e he c =>
    hmono he ((component_inter_eq_pair hC e c).superset (Or.inr rfl)).1
  have hid : ∀ {C : Set F} {D : ∀ e, Diagram (σ e) (σ e)} (_ : G.IsTangleState σ D C)
      {h : Fin nE × Bool} (_ : Sum.inr h.1 ∈ forkCells G h₁ h₃) (_ : D h.1 = Diagram.id _)
      (k : Fin (σ h.1)), connectedComponentIn (C ∩ Q) (G.endPoint σ h.1 h.2 k) =
        connectedComponentIn (C ∩ Q) (G.endPoint σ h.1 (!h.2) k) := fun hC h he hD k => by
    have h1 := hstrip hC he (strandEnd h.2 k)
    rw [hD, diagramPoint_strandEnd, show (Diagram.id (σ h.1)).1 (strandEnd h.2 k) =
      strandEnd (!h.2) k by cases h.2 <;> rfl, diagramPoint_strandEnd] at h1
    exact h1
  have h13 : h₁ ≠ h₃ := hf.ne.2.1
  have hmem : ∀ {C : Set F} {D : ∀ e, Diagram (σ e) (σ e)} (_ : G.IsTangleState σ D C)
      (h : Fin nE × Bool), h ∈ G.halfEdges (G.ends h₃.1 !h₃.2) ∨ h.1 = h₃.1 ∨ h.1 = h₁.1 →
        ∀ k, G.endPoint σ h.1 h.2 k ∈ C ∩ Q := by
    rintro C D hC h (hh | hh | hh) k
    · refine ⟨endPoint_mem hC _ _ k, hcell _ c₁ ?_⟩
      have h1 := G.strip_end_mem_disc h.1 h.2 (Ioo_subset_Icc_self (cableCentre_mem_Ioo k))
      rwa [(Finset.mem_filter.1 hh).2] at h1
    · exact ⟨endPoint_mem hC _ _ k, hcell _ c₂ (hh ▸ G.endPoint_mem_strip σ h.1 h.2 k)⟩
    · exact ⟨endPoint_mem hC _ _ k, hcell _ c₄ (hh ▸ G.endPoint_mem_strip σ h.1 h.2 k)⟩
  have hform : ∀ c ∈ forkCells G h₁ h₃, ∀ p ∈ cellMarks G σ c, ∃ h : Fin nE × Bool,
      (h ∈ G.halfEdges (G.ends h₃.1 !h₃.2) ∨ h.1 = h₃.1 ∨ h.1 = h₁.1) ∧
        ∃ k, G.endPoint σ h.1 h.2 k = p := by
    rintro _ (rfl | rfl | rfl | rfl) p hp
    · obtain ⟨h, hh, k, hk⟩ := hp
      exact ⟨h, Or.inl hh, k, hk⟩
    · obtain ⟨k | k, hk⟩ := hp
      exacts [⟨(h₃.1, false), Or.inr (Or.inl rfl), k, hk⟩,
        ⟨(h₃.1, true), Or.inr (Or.inl rfl), k, hk⟩]
    · obtain ⟨h, hh, k, hk⟩ := hp
      rw [hf.eq] at hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl
      exacts [⟨_, Or.inr (Or.inr rfl), k, hk⟩, Fin.elim0 (k.cast hσ₂),
        ⟨_, Or.inr (Or.inl rfl), k, hk⟩]
    · obtain ⟨k | k, hk⟩ := hp
      exacts [⟨(h₁.1, false), Or.inr (Or.inr rfl), k, hk⟩,
        ⟨(h₁.1, true), Or.inr (Or.inr rfl), k, hk⟩]
  -- from the first state to the second
  obtain ⟨Θ₁, hb₁, hg₁, hn₁⟩ : ∃ Θ : F → F, (∀ k, Θ (b k) = d (θ k)) ∧ (∀ k, Θ (g k) = d k) ∧
      ∀ h : Fin nE × Bool, h ≠ h₁ → h ≠ h₃ → ∀ k, Θ (G.endPoint σ h.1 h.2 k) =
        G.endPoint σ h.1 h.2 k := by
    refine ⟨extend b (d ∘ θ) (extend g d id), fun k => (hinj h₃).extend_apply _ _ k, fun k => ?_,
      fun h h1 h3 k => ?_⟩
    · rw [extend_apply' _ _ _ fun ⟨k', hk'⟩ => hne h13.symm hk']
      exact (hinj h₁).extend_apply _ _ k
    · rw [extend_apply' _ _ _ fun ⟨k', hk'⟩ => hne h3.symm hk',
        extend_apply' _ _ _ fun ⟨k', hk'⟩ => hne h1.symm hk']
      rfl
  obtain ⟨Θ₂, hb₂, hg₂, hn₂⟩ : ∃ Θ : F → F, (∀ k, Θ (b k) = a k) ∧ (∀ k, Θ (g (θ k)) = a k) ∧
      ∀ h : Fin nE × Bool, h ≠ h₁ → h ≠ h₃ → ∀ k, Θ (G.endPoint σ h.1 h.2 k) =
        G.endPoint σ h.1 h.2 k := by
    refine ⟨extend b a (extend (g ∘ θ) a id), fun k => (hinj h₃).extend_apply _ _ k, fun k => ?_,
      fun h h1 h3 k => ?_⟩
    · rw [extend_apply' _ _ _ fun ⟨k', hk'⟩ => hne h13.symm hk']
      exact ((hinj h₁).comp hθ.1).extend_apply _ _ k
    · rw [extend_apply' _ _ _ fun ⟨k', hk'⟩ => hne h3.symm hk',
        extend_apply' _ _ _ fun ⟨k', hk'⟩ => hne h1.symm hk']
      rfl
  have hwne : ∀ h ∈ G.halfEdges (G.ends h₃.1 !h₃.2), h ≠ h₁ ∧ h ≠ h₃ := fun h hh => by
    have h1 := (Finset.mem_filter.1 hh).2
    constructor <;> rintro rfl
    exacts [hvw (hf.ends_left.symm.trans h1), hvw h1]
  have hd : ∀ {Θ : F → F}, (∀ h : Fin nE × Bool, h ≠ h₁ → h ≠ h₃ → ∀ k,
      Θ (G.endPoint σ h.1 h.2 k) = G.endPoint σ h.1 h.2 k) →
      (∀ k, Θ (a k) = a k) ∧ ∀ k, Θ (d k) = d k := fun hn =>
    ⟨hn (h₃.1, !h₃.2) (fun h => hf.fst_ne.2.1 (congrArg Prod.fst h).symm)
      (fun h => Bool.not_ne_self _ (congrArg Prod.snd h)), hn (h₁.1, !h₁.2)
      (fun h => Bool.not_ne_self _ (congrArg Prod.snd h)) fun h =>
        hf.fst_ne.2.1 (Prod.ext_iff.1 h).1⟩
  have hΘ₁ : ∀ c ∈ forkCells G h₁ h₃, ∀ p ∈ cellMarks G σ c, Θ₁ p ∈ C₂ ∩ Q := by
    intro c hc p hp
    obtain ⟨h, hh, k, rfl⟩ := hform c hc p hp
    by_cases h1 : h = h₁
    · subst h1
      exact hg₁ k ▸ hmem hC₂ (h.1, !h.2) (Or.inr (Or.inr rfl)) k
    by_cases h3 : h = h₃
    · subst h3
      exact hb₁ k ▸ hmem hC₂ (h₁.1, !h₁.2) (Or.inr (Or.inr rfl)) (θ k)
    · rw [hn₁ h h1 h3 k]
      exact hmem hC₂ h hh k
  have hΘ₂ : ∀ c ∈ forkCells G h₁ h₃, ∀ p ∈ cellMarks G σ c, Θ₂ p ∈ C₁ ∩ Q := by
    intro c hc p hp
    obtain ⟨h, hh, k, rfl⟩ := hform c hc p hp
    by_cases h1 : h = h₁
    · subst h1
      obtain ⟨k, rfl⟩ := hθ.2 k
      exact hg₂ k ▸ hmem hC₁ (h₃.1, !h₃.2) (Or.inr (Or.inl rfl)) k
    by_cases h3 : h = h₃
    · subst h3
      exact hb₂ k ▸ hmem hC₁ (h.1, !h.2) (Or.inr (Or.inl rfl)) k
    · rw [hn₂ h h1 h3 k]
      exact hmem hC₁ h hh k
  have key₁ : ∀ c, connectedComponentIn (C₂ ∩ Q) (Θ₁ (G.diagramPoint σ h₃.1 c)) =
      connectedComponentIn (C₂ ∩ Q) (G.diagramPoint σ h₁.1 (slide h₁ h₃ θ c)) := fun c => by
    obtain ⟨k, rfl | rfl⟩ := exists_strandEnd h₃.2 c
    · rw [(slide_strandEnd θ k).1, diagramPoint_strandEnd, diagramPoint_strandEnd]
      exact congrArg _ (hb₁ k)
    · rw [(slide_strandEnd θ k).2, diagramPoint_strandEnd, diagramPoint_strandEnd]
      exact (congrArg _ ((hd hn₁).1 k)).trans ((hid hC₂ c₂ hD₂ k).symm.trans (hv k).2)
  have key₂ : ∀ c, connectedComponentIn (C₁ ∩ Q) (Θ₂ (G.diagramPoint σ h₁.1 (slide h₁ h₃ θ c))) =
      connectedComponentIn (C₁ ∩ Q) (G.diagramPoint σ h₃.1 c) := fun c => by
    obtain ⟨k, rfl | rfl⟩ := exists_strandEnd h₃.2 c
    · rw [(slide_strandEnd θ k).1, diagramPoint_strandEnd, diagramPoint_strandEnd]
      exact (congrArg _ ((hd hn₂).2 (θ k))).trans
        ((hid hC₁ c₄ hD₁ (θ k)).symm.trans (hv k).1.symm)
    · rw [(slide_strandEnd θ k).2, diagramPoint_strandEnd, diagramPoint_strandEnd]
      exact congrArg _ (hg₂ k)
  -- what is joined by one state is joined by the other
  have hcov : ∀ {p}, p ∈ G.vertexPoints σ (G.ends h₃.1 h₃.2) → ∃ k, p = b k ∨ p = g (θ k) := by
    rintro p ⟨h, hh, k, rfl⟩
    rw [hf.eq] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · obtain ⟨k, rfl⟩ := hθ.2 k
      exact ⟨k, Or.inr rfl⟩
    · exact Fin.elim0 (k.cast hσ₂)
    · exact ⟨k, Or.inl rfl⟩
  have hdisc : ∀ {C : Set F} (_ : ∀ k, connectedComponentIn (C ∩ G.disc (G.ends h₃.1 h₃.2)) (b k) ∩
      G.vertexPoints σ (G.ends h₃.1 h₃.2) = {b k, g (θ k)}) {p q : F} {k}
      (_ : p = b k ∨ p = g (θ k)) (_ : q ∈ connectedComponentIn (C ∩ G.disc (G.ends h₃.1 h₃.2)) p ∩
        G.vertexPoints σ (G.ends h₃.1 h₃.2)), q = b k ∨ q = g (θ k) := by
    rintro C hC p q k (rfl | rfl) hq
    · exact (hC k).subset hq
    · rw [← connectedComponentIn_eq ((hC k).superset (Or.inr rfl)).1] at hq
      exact (hC k).subset hq
  have m₁ : ∀ {p q}, p ∈ marks G σ → q ∈ marks G σ → q ∈ connectedComponentIn (C₁ ∩ Q) p →
      Θ₁ q ∈ connectedComponentIn (C₂ ∩ Q) (Θ₁ p) := fun {p q} hp hq hpq => by
    refine map_mem_of_isCellSystem (isCellSystem_of_isTangleState hC₁) hc₁ hsurf
      (fun c hc p hp q hq => ?_) hp hq hpq
    suffices h : connectedComponentIn (C₂ ∩ Q) (Θ₁ p) = connectedComponentIn (C₂ ∩ Q) (Θ₁ q) by
      rw [h]
      exact mem_connectedComponentIn (hΘ₁ c hc q hq.2)
    rcases hc with rfl | rfl | rfl | rfl
    · have h1 := (component_inter_vertexPoints_eq hC₁ hC₂ hc₁ hc₂ hw hp).subset hq
      obtain ⟨h, hh, k, rfl⟩ := hp
      obtain ⟨h', hh', k', rfl⟩ := hq.2
      rw [hn₁ h (hwne h hh).1 (hwne h hh).2, hn₁ h' (hwne h' hh').1 (hwne h' hh').2]
      exact hmono c₁ h1.1
    · obtain ⟨c, rfl⟩ := hp
      rcases (component_inter_eq_pair hC₁ _ c).subset hq with rfl | rfl
      · rfl
      · rw [key₁, key₁, ← hD]
        exact hstrip hC₂ c₄ _
    · obtain ⟨k, hk⟩ := hcov hp
      have h1 : ∀ x, x = b k ∨ x = g (θ k) → Θ₁ x = d (θ k) := by
        rintro _ (rfl | rfl)
        exacts [hb₁ k, hg₁ (θ k)]
      rw [h1 p hk, h1 q (hdisc hv₁ hk hq)]
    · obtain ⟨c, rfl⟩ := hp
      obtain ⟨k, hk⟩ := exists_strandEnd h₁.2 c
      have h1 : ∀ c, c = strandEnd h₁.2 k ∨ c = strandEnd (!h₁.2) k →
          Θ₁ (G.diagramPoint σ h₁.1 c) = d k := by
        rintro _ (rfl | rfl) <;> rw [diagramPoint_strandEnd]
        exacts [hg₁ k, (hd hn₁).2 k]
      rcases (component_inter_eq_pair hC₁ _ c).subset hq with rfl | rfl
      · rfl
      · rw [h1 c hk, h1 _ (hD₁ ▸ id_strandEnd hk)]
  have m₂ : ∀ {p q}, p ∈ marks G σ → q ∈ marks G σ → q ∈ connectedComponentIn (C₂ ∩ Q) p →
      Θ₂ q ∈ connectedComponentIn (C₁ ∩ Q) (Θ₂ p) := fun {p q} hp hq hpq => by
    refine map_mem_of_isCellSystem (isCellSystem_of_isTangleState hC₂) hc₂ hsurf
      (fun c hc p hp q hq => ?_) hp hq hpq
    suffices h : connectedComponentIn (C₁ ∩ Q) (Θ₂ p) = connectedComponentIn (C₁ ∩ Q) (Θ₂ q) by
      rw [h]
      exact mem_connectedComponentIn (hΘ₂ c hc q hq.2)
    rcases hc with rfl | rfl | rfl | rfl
    · have h1 := (component_inter_vertexPoints_eq hC₂ hC₁ hc₂ hc₁ hw hp).subset hq
      obtain ⟨h, hh, k, rfl⟩ := hp
      obtain ⟨h', hh', k', rfl⟩ := hq.2
      rw [hn₂ h (hwne h hh).1 (hwne h hh).2, hn₂ h' (hwne h' hh').1 (hwne h' hh').2]
      exact hmono c₁ h1.1
    · obtain ⟨c, rfl⟩ := hp
      obtain ⟨k, hk⟩ := exists_strandEnd h₃.2 c
      have h1 : ∀ c, c = strandEnd h₃.2 k ∨ c = strandEnd (!h₃.2) k →
          Θ₂ (G.diagramPoint σ h₃.1 c) = a k := by
        rintro _ (rfl | rfl) <;> rw [diagramPoint_strandEnd]
        exacts [hb₂ k, (hd hn₂).1 k]
      rcases (component_inter_eq_pair hC₂ _ c).subset hq with rfl | rfl
      · rfl
      · rw [h1 c hk, h1 _ (hD₂ ▸ id_strandEnd hk)]
    · obtain ⟨k, hk⟩ := hcov hp
      have h1 : ∀ x, x = b k ∨ x = g (θ k) → Θ₂ x = a k := by
        rintro _ (rfl | rfl)
        exacts [hb₂ k, hg₂ k]
      rw [h1 p hk, h1 q (hdisc hv₂ hk hq)]
    · obtain ⟨c', rfl⟩ := hp
      obtain ⟨c, rfl⟩ := slide_surjective (h₁ := h₁) (h₃ := h₃) hθ.2 c'
      rcases (component_inter_eq_pair hC₂ _ _).subset hq with rfl | rfl
      · rfl
      · rw [hD, key₂, key₂]
        exact hstrip hC₁ c₂ _
  have hfix : ∀ p ∈ forkMarks G σ h₁ h₃, p ∈ marks G σ ∧ Θ₁ p = p ∧ Θ₂ p = p := by
    rintro _ (⟨h, hh, -, k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨⟨h.1, h.2, k, rfl⟩, hn₁ h (hwne h hh).1 (hwne h hh).2 k,
        hn₂ h (hwne h hh).1 (hwne h hh).2 k⟩
    · exact ⟨⟨h₁.1, _, k, rfl⟩, (hd hn₁).2 k, (hd hn₂).2 k⟩
  have hback : ∀ c ∈ forkCells G h₁ h₃, ∀ m ∈ cellMarks G σ c, Θ₂ m ∈ marks G σ ∧
      connectedComponentIn (C₂ ∩ Q) (Θ₁ (Θ₂ m)) = connectedComponentIn (C₂ ∩ Q) m := by
    intro c hc m hm
    obtain ⟨h, hh, k, rfl⟩ := hform c hc m hm
    by_cases h1 : h = h₁
    · subst h1
      obtain ⟨k, rfl⟩ := hθ.2 k
      exact ⟨hg₂ k ▸ ⟨_, _, k, rfl⟩, (congrArg (fun x => connectedComponentIn (C₂ ∩ Q) (Θ₁ x))
        (hg₂ k)).trans ((congrArg _ ((hd hn₁).1 k)).trans ((hid hC₂ c₂ hD₂ k).symm.trans (hv k).2))⟩
    by_cases h3 : h = h₃
    · subst h3
      exact ⟨hb₂ k ▸ ⟨_, _, k, rfl⟩, (congrArg (fun x => connectedComponentIn (C₂ ∩ Q) (Θ₁ x))
        (hb₂ k)).trans ((congrArg _ ((hd hn₁).1 k)).trans (hid hC₂ c₂ hD₂ k).symm)⟩
    · rw [hn₂ h h1 h3, hn₁ h h1 h3]
      exact ⟨⟨_, _, k, rfl⟩, rfl⟩
  refine ⟨fun x hx => ?_, fun p hp => Subset.antisymm (fun q hq => ⟨?_, hq.2⟩)
    fun q hq => ⟨?_, hq.2⟩⟩
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx.2
    obtain ⟨m, _, -, he⟩ := (isCellSystem_of_isTangleState hC₂).pair c (hsurf c hc) x ⟨hx.1, hxc⟩
    obtain ⟨hmx, hm⟩ := he.superset (mem_insert m _)
    obtain ⟨hm₂, hm₁⟩ := hback c hc m hm
    rw [hmono hc hmx]
    obtain ⟨p, q, hpq, he⟩ := hpair _ (hΘ₂ c hc m hm)
    refine ⟨p, q, hpq, Subset.antisymm (fun s hs => ?_) fun s hs => ?_⟩
    · rw [← he]
      obtain ⟨h1, -, h3⟩ := hfix s hs.2
      exact ⟨h3 ▸ m₂ (cellMarks_subset c hm) h1 hs.1, hs.2⟩
    · obtain ⟨h4, h5⟩ := he.superset hs
      obtain ⟨h1, h2, -⟩ := hfix s h5
      exact ⟨hm₁ ▸ h2 ▸ m₁ hm₂ h1 h4, h5⟩
  · obtain ⟨h1, h2, -⟩ := hfix p hp
    obtain ⟨h3, h4, -⟩ := hfix q hq.2
    exact h2 ▸ h4 ▸ m₁ h1 h3 hq.1
  · obtain ⟨h1, -, h2⟩ := hfix p hp
    obtain ⟨h3, -, h4⟩ := hfix q hq.2
    exact h2 ▸ h4 ▸ m₂ h1 h3 hq.1

/-- A state with a diagram on the third edge of the fork only joins the ends of strands around in
pairs. -/
theorem exists_pair_forkCells {D : ∀ e, Diagram (σ e) (σ e)} (hf : IsFork G h₁ h₂ h₃)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) (hC : G.IsTangleState σ D C)
    (hCc : IsCompact C) (hσ₂ : σ h₂.1 = 0) (hD : D h₁.1 = Diagram.id _) {x : F}
    (hx : x ∈ C ∩ ⋃ c ∈ forkCells G h₁ h₃, closedCell G c) :
    ∃ p q, p ≠ q ∧ connectedComponentIn (C ∩ ⋃ c ∈ forkCells G h₁ h₃, closedCell G c) x ∩
      forkMarks G σ h₁ h₃ = {p, q} := by
  set O := {x | ∃ h ∈ G.halfEdges (G.ends h₃.1 !h₃.2), h ≠ (h₃.1, !h₃.2) ∧ ∃ k,
    G.endPoint σ h.1 h.2 k = x}
  have hQ : ⋃ c ∈ forkCells G h₁ h₃, closedCell G c = edgeStrip G h₁.1 ∪
      (G.disc (G.ends h₃.1 h₃.2) ∪ (G.disc (G.ends h₃.1 !h₃.2) ∪ edgeStrip G h₃.1)) := by
    simp only [forkCells, biUnion_insert, biUnion_singleton, closedCell, Sum.elim_inl, Sum.elim_inr]
    ac_rfl
  have hvw := hf.ends_ne_ends
  have hcl : ∀ {Z : Set F}, IsCompact Z → IsClosed (C ∩ Z) := fun hZ => (hCc.inter hZ).isClosed
  have hclW := hcl (isCompact_disc G (G.ends h₃.1 !h₃.2))
  have hclE := hcl (isCompact_strip G h₃.1)
  have hclV := hcl (isCompact_disc G (G.ends h₃.1 h₃.2))
  have hfin : ∀ h : Fin nE × Bool, (range (G.endPoint σ h.1 h.2)).Finite := fun _ => finite_range _
  have hO : O.Finite := finite_marks.subset fun x ⟨h, _, _, k, hk⟩ => ⟨_, _, k, hk.symm⟩
  -- the vertex next to the fork and its edge
  have s₁ : ∀ x ∈ C ∩ G.disc (G.ends h₃.1 !h₃.2) ∪ C ∩ edgeStrip G h₃.1, ∃ p q, p ≠ q ∧
      connectedComponentIn (C ∩ G.disc (G.ends h₃.1 !h₃.2) ∪ C ∩ edgeStrip G h₃.1) x ∩
        (O ∪ range (G.endPoint σ h₃.1 h₃.2)) = {p, q} := by
    refine exists_pair_union (S₀ := range (G.endPoint σ h₃.1 !h₃.2)) hclW hclE
      ((hO.union (hfin (h₃.1, !h₃.2))).union (hfin h₃)) ?_ ?_ ?_ (fun x hx => ?_) fun x hx => ?_
    · rw [← inter_inter_distrib_left, inter_comm (G.disc _),
        strip_inter_disc_ends G (by simpa using hvw.symm), hC.2.1]
    · rw [disjoint_left]
      rintro _ ⟨h, hh, hne, k, rfl⟩ ⟨-, hx⟩
      have h1 := endPoint_mem_strip_iff.1 hx
      have h2 := (Finset.mem_filter.1 hh).2
      rcases Bool.eq_or_eq_not h.2 h₃.2 with h3 | h3
      exacts [hvw (by rw [← h2, h1, h3]), hne (Prod.ext h1 h3)]
    · rw [disjoint_left]
      rintro _ ⟨k, rfl⟩ ⟨-, hx⟩
      exact hvw (endPoint_mem_disc_iff.1 hx)
    · obtain ⟨h, hh, h', hh', hne, k, k', he⟩ := hC.2.2.2 _ hw x hx
      have hver : G.vertexPoints σ (G.ends h₃.1 !h₃.2) = O ∪ range (G.endPoint σ h₃.1 !h₃.2) := by
        refine Subset.antisymm ?_ (union_subset (fun x ⟨h, hh, _, hx⟩ => ⟨h, hh, hx⟩) ?_)
        · rintro _ ⟨h, hh, k, rfl⟩
          by_cases h3 : h = (h₃.1, !h₃.2)
          · subst h3
            exact Or.inr ⟨k, rfl⟩
          · exact Or.inl ⟨h, hh, h3, k, rfl⟩
        · rintro _ ⟨k, rfl⟩
          exact ⟨(h₃.1, !h₃.2), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, k, rfl⟩
      rw [hver] at he
      by_cases h3 : h = (h₃.1, !h₃.2)
      · exact ⟨_, ⟨h', hh', fun h4 => hne (h3.trans h4.symm), k', rfl⟩, _,
          fun h5 => hne ((G.endPoint_eq_iff σ).1 h5).1.symm, he.trans (pair_comm _ _)⟩
      · exact ⟨_, ⟨h, hh, h3, k, rfl⟩, _, fun h5 => hne ((G.endPoint_eq_iff σ).1 h5).1, he⟩
    · have h1 := (isCellSystem_of_isTangleState hC).pair (.inr h₃.1) trivial x hx
      rw [cellMarks, Sum.elim_inr, range_diagramPoint G σ h₃.1 !h₃.2, Bool.not_not] at h1
      exact h1
  have s₂ : ∀ x ∈ C ∩ G.disc (G.ends h₃.1 h₃.2) ∪
      (C ∩ G.disc (G.ends h₃.1 !h₃.2) ∪ C ∩ edgeStrip G h₃.1), ∃ p q, p ≠ q ∧
      connectedComponentIn (C ∩ G.disc (G.ends h₃.1 h₃.2) ∪
        (C ∩ G.disc (G.ends h₃.1 !h₃.2) ∪ C ∩ edgeStrip G h₃.1)) x ∩
        (range (G.endPoint σ h₁.1 h₁.2) ∪ O) = {p, q} := by
    refine exists_pair_union (S₀ := range (G.endPoint σ h₃.1 h₃.2)) hclV (hclW.union hclE)
      (((hfin h₁).union (hfin h₃)).union hO) ?_ ?_ ?_ (fun x hx => ?_) fun x hx => ?_
    · rw [inter_union_distrib_left, ← inter_inter_distrib_left, ← inter_inter_distrib_left,
        (G.disjoint_disc _ _ hvw).inter_eq, inter_empty, empty_union, inter_comm (G.disc _),
        strip_inter_disc_ends G hvw, hC.2.1]
    · rw [disjoint_left]
      rintro _ ⟨k, rfl⟩ (⟨-, hx⟩ | ⟨-, hx⟩)
      exacts [hvw (hf.ends_left.symm.trans (endPoint_mem_disc_iff.1 hx)),
        hf.fst_ne.2.1 (endPoint_mem_strip_iff.1 hx)]
    · rw [disjoint_left]
      rintro _ ⟨h, hh, -, k, rfl⟩ ⟨-, hx⟩
      exact hvw ((endPoint_mem_disc_iff.1 hx).symm.trans (Finset.mem_filter.1 hh).2)
    · have hne₂ : ∀ {h}, h ∈ G.halfEdges (G.ends h₃.1 h₃.2) → Fin (σ h.1) → h = h₁ ∨ h = h₃ :=
        fun {h} hh j => by
          rw [hf.eq] at hh
          simp only [Finset.mem_insert, Finset.mem_singleton] at hh
          rcases hh with rfl | rfl | rfl
          exacts [Or.inl rfl, (hσ₂ ▸ j).elim0, Or.inr rfl]
      have hver : G.vertexPoints σ (G.ends h₃.1 h₃.2) =
          range (G.endPoint σ h₁.1 h₁.2) ∪ range (G.endPoint σ h₃.1 h₃.2) := by
        refine Subset.antisymm ?_ (union_subset ?_ ?_)
        · rintro _ ⟨h, hh, j, rfl⟩
          rcases hne₂ hh j with rfl | rfl
          exacts [Or.inl ⟨j, rfl⟩, Or.inr ⟨j, rfl⟩]
        · rintro _ ⟨j, rfl⟩
          exact ⟨h₁, by simp [hf.eq], j, rfl⟩
        · rintro _ ⟨j, rfl⟩
          exact ⟨h₃, by simp [hf.eq], j, rfl⟩
      obtain ⟨h, hh, h', hh', hne, j, j', hj⟩ := hC.2.2.2 _ (by rw [hf.card]; norm_num) x hx
      rw [hver] at hj
      rcases hne₂ hh j with rfl | rfl <;> rcases hne₂ hh' j' with rfl | rfl
      · exact (hne rfl).elim
      · exact ⟨_, ⟨j, rfl⟩, _, fun h5 => hne ((G.endPoint_eq_iff σ).1 h5).1, hj⟩
      · exact ⟨_, ⟨j', rfl⟩, _, fun h5 => hne ((G.endPoint_eq_iff σ).1 h5).1.symm,
          hj.trans (pair_comm _ _)⟩
      · exact (hne rfl).elim
    · rw [union_comm (range _)]
      exact s₁ x hx
  have hends : ∀ b, G.ends h₁.1 b ≠ G.ends h₃.1 !h₃.2 := fun b h => by
    rcases Bool.eq_or_eq_not b h₁.2 with rfl | rfl
    exacts [hvw (hf.ends_left.symm.trans h), hf.ends_ne_ends_not h]
  have s₃ := exists_pair_union (A := C ∩ edgeStrip G h₁.1) (S := range (G.endPoint σ h₁.1 !h₁.2))
    (S₀ := range (G.endPoint σ h₁.1 h₁.2)) (S' := O) (hcl (isCompact_strip G h₁.1))
    (hclV.union (hclW.union hclE)) (((hfin (h₁.1, !h₁.2)).union (hfin h₁)).union hO)
    (by
      rw [inter_union_distrib_left, inter_union_distrib_left, ← inter_inter_distrib_left,
        ← inter_inter_distrib_left, ← inter_inter_distrib_left,
        (disjoint_strip_disc G hends).inter_eq, (disjoint_strip_strip G hf.fst_ne.2.1).inter_eq,
        inter_empty, union_empty, union_empty, ← hf.ends_left,
        strip_inter_disc_ends G hf.fst_ne.2.2, hC.2.1])
    (by
      rw [disjoint_left]
      rintro _ ⟨k, rfl⟩ (⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩)
      exacts [hf.fst_ne.2.2 (hf.ends_left.trans (endPoint_mem_disc_iff.1 hx).symm),
        hends _ (endPoint_mem_disc_iff.1 hx), hf.fst_ne.2.1 (endPoint_mem_strip_iff.1 hx)])
    (by
      rw [disjoint_left]
      rintro _ ⟨h, hh, -, k, rfl⟩ ⟨-, hx⟩
      exact hends h.2 (by rw [← endPoint_mem_strip_iff.1 hx, (Finset.mem_filter.1 hh).2]))
    (fun x hx => by
      obtain ⟨j, hj⟩ := exists_endPoint_of_id hC hD hx !h₁.2
      rw [Bool.not_not] at hj
      exact ⟨_, ⟨j, rfl⟩, _, fun h5 => Bool.not_ne_self _
        (congrArg Prod.snd ((G.endPoint_eq_iff σ).1 h5).1), hj⟩) s₂
  rw [hQ, inter_union_distrib_left, inter_union_distrib_left, inter_union_distrib_left] at hx ⊢
  rw [forkMarks, union_comm {x | _}]
  exact s₃ x hx

end FurtherTheorems.GraphLikeBasis
