/-
The itinerary of a curve through the cells of a banded graph.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Pairing
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Walk

/-!
# Itineraries of curves through the cells of a banded graph

A system of curves in the surface of a banded graph meets the ends of the strips in the ends of
strands, and joins these in pairs in every cell; tangle states are examples.  A core of the system,
an arc or a loop, passes finitely many marked points and between two of them stays in one cell, as
two cells share only marked points of the system.  At an inner marked point it passes from one cell
to the other: the component of the system in each of the two cells contains a second marked point,
so it is not a point.  Consecutive marked points are partners in their cell, so the itinerary is
determined by its start.

## Main definitions

* `FurtherTheory.ColouredRelUnique.IsCellSystem`: a system of curves through the cells.
* `FurtherTheory.ColouredRelUnique.IsPaired`: two systems that join the same ends.

## Main results

* `FurtherTheory.ColouredRelUnique.isPaired_of_isTangleState`: tangle states of the same diagrams
  join the same ends.

* `FurtherTheory.ColouredRelUnique.exists_isFullWalk`: a core has an itinerary.
* `FurtherTheory.ColouredRelUnique.IsFullWalk.agree`: two itineraries with one start agree.
* `FurtherTheory.ColouredRelUnique.IsFullWalk.turns_base`: at the base point of a loop the cell
  changes too.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.StripGraph

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C C' : Set F}

/-- The closed disc of a vertex or the closed strip of an edge. -/
abbrev closedCell (G : StripGraph F nV nE) (c : Fin nV ⊕ Fin nE) : Set F :=
  c.elim G.disc fun e => G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1)

/-- The ends of strands in a cell. -/
abbrev cellMarks (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (c : Fin nV ⊕ Fin nE) : Set F :=
  c.elim (G.vertexPoints colour) fun e => range (G.diagramPoint colour e)

/-- The ends of strands. -/
def marks (G : StripGraph F nV nE) (colour : Fin nE → ℕ) : Set F :=
  {x | ∃ e b k, x = G.endPoint colour e b k}

/-- The cells of which the surface cut off at the points consists. -/
def InSurface (G : StripGraph F nV nE) (c : Fin nV ⊕ Fin nE) : Prop :=
  c.elim (fun v => (G.halfEdges v).card ≠ 1) fun _ => True

/-- There are finitely many ends of strands. -/
theorem finite_marks : (marks G colour).Finite :=
  (finite_range fun i : Σ e : Fin nE, Bool × Fin (colour e) =>
    G.endPoint colour i.1 i.2.1 i.2.2).subset fun _ ⟨e, b, k, h⟩ => ⟨⟨e, b, k⟩, h.symm⟩

/-- The ends of strands in a cell are ends of strands. -/
theorem cellMarks_subset (c : Fin nV ⊕ Fin nE) : cellMarks G colour c ⊆ marks G colour := by
  rcases c with v | e
  · rintro _ ⟨h, -, k, rfl⟩
    exact ⟨h.1, h.2, k, rfl⟩
  · rintro _ ⟨k | k, rfl⟩
    exacts [⟨e, false, k, rfl⟩, ⟨e, true, k, rfl⟩]

/-- The set `C` is a **system of curves through the cells**: it meets the ends of the strips in the
ends of strands, and its part in each cell of the surface consists of components with two ends of
strands.  Two ends at one edge may be joined in the disc of a vertex. -/
structure IsCellSystem (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (C : Set F) : Prop where
  /-- The set meets the ends of the strips in the ends of strands. -/
  gate : ∀ e b, C ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 =
    range (G.endPoint colour e b)
  /-- A component of the part in a cell has two ends of strands. -/
  pair : ∀ c, InSurface G c → ∀ x ∈ C ∩ closedCell G c, ∃ p q, p ≠ q ∧
    connectedComponentIn (C ∩ closedCell G c) x ∩ cellMarks G colour c = {p, q}

/-- Two systems of curves through the cells **join the same ends** of strands in every cell. -/
structure IsPaired (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (C C' : Set F) : Prop where
  /-- The first is a system of curves through the cells. -/
  left : IsCellSystem G colour C
  /-- The second is a system of curves through the cells. -/
  right : IsCellSystem G colour C'
  /-- They join the same ends. -/
  same : ∀ c, InSurface G c → ∀ p ∈ cellMarks G colour c,
    connectedComponentIn (C ∩ closedCell G c) p ∩ cellMarks G colour c =
      connectedComponentIn (C' ∩ closedCell G c) p ∩ cellMarks G colour c

/-- The order of the two systems does not matter. -/
theorem IsPaired.symm (h : IsPaired G colour C C') : IsPaired G colour C' C :=
  ⟨h.right, h.left, fun c hc p hp => (h.same c hc p hp).symm⟩

/-- A system of curves through the cells contains the ends of the strands. -/
theorem IsCellSystem.endPoint_mem (hC : IsCellSystem G colour C) (e : Fin nE) (b : Bool)
    (k : Fin (colour e)) : G.endPoint colour e b k ∈ C :=
  ((hC.gate e b).symm ▸ mem_range_self k :
    G.endPoint colour e b k ∈ C ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1).1

/-- A tangle state is a system of curves through the cells. -/
theorem isCellSystem_of_isTangleState (hC : G.IsTangleState colour D C) :
    IsCellSystem G colour C := by
  refine ⟨hC.2.1, fun c hc x hx => ?_⟩
  rcases c with v | e
  · obtain ⟨h, -, h', -, hne, k, k', hk⟩ := hC.2.2.2 v hc x hx
    exact ⟨_, _, fun he => hne ((G.endPoint_eq_iff colour).1 he).1, hk⟩
  · obtain ⟨a, ha⟩ := hC.2.2.1 e x hx
    exact ⟨_, _, fun he => (D e).2.2.1 a (G.diagramPoint_injective colour e he).symm, ha⟩

/-- Two tangle states of the same diagrams join the same ends. -/
theorem isPaired_of_isTangleState [T2Space F] (hC : G.IsTangleState colour D C)
    (hC' : G.IsTangleState colour D C') (hCc : IsCompact C) (hCc' : IsCompact C') :
    IsPaired G colour C C' := by
  refine ⟨isCellSystem_of_isTangleState hC, isCellSystem_of_isTangleState hC',
    fun c hc p hp => ?_⟩
  rcases c with v | e
  · exact component_inter_vertexPoints_eq hC hC' hCc hCc' hc hp
  · exact component_inter_diagramPoint_eq hC hC' e hp

/-- An end of a strand in the surface of a cell is one of the ends of that cell. -/
theorem mem_cellMarks {x : F} (hx : x ∈ marks G colour) {c : Fin nV ⊕ Fin nE}
    (hxc : x ∈ closedCell G c) : x ∈ cellMarks G colour c := by
  obtain ⟨e, b, k, rfl⟩ := hx
  have hk : cableCentre (colour e) k ∈ Icc (-1 : ℝ) 1 :=
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  rcases c with v | e'
  · have hm : G.endPoint colour e b k ∈ {x | ∃ b', G.ends e b' = v ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
        G.strip e (if b' then 1 else 0, s) = x} := by
      rw [← G.strip_inter_disc]
      exact ⟨G.endPoint_mem_strip colour e b k, hxc⟩
    obtain ⟨b', hv, s, hs, he⟩ := hm
    obtain ⟨-, hq⟩ := G.strip_injective e e _ ⟨by cases b' <;> simp, hs⟩ _
      ⟨by cases b <;> simp, hk⟩ he
    have hb : b' = b := by
      have := congrArg Prod.fst hq
      cases b <;> cases b' <;> simp at this ⊢
    subst hb
    exact ⟨(e, b'), Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩, k, rfl⟩
  · obtain ⟨q, hq, he⟩ := hxc
    obtain ⟨rfl, -⟩ := G.strip_injective e' e q hq _ ⟨by cases b <;> simp, hk⟩ he
    cases b
    exacts [⟨Sum.inl k, rfl⟩, ⟨Sum.inr k, rfl⟩]

/-- The surface cut off at the points is the union of its cells. -/
theorem exists_cell_of_mem {x : F} (hx : x ∈ G.pointSurface) :
    ∃ c, InSurface G c ∧ x ∈ closedCell G c := by
  rcases hx with h | h
  · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 h
    exact ⟨.inl v, hv, hxv⟩
  · obtain ⟨e, he⟩ := mem_iUnion.1 h
    exact ⟨.inr e, trivial, he⟩

/-- Two cells share only ends of strands. -/
theorem cell_unique (hC : IsCellSystem G colour C) {x : F} (hx : x ∈ C)
    (hxm : x ∉ marks G colour) {c c' : Fin nV ⊕ Fin nE} (hc : x ∈ closedCell G c)
    (hc' : x ∈ closedCell G c') : c = c' := by
  have key : ∀ e v, x ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) → x ∈ G.disc v → False := by
    intro e v he hv
    have hm : x ∈ {x | ∃ b, G.ends e b = v ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
        G.strip e (if b then 1 else 0, s) = x} := by
      rw [← G.strip_inter_disc]
      exact ⟨he, hv⟩
    obtain ⟨b, -, s, hs, hsx⟩ := hm
    obtain ⟨k, hk⟩ : x ∈ range (G.endPoint colour e b) := (hC.gate e b) ▸ ⟨hx, s, hs, hsx⟩
    exact hxm ⟨e, b, k, hk.symm⟩
  rcases c with v | e <;> rcases c' with w | e'
  · by_contra h
    exact disjoint_left.1 (G.disjoint_disc v w fun he => h (congrArg _ he)) hc hc'
  · exact (key e' v hc' hc).elim
  · exact (key e w hc hc').elim
  · obtain ⟨q, hq, rfl⟩ := hc
    obtain ⟨q', hq', he⟩ := hc'
    exact congrArg _ (G.strip_injective e e' q hq q' hq' he.symm).1

/-- A core of a tangle state: an arc or loop, apart from the rest of the state, which meets
points only in its ends. -/
structure IsCore (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (C : Set F) (γ : ℝ → F) :
    Prop where
  /-- The core is continuous. -/
  continuousOn : ContinuousOn γ (Icc 0 1)
  /-- It is injective but for a return at the last time. -/
  injOn_left : InjOn γ (Ico 0 1)
  /-- It is injective but for a return to the first point. -/
  injOn_right : InjOn γ (Ioc 0 1)
  /-- The rest of the state is closed and apart. -/
  rest : ∃ R, IsClosed R ∧ C = γ '' Icc 0 1 ∪ R ∧ Disjoint (γ '' Icc 0 1) R
  /-- The inner points lie inside. -/
  mem_interior : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∈ interior G.pointSurface
  /-- The inner points are no coloured points. -/
  card_ne : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ e b k, γ s = G.endPoint colour e b k →
    (G.halfEdges (G.ends e b)).card ≠ 1
  /-- It begins at a marked point. -/
  start : γ 0 ∈ marks G colour
  /-- It ends at a marked point. -/
  finish : γ 1 ∈ marks G colour

/-- The itinerary of a core, with all the marked points that it passes. -/
structure IsFullWalk (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (C : Set F) {N : ℕ}
    (t : Fin (N + 1) → ℝ) (cell : Fin N → Fin nV ⊕ Fin nE) (γ : ℝ → F) : Prop
    extends IsGateWalk G colour t cell γ where
  /-- The closed pieces lie in their cells. -/
  mem_closed : ∀ k : Fin N, ∀ s ∈ Icc (t k.castSucc) (t k.succ), γ s ∈ closedCell G (cell k)
  /-- The cells belong to the surface. -/
  inSurface : ∀ k, InSurface G (cell k)
  /-- All marked points passed are listed. -/
  complete : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ marks G colour → ∃ k, t k = s
  /-- Consecutive points are partners in their cell. -/
  pair : ∀ k : Fin N, γ (t k.castSucc) ≠ γ (t k.succ) ∧
    connectedComponentIn (C ∩ closedCell G (cell k)) (γ (t k.castSucc)) ∩
        cellMarks G colour (cell k) =
      {γ (t k.castSucc), γ (t k.succ)}

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Cells are compact. -/
theorem isCompact_closedCell (c : Fin nV ⊕ Fin nE) : IsCompact (closedCell G c) := by
  rcases c with v | e
  · obtain ⟨h⟩ := G.disc_homeomorph v
    have : CompactSpace (G.disc v) := h.symm.compactSpace
    exact isCompact_iff_compactSpace.2 this
  · exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (G.contMDiffOn_strip e).continuousOn

omit [IsManifold (𝓡 2) ∞ F] in
/-- An inner point of the surface in just one cell is in its open cell. -/
theorem mem_openCell_of (hC : IsCellSystem G colour C)
    {x : F} (hx : x ∈ C) (hxm : x ∉ marks G colour) (hxi : x ∈ interior G.pointSurface)
    {c : Fin nV ⊕ Fin nE} (hxc : x ∈ closedCell G c) : x ∈ openCell G c := by
  have hopen : IsOpen (interior G.pointSurface ∩ ⋂ d ∈ {d | d ≠ c}, (closedCell G d)ᶜ) :=
    isOpen_interior.inter ((toFinite _).isOpen_biInter fun d _ =>
      (isCompact_closedCell d).isClosed.isOpen_compl)
  refine mem_interior.2 ⟨_, fun y hy => ?_, hopen,
    hxi, mem_iInter₂.2 fun d hd hxd => hd (cell_unique hC hx hxm hxd hxc)⟩
  obtain ⟨d, -, hyd⟩ := exists_cell_of_mem (interior_subset hy.1)
  by_cases h : d = c
  · exact h ▸ hyd
  · exact absurd hyd (mem_iInter₂.1 hy.2 d h)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A connected subset of a set which is cut into two closed parts stays in the part it meets. -/
theorem subset_of_meets {K A R : Set F} (hK : IsPreconnected K) (hA : IsClosed A)
    (hR : IsClosed R) (hKAR : K ⊆ A ∪ R) (hd : ∀ y ∈ K, y ∈ A → y ∉ R) {x : F} (hxK : x ∈ K)
    (hxA : x ∈ A) : K ⊆ A := fun y hy => by
  by_contra hyA
  obtain ⟨z, hzK, hzA, hzR⟩ := isPreconnected_closed_iff.1 hK A R hA hR hKAR ⟨x, hxK, hxA⟩
    ⟨y, hy, (hKAR hy).resolve_left hyA⟩
  exact hd z hzK hzA hzR

omit [IsManifold (𝓡 2) ∞ F] in
/-- At a marked point the state passes from the strip to the disc. -/
theorem turns_at (hC : IsCellSystem G colour C) {γ : ℝ → F} {a a' s₀ : ℝ}
    {R : Set F} (hR : IsClosed R) (hcov : C ⊆ γ '' Ioo a a' ∪ R) (hxR : γ s₀ ∉ R)
    {c c' : Fin nV ⊕ Fin nE}
    (hl : ∀ s ∈ Ioo a s₀, γ s ∈ C ∧ γ s ∈ closedCell G c ∧ γ s ∉ marks G colour)
    (hr : ∀ s ∈ Ioo s₀ a', γ s ∈ C ∧ γ s ∈ closedCell G c' ∧ γ s ∉ marks G colour)
    {e : Fin nE} {b : Bool} {k : Fin (colour e)} (hx : γ s₀ = G.endPoint colour e b k)
    (hv : (G.halfEdges (G.ends e b)).card ≠ 1) : Turns G colour c c' (γ s₀) := by
  have key : ∀ d, InSurface G d → γ s₀ ∈ closedCell G d → d = c ∨ d = c' := by
    intro d hd hxd
    have hxC : γ s₀ ∈ C ∩ closedCell G d := ⟨hx ▸ hC.endPoint_mem e b k, hxd⟩
    obtain ⟨p, q, hpq, hK⟩ := hC.pair d hd _ hxC
    set K := connectedComponentIn (C ∩ closedCell G d) (γ s₀)
    obtain ⟨s, hs, hsne, hsd⟩ : ∃ s ∈ Ioo a a', s ≠ s₀ ∧ γ s ∈ closedCell G d := by
      by_contra hno
      push Not at hno
      have hsub : K ⊆ {γ s₀} := by
        refine subset_of_meets isPreconnected_connectedComponentIn isClosed_singleton hR
          (fun y hy => ?_) (fun y _ hy => by rw [mem_singleton_iff.1 hy]; exact hxR)
          (mem_connectedComponentIn hxC) rfl
        obtain ⟨hyC, hyd⟩ := connectedComponentIn_subset _ _ hy
        rcases hcov hyC with ⟨s, hs, rfl⟩ | hyR
        · rcases eq_or_ne s s₀ with rfl | hne
          · exact Or.inl rfl
          · exact absurd hyd (hno s hs hne)
        · exact Or.inr hyR
      have hp : p ∈ K :=
        ((hK.symm ▸ mem_insert p {q} : p ∈ K ∩ cellMarks G colour d)).1
      have hq : q ∈ K :=
        ((hK.symm ▸ mem_insert_of_mem p rfl : q ∈ K ∩ cellMarks G colour d)).1
      exact hpq ((hsub hp).trans (hsub hq).symm)
    rcases lt_or_gt_of_ne hsne with h | h
    · obtain ⟨h1, h2, h3⟩ := hl s ⟨hs.1, h⟩
      exact Or.inl (cell_unique hC h1 h3 hsd h2)
    · obtain ⟨h1, h2, h3⟩ := hr s ⟨h, hs.2⟩
      exact Or.inr (cell_unique hC h1 h3 hsd h2)
  have he : γ s₀ ∈ closedCell G (.inr e) := hx ▸ G.endPoint_mem_strip colour e b k
  have hd : γ s₀ ∈ closedCell G (.inl (G.ends e b)) :=
    hx ▸ G.strip_end_mem_disc e b (Ioo_subset_Icc_self (cableCentre_mem_Ioo k))
  refine ⟨e, b, k, hx, hv, ?_⟩
  rcases key (.inr e) trivial he with h1 | h1 <;>
    rcases key (.inl (G.ends e b)) hv hd with h2 | h2
  · exact absurd (h1.trans h2.symm) Sum.inr_ne_inl
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h2.symm, h1.symm⟩
  · exact absurd (h1.trans h2.symm) Sum.inr_ne_inl

omit [IsManifold (𝓡 2) ∞ F] in
/-- **A core has an itinerary.** -/
theorem exists_isFullWalk (hC : IsCellSystem G colour C) {γ : ℝ → F}
    (hγ : IsCore G colour C γ) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (cell : Fin N → Fin nV ⊕ Fin nE),
      0 < N ∧ IsFullWalk G colour C t cell γ := by
  obtain ⟨R, hR, hCeq, hdR⟩ := hγ.rest
  have hsubC : γ '' Icc 0 1 ⊆ C := hCeq ▸ subset_union_left
  have hinj : ∀ {r r' : ℝ}, r ∈ Icc (0 : ℝ) 1 → r' ∈ Icc (0 : ℝ) 1 → γ r = γ r' → r < r' →
      r = 0 ∧ r' = 1 := fun {r r'} hr hr' h hlt => by
    constructor
    · by_contra h0
      exact hlt.ne (hγ.injOn_right ⟨lt_of_le_of_ne hr.1 (Ne.symm h0), hr.2⟩
        ⟨hr.1.trans_lt hlt, hr'.2⟩ h)
    · by_contra h1
      exact hlt.ne (hγ.injOn_left ⟨hr.1, hlt.trans_le hr'.2⟩
        ⟨hr'.1, lt_of_le_of_ne hr'.2 h1⟩ h)
  have hSf : {s ∈ Icc (0 : ℝ) 1 | γ s ∈ marks G colour}.Finite := by
    refine ((Finite.of_finite_image ?_ (f := γ) (s := {s ∈ Ico (0 : ℝ) 1 | γ s ∈ marks G colour})
      (hγ.injOn_left.mono fun s hs => hs.1)).union (finite_singleton 1)).subset fun s hs => ?_
    · exact finite_marks.subset (image_subset_iff.2 fun s hs => hs.2)
    · rcases eq_or_lt_of_le hs.1.2 with h | h
      exacts [Or.inr h, Or.inl ⟨⟨hs.1.1, h⟩, hs.2⟩]
  set S := hSf.toFinset with hSdef
  have h0S : (0 : ℝ) ∈ S := hSf.mem_toFinset.2 ⟨left_mem_Icc.2 zero_le_one, hγ.start⟩
  have h1S : (1 : ℝ) ∈ S := hSf.mem_toFinset.2 ⟨right_mem_Icc.2 zero_le_one, hγ.finish⟩
  have hcard : 1 < S.card := Finset.one_lt_card.2 ⟨0, h0S, 1, h1S, zero_ne_one⟩
  obtain ⟨N, hN⟩ : ∃ N, S.card = N + 1 := ⟨S.card - 1, by omega⟩
  let t : Fin (N + 1) → ℝ := S.orderEmbOfFin hN
  have hmono : StrictMono t := (S.orderEmbOfFin hN).strictMono
  have hrange : ∀ s, s ∈ S ↔ ∃ k, t k = s := fun s => by
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S hN, mem_range]
  have ht01 : ∀ k, t k ∈ Icc (0 : ℝ) 1 ∧ γ (t k) ∈ marks G colour := fun k =>
    hSf.mem_toFinset.1 ((hrange _).2 ⟨k, rfl⟩)
  have hzero : t 0 = 0 := by
    obtain ⟨k, hk⟩ := (hrange 0).1 h0S
    exact le_antisymm (hk ▸ hmono.monotone (Fin.zero_le k)) (ht01 0).1.1
  have hlast : t (Fin.last N) = 1 := by
    obtain ⟨k, hk⟩ := (hrange 1).1 h1S
    exact le_antisymm (ht01 _).1.2 (hk ▸ hmono.monotone (Fin.le_last k))
  have hcompl : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ marks G colour → ∃ k, t k = s := fun s hs hm =>
    (hrange s).1 (hSf.mem_toFinset.2 ⟨hs, hm⟩)
  have hbetween : ∀ k : Fin N, ∀ s ∈ Ioo (t k.castSucc) (t k.succ),
      s ∈ Ioo (0 : ℝ) 1 ∧ γ s ∉ marks G colour := fun k s hs => by
    have h01 : s ∈ Ioo (0 : ℝ) 1 :=
      ⟨(ht01 _).1.1.trans_lt hs.1, hs.2.trans_le (ht01 _).1.2⟩
    refine ⟨h01, fun hm => ?_⟩
    obtain ⟨i, rfl⟩ := hcompl s (Ioo_subset_Icc_self h01) hm
    have h1 := hmono.lt_iff_lt.1 hs.1
    have h2 := hmono.lt_iff_lt.1 hs.2
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  have hcell : ∀ k : Fin N, ∃ c, InSurface G c ∧
      ∀ s ∈ Ioo (t k.castSucc) (t k.succ), γ s ∈ closedCell G c := by
    intro k
    have hlt : t k.castSucc < t k.succ := hmono Fin.castSucc_lt_succ
    set m := (t k.castSucc + t k.succ) / 2
    have hm : m ∈ Ioo (t k.castSucc) (t k.succ) := ⟨by simp only [m]; linarith,
      by simp only [m]; linarith⟩
    obtain ⟨c, hc, hmc⟩ := exists_cell_of_mem
      (interior_subset (hγ.mem_interior m (hbetween k m hm).1))
    refine ⟨c, hc, fun s hs => ?_⟩
    refine subset_of_meets (isPreconnected_Ioo.image γ (hγ.continuousOn.mono fun r hr =>
        Ioo_subset_Icc_self (hbetween k r hr).1))
      (isCompact_closedCell c).isClosed
      (R := ⋃ d ∈ {d | d ≠ c}, closedCell G d)
      (((toFinite {d | d ≠ c}).isClosed_biUnion fun d _ => (isCompact_closedCell d).isClosed))
      ?_ ?_ (mem_image_of_mem γ hm) hmc (mem_image_of_mem γ hs)
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨d, -, hd⟩ := exists_cell_of_mem
        (interior_subset (hγ.mem_interior r (hbetween k r hr).1))
      rcases eq_or_ne d c with rfl | hdc
      exacts [Or.inl hd, Or.inr (mem_iUnion₂.2 ⟨d, hdc, hd⟩)]
    · rintro _ ⟨r, hr, rfl⟩ hrc hrd
      obtain ⟨d, hdc, hd⟩ := mem_iUnion₂.1 hrd
      exact hdc (cell_unique hC (hsubC (mem_image_of_mem γ (Ioo_subset_Icc_self
        (hbetween k r hr).1))) (hbetween k r hr).2 hd hrc)
  choose cell hcs hcm using hcell
  have hclosed : ∀ k : Fin N, ∀ s ∈ Icc (t k.castSucc) (t k.succ),
      γ s ∈ closedCell G (cell k) := by
    intro k s hs
    have hlt : t k.castSucc < t k.succ := hmono Fin.castSucc_lt_succ
    have hI : Icc (t k.castSucc) (t k.succ) ⊆ Icc 0 1 :=
      Icc_subset_Icc (ht01 _).1.1 (ht01 _).1.2
    rw [← closure_Ioo hlt.ne] at hs
    have hmem := ((hγ.continuousOn.mono hI).mono (closure_Ioo hlt.ne).subset).image_closure
      (mem_image_of_mem γ hs)
    exact (isCompact_closedCell (cell k)).isClosed.closure_subset_iff.2
      (image_subset_iff.2 (hcm k)) hmem
  have hne : ∀ k : Fin N, γ (t k.castSucc) ≠ γ (t k.succ) := by
    intro k he
    obtain ⟨h0, h1⟩ := hinj (ht01 _).1 (ht01 _).1 he (hmono Fin.castSucc_lt_succ)
    have hk0 : k.castSucc = 0 := hmono.injective (h0.trans hzero.symm)
    have hk1 : k.succ = Fin.last N := hmono.injective (h1.trans hlast.symm)
    have hxC : γ (t k.castSucc) ∈ C ∩ closedCell G (cell k) :=
      ⟨hsubC (mem_image_of_mem γ (ht01 _).1),
        hclosed k _ (left_mem_Icc.2 (hmono Fin.castSucc_lt_succ).le)⟩
    obtain ⟨p, q, hpq, hK⟩ := hC.pair _ (hcs k) _ hxC
    have hsub : connectedComponentIn (C ∩ closedCell G (cell k)) (γ (t k.castSucc)) ⊆
        γ '' Icc 0 1 :=
      subset_of_meets isPreconnected_connectedComponentIn
        (isCompact_Icc.image_of_continuousOn hγ.continuousOn).isClosed hR
        (fun y hy => hCeq ▸ (connectedComponentIn_subset _ _ hy).1)
        (fun y _ hy => disjoint_left.1 hdR hy) (mem_connectedComponentIn hxC)
        (mem_image_of_mem γ (ht01 _).1)
    have hall : ∀ z ∈ connectedComponentIn (C ∩ closedCell G (cell k)) (γ (t k.castSucc)) ∩
        cellMarks G colour (cell k), z = γ (t k.castSucc) := by
      rintro z ⟨hz, hzm⟩
      obtain ⟨s, hs, rfl⟩ := hsub hz
      obtain ⟨i, rfl⟩ := hcompl s hs (cellMarks_subset _ hzm)
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · rw [hzero, h0]
      · have hN1 : N = 1 := by
          simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last,
            Fin.val_zero] at hk0 hk1
          omega
        rw [show j.succ = k.succ from Fin.ext (by simp only [Fin.val_succ]; omega)]
        exact he.symm
    exact hpq ((hall p (hK.symm ▸ mem_insert p {q})).trans
      (hall q (hK.symm ▸ mem_insert_of_mem p rfl)).symm)
  refine ⟨N, t, cell, by omega, ⟨hmono, hzero, hlast, fun k => ?_, fun k s hs => ?_,
    fun k k' hkk => ?_⟩, hclosed, hcs, hcompl, fun k => ⟨hne k, ?_⟩⟩
  · obtain ⟨e, b, i, h⟩ := (ht01 k).2
    exact ⟨e, b, i, h⟩
  · obtain ⟨hs01, hsm⟩ := hbetween k s hs
    exact mem_openCell_of hC (hsubC (mem_image_of_mem γ (Ioo_subset_Icc_self hs01))) hsm
      (hγ.mem_interior s hs01) (hcm k s hs)
  · have hmid : k.succ = k'.castSucc := Fin.ext (by simpa using hkk)
    have ha : t k.castSucc < t k'.castSucc := hmid ▸ hmono Fin.castSucc_lt_succ
    have hb : t k'.castSucc < t k'.succ := hmono Fin.castSucc_lt_succ
    have hin : t k'.castSucc ∈ Ioo (0 : ℝ) 1 :=
      ⟨(ht01 _).1.1.trans_lt ha, hb.trans_le (ht01 _).1.2⟩
    obtain ⟨e, b, i, hx⟩ := (ht01 k'.castSucc).2
    refine turns_at hC (a := t k.castSucc) (a' := t k'.succ)
      (R := R ∪ γ '' (Icc 0 (t k.castSucc) ∪ Icc (t k'.succ) 1))
      (hR.union ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn
        (hγ.continuousOn.mono (union_subset (Icc_subset_Icc le_rfl (ht01 _).1.2)
          (Icc_subset_Icc (ht01 _).1.1 le_rfl)))).isClosed)
      (fun y hy => ?_) ?_ (fun s hs => ?_) (fun s hs => ?_) hx (hγ.card_ne _ hin e b i hx)
    · rw [hCeq] at hy
      rcases hy with ⟨s, hs, rfl⟩ | hy
      · rcases le_or_gt s (t k.castSucc) with h | h
        · exact Or.inr (Or.inr (mem_image_of_mem γ (Or.inl ⟨hs.1, h⟩)))
        · rcases le_or_gt (t k'.succ) s with h' | h'
          · exact Or.inr (Or.inr (mem_image_of_mem γ (Or.inr ⟨h', hs.2⟩)))
          · exact Or.inl (mem_image_of_mem γ ⟨h, h'⟩)
      · exact Or.inr (Or.inl hy)
    · rintro (h | ⟨r, hr, he⟩)
      · exact disjoint_left.1 hdR (mem_image_of_mem γ (Ioo_subset_Icc_self hin)) h
      · rcases hr with hr | hr
        · exact (hr.2.trans_lt ha).ne (hγ.injOn_left ⟨hr.1, (hr.2.trans_lt ha).trans hin.2⟩
            ⟨hin.1.le, hin.2⟩ he)
        · exact (hb.trans_le hr.1).ne' (hγ.injOn_right ⟨hin.1.trans (hb.trans_le hr.1), hr.2⟩
            ⟨hin.1, hin.2.le⟩ he)
    · have hs' : s ∈ Ioo (t k.castSucc) (t k.succ) := ⟨hs.1, hmid ▸ hs.2⟩
      exact ⟨hsubC (mem_image_of_mem γ (Ioo_subset_Icc_self (hbetween k s hs').1)),
        hcm k s hs', (hbetween k s hs').2⟩
    · exact ⟨hsubC (mem_image_of_mem γ (Ioo_subset_Icc_self (hbetween k' s hs).1)),
        hcm k' s hs, (hbetween k' s hs).2⟩
  · set x := γ (t k.castSucc)
    set y := γ (t k.succ)
    have hlt : t k.castSucc < t k.succ := hmono Fin.castSucc_lt_succ
    have hI : γ '' Icc (t k.castSucc) (t k.succ) ⊆ C ∩ closedCell G (cell k) := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hsubC (mem_image_of_mem γ (Icc_subset_Icc (ht01 _).1.1 (ht01 _).1.2 hs)),
        hclosed k s hs⟩
    have hxC : x ∈ C ∩ closedCell G (cell k) := hI (mem_image_of_mem γ (left_mem_Icc.2 hlt.le))
    have hyK : y ∈ connectedComponentIn (C ∩ closedCell G (cell k)) x :=
      (isPreconnected_Icc.image γ (hγ.continuousOn.mono
        (Icc_subset_Icc (ht01 _).1.1 (ht01 _).1.2))).subset_connectedComponentIn
        (mem_image_of_mem γ (left_mem_Icc.2 hlt.le)) hI
        (mem_image_of_mem γ (right_mem_Icc.2 hlt.le))
    obtain ⟨p, q, -, hK⟩ := hC.pair _ (hcs k) _ hxC
    have hx : x ∈ ({p, q} : Set F) := hK ▸ ⟨mem_connectedComponentIn hxC,
      mem_cellMarks (ht01 _).2 hxC.2⟩
    have hy : y ∈ ({p, q} : Set F) := hK ▸ ⟨hyK,
      mem_cellMarks (ht01 _).2 (hI (mem_image_of_mem γ (right_mem_Icc.2 hlt.le))).2⟩
    rw [hK]
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd (hx.trans hy.symm) (hne k)
    · rw [hx, hy]
    · rw [hx, hy, pair_comm]
    · exact absurd (hx.trans hy.symm) (hne k)

variable {N N' : ℕ} {t : Fin (N + 1) → ℝ} {t' : Fin (N' + 1) → ℝ}
  {cell : Fin N → Fin nV ⊕ Fin nE} {cell' : Fin N' → Fin nV ⊕ Fin nE} {γ γ' : ℝ → F}

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- A turn determines the next cell. -/
theorem turns_unique {c d d' : Fin nV ⊕ Fin nE} {x : F} (h : Turns G colour c d x)
    (h' : Turns G colour c d' x) : d = d' := by
  obtain ⟨e, b, k, hx, -, h1⟩ := h
  obtain ⟨e', b', k', hx', -, h1'⟩ := h'
  obtain ⟨heb, -⟩ := (G.endPoint_eq_iff colour).1 (hx.symm.trans hx')
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 heb
  rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;> rcases h1' with ⟨hc', hd'⟩ | ⟨hc', hd'⟩
  · rw [hd, hd']
  · simp [hc] at hc'
  · simp [hc] at hc'
  · rw [hd, hd']

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- **Two itineraries with one start agree as far as both go.** -/
theorem IsFullWalk.agree (hC : IsPaired G colour C C') (hw : IsFullWalk G colour C t cell γ)
    (hw' : IsFullWalk G colour C' t' cell' γ') (h0 : γ 0 = γ' 0)
    (hc0 : ∀ (hN : 0 < N) (hN' : 0 < N'), cell ⟨0, hN⟩ = cell' ⟨0, hN'⟩) :
    ∀ (k : ℕ) (hk : k < N + 1) (hk' : k < N' + 1), γ (t ⟨k, hk⟩) = γ' (t' ⟨k, hk'⟩) ∧
      ∀ (h : k < N) (h' : k < N'), cell ⟨k, h⟩ = cell' ⟨k, h'⟩ := by
  intro k
  induction k with
  | zero =>
    intro hk hk'
    exact ⟨by rw [Fin.zero_eta, Fin.zero_eta, hw.zero, hw'.zero, h0], hc0⟩
  | succ k ih =>
    intro hk hk'
    obtain ⟨hp, hc⟩ := ih (by omega) (by omega)
    have hkN : k < N := by omega
    have hkN' : k < N' := by omega
    have hc := hc hkN hkN'
    obtain ⟨hne, hK⟩ := hw.pair ⟨k, hkN⟩
    obtain ⟨hne', hK'⟩ := hw'.pair ⟨k, hkN'⟩
    rw [← hc] at hK'
    change γ (t ⟨k, _⟩) ≠ γ (t ⟨k + 1, _⟩) at hne
    change γ' (t' ⟨k, _⟩) ≠ γ' (t' ⟨k + 1, _⟩) at hne'
    change connectedComponentIn _ (γ (t ⟨k, _⟩)) ∩ _ = {γ (t ⟨k, _⟩), γ (t ⟨k + 1, _⟩)} at hK
    change connectedComponentIn _ (γ' (t' ⟨k, _⟩)) ∩ _ =
      {γ' (t' ⟨k, _⟩), γ' (t' ⟨k + 1, _⟩)} at hK'
    have hpm : γ (t ⟨k, by omega⟩) ∈ cellMarks G colour (cell ⟨k, hkN⟩) :=
      (hK.symm.subset (mem_insert _ _)).2
    rw [hC.same _ (hw.inSurface _) _ hpm, hp, hK'] at hK
    have hq : γ' (t' ⟨k + 1, hk'⟩) ∈
        ({γ' (t' ⟨k, by omega⟩), γ (t ⟨k + 1, hk⟩)} : Set F) :=
      hK ▸ mem_insert_of_mem _ rfl
    have heq : γ (t ⟨k + 1, hk⟩) = γ' (t' ⟨k + 1, hk'⟩) := by
      rcases hq with h | h
      · exact absurd h.symm hne'
      · exact h.symm
    refine ⟨heq, fun h h' => ?_⟩
    have h1 := hw.turn ⟨k, hkN⟩ ⟨k + 1, h⟩ rfl
    have h2 := hw'.turn ⟨k, hkN'⟩ ⟨k + 1, h'⟩ rfl
    change Turns G colour _ _ (γ (t ⟨k + 1, hk⟩)) at h1
    change Turns G colour _ _ (γ' (t' ⟨k + 1, hk'⟩)) at h2
    rw [← heq, ← hc] at h2
    exact turns_unique h1 h2

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- Between two times an itinerary passes no marked point. -/
theorem IsFullWalk.not_mark (hw : IsFullWalk G colour C t cell γ) (i : Fin N) :
    ∀ s ∈ Ioo (t i.castSucc) (t i.succ), γ s ∉ marks G colour := by
  intro s hs hm
  have h0 := hw.strictMono.monotone (Fin.zero_le i.castSucc)
  have hl := hw.strictMono.monotone (Fin.le_last i.succ)
  rw [hw.zero] at h0
  rw [hw.last] at hl
  obtain ⟨j, rfl⟩ := hw.complete s ⟨h0.trans hs.1.le, hs.2.le.trans hl⟩ hm
  have h1 := hw.strictMono.lt_iff_lt.1 hs.1
  have h2 := hw.strictMono.lt_iff_lt.1 hs.2
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2
  omega

omit [IsManifold (𝓡 2) ∞ F] in
/-- **At the base point of a loop the cell changes too.** -/
theorem IsFullWalk.turns_base (hC : IsCellSystem G colour C) (hper : ∀ s, γ (s + 1) = γ s)
    (hγ : IsCore G colour C γ) (hw : IsFullWalk G colour C t cell γ) {k₀ kl : Fin N}
    (hk₀ : (k₀ : ℕ) = 0) (hkl : (kl : ℕ) + 1 = N) {e : Fin nE} {b : Bool}
    {k : Fin (colour e)} (hx : γ 0 = G.endPoint colour e b k)
    (hv : (G.halfEdges (G.ends e b)).card ≠ 1) :
    2 ≤ N ∧ Turns G colour (cell kl) (cell k₀) (γ 0) := by
  have hz : k₀.castSucc = 0 := Fin.ext (by simpa using hk₀)
  have hl : kl.succ = Fin.last N := Fin.ext (by simpa using hkl)
  have h10 : γ 1 = γ 0 := by simpa using hper 0
  have hN2 : 2 ≤ N := by
    by_contra h
    have hkk : k₀ = kl := Fin.ext (by omega)
    have := (hw.pair k₀).1
    rw [hz, hw.zero, hkk, hl, hw.last, h10] at this
    exact this rfl
  refine ⟨hN2, ?_⟩
  obtain ⟨R, hR, hCeq, hdR⟩ := hγ.rest
  have hsubC : γ '' Icc 0 1 ⊆ C := hCeq ▸ subset_union_left
  have htI : ∀ i, t i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨hw.zero ▸ hw.strictMono.monotone (Fin.zero_le i),
      hw.last ▸ hw.strictMono.monotone (Fin.le_last i)⟩
  have ha : t kl.castSucc < 1 := hw.last ▸ hl ▸ hw.strictMono Fin.castSucc_lt_succ
  have hb : 0 < t k₀.succ := hw.zero ▸ hz ▸ hw.strictMono Fin.castSucc_lt_succ
  have hnot := hw.not_mark
  refine turns_at hC (s₀ := 0) (a := t kl.castSucc - 1) (a' := t k₀.succ)
    (R := R ∪ γ '' Icc (t k₀.succ) (t kl.castSucc))
    (hR.union (isCompact_Icc.image_of_continuousOn
      (hγ.continuousOn.mono (Icc_subset_Icc (htI _).1 (htI _).2))).isClosed)
    (fun y hy => ?_) ?_ (fun s hs => ?_) (fun s hs => ?_) hx hv
  · rw [hCeq] at hy
    rcases hy with ⟨s, hs, rfl⟩ | hy
    · rcases lt_or_ge s (t k₀.succ) with h | h
      · exact Or.inl (mem_image_of_mem γ ⟨by linarith [hs.1], h⟩)
      · rcases le_or_gt s (t kl.castSucc) with h' | h'
        · exact Or.inr (Or.inr (mem_image_of_mem γ ⟨h, h'⟩))
        · refine Or.inl ⟨s - 1, ⟨by linarith, by linarith [hs.2]⟩, ?_⟩
          rw [← hper (s - 1), sub_add_cancel]
    · exact Or.inr (Or.inl hy)
  · rintro (h | ⟨r, hr, he⟩)
    · exact disjoint_left.1 hdR (mem_image_of_mem γ (left_mem_Icc.2 zero_le_one)) h
    · exact (hb.trans_le hr.1).ne' (hγ.injOn_left ⟨(hb.trans_le hr.1).le, hr.2.trans_lt ha⟩
        ⟨le_rfl, one_pos⟩ he)
  · have hs' : s + 1 ∈ Ioo (t kl.castSucc) (t kl.succ) := by
      rw [hl, hw.last]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← hper s]
    exact ⟨hsubC (mem_image_of_mem γ ⟨(htI _).1.trans hs'.1.le, hs'.2.le.trans (htI _).2⟩),
      hw.mem_closed kl _ (Ioo_subset_Icc_self hs'), hnot kl _ hs'⟩
  · have hs' : s ∈ Ioo (t k₀.castSucc) (t k₀.succ) := by
      rw [hz, hw.zero]
      exact hs
    exact ⟨hsubC (mem_image_of_mem γ ⟨hs.1.le, hs.2.le.trans (htI _).2⟩),
      hw.mem_closed k₀ _ (Ioo_subset_Icc_self hs'), hnot k₀ _ hs'⟩

end FurtherTheory.ColouredRelUnique

end
