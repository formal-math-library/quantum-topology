/-
The annuli of a ribbon graph in an oriented manifold.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.RibbonGraph.InManifoldFigure

/-!
# The annuli of a ribbon graph in an oriented manifold

The annuli of a ribbon graph, as sets of points of the manifold, do not depend on how the graph is
drawn.

## Main definitions and results

* `Published2.RibbonGraph.annuli T`: the annuli of the ribbon graph `T`, each as a set of points.
* `Published2.RibbonGraph.map_nhds_chart`: the embedding of a drawing is open.
* `Published2.RibbonGraph.subset_edge_of_isPreconnected`: a connected part of a ribbon graph that
  meets an annulus lies on it.
* `Published2.RibbonGraph.edge_eq_of_mem`: in two drawings of one graph the ribbons through a point
  are one annulus as soon as one of them is an annulus.
* `Published2.RibbonGraph.mem_annuli_graph_iff`: the annuli of the graph of a drawing are its edges
  with attached ends.
* `Published2.RibbonGraph.turnDrawing`: a drawing with the directions of some annuli reversed.
* `Published2.RibbonGraph.exists_drawing_reverse`: a ribbon graph stays one when the tangent vectors
  along some annuli are reversed.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace Published2.RibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The annuli of a ribbon graph in an oriented manifold, each given by the set of the points of its
core: the edges with attached ends of the drawings of the graph. -/
def annuli (T : InManifold C o) : Set (Set M) :=
  {K | ∃ P : InManifold.Drawing C o, P.graph = T ∧ ∃ r, P.diagram.graph.annular r = true ∧
    P.edge r = K}

/-- The points of a ribbon of a diagram are points of the diagram. -/
theorem strand_mem_support {A B : Boundary C} (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : D.strand r s ∈ D.support :=
  Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)

/-- The points of a ribbon of a drawing lie on its edge. -/
theorem chart_strand_mem_edge (P : InManifold.Drawing C o) (r : Fin P.diagram.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : P.chart (P.diagram.strand r s) ∈ P.edge r :=
  ⟨_, mem_image_of_mem _ hs, rfl⟩

/-- The embedding of a drawing is open: it carries the neighbourhoods of a point of its domain to
those of the image. -/
theorem map_nhds_chart (P : InManifold.Drawing C o) {p : ℝ × ℝ × ℝ} (hp : p ∈ P.nhd) :
    Filter.map P.chart (𝓝 p) = 𝓝 (P.chart p) := by
  obtain ⟨A, hA, -⟩ := P.preservesAt_chart p hp
  have hsrc : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    inferInstanceAs (FiniteDimensional ℝ (ℝ × ℝ × ℝ))
  have hfin : FiniteDimensional ℝ (TangentSpace I (P.chart p)) := A.finiteDimensional
  have hE : FiniteDimensional ℝ E := hfin
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := I)
    (f := P.chart) (n := ∞) (by simp) BoundarylessManifold.isInteriorPoint ?_ ?_).map_nhds_eq'
  · filter_upwards [P.isOpen_nhd.mem_nhds hp] with y hy
    exact (P.contMDiffOn_chart y hy).contMDiffAt (P.isOpen_nhd.mem_nhds hy)
  · rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart p) = ⇑A from funext fun v => (hA v).symm]
    exact A.bijective

/-- The embedding of a drawing carries open parts of its domain to open sets. -/
theorem isOpen_image_chart (P : InManifold.Drawing C o) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hUP : U ⊆ P.nhd) : IsOpen (P.chart '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← map_nhds_chart P (hUP hp)]
  exact Filter.image_mem_map (hU.mem_nhds hp)

/-- An annulus of a diagram has no point in common with a coupon. -/
theorem strand_ne_plaque {A B : Boundary C} (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (κ : Fin D.graph.coupons)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) : D.strand r s ≠ D.plaque κ q := fun h => by
  obtain ⟨e, top, hl, -⟩ := D.strand_plaque r κ s q hs hq h
  exact D.graph.annular_not_leg r e κ top hr hl

/-- **An annulus is separated from the rest of the graph**: a connected set of points of a ribbon
graph that meets an annulus lies on this annulus. -/
theorem subset_edge_of_isPreconnected (P : InManifold.Drawing C o)
    {r : Fin P.diagram.graph.ribbons} (hr : P.diagram.graph.annular r = true) {K : Set M}
    (hK : IsPreconnected K) (hsub : K ⊆ P.graph.carrier) (hmeet : (K ∩ P.edge r).Nonempty) :
    K ⊆ P.edge r := by
  -- disjoint open sets about the points of the annulus and about the rest of the diagram
  set S : Set (ℝ × ℝ × ℝ) := P.diagram.strand r '' Icc 0 1 with hS
  set R : Set (ℝ × ℝ × ℝ) := (⋃ ρ ∈ {ρ | ρ ≠ r}, P.diagram.strand ρ '' Icc 0 1) ∪
    ⋃ c, P.diagram.plaque c '' unitSquare with hR
  have hSR : P.diagram.support ⊆ S ∪ R := by
    rintro p (hp | hp)
    · obtain ⟨ρ, hρ⟩ := mem_iUnion.1 hp
      rcases eq_or_ne ρ r with rfl | h
      · exact Or.inl hρ
      · exact Or.inr (Or.inl (mem_biUnion h hρ))
    · exact Or.inr (Or.inr hp)
  have hScomp : IsCompact S := isCompact_Icc.image (P.diagram.strand_contDiff r).continuous
  have hRcomp : IsCompact R :=
    (toFinite _).isCompact_biUnion (fun ρ _ =>
      isCompact_Icc.image (P.diagram.strand_contDiff ρ).continuous) |>.union
      (isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).image
        (P.diagram.plaque_contDiff c).continuous)
  have hdisj : Disjoint S R := by
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ (hp | hp)
    · obtain ⟨ρ, hρ, t', ht', heq⟩ := mem_iUnion₂.1 hp
      exact hρ (P.diagram.strand_injective ρ r t' t ht' ht heq).1
    · obtain ⟨κ, q, hq, heq⟩ := mem_iUnion.1 hp
      exact strand_ne_plaque P.diagram hr ht κ hq heq.symm
  obtain ⟨U, V, hU, hV, hSU, hRV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hScomp hRcomp hdisj
  -- their images separate the annulus from the rest of the graph
  have hK' : K ⊆ P.chart '' (U ∩ P.nhd) ∪ P.chart '' (V ∩ P.nhd) := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hsub hx
    have hn := P.support_subset_nhd hp
    rcases hSR hp with h | h
    · exact Or.inl ⟨p, ⟨hSU h, hn⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨hRV h, hn⟩, rfl⟩
  have hUV' : Disjoint (P.chart '' (U ∩ P.nhd)) (P.chart '' (V ∩ P.nhd)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    exact Set.disjoint_left.1 hUV hp.1 (P.injOn_chart hq.2 hp.2 hqp ▸ hq.1)
  obtain ⟨y, hy, _, ⟨t, ht, rfl⟩, rfl⟩ := hmeet
  have hKU := hK.subset_left_of_subset_union
    (isOpen_image_chart P (hU.inter P.isOpen_nhd) inter_subset_right)
    (isOpen_image_chart P (hV.inter P.isOpen_nhd) inter_subset_right) hUV' hK'
    ⟨_, hy, _, ⟨hSU (mem_image_of_mem _ ht), P.support_subset_nhd (strand_mem_support _ _ ht)⟩, rfl⟩
  intro x hx
  obtain ⟨p, hp, rfl⟩ := hsub hx
  obtain ⟨q, hq, hqp⟩ := hKU hx
  have hqp' := P.injOn_chart hq.2 (P.support_subset_nhd hp) hqp
  subst hqp'
  exact ⟨_, (hSR hp).resolve_right fun h => Set.disjoint_left.1 hUV hq.1 (hRV h), rfl⟩

/-- The edge of a ribbon of a drawing lies in the graph. -/
theorem edge_subset_carrier (P : InManifold.Drawing C o) (r : Fin P.diagram.graph.ribbons) :
    P.edge r ⊆ P.graph.carrier :=
  image_mono fun _ ⟨_, hs, h⟩ => h ▸ strand_mem_support P.diagram r hs

/-- **The annuli do not depend on the drawing.**  If two drawings draw the same graph and a ribbon
of the first, which is an annulus, meets a ribbon of the second in the manifold, then the second
ribbon is an annulus as well. -/
theorem annular_of_mem {P P' : InManifold.Drawing C o} (hP : P'.graph = P.graph)
    {r : Fin P.diagram.graph.ribbons} (hr : P.diagram.graph.annular r = true)
    {r' : Fin P'.diagram.graph.ribbons} (h : (P'.edge r' ∩ P.edge r).Nonempty) :
    P'.diagram.graph.annular r' = true := by
  by_contra hr'
  rw [Bool.not_eq_true] at hr'
  -- the ribbon of the second drawing ends on a coupon
  obtain ⟨c, top, hleg⟩ : ∃ c top, (r', false) ∈ P'.diagram.graph.legs c top := by
    by_contra hno
    push Not at hno
    obtain ⟨top, a, ha, -⟩ := P'.diagram.free_end (r', false) ⟨hr', hno⟩
    cases top <;> exact notMem_empty a ha
  obtain ⟨xs, -, hxs, hall⟩ := P'.diagram.legs_attached c top
  obtain ⟨x, hx, hat⟩ : ∃ x ∈ xs, IsLegAt (P'.diagram.strand r') (P'.diagram.framing r')
      (P'.diagram.plaque c) false top x := by
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hleg
    have hlen := hall.length_eq
    refine ⟨xs[i]'(hlen ▸ hi), List.getElem_mem _, ?_⟩
    have := hall.get hi (hlen ▸ hi)
    simpa [hget] using this
  -- this end lies on the annulus and on a coupon of the first drawing
  have hlev : ∀ b : Bool, level b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [level]
  have hq : (x, level top) ∈ unitSquare := ⟨Ioo_subset_Icc_self (hxs x hx), hlev top⟩
  have hw : (P'.chart ∘ unitSquare.domRestrict (P'.diagram.plaque c),
      Arrow.mk (P'.diagram.colouring.coupon c)) ∈ P.graph.coupons :=
    congrArg InManifold.coupons hP ▸ ⟨_, ⟨c, rfl⟩, rfl, IsSameCoupon.refl _⟩
  obtain ⟨_, ⟨κ, rfl⟩, -, hsame⟩ := hw
  obtain ⟨q, hqeq⟩ : P'.chart (P'.diagram.plaque c (x, level top)) ∈
      range (P.chart ∘ unitSquare.domRestrict (P.diagram.plaque κ)) :=
    hsame.range_eq ▸ mem_range_self (⟨(x, level top), hq⟩ : unitSquare)
  obtain ⟨_, ⟨s, hs, rfl⟩, hseq⟩ := subset_edge_of_isPreconnected P hr
    (P'.isEdge r').isPreconnected (hP ▸ edge_subset_carrier P' r') h
    (chart_strand_mem_edge P' r' (hlev false))
  have hpl : P.diagram.plaque κ q ∈ P.nhd :=
    P.support_subset_nhd (Or.inr (mem_iUnion.2 ⟨κ, mem_image_of_mem _ q.2⟩))
  refine strand_ne_plaque P.diagram hr hs κ q.2 (P.injOn_chart
    (P.support_subset_nhd (strand_mem_support _ r hs)) hpl (hseq.trans (Eq.trans ?_ hqeq.symm)))
  exact congrArg P'.chart hat.1

/-- In two drawings of one graph an annulus of the first and a ribbon of the second that meets it
are the same set of points. -/
theorem edge_eq_of_mem {P P' : InManifold.Drawing C o} (hP : P'.graph = P.graph)
    {r : Fin P.diagram.graph.ribbons} (hr : P.diagram.graph.annular r = true)
    {r' : Fin P'.diagram.graph.ribbons} (h : (P'.edge r' ∩ P.edge r).Nonempty) :
    P'.edge r' = P.edge r :=
  Subset.antisymm
    (subset_edge_of_isPreconnected P hr (P'.isEdge r').isPreconnected
      (hP ▸ edge_subset_carrier P' r') h)
    (subset_edge_of_isPreconnected P' (annular_of_mem hP hr h) (P.isEdge r).isPreconnected
      (hP ▸ edge_subset_carrier P r) (inter_comm _ _ ▸ h))

/-- The annuli of the graph of a drawing are its edges with attached ends. -/
theorem mem_annuli_graph_iff (P : InManifold.Drawing C o) {K : Set M} :
    K ∈ annuli P.graph ↔ ∃ r, P.diagram.graph.annular r = true ∧ P.edge r = K := by
  refine ⟨?_, fun h => ⟨P, rfl, h⟩⟩
  rintro ⟨P', hP', r', hr', rfl⟩
  -- a point of the annulus lies on a ribbon of the drawing
  obtain ⟨z, hz, hz1, -⟩ := (hP' ▸ P'.isEdge r').exists_mem_strands
    (chart_strand_mem_edge P' r' ⟨le_rfl, zero_le_one⟩)
  obtain ⟨r, hr, -⟩ := P.exists_mem_edge_of_mem_strands hz
  have hmeet : (P.edge r ∩ P'.edge r').Nonempty :=
    ⟨z.1, hr, hz1 ▸ chart_strand_mem_edge P' r' ⟨le_rfl, zero_le_one⟩⟩
  exact ⟨r, annular_of_mem hP'.symm hr' hmeet, edge_eq_of_mem hP'.symm hr' hmeet⟩

/-- Two annuli of a ribbon graph with a common point are equal. -/
theorem eq_of_mem_annuli {T : InManifold C o} {K K' : Set M} (hK : K ∈ annuli T)
    (hK' : K' ∈ annuli T) {x : M} (hx : x ∈ K) (hx' : x ∈ K') : K = K' := by
  obtain ⟨P, rfl, r, hr, rfl⟩ := hK
  obtain ⟨r', -, rfl⟩ := (mem_annuli_graph_iff P).1 hK'
  rw [P.eq_of_mem_edge hx hx']

/-- A point of the annulus `K` lies on an annulus of the set `S` exactly when `K` belongs to `S`. -/
theorem mem_sUnion_annuli_iff {T : InManifold C o} {S : Set (Set M)} {K : Set M}
    (hK : K ∈ annuli T) {x : M} (hx : x ∈ K) : x ∈ ⋃₀ (annuli T ∩ S) ↔ K ∈ S :=
  ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ => eq_of_mem_annuli hK h1 hx h3 ▸ h2, fun h => ⟨K, ⟨hK, h⟩, hx⟩⟩

/-- A ribbon graph without coupons is made of annuli. -/
theorem annular_of_coupons_eq_empty (P : InManifold.Drawing C o) (h : P.graph.coupons = ∅)
    (r : Fin P.diagram.graph.ribbons) : P.diagram.graph.annular r = true := by
  by_contra hr
  rw [Bool.not_eq_true] at hr
  obtain ⟨top, a, ha, -⟩ := P.diagram.free_end (r, false) ⟨hr, fun κ _ _ =>
    notMem_empty (P.chart ∘ unitSquare.domRestrict (P.diagram.plaque κ),
      Arrow.mk (P.diagram.colouring.coupon κ))
      (h.subset ⟨_, ⟨κ, rfl⟩, rfl, IsSameCoupon.refl _⟩)⟩
  cases top <;> exact notMem_empty a ha

/-- A point of a ribbon of a drawing lies on an annulus of the set `S` exactly when the ribbon is an
annulus and belongs to `S`. -/
theorem chart_strand_mem_iff (P : InManifold.Drawing C o) (S : Set (Set M))
    (r : Fin P.diagram.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    P.chart (P.diagram.strand r s) ∈ ⋃₀ (annuli P.graph ∩ S) ↔
      P.diagram.graph.annular r = true ∧ P.edge r ∈ S := by
  constructor
  · rintro ⟨_, ⟨hK, hS⟩, hx⟩
    obtain ⟨r', hr', rfl⟩ := (mem_annuli_graph_iff P).1 hK
    obtain rfl := P.eq_of_mem_edge hx (chart_strand_mem_edge P r hs)
    exact ⟨hr', hS⟩
  · exact fun h => ⟨_, ⟨⟨P, rfl, r, h.1, rfl⟩, h.2⟩, chart_strand_mem_edge P r hs⟩

/-- A ribbon graph with the directions of some of its ribbons reversed. -/
def turn (Γ : RibbonGraphB) (t : Fin Γ.ribbons → Bool) : RibbonGraphB :=
  { Γ with dir := fun r => Γ.dir r != t r }

/-- Reversing the directions of annuli does not change the objects carried by the coupons. -/
theorem baseColour_turn (Γ : RibbonGraphB) {t : Fin Γ.ribbons → Bool}
    (ht : ∀ r, t r = true → Γ.annular r = true) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons)
    (top : Bool) : (turn Γ t).baseColour col c top = Γ.baseColour col c top := by
  refine congrArg tensorList (List.map_congr_left fun b hb => ?_)
  have h : t b.1 = false := by
    by_contra h
    exact Γ.annular_not_leg b.1 b.2 c top (ht _ (Bool.not_eq_false _ ▸ h)) hb
  simp [legColour, upward, turn, h]

/-- A diagram with the directions of some of its annuli reversed: the same curves and squares. -/
def turnDiagram {A B : Boundary C} (D : Diagram A B) (t : Fin D.graph.ribbons → Bool)
    (ht : ∀ r, t r = true → D.graph.annular r = true) : Diagram A B where
  graph := turn D.graph t
  colouring := ⟨D.colouring.ribbon, fun c => eqToHom (baseColour_turn _ ht _ c false) ≫
    D.colouring.coupon c ≫ eqToHom (baseColour_turn _ ht _ c true).symm⟩
  strand := D.strand
  framing := D.framing
  plaque := D.plaque
  boundary_covered := D.boundary_covered
  plaque_upward := D.plaque_upward
  strand_contDiff := D.strand_contDiff
  framing_contDiff := D.framing_contDiff
  plaque_contDiff := D.plaque_contDiff
  framing_independent := D.framing_independent
  plaque_immersion := D.plaque_immersion
  annular_periodic := D.annular_periodic
  strand_injective := D.strand_injective
  plaque_injective := D.plaque_injective
  strand_plaque := D.strand_plaque
  legs_attached := D.legs_attached
  strand_mem_openCube := D.strand_mem_openCube
  plaque_mem_openCube := D.plaque_mem_openCube
  free_end b hb := by
    have h : t b.1 = false := by
      by_contra h
      exact Bool.false_ne_true (hb.1.symm.trans (ht _ (Bool.not_eq_false _ ▸ h)))
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end b hb
    exact ⟨top, a, ha, h1, by simpa [turn, upward, h] using h2, h3⟩

/-- Reversing the directions of annuli does not change the coupons. -/
theorem couponFigure_turnDiagram {A B : Boundary C} (D : Diagram A B)
    {t : Fin D.graph.ribbons → Bool} (ht : ∀ r, t r = true → D.graph.annular r = true) :
    (turnDiagram D t ht).couponFigure = D.couponFigure := by
  have key : ∀ {X X' Y Y' : C} (hX : X' = X) (hY : Y = Y') (f : X ⟶ Y),
      Arrow.mk (eqToHom hX ≫ f ≫ eqToHom hY) = Arrow.mk f := by
    rintro X _ Y _ rfl rfl f
    simp
  exact congrArg range (funext fun _ => Prod.ext rfl (key _ _ _))

/-- A drawing with the directions of some of its annuli reversed. -/
def turnDrawing (P : InManifold.Drawing C o) (t : Fin P.diagram.graph.ribbons → Bool)
    (ht : ∀ r, t r = true → P.diagram.graph.annular r = true) : InManifold.Drawing C o :=
  InManifold.Drawing.mk (turnDiagram P.diagram t ht) P.nhd P.chart P.isOpen_nhd P.support_subset_nhd
    P.contMDiffOn_chart P.injOn_chart P.preservesAt_chart

/-- A drawing with the directions of some of its annuli reversed draws the same coupons. -/
theorem coupons_turnDrawing (P : InManifold.Drawing C o) {t : Fin P.diagram.graph.ribbons → Bool}
    (ht : ∀ r, t r = true → P.diagram.graph.annular r = true) :
    (turnDrawing P t ht).graph.coupons = P.graph.coupons :=
  congrArg (fun W : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C) =>
    {w : (unitSquare → M) × Arrow C | ∃ w₀ ∈ W, w.2 = w₀.2 ∧ IsSameCoupon (P.chart ∘ w₀.1) w.1})
    (couponFigure_turnDiagram P.diagram ht)

open Classical in
/-- The ribbons of a graph of a drawing with the directions of the annuli of the set `S` reversed:
the tangent vectors along these annuli are reversed. -/
theorem strands_turnDrawing (P : InManifold.Drawing C o) (S : Set (Set M))
    {t : Fin P.diagram.graph.ribbons → Bool}
    (ht : ∀ r, t r = true ↔ P.diagram.graph.annular r = true ∧ P.edge r ∈ S) :
    (turnDrawing P t fun r hr => ((ht r).1 hr).1).graph.strands =
      (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C =>
        if z.1 ∈ ⋃₀ (annuli P.graph ∩ S) then ⟨z.1, -z.2.1, z.2.2⟩ else z) ''
          P.graph.strands := by
  have key : ∀ (r : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → ∀ a b c : ℝ,
      (if P.chart (P.diagram.strand r s) ∈ ⋃₀ (annuli P.graph ∩ S) then
        (⟨P.chart (P.diagram.strand r s),
          -mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
            ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
            (b • P.diagram.framing r s + c • deriv (P.diagram.strand r) s),
          P.diagram.colouring.ribbon r⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) else
        ⟨P.chart (P.diagram.strand r s),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
            ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s),
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
            (b • P.diagram.framing r s + c • deriv (P.diagram.strand r) s),
          P.diagram.colouring.ribbon r⟩) =
      ⟨P.chart (P.diagram.strand r s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
          ((a * outward (P.diagram.graph.dir r != t r)) • deriv (P.diagram.strand r) s),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
          (b • P.diagram.framing r s + c • deriv (P.diagram.strand r) s),
        P.diagram.colouring.ribbon r⟩ := by
    intro r s hs a b c
    have hiff := chart_strand_mem_iff P S r hs
    set L : (ℝ × ℝ × ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I P.chart (P.diagram.strand r s)
    split_ifs with h
    · refine sigma_tangent_ext rfl (Prod.ext ?_ rfl)
      show -L ((a * outward (P.diagram.graph.dir r)) • deriv (P.diagram.strand r) s) =
        L ((a * outward (P.diagram.graph.dir r != t r)) • deriv (P.diagram.strand r) s)
      rw [(ht r).2 (hiff.1 h), ← map_neg, ← neg_smul, ← mul_neg]
      cases P.diagram.graph.dir r <;> simp [outward]
    · have h' : t r = false := Bool.eq_false_iff.2 fun hr => h (hiff.2 ((ht r).1 hr))
      rw [h', Bool.bne_false]
  ext z
  rw [InManifold.Drawing.mem_strands_graph_iff]
  constructor
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, P.mem_strands_graph_iff.2 ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, key r s hs a b c⟩
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := P.mem_strands_graph_iff.1 hz
    exact ⟨r, s, hs, a, ha, b, hb, c, key r s hs a b c⟩

open Classical in
/-- When the tangent vectors over a set `A` are reversed, those at the points of `A` change their
sign. -/
theorem mem_image_reverse_of_mem {T : InManifold C o} {A : Set M} {x : M} (hx : x ∈ A)
    {τ n : TangentSpace I x} {X : C} :
    (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈
        (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C =>
          if z.1 ∈ A then ⟨z.1, -z.2.1, z.2.2⟩ else z) '' T.strands ↔
      (⟨x, -τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands := by
  refine ⟨?_, fun h => ⟨_, h, (if_pos hx).trans (sigma_tangent_ext rfl
    (Prod.ext (neg_neg _) rfl))⟩⟩
  rintro ⟨⟨y, τ', n', X'⟩, hz, hzx⟩
  by_cases hy : y ∈ A
  · cases (if_pos hy).symm.trans hzx
    exact (neg_neg τ').symm ▸ hz
  · cases (if_neg hy).symm.trans hzx
    exact absurd hx hy

open Classical in
/-- When the tangent vectors over a set `A` are reversed, those at the other points stay. -/
theorem mem_image_reverse_of_notMem {T : InManifold C o} {A : Set M} {x : M} (hx : x ∉ A)
    {τ n : TangentSpace I x} {X : C} :
    (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈
        (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C =>
          if z.1 ∈ A then ⟨z.1, -z.2.1, z.2.2⟩ else z) '' T.strands ↔
      (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands := by
  refine ⟨?_, fun h => ⟨_, h, if_neg hx⟩⟩
  rintro ⟨⟨y, τ', n', X'⟩, hz, hzx⟩
  by_cases hy : y ∈ A
  · cases (if_pos hy).symm.trans hzx
    exact absurd hy hx
  · cases (if_neg hy).symm.trans hzx
    exact hz

/-- Two ribbon graphs that run in opposite directions at a point are different. -/
theorem ne_of_neg_mem_strands {T T' : InManifold C o} {x : M} {τ n n' : TangentSpace I x} {X X' : C}
    (h : (⟨x, τ, n, X⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T.strands)
    (h' : (⟨x, -τ, n', X'⟩ : Σ x : M, TangentSpace I x × TangentSpace I x × C) ∈ T'.strands) :
    T' ≠ T := by
  rintro rfl
  obtain ⟨-, t, ht, hτ⟩ := T'.eq_of_mem_strands h h'
  have h0 := (LinearIndependent.pair_iff.1 (T'.linearIndependent_of_mem_strands h)) (1 + t) 0 (by
    rw [add_smul, one_smul, ← hτ, zero_smul, add_zero, add_neg_cancel])
  linarith [h0.1]

open Classical in
/-- A ribbon graph stays one when the tangent vectors along its annuli of the set `S` are reversed:
it can be drawn, as the graph itself with other directions. -/
theorem exists_drawing_reverse (S : Set (Set M)) (T : InManifold C o) :
    (T.carrier = ∅ ∧ (fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C =>
        if z.1 ∈ ⋃₀ (annuli T ∩ S) then ⟨z.1, -z.2.1, z.2.2⟩ else z) '' T.strands = ∅ ∧
      T.coupons = ∅) ∨
    ∃ P : InManifold.Drawing C o, P.chart '' P.diagram.support = T.carrier ∧
      Figure.image I P.chart P.diagram.figure =
        ((fun z : Σ x : M, TangentSpace I x × TangentSpace I x × C =>
          if z.1 ∈ ⋃₀ (annuli T ∩ S) then ⟨z.1, -z.2.1, z.2.2⟩ else z) '' T.strands,
        T.coupons) := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · exact Or.inl ⟨rfl, image_empty _, rfl⟩
  have ht : ∀ r, decide (P.diagram.graph.annular r = true ∧ P.edge r ∈ S) = true ↔
      P.diagram.graph.annular r = true ∧ P.edge r ∈ S := fun _ => decide_eq_true_iff
  exact Or.inr ⟨turnDrawing P _ fun r hr => ((ht r).1 hr).1, rfl,
    Prod.ext (strands_turnDrawing P S ht) (coupons_turnDrawing P fun r hr => ((ht r).1 hr).1)⟩

end Published2.RibbonGraph
