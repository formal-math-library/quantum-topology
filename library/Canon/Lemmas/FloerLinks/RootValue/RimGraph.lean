/-
The boundary of a piece of discs between webs of thickness one.
-/
import Canon.Lemmas.FloerLinks.Locality.ThinWebs
import Canon.Lemmas.FloerLinks.RootValue.DiscBoundary

/-!
# The boundary of a piece of discs

Let a foam realise a piece of discs between two webs of thickness one with the same segments
outside.  The segments inside in the two planes and the uprights over their ends on the rim make
up a graph in the piece all whose points have two branches, and each of its points goes to the
circle in the disc it is on.  A disc without a point of the graph would be a closed surface, and
one with two components of it would have a closed curve in the circle without a point.  So each
disc has one component of the graph, and their number depends on the two webs alone.

## Main definitions

* `FloerLinks.RootValue.IsDiscFoam`: a foam realises a piece of discs between thin webs.
* `FloerLinks.RootValue.rimGraph`: the graph on the boundary.
* `FloerLinks.RootValue.rimCount`: the number of its components.

## Main results

* `FloerLinks.RootValue.IsDiscFoam.inter_rimGraph`: **a disc has one component of the graph.**
* `FloerLinks.RootValue.rimCount_comm`: the count does not tell the two planes apart.
-/

open GlFoam GlFoam.Triangulation FoamCat FloerLinks.OneLine FloerLinks.Trace Set Filter
open scoped Topology

namespace FloerLinks.RootValue

set_option maxSynthPendingDepth 3

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {N : ℕ} {P : LocalTerm N} {W : FoamBetween Γ Γ'}

/-- The ends on the rim of the segments in the set. -/
def rimEnds (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Set (ℝ × ℝ) :=
  {p | p ∈ U ∧ IsEnd U Γ p}

/-- The points of the segments in the set. -/
def innerPart (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) : Set (ℝ × ℝ) :=
  ⋃ e ∈ {e | Γ.tail e ∈ U ∧ Γ.head e ∈ U}, segment ℝ (Γ.tail e) (Γ.head e)

/-- The segments in the set in both planes, with the uprights over their ends on the rim. -/
def rimGraph (U : Set (ℝ × ℝ)) (Γ Γ' : PlaneWeb) : Set Trace.Space :=
  innerPart U Γ ×ˢ {0} ∪ innerPart U Γ' ×ˢ {1} ∪ rimEnds U Γ ×ˢ Icc (0 : ℝ) 1

/-- The number of components of the graph. -/
noncomputable def rimCount (U : Set (ℝ × ℝ)) (Γ Γ' : PlaneWeb) : ℕ :=
  (connectedComponentIn (rimGraph U Γ Γ') '' rimGraph U Γ Γ').ncard

/-- An end on the rim is an end of a segment inside and of one that leaves. -/
theorem exists_outer_of_mem_rimEnds (hΓ : IsArcEnd U Γ) {p : ℝ × ℝ} (hp : p ∈ rimEnds U Γ) :
    ∃ e f, LeavesDisc U Γ e ∧ e ∈ Γ.segmentsThrough p ∧ f ∈ innerAt U Γ p ∧
      Γ.segmentsThrough p = {e, f} := by
  classical
  obtain ⟨hpU, f, hf⟩ := hp
  have hfm : f ∈ innerAt U Γ p := by simp [hf]
  obtain ⟨hfp, -⟩ := Finset.mem_filter.1 hfm
  have hdeg := Γ.degree p
    ((PlaneWeb.mem_segmentsThrough.1 hfp).imp (fun h => ⟨f, h⟩) fun h => ⟨f, h⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdeg
  obtain ⟨e, hep, hne⟩ := Finset.exists_mem_ne (s := Γ.segmentsThrough p)
    (by rcases hdeg with h | h <;> exact lt_of_lt_of_eq (by norm_num) h.symm) f
  have hout : LeavesDisc U Γ e := by
    by_contra hin
    rw [LeavesDisc, not_or, not_not, not_not] at hin
    have : e ∈ innerAt U Γ p := Finset.mem_filter.2 ⟨hep, hin⟩
    rw [hf, Finset.mem_singleton] at this
    exact hne this
  have hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
    rcases PlaneWeb.mem_segmentsThrough.1 hep with h | h <;> rw [← h]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  exact ⟨e, f, hout, hep, hfm, (innerAt_outer hΓ hpU hfm hout hpe).2.2⟩

/-- At an end of a segment of a thin web another segment ends. -/
theorem exists_other_of_thin (h : ∀ e, Γ.thickness e = 1) {p : ℝ × ℝ} {e : Fin Γ.numEdges}
    (he : p = Γ.tail e ∨ p = Γ.head e) : ∃ g, g ≠ e ∧ (p = Γ.tail g ∨ p = Γ.head g) := by
  rcases he with rfl | rfl
  · obtain ⟨g, hg⟩ := (Locality.exists_next_of_thin h e).2
    exact ⟨g, fun q => Γ.tail_ne_head e (by rw [← hg, q]), .inr hg.symm⟩
  · obtain ⟨g, hg⟩ := (Locality.exists_next_of_thin h e).1
    exact ⟨g, fun q => Γ.tail_ne_head e (by rw [← hg, q]), .inl hg.symm⟩

/-- Ends on the rim pass to a thin web with the same segments outside. -/
theorem rimEnds_subset (hΓ : IsArcEnd U Γ) (hΓ' : IsArcEnd U Γ')
    (h1 : ∀ e, Γ'.thickness e = 1) (hsame : outerSegments U Γ = outerSegments U Γ') :
    rimEnds U Γ ⊆ rimEnds U Γ' := by
  classical
  intro p hp
  obtain ⟨e, f, he, hep, hf, hall⟩ := exists_outer_of_mem_rimEnds hΓ hp
  obtain ⟨e₁, ht, hh⟩ := exists_sameSegment hsame he
  have he₁ : LeavesDisc U Γ' e₁ := by rwa [LeavesDisc, ht, hh]
  have hpe₁ : p = Γ'.tail e₁ ∨ p = Γ'.head e₁ := by
    rw [ht, hh]
    exact (PlaneWeb.mem_segmentsThrough.1 hep).imp Eq.symm fun h => Eq.symm h
  obtain ⟨g, hge, hg⟩ := exists_other_of_thin h1 hpe₁
  have hgin : g ∈ innerAt U Γ' p := by
    refine Finset.mem_filter.2 ⟨PlaneWeb.mem_segmentsThrough.2
      (hg.imp Eq.symm fun h => Eq.symm h), ?_⟩
    by_contra hin
    rw [not_and_or] at hin
    obtain ⟨g₀, ht₀, hh₀⟩ := exists_sameSegment hsame.symm hin
    have hg₀ : g₀ ∈ Γ.segmentsThrough p := PlaneWeb.mem_segmentsThrough.2 <| by
      rw [ht₀, hh₀]
      exact hg.imp Eq.symm fun h => Eq.symm h
    rw [hall, Finset.mem_insert, Finset.mem_singleton] at hg₀
    rcases hg₀ with rfl | rfl
    · exact hge (Γ'.eq_of_ends (by rw [← ht₀, ← hh₀, ht, hh]))
    · have := (Finset.mem_filter.1 hf).2
      rw [ht₀, hh₀] at this
      exact hin.elim (· this.1) (· this.2)
  exact ⟨hp.1, g, (innerAt_outer hΓ' hp.1 hgin he₁ (by
    rcases hpe₁ with h | h <;> rw [h]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _])).2.1⟩

/-- All but finitely many points of the open interval come near every point of the closed one. -/
theorem Icc_subset_closure_sdiff {B : Set ℝ} (hB : B.Finite) :
    Icc (0 : ℝ) 1 ⊆ closure (Ioo (0 : ℝ) 1 \ B) := by
  rw [← closure_Ioo zero_ne_one, Set.sdiff_eq]
  exact closure_minimal ((hB.countable.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo)
    isClosed_closure

/-- A segment at one height. -/
theorem segment_level (a b : ℝ × ℝ) (h : ℝ) :
    segment ℝ ((a, h) : Trace.Space) (b, h) = segment ℝ a b ×ˢ {h} := by
  rw [← Prod.image_mk_segment_left, Set.prod_singleton]

/-- An upright segment. -/
theorem segment_upright (p : ℝ × ℝ) (z z' : ℝ) :
    segment ℝ ((p, z) : Trace.Space) (p, z') = {p} ×ˢ uIcc z z' := by
  rw [← Prod.image_mk_segment_right, segment_eq_uIcc, Set.singleton_prod]

/-- A point of the segments inside at one height has two branches. -/
theorem exists_branches_level {Δ : PlaneWeb} (h1 : ∀ e, Δ.thickness e = 1) (hΔ : IsArcEnd U Δ)
    {h h' : ℝ} (hne : h ≠ h') {S : Set Trace.Space} (hlevel : innerPart U Δ ×ˢ {h} ⊆ S)
    (hup : ∀ p ∈ rimEnds U Δ, segment ℝ ((p, h) : Trace.Space) (p, h') ⊆ S) {q : ℝ × ℝ}
    (hq : q ∈ innerPart U Δ) :
    ∃ a b, a ≠ ((q, h) : Trace.Space) ∧ b ≠ (q, h) ∧ segment ℝ ((q, h) : Trace.Space) a ⊆ S ∧
      segment ℝ (q, h) b ⊆ S ∧ segment ℝ (q, h) a ∩ segment ℝ (q, h) b ⊆ {(q, h)} := by
  classical
  obtain ⟨e, he, hqe⟩ := mem_iUnion₂.1 hq
  have hne' : ∀ {a : ℝ × ℝ}, a ≠ q → ((a, h) : Trace.Space) ≠ (q, h) := fun ha e' =>
    ha (congrArg Prod.fst e')
  have hlev : ∀ {g : Fin Δ.numEdges} {a : ℝ × ℝ}, Δ.tail g ∈ U ∧ Δ.head g ∈ U →
      segment ℝ q a ⊆ segment ℝ (Δ.tail g) (Δ.head g) →
      segment ℝ ((q, h) : Trace.Space) (a, h) ⊆ S := fun hg ha => by
    rw [segment_level]
    exact (Set.prod_mono (ha.trans (subset_biUnion_of_mem
      (u := fun e => segment ℝ (Δ.tail e) (Δ.head e)) hg)) subset_rfl).trans hlevel
  have hmeet : ∀ {a b : ℝ × ℝ}, segment ℝ q a ∩ segment ℝ q b ⊆ {q} →
      segment ℝ ((q, h) : Trace.Space) (a, h) ∩ segment ℝ (q, h) (b, h) ⊆ {(q, h)} := by
    intro a b hab y hy
    rw [segment_level, segment_level] at hy
    exact Prod.ext (hab ⟨hy.1.1, hy.2.1⟩) hy.1.2
  by_cases hend : q = Δ.tail e ∨ q = Δ.head e
  · have halves : ∀ g, q = Δ.tail g ∨ q = Δ.head g →
        ∃ a, a ≠ q ∧ segment ℝ q a = segment ℝ (Δ.tail g) (Δ.head g) := by
      rintro g (rfl | rfl)
      · exact ⟨_, (Δ.tail_ne_head g).symm, rfl⟩
      · exact ⟨_, Δ.tail_ne_head g, segment_symm ℝ _ _⟩
    obtain ⟨a, ha, ea⟩ := halves e hend
    obtain ⟨g, hge, hg⟩ := exists_other_of_thin h1 hend
    obtain ⟨b, hb, eb⟩ := halves g hg
    by_cases hgin : Δ.tail g ∈ U ∧ Δ.head g ∈ U
    · refine ⟨(a, h), (b, h), hne' ha, hne' hb, hlev he ea.subset, hlev hgin eb.subset,
        hmeet ?_⟩
      rw [ea, eb]
      exact segments_inter_subset hge hend hg
    · have hqU : q ∈ U := by rcases hend with rfl | rfl <;> simp [he.1, he.2]
      have hem : e ∈ innerAt U Δ q := Finset.mem_filter.2
        ⟨PlaneWeb.mem_segmentsThrough.2 (hend.imp Eq.symm fun h => Eq.symm h), he⟩
      have hqg : q ∈ segment ℝ (Δ.tail g) (Δ.head g) := eb ▸ left_mem_segment ℝ _ _
      have hR : q ∈ rimEnds U Δ :=
        ⟨hqU, e, (innerAt_outer hΔ hqU hem (not_and_or.1 hgin) hqg).2.1⟩
      refine ⟨(a, h), (q, h'), hne' ha, fun e' => hne (congrArg Prod.snd e').symm,
        hlev he ea.subset, hup q hR, fun y hy => ?_⟩
      rw [segment_level, segment_upright] at hy
      exact Prod.ext hy.2.1 hy.1.2
  · push Not at hend
    exact ⟨(Δ.tail e, h), (Δ.head e, h), hne' hend.1.symm, hne' hend.2.symm,
      hlev he ((convex_segment _ _).segment_subset hqe (left_mem_segment ℝ _ _)),
      hlev he ((convex_segment _ _).segment_subset hqe (right_mem_segment ℝ _ _)),
      hmeet (halves_inter_subset hqe hend.1)⟩

/-- The branches at the points of a component stay in it. -/
theorem HasBranches.connectedComponentIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (h : HasBranches S) (x : E) : HasBranches (connectedComponentIn S x) := by
  intro p hp
  obtain ⟨a, b, ha, hb, hsa, hsb, hab⟩ := h p (connectedComponentIn_subset _ _ hp)
  have key : ∀ c, segment ℝ p c ⊆ S → segment ℝ p c ⊆ _root_.connectedComponentIn S x := by
    intro c hc
    rw [connectedComponentIn_eq hp]
    exact (convex_segment p c).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) hc
  exact ⟨a, b, ha, hb, key a hsa, key b hsb, hab⟩

/-- A foam that realises a piece of discs between thin webs with the same segments outside. -/
structure IsDiscFoam (U : Set (ℝ × ℝ)) (P : LocalTerm N) (W : FoamBetween Γ Γ') : Prop where
  /-- The set is strictly convex. -/
  strict : StrictConvex ℝ U
  /-- The set is closed. -/
  closed : IsClosed U
  /-- The foam realises the piece. -/
  realized : P.IsRealizedBy U W
  /-- The components of the piece are discs. -/
  discs : ∀ x ∈ P.support,
    Nonempty (connectedComponentIn P.support x ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)
  /-- The lower web ends in arcs in the set. -/
  arcs : IsArcEnd U Γ
  /-- The upper web ends in arcs in the set. -/
  arcsTop : IsArcEnd U Γ'
  /-- The lower web has thickness one. -/
  thin : ∀ e, Γ.thickness e = 1
  /-- The upper web has thickness one. -/
  thinTop : ∀ e, Γ'.thickness e = 1
  /-- The two webs have the same segments outside. -/
  outer : outerSegments U Γ = outerSegments U Γ'

namespace IsDiscFoam

variable (h : IsDiscFoam U P W)
include h

theorem walls : HasWalls U W :=
  hasWalls_of_isRealizedBy h.strict h.closed h.realized

theorem rimEnds_eq : rimEnds U Γ = rimEnds U Γ' :=
  (rimEnds_subset h.arcs h.arcsTop h.thinTop h.outer).antisymm
    (rimEnds_subset h.arcsTop h.arcs h.thin h.outer.symm)

/-- The graph has two branches at each point. -/
theorem hasBranches_rimGraph : HasBranches (rimGraph U Γ Γ') := by
  classical
  have up : ∀ p ∈ rimEnds U Γ, ∀ z z' : ℝ, z ∈ Icc (0 : ℝ) 1 → z' ∈ Icc (0 : ℝ) 1 →
      segment ℝ ((p, z) : Trace.Space) (p, z') ⊆ rimGraph U Γ Γ' := fun p hp z z' hz hz' => by
    rw [segment_upright]
    exact (Set.prod_mono (singleton_subset_iff.2 hp) (uIcc_subset_Icc hz hz')).trans
      subset_union_right
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have bottom : ∀ q ∈ innerPart U Γ, _ := fun q hq =>
    exists_branches_level h.thin h.arcs (zero_ne_one' ℝ)
      (subset_union_left.trans subset_union_left) (fun p hp => up p hp 0 1 h0 h1) hq
  have top : ∀ q ∈ innerPart U Γ', _ := fun q hq =>
    exists_branches_level h.thinTop h.arcsTop (one_ne_zero (α := ℝ))
      (subset_union_right.trans subset_union_left)
      (fun p hp => up p (h.rimEnds_eq ▸ hp) 1 0 h1 h0) hq
  have inner : ∀ {Δ : PlaneWeb} {p : ℝ × ℝ}, p ∈ rimEnds U Δ → p ∈ innerPart U Δ := by
    rintro Δ p ⟨-, f, hf⟩
    obtain ⟨hfp, hfin⟩ := Finset.mem_filter.1 (show f ∈ innerAt U Δ p by simp [hf])
    refine mem_biUnion (x := f) hfin ?_
    rcases PlaneWeb.mem_segmentsThrough.1 hfp with h | h <;> rw [← h]
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
  rintro ⟨q, z⟩ ((⟨hq, rfl⟩ | ⟨hq, rfl⟩) | ⟨hq, hz⟩)
  · exact bottom q hq
  · exact top q hq
  rcases eq_or_ne z 0 with rfl | hz0
  · exact bottom q (inner hq)
  rcases eq_or_ne z 1 with rfl | hz1
  · exact top q (inner (h.rimEnds_eq ▸ hq))
  refine ⟨(q, 0), (q, 1), fun e => hz0 (congrArg Prod.snd e).symm,
    fun e => hz1 (congrArg Prod.snd e).symm, up q hq z 0 hz h0, up q hq z 1 hz h1,
    halves_inter_subset ?_ fun e => hz0 (congrArg Prod.snd e)⟩
  rw [segment_upright, uIcc_of_le zero_le_one]
  exact ⟨rfl, hz⟩

/-- The graph is compact. -/
theorem isCompact_rimGraph : IsCompact (rimGraph U Γ Γ') := by
  have inner : ∀ Δ : PlaneWeb, IsCompact (innerPart U Δ) := fun Δ =>
    (Set.toFinite _).isCompact_biUnion fun e _ => by
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
  have fin : (rimEnds U Γ).Finite :=
    ((finite_range Γ.tail).union (finite_range Γ.head)).subset fun p hp => by
      obtain ⟨e, -, -, hep, -⟩ := exists_outer_of_mem_rimEnds h.arcs hp
      exact (PlaneWeb.mem_segmentsThrough.1 hep).imp (fun q => ⟨e, q⟩) fun q => ⟨e, q⟩
  exact (((inner Γ).prod isCompact_singleton).union ((inner Γ').prod isCompact_singleton)).union
    (fin.isCompact.prod isCompact_Icc)

/-- A point over an end on the rim that is no vertex lies on an upright side of a wall. -/
theorem exists_wall_side {p : ℝ × ℝ} (hp : p ∈ rimEnds U Γ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (hv : ((p, z) : Trace.Space) ∉ points W.vertex) :
    ∃ s : W.toFoam.Side, ¬ IsLocal U W s.1 ∧ (tail W.vertex s).1 = p ∧
      (head W.vertex s).1 = p ∧ ∃ θ ∈ Ioo (0 : ℝ) 1,
        tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) = (p, z) := by
  classical
  obtain ⟨e, f, he, hep, hf, hall⟩ := exists_outer_of_mem_rimEnds h.arcs hp
  obtain ⟨hfp, hfin⟩ := Finset.mem_filter.1 hf
  obtain ⟨a, hap, ea, -⟩ := segment_eq_from_end hep
  have hpe : p ∈ segment ℝ (Γ.tail e) (Γ.head e) := ea ▸ left_mem_segment ℝ _ _
  obtain ⟨t, hto, hxt⟩ := exists_isOver_mem h.walls h.strict h.arcs he (x := (p, z)) hpe hz
  have hout := exists_of_not_isLocal (hto.not_isLocal h.walls)
  -- near the end the walls are over one segment
  set C := (⋃ g ∈ {g | p ∉ segment ℝ (Γ.tail g) (Γ.head g)},
    segment ℝ (Γ.tail g) (Γ.head g)) ∪ ({Γ.tail f, Γ.head f} \ {p}) with hC
  have hCc : IsClosed C := IsClosed.union ((Set.toFinite _).isClosed_biUnion fun g _ => by
    rw [← convexHull_pair]
    exact (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)) (Set.toFinite _).isClosed
  have hpC : p ∉ C := by simp [hC]
  have near : ∀ q ∈ webSupport Γ \ interior U, q ∉ C → q ∈ segment ℝ p a := by
    rintro q ⟨hq, hqi⟩ hqC
    obtain ⟨g, hg⟩ := mem_iUnion.1 hq
    have hpg : p ∈ segment ℝ (Γ.tail g) (Γ.head g) := by
      by_contra hpg
      exact hqC (.inl (mem_biUnion (x := g) hpg hg))
    rcases eq_or_ne g e with rfl | hge
    · rwa [← ea]
    have hgp : g ∈ Γ.segmentsThrough p := PlaneWeb.mem_segmentsThrough.2
      ((Γ.meet g e hge ⟨hpg, hpe⟩).1.imp Eq.symm fun h => Eq.symm h)
    rw [hall, Finset.mem_insert, Finset.mem_singleton] at hgp
    obtain rfl := hgp.resolve_left hge
    by_cases hqp : q = p
    · exact hqp ▸ left_mem_segment ℝ _ _
    refine absurd (h.strict.openSegment_subset hfin.1 hfin.2 (Γ.tail_ne_head g)
      (mem_openSegment_of_ne_left_right (fun e' => ?_) (fun e' => ?_) hg)) hqi
    all_goals exact hqC (.inr ⟨by simp [e'], hqp⟩)
  -- the vertices with weight are over the end
  obtain ⟨w, hw0, hw1, hwx⟩ := (mem_hull_iff t _).1 hxt
  have over : ∀ i, 0 < w i → (W.vertex t i).1 = p := by
    intro i hi
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        p + r • ((W.vertex t i).1 - p) ∉ C ∧ p - r • ((W.vertex t i).1 - p) ∉ C ∧
          r ≤ w i ∧ r ≤ 1 := by
      have hc₁ : Continuous fun r : ℝ => p + r • ((W.vertex t i).1 - p) := by fun_prop
      have hc₂ : Continuous fun r : ℝ => p - r • ((W.vertex t i).1 - p) := by fun_prop
      have m₁ := hc₁.continuousAt.preimage_mem_nhds (x := (0 : ℝ))
        (hCc.isOpen_compl.mem_nhds (by simpa using hpC))
      have m₂ := hc₂.continuousAt.preimage_mem_nhds (x := (0 : ℝ))
        (hCc.isOpen_compl.mem_nhds (by simpa using hpC))
      filter_upwards [nhdsWithin_le_nhds m₁, nhdsWithin_le_nhds m₂,
        nhdsWithin_le_nhds (Iic_mem_nhds hi), nhdsWithin_le_nhds (Iic_mem_nhds one_pos)]
        with r h₁ h₂ h₃ h₄
      exact ⟨h₁, h₂, h₃, h₄⟩
    obtain ⟨r, hr0, hC₁, hC₂, hrw, hr1⟩ := ((eventually_mem_nhdsWithin).and hev).exists
    rw [mem_Ioi] at hr0
    have hfst : ∀ u : Fin 3 → ℝ, (comb W.vertex t u).1 = ∑ j, u j • (W.vertex t j).1 := fun u => by
      simp [comb, Prod.fst_sum]
    have mem : ∀ u : Fin 3 → ℝ, (∀ j, 0 ≤ u j) → ∑ j, u j = 1 →
        (comb W.vertex t u).1 ∈ webSupport Γ \ interior U := fun u hu0 hu1 =>
      (h.walls.2.2.1 t hout ((mem_hull_iff t _).2 ⟨u, hu0, hu1, rfl⟩)).1
    have hp' : ∑ j, w j • (W.vertex t j).1 = p := by rw [← hfst, hwx]
    have h₁ := mem (fun j => (1 - r) * w j + if j = i then r else 0)
      (fun j => add_nonneg (mul_nonneg (by linarith) (hw0 j)) (by split_ifs <;> linarith))
      (by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw1])
    have h₂ := mem (fun j => (1 + r) * w j - if j = i then r else 0)
      (fun j => by
        split_ifs with hj
        · subst hj; nlinarith
        · nlinarith [hw0 j])
      (by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, hw1])
    rw [hfst] at h₁ h₂
    simp only [add_smul, sub_smul, mul_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.smul_sum, hp', Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at h₁ h₂
    have k₁ : p + r • ((W.vertex t i).1 - p) ∈ segment ℝ p a := near _ (by
      convert h₁ using 1
      module) hC₁
    have k₂ : p - r • ((W.vertex t i).1 - p) ∈ segment ℝ p a := near _ (by
      convert h₂ using 1
      module) hC₂
    rw [segment_eq_image'] at k₁ k₂
    obtain ⟨α, hα, eα⟩ := k₁
    obtain ⟨β, hβ, eβ⟩ := k₂
    have hzero : (α + β) • (a - p) = 0 := by
      linear_combination (norm := module) eα + eβ
    have hαβ := (smul_eq_zero.1 hzero).resolve_right (sub_ne_zero.2 hap)
    obtain rfl : α = 0 := by linarith [hα.1, hβ.1]
    refine sub_eq_zero.1 ((smul_eq_zero.1 (?_ : r • ((W.vertex t i).1 - p) = 0)).resolve_left
      hr0.ne')
    linear_combination (norm := module) -eα
  -- two of them carry weight
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra hno
    push Not at hno
    linarith [Finset.sum_nonpos (s := Finset.univ) fun j _ => hno j]
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ 0 < w j := by
    by_contra hno
    push Not at hno
    have hzero : ∀ j, j ≠ i → w j = 0 := fun j hj => le_antisymm (hno j hj) (hw0 j)
    have h1 : w i = 1 := by
      rw [← hw1, Finset.sum_eq_single i (fun j _ hj => hzero j hj) (by simp)]
    refine hv (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, ?_⟩)
    rw [← hwx, comb, Finset.sum_eq_single i (fun j _ hj => by rw [hzero j hj, zero_smul])
      (by simp), h1, one_smul]
  obtain ⟨l, hil, hjl⟩ := exists_third hji.symm
  have hwl : w l = 0 := le_antisymm (not_lt.1 fun hl =>
    third_fst_ne hji.symm hil hjl (over i hi) (over j hj) (over l hl)) (hw0 l)
  obtain ⟨k, hk⟩ := exists_edge_eq (W := W) (t := t) hji.symm
  have hsum : w i + w j = 1 ∧ w i • W.vertex t i + w j • W.vertex t j = (p, z) := by
    have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, l} :=
      (Finset.eq_univ_of_card _ (Finset.card_eq_three.2
        ⟨i, j, l, hji.symm, hil, hjl, rfl⟩)).symm
    constructor
    · rw [← hw1, huniv, Finset.sum_insert (by simp [hji.symm, hil]), Finset.sum_pair hjl, hwl,
        add_zero]
    · rw [← hwx, comb, huniv, Finset.sum_insert (by simp [hji.symm, hil]), Finset.sum_pair hjl,
        hwl, zero_smul, add_zero]
  refine ⟨(t, k), hto.not_isLocal h.walls, ?_, ?_, ?_⟩
  · rcases Sym2.eq_iff.1 hk with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q]
    exacts [over i hi, over j hj]
  · rcases Sym2.eq_iff.1 hk with ⟨-, q⟩ | ⟨-, q⟩ <;> rw [q]
    exacts [over j hj, over i hi]
  · rcases Sym2.eq_iff.1 hk with ⟨q, q'⟩ | ⟨q, q'⟩ <;> rw [q, q', ← hsum.2]
    · refine ⟨w j, ⟨hj, by linarith [hsum.1]⟩, ?_⟩
      rw [show w i = 1 - w j by linarith [hsum.1]]
      module
    · refine ⟨w i, ⟨hi, by linarith [hsum.1]⟩, ?_⟩
      rw [show w j = 1 - w i by linarith [hsum.1]]
      module

/-- A point over an end on the rim that is no vertex lies on one side in the piece. -/
theorem exists_local_side {p : ℝ × ℝ} (hp : p ∈ rimEnds U Γ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (hv : ((p, z) : Trace.Space) ∉ points W.vertex) :
    ∃ s : W.toFoam.Side, IsLocal U W s.1 ∧
      (∀ s' ∈ sidesAlong W.vertex s, IsLocal U W s'.1 → s'.1 = s.1) ∧
      ∃ θ ∈ Ioo (0 : ℝ) 1,
        tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) = (p, z) := by
  classical
  obtain ⟨s₀, hwall, ha, hb, θ, hθ, hx⟩ := h.exists_wall_side hp hz hv
  have hne : (innerAt U Γ p).Nonempty := by
    obtain ⟨f, hf⟩ := hp.2
    exact ⟨f, by simp [hf]⟩
  have hnb : ¬ IsBoundary W.vertex s₀ := fun hb' => Foam.tail_ne_head s₀ <| by
    rcases W.boundary_mem_planes _ hb' with ⟨q, q'⟩ | ⟨q, q'⟩ <;>
      exact Prod.ext (ha.trans hb.symm) (q.trans q'.symm)
  have hself : s₀ ∈ sidesAlong W.vertex s₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have h3 := not_isBinding_of_discs h.strict h.discs h.realized h.thin s₀
  have h2 : (sidesAlong W.vertex s₀).card = 2 := by
    have h1 := W.sides_le s₀
    have h0 : 0 < (sidesAlong W.vertex s₀).card := Finset.card_pos.2 ⟨_, hself⟩
    unfold IsBinding IsBoundary at *
    omega
  obtain ⟨s, hs, hs0⟩ := Finset.exists_mem_ne (show 1 < (sidesAlong W.vertex s₀).card by omega) s₀
  have hedge := (Finset.mem_filter.1 hs).2
  have hloc : ∀ u ∈ sidesAlong W.vertex s₀, u ≠ s₀ → IsLocal U W u.1 := fun u hu hu0 =>
    by_contra fun hn =>
      hu0 (wall_unique h.walls h.strict h.arcs hwall hn ha hb hp.1 hne (Finset.mem_filter.1 hu).2)
  refine ⟨s, hloc s hs hs0, fun u hu hul => ?_, ?_⟩
  · have hu₀ : u ∈ sidesAlong W.vertex s₀ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2.trans hedge⟩
    by_contra hne'
    have : 3 ≤ (sidesAlong W.vertex s₀).card := by
      refine (Finset.card_eq_three.2 ⟨s₀, s, u, hs0.symm, fun e => hwall (e ▸ hul),
        fun e => hne' (congrArg Prod.fst e).symm, rfl⟩).ge.trans (Finset.card_le_card fun v hv' => ?_)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl
      exacts [hself, hs, hu₀]
    omega
  · rcases Sym2.eq_iff.1 hedge with ⟨q, q'⟩ | ⟨q, q'⟩
    · exact ⟨θ, hθ, by rw [q, q', hx]⟩
    · refine ⟨1 - θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
      rw [q, q', ← hx]
      module

/-- The piece consists of the triangles over the set. -/
theorem support_eq :
    P.support = ⋃ t ∈ {t | IsLocal U W t}, convexHull ℝ (range (W.vertex t)) := by
  refine Subset.antisymm (fun y hy => ?_)
    (iUnion₂_subset fun t ht => hull_subset_support h.realized ht)
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy
  rw [h.realized.1] at hq
  obtain ⟨t, r, ht, e, -⟩ := hq
  refine mem_biUnion (x := t) ht (convexHull_mono ?_ hyq)
  rw [e]
  rintro _ ⟨i, rfl⟩
  exact ⟨_, rfl⟩

/-- The uprights over ends on the rim are in the piece. -/
theorem upright_mem_support {p : ℝ × ℝ} (hp : p ∈ rimEnds U Γ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    ((p, z) : Trace.Space) ∈ P.support := by
  classical
  have hclosed : IsClosed P.support := h.support_eq ▸
    (Set.toFinite _).isClosed_biUnion fun t _ => isClosed_hull t
  have hfin : {u : ℝ | ((p, u) : Trace.Space) ∈ points W.vertex}.Finite :=
    (Finset.finite_toSet _).preimage fun u _ u' _ e => congrArg Prod.snd e
  have hsub : Ioo (0 : ℝ) 1 \ {u : ℝ | ((p, u) : Trace.Space) ∈ points W.vertex} ⊆
      (fun u : ℝ => ((p, u) : Trace.Space)) ⁻¹' P.support := by
    rintro u ⟨hu, huv⟩
    obtain ⟨s, hs, -, θ, hθ, hx⟩ := h.exists_local_side hp (Ioo_subset_Icc_self hu) huv
    show ((p, u) : Trace.Space) ∈ P.support
    rw [← hx]
    exact hull_subset_support h.realized hs
      (IsSpatial.mem_hull_of_mem_sidesAlong (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        ⟨hθ.1.le, hθ.2.le⟩)
  exact closure_minimal hsub (hclosed.preimage (by fun_prop)) (Icc_subset_closure_sdiff hfin hz)

/-- The graph is in the piece. -/
theorem rimGraph_subset : rimGraph U Γ Γ' ⊆ P.support := by
  have level : ∀ {Δ : PlaneWeb} {z : ℝ} {side : Fin Δ.numEdges → Fin W.numTriangles × Fin 3},
      IsLevelSides W Δ z side → innerPart U Δ ×ˢ {z} ⊆ P.support := by
    rintro Δ z side hs ⟨q, _⟩ ⟨hq, rfl⟩
    obtain ⟨e, he, hqe⟩ := mem_iUnion₂.1 hq
    rw [segment_eq_image_lineMap] at hqe
    obtain ⟨s, hs01, rfl⟩ := hqe
    exact hull_subset_support h.realized (side_mem h.strict h.realized hs he.1 he.2)
      (levelPoint_mem_hull hs e hs01)
  rintro ⟨q, z⟩ ((hy | hy) | ⟨hq, hz⟩)
  exacts [level isLevelSides_bottom hy, level isLevelSides_top hy, h.upright_mem_support hq hz]

/-- A point of the graph that is no vertex goes to the circle. -/
theorem norm_eq_one_of_notMem_points {x₀ y : Trace.Space}
    (φ : connectedComponentIn P.support x₀ ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)
    (hy : y ∈ rimGraph U Γ Γ') (hyK : y ∈ connectedComponentIn P.support x₀)
    (hv : y ∉ points W.vertex) : ‖(φ ⟨y, hyK⟩ : ℝ × ℝ)‖ = 1 := by
  have level : ∀ {Δ : PlaneWeb} {z : ℝ} {side : Fin Δ.numEdges → Fin W.numTriangles × Fin 3},
      IsLevelSides W Δ z side → y ∈ innerPart U Δ ×ˢ {z} → ‖(φ ⟨y, hyK⟩ : ℝ × ℝ)‖ = 1 := by
    intro Δ z side hs hy'
    obtain ⟨q, u⟩ := y
    obtain ⟨hq, hu⟩ := hy'
    obtain rfl : u = z := hu
    obtain ⟨e, he, hqe⟩ := mem_iUnion₂.1 hq
    rw [segment_eq_image_lineMap] at hqe
    obtain ⟨s, hs01, rfl⟩ := hqe
    have hvert : ∀ q, q = Δ.tail e ∨ q = Δ.head e →
        ((q, u) : Trace.Space) ∈ points W.vertex := fun q hq => by
      have hmem : ∀ i, W.vertex (side e).1 i ∈ points W.vertex := fun i =>
        Finset.mem_image.2 ⟨((side e).1, i), Finset.mem_univ _, rfl⟩
      rcases Sym2.eq_iff.1 (hs.1 e) with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hq with rfl | rfl
      exacts [a ▸ hmem _, b ▸ hmem _, b ▸ hmem _, a ▸ hmem _]
    have hs' : s ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne hs01.1 fun e0 => hv (hvert _ (.inl ?_)),
        lt_of_le_of_ne hs01.2 fun e1 => hv (hvert _ (.inr ?_))⟩
      · rw [← e0, AffineMap.lineMap_apply_zero]
      · rw [e1, AffineMap.lineMap_apply_one]
    have hK : convexHull ℝ (range (W.vertex (side e).1)) ⊆
        connectedComponentIn P.support x₀ := by
      rw [connectedComponentIn_eq hyK]
      exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn
        (levelPoint_mem_hull hs e hs01)
        (hull_subset_support h.realized (side_mem h.strict h.realized hs he.1 he.2))
    exact norm_eq_one_of_level h.realized hs φ hK hs'
  rcases hy with (hy | hy) | hy
  · exact level isLevelSides_bottom hy
  · exact level isLevelSides_top hy
  obtain ⟨q, z⟩ := y
  obtain ⟨hq, hz⟩ := hy
  obtain ⟨s, -, honly, θ, hθ, hx⟩ := h.exists_local_side hq hz hv
  exact norm_eq_one_of_side h.realized φ (t := s.1) (k := s.2) honly hθ hx hyK

/-- **A point of the graph goes to the circle.** -/
theorem norm_eq_one {x₀ x : Trace.Space}
    (φ : connectedComponentIn P.support x₀ ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)
    (hx : x ∈ rimGraph U Γ Γ') (hxK : x ∈ connectedComponentIn P.support x₀) :
    ‖(φ ⟨x, hxK⟩ : ℝ × ℝ)‖ = 1 := by
  classical
  obtain ⟨a, -, ha, -, hseg, -, -⟩ := h.hasBranches_rimGraph x hx
  have hK : segment ℝ x a ⊆ connectedComponentIn P.support x₀ := by
    rw [connectedComponentIn_eq hxK]
    exact (convex_segment x a).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ _ _) (hseg.trans h.rimGraph_subset)
  let F : Trace.Space → ℝ × ℝ := fun v =>
    if hv : v ∈ connectedComponentIn P.support x₀ then (φ ⟨v, hv⟩ : ℝ × ℝ) else 0
  have hFc : ContinuousOn F (connectedComponentIn P.support x₀) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp φ.continuous using 1
    funext v
    simp [F]
  have hray : ∀ r ∈ Icc (0 : ℝ) 1, x + r • (a - x) ∈ segment ℝ x a := fun r hr => by
    rw [segment_eq_image']
    exact ⟨r, hr, rfl⟩
  have hfin : {r : ℝ | x + r • (a - x) ∈ points W.vertex}.Finite :=
    (Finset.finite_toSet _).preimage fun r _ r' _ e =>
      smul_left_injective ℝ (sub_ne_zero.2 ha) (add_left_cancel e)
  have hone : EqOn (fun r : ℝ => ‖F (x + r • (a - x))‖) (fun _ => 1)
      (Ioo (0 : ℝ) 1 \ {r : ℝ | x + r • (a - x) ∈ points W.vertex}) := fun r hr => by
    have hm := hray r (Ioo_subset_Icc_self hr.1)
    show ‖F _‖ = 1
    rw [show F _ = _ from dif_pos (hK hm)]
    exact h.norm_eq_one_of_notMem_points φ (hseg hm) _ hr.2
  have key := hone.of_subset_closure
    ((hFc.comp (by fun_prop) fun r hr => hK (hray r hr)).norm) continuousOn_const
    (sdiff_subset.trans Ioo_subset_Icc_self) (Icc_subset_closure_sdiff hfin)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
  simpa [F, hxK] using key

/-- **Every disc reaches the graph.** -/
theorem exists_mem_rimGraph {x₀ : Trace.Space} (hx₀ : x₀ ∈ P.support) :
    (connectedComponentIn P.support x₀ ∩ rimGraph U Γ Γ').Nonempty := by
  classical
  by_contra hempty
  set K := connectedComponentIn P.support x₀ with hKdef
  have hhull : ∀ t, IsLocal U W t → ∀ v ∈ convexHull ℝ (range (W.vertex t)), v ∈ K →
      convexHull ℝ (range (W.vertex t)) ⊆ K := fun t ht v hv hvK => by
    rw [hKdef, connectedComponentIn_eq hvK]
    exact (convex_convexHull ℝ _).isPreconnected.subset_connectedComponentIn hv
      (hull_subset_support h.realized ht)
  let A := Finset.univ.filter fun t => IsLocal U W t ∧ convexHull ℝ (range (W.vertex t)) ⊆ K
  have hA : A.Nonempty := by
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hx₀
    rw [h.realized.1] at hq
    obtain ⟨t, r, ht, e, -⟩ := hq
    have hxt : x₀ ∈ convexHull ℝ (range (W.vertex t)) := by
      refine convexHull_mono ?_ hxq
      rw [e]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht,
      hhull t ht x₀ hxt (mem_connectedComponentIn hx₀)⟩⟩
  obtain ⟨φ, hφc, hφi⟩ := exists_planeMap h.discs hx₀
  have hsub : (⋃ t ∈ A, convexHull ℝ (range (W.vertex t))) ⊆ K :=
    iUnion₂_subset fun t ht => (Finset.mem_filter.1 ht).2.2
  refine false_of_closed_sheets (IsSpatial.of_isEmbedded W.embedded) A hA (fun t htA k => ?_)
    (hφc.mono hsub) (hφi.mono hsub)
  obtain ⟨-, ht, htK⟩ := Finset.mem_filter.1 htA
  have hcorner : ∀ i, W.vertex t i ∈ K := fun i =>
    htK (subset_convexHull ℝ _ (mem_range_self i))
  have hmem : ∀ v, v ∈ rimGraph U Γ Γ' → v ∈ K → False := fun v hv hvK => hempty ⟨v, hvK, hv⟩
  by_cases hb : IsBoundary W.vertex (t, k)
  · exfalso
    have level : ∀ {Δ : PlaneWeb} {z : ℝ} {side : Fin Δ.numEdges → Fin W.numTriangles × Fin 3},
        IsLevelSides W Δ z side → ∀ e, side e = (t, k) →
          tail W.vertex (t, k) ∈ innerPart U Δ ×ˢ {z} := by
      intro Δ z side hs e he
      have hh := hs.1 e
      rw [he] at hh
      have hends : Δ.tail e ∈ U ∧ Δ.head e ∈ U := by
        rcases Sym2.eq_iff.1 hh with ⟨a, b⟩ | ⟨a, b⟩
        · have h₀ : (tail W.vertex (t, k)).1 ∈ U := ht k
          have h₁ : (head W.vertex (t, k)).1 ∈ U := ht (k + 1)
          rw [a] at h₀
          rw [b] at h₁
          exact ⟨h₀, h₁⟩
        · have h₀ : (tail W.vertex (t, k)).1 ∈ U := ht k
          have h₁ : (head W.vertex (t, k)).1 ∈ U := ht (k + 1)
          rw [a] at h₀
          rw [b] at h₁
          exact ⟨h₁, h₀⟩
      rcases Sym2.eq_iff.1 hh with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a]
      exacts [⟨mem_biUnion (x := e) hends (left_mem_segment ℝ _ _), rfl⟩,
        ⟨mem_biUnion (x := e) hends (right_mem_segment ℝ _ _), rfl⟩]
    rcases W.boundary_mem_planes _ hb with ⟨q, q'⟩ | ⟨q, q'⟩
    · obtain ⟨e, he⟩ := (FoamBetween.exists_bottomSide W).choose_spec.2.1 (t, k) q q'
      exact hmem _ (.inl (.inl (level isLevelSides_bottom e he.symm))) (hcorner k)
    · obtain ⟨e, he⟩ := W.exists_topSide.choose_spec.2.1 (t, k) q q'
      exact hmem _ (.inl (.inr (level isLevelSides_top e he.symm))) (hcorner k)
  obtain ⟨s, hs, hne⟩ := Finset.exists_mem_ne (show 1 < (sidesAlong W.vertex (t, k)).card by
    have h0 : 0 < (sidesAlong W.vertex (t, k)).card :=
      Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    unfold IsBoundary at hb
    omega) (t, k)
  have hedge := (Finset.mem_filter.1 hs).2
  have hvs : W.vertex t k ∈ range (W.vertex s.1) := by
    rcases Sym2.eq_iff.1 hedge with ⟨a, -⟩ | ⟨-, a⟩
    exacts [⟨_, a⟩, ⟨_, a⟩]
  by_cases hsl : IsLocal U W s.1
  · exact ⟨s, hs, hne, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsl,
      hhull _ hsl _ (subset_convexHull ℝ _ hvs) (hcorner k)⟩⟩
  exfalso
  have hthin := thickness_of_discs h.strict h.closed h.discs h.realized h.thin h.thinTop
  obtain ⟨p, hpU, hz₁, hz₂, hend⟩ := isEnd_of_mixed h.walls h.strict h.arcs
    (singleColouring hthin (0 : Fin 1)) (s := (t, k)) ht hsl hedge
  refine hmem (W.vertex t k) (.inr ⟨?_, W.mem_slab _ ?_⟩) (hcorner k)
  · rcases Sym2.eq_iff.1 hedge with ⟨a, -⟩ | ⟨-, a⟩
    · exact ⟨ht k, by rw [show W.vertex t k = tail W.vertex s from a.symm, hz₁]; exact hend⟩
    · exact ⟨ht k, by rw [show W.vertex t k = head W.vertex s from a.symm, hz₂]; exact hend⟩
  · exact Finset.mem_image.2 ⟨(t, k), Finset.mem_univ _, rfl⟩

/-- **A disc has one component of the graph.** -/
theorem inter_rimGraph {x : Trace.Space} (hx : x ∈ rimGraph U Γ Γ') :
    connectedComponentIn P.support x ∩ rimGraph U Γ Γ' =
      connectedComponentIn (rimGraph U Γ Γ') x := by
  classical
  refine Subset.antisymm ?_ (subset_inter
    (connectedComponentIn_mono _ h.rimGraph_subset) (connectedComponentIn_subset _ _))
  rintro y ⟨hyK, hyG⟩
  by_contra hyC
  set C := connectedComponentIn (rimGraph U Γ Γ') x with hC
  set K := connectedComponentIn P.support x
  obtain ⟨φ⟩ := h.discs x (h.rimGraph_subset hx)
  obtain ⟨g, hgc, hgi⟩ := exists_lineCoordinate (h.norm_eq_one φ hyG hyK)
  let F : Trace.Space → ℝ × ℝ := fun v => if hv : v ∈ K then (φ ⟨v, hv⟩ : ℝ × ℝ) else 0
  have hCK : C ⊆ K := connectedComponentIn_mono _ h.rimGraph_subset
  have hFc : ContinuousOn F K := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert continuous_subtype_val.comp φ.continuous using 1
    funext v
    simp [F]
  have hFinj : InjOn F K := fun v hv v' hv' e => by
    simp only [F, dif_pos hv, dif_pos hv'] at e
    exact congrArg Subtype.val (φ.injective (Subtype.ext e))
  have hFC : ∀ v ∈ C, ‖F v‖ = 1 ∧ F v ≠ (φ ⟨y, hyK⟩ : ℝ × ℝ) := fun v hv => by
    refine ⟨?_, fun e => hyC ?_⟩
    · rw [show F v = (φ ⟨v, hCK hv⟩ : ℝ × ℝ) from dif_pos (hCK hv)]
      exact h.norm_eq_one φ (connectedComponentIn_subset _ _ hv) _
    · rw [hFinj (hCK hv) hyK (e.trans (by rw [show F y = _ from dif_pos hyK]))] at hv
      exact hv
  have hcompact : IsCompact C := by
    refine h.isCompact_rimGraph.of_isClosed_subset (isClosed_of_closure_subset ?_)
      (connectedComponentIn_subset _ _)
    exact (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx))
      (closure_minimal (connectedComponentIn_subset _ _) h.isCompact_rimGraph.isClosed)
  exact not_injOn_of_branches hcompact ⟨x, mem_connectedComponentIn hx⟩
    (h.hasBranches_rimGraph.connectedComponentIn x) (g := fun v => g (F v))
    (hgc.comp (hFc.mono hCK) fun v hv => hFC v hv)
    fun v hv v' hv' e => hFinj (hCK hv) (hCK hv') (hgi (hFC v hv) (hFC v' hv') e)

/-- The discs correspond to the components of the graph. -/
theorem ncard_components :
    (connectedComponentIn P.support '' P.support).ncard = rimCount U Γ Γ' := by
  have hinj : InjOn (· ∩ rimGraph U Γ Γ') (connectedComponentIn P.support '' P.support) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨x', -, rfl⟩ e
    obtain ⟨v, hv⟩ := h.exists_mem_rimGraph hx
    simp only at e
    have hv' : v ∈ connectedComponentIn P.support x' ∩ rimGraph U Γ Γ' := e ▸ hv
    exact (connectedComponentIn_eq hv.1).trans (connectedComponentIn_eq hv'.1).symm
  rw [rimCount, ← hinj.ncard_image]
  congr 1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨v, hvK, hvG⟩ := h.exists_mem_rimGraph hx
    exact ⟨v, hvG, by
      show _ = connectedComponentIn P.support x ∩ _
      rw [connectedComponentIn_eq hvK, h.inter_rimGraph hvG]⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, h.rimGraph_subset hx, rfl⟩, h.inter_rimGraph hx⟩

end IsDiscFoam

/-- **The count does not tell the planes apart.** -/
theorem rimCount_comm (h : rimEnds U Γ = rimEnds U Γ') : rimCount U Γ' Γ = rimCount U Γ Γ' := by
  let σ : Trace.Space ≃ₜ Trace.Space :=
    (Homeomorph.refl (ℝ × ℝ)).prodCongr (Homeomorph.subLeft (1 : ℝ))
  have hG : σ '' rimGraph U Γ Γ' = rimGraph U Γ' Γ := by
    ext ⟨q, z⟩
    constructor
    · rintro ⟨⟨q', z'⟩, ((⟨hq, rfl⟩ | ⟨hq, rfl⟩) | ⟨hq, hz⟩), e⟩ <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exacts [.inl (.inr ⟨hq, by simp⟩), .inl (.inl ⟨hq, by simp⟩),
        .inr ⟨h ▸ hq, by simpa [and_comm] using hz⟩]
    · intro hy
      refine ⟨(q, 1 - z), ?_, by simp [σ]⟩
      rcases hy with (⟨hq, rfl⟩ | ⟨hq, rfl⟩) | ⟨hq, hz⟩
      exacts [.inl (.inr ⟨hq, by simp⟩), .inl (.inl ⟨hq, by simp⟩),
        .inr ⟨h ▸ hq, by simpa [and_comm] using hz⟩]
  have hc : connectedComponentIn (rimGraph U Γ' Γ) '' rimGraph U Γ' Γ =
      (σ '' ·) '' (connectedComponentIn (rimGraph U Γ Γ') '' rimGraph U Γ Γ') := by
    rw [← hG, image_image, image_image]
    exact image_congr fun x hx => (σ.image_connectedComponentIn hx).symm
  rw [rimCount, hc]
  exact ncard_image_of_injective _ (image_injective.2 σ.injective)

end FloerLinks.RootValue
