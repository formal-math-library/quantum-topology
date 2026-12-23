/-
The part of a bifold over an open set without singular points.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.InstantonFloer.Webs.FlatModel
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Open parts of a bifold without singular points

Over an open set without singular points a bifold is a manifold.  It has the charts of the bifold on
convex open sets of free points on which they are injective, so the theory of bifolds without
singular set and with convex charts applies to it.

## Main definitions

* `FurtherProofs.BifoldPart.Piece`: the pieces of charts.
* `FurtherProofs.BifoldPart.atlas`: the bifold atlas of the part.
* `FurtherProofs.BifoldPart.metric`: its metric.
* `FurtherProofs.BifoldPart.regularPart`: the largest open set without singular points.

## Main results

* `FurtherProofs.BifoldPart.exists_piece`: each free point lies in a piece.
* `FurtherProofs.BifoldPart.isLift_of_atlas`: changes of charts of the part are changes of charts.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb TopologicalSpace
open GaugeAnalysis (continuous_signAct)
open InstantonWeb.FlatModel (signAct_one mem_signGroup_empty isFree_empty)

noncomputable section

namespace FurtherProofs.BifoldPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- A convex open set of free points of a chart over the open set `O`, on which the chart is
injective. -/
structure Piece (A : BifoldAtlas n I M S) (O : Opens M) where
  /-- The chart. -/
  index : A.Index
  /-- The set. -/
  domain : Set (Coord n)
  isOpen_domain : IsOpen domain
  convex_domain : Convex ℝ domain
  nonempty_domain : domain.Nonempty
  isRegularPoint {x : Coord n} : x ∈ domain → A.IsRegularPoint index x
  chart_mem {x : Coord n} : x ∈ domain → A.chart index x ∈ O
  injOn_chart : InjOn (A.chart index) domain

variable {A : BifoldAtlas n I M S} {O : Opens M}

open scoped Classical in
/-- The chart on a piece. -/
def Piece.chart (p : Piece A O) (x : Coord n) : O :=
  if h : x ∈ p.domain then ⟨A.chart p.index x, p.chart_mem h⟩
  else ⟨A.chart p.index p.nonempty_domain.some, p.chart_mem p.nonempty_domain.some_mem⟩

theorem Piece.coe_chart (p : Piece A O) {x : Coord n} (hx : x ∈ p.domain) :
    (p.chart x : M) = A.chart p.index x := by
  rw [chart, dif_pos hx]

theorem Piece.coe_chart_eventuallyEq (p : Piece A O) {x : Coord n} (hx : x ∈ p.domain) :
    Subtype.val ∘ p.chart =ᶠ[𝓝 x] A.chart p.index :=
  eventually_of_mem (p.isOpen_domain.mem_nhds hx) fun _ => p.coe_chart

/-- **Each free point over the open set lies in a piece** inside a given neighbourhood. -/
theorem exists_piece {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    (hO : A.chart i x ∈ O) {V : Set (Coord n)} (hV : V ∈ 𝓝 x) :
    ∃ p : Piece A O, p.index = i ∧ x ∈ p.domain ∧ p.domain ⊆ V := by
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ A.domain i := (A.isOpen_domain i).mem_nhds hx.1
  have h2 : ∀ᶠ y in 𝓝 x, A.chart i y ∈ O :=
    (A.continuousOn_chart i).continuousAt h1 |>.eventually (O.isOpen.mem_nhds hO)
  have h3 : ∀ᶠ p : Coord n × Coord n in 𝓝 x ×ˢ 𝓝 x, ∀ s : Fin n → ℤˣ, s ∈ signGroup (A.axes i) →
      s ≠ 1 → signAct s p.1 ≠ p.2 := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : s ∈ signGroup (A.axes i) ∧ s ≠ 1
    · have h4 : signAct s x ≠ x := fun h => hs.2 (hx.2 s hs.1 h)
      have h5 : Tendsto (fun p : Coord n × Coord n => (signAct s p.1, p.2)) (𝓝 x ×ˢ 𝓝 x)
          (𝓝 (signAct s x, x)) := by
        rw [nhds_prod_eq]
        exact ((continuous_signAct s).continuousAt.tendsto.comp tendsto_fst).prodMk tendsto_snd
      exact (h5.eventually (isClosed_diagonal.isOpen_compl.mem_nhds h4)).mono fun p hp _ _ => hp
    · exact .of_forall fun p h4 h5 => (hs ⟨h4, h5⟩).elim
  obtain ⟨W, hW, h4⟩ := (eventually_prod_self_iff (r := fun y z : Coord n => ∀ s : Fin n → ℤˣ,
    s ∈ signGroup (A.axes i) → s ≠ 1 → signAct s y ≠ z)).1 h3
  obtain ⟨r, hr, h5⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hV hW) (h1.and h2))
  refine ⟨⟨i, Metric.ball x r, Metric.isOpen_ball, convex_ball x r, ⟨x, Metric.mem_ball_self hr⟩,
    fun {y} hy => ⟨(h5 hy).2.1, fun s hs h => ?_⟩, fun hy => (h5 hy).2.2, fun y hy z hz h => ?_⟩,
    rfl, Metric.mem_ball_self hr, fun y hy => (h5 hy).1.1⟩
  · by_contra h'
    exact h4 y (h5 hy).1.2 y (h5 hy).1.2 s hs h' h
  · obtain ⟨s, hs, rfl⟩ := (A.chart_eq_iff i y (h5 hy).2.1 z (h5 hz).2.1).1 h
    by_cases h' : s = 1
    · rw [h', signAct_one]
    · exact (h4 y (h5 hy).1.2 _ (h5 hz).1.2 s hs h' rfl).elim

variable (A O)

/-- **The part of a bifold** over an open set without singular points, as a bifold without singular
set. -/
def atlas (hO : Disjoint (O : Set M) S) : BifoldAtlas n I O (∅ : Set O) where
  Index := Piece A O
  axes _ := ∅
  card_axes _ := by simp
  domain p := p.domain
  isOpen_domain p := p.isOpen_domain
  stable_domain p s hs x hx := by
    rw [mem_signGroup_empty.1 hs, signAct_one]
    exact hx
  chart p := p.chart
  continuousOn_chart p := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (((A.continuousOn_chart p.index).mono fun x hx => (p.isRegularPoint hx).1).congr
      fun x => p.coe_chart)
  isOpen_image p U hU hUp := by
    have h1 : p.chart '' U = Subtype.val ⁻¹' (A.chart p.index '' U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (p.coe_chart (hUp hx)).symm⟩
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, Subtype.ext ((p.coe_chart (hUp hx)).trans h)⟩
    rw [h1]
    exact (A.isOpen_image p.index U hU fun x hx => (p.isRegularPoint (hUp hx)).1).preimage
      continuous_subtype_val
  chart_eq_iff p x hx y hy := by
    refine ⟨fun h => ⟨1, mem_signGroup_empty.2 rfl, ?_⟩, ?_⟩
    · rw [signAct_one]
      refine (p.injOn_chart hx hy ?_).symm
      rw [← p.coe_chart hx, ← p.coe_chart hy, h]
    · rintro ⟨s, hs, rfl⟩
      rw [mem_signGroup_empty.1 hs, signAct_one]
  chart_mem_iff p x hx := ⟨fun h => h.elim, fun h => h (isFree_empty x)⟩
  exists_chart y := by
    obtain ⟨i, x, hx, h⟩ := A.exists_chart y
    have h1 : IsFree (A.axes i) x := by
      by_contra h2
      exact disjoint_left.1 hO y.2 (h ▸ (A.chart_mem_iff i x hx).2 h2)
    obtain ⟨p, rfl, hp, -⟩ := exists_piece ⟨hx, h1⟩ (h ▸ y.2) univ_mem
    exact ⟨p, x, hp, Subtype.ext ((p.coe_chart hp).trans h)⟩
  contMDiffAt_chart p x hx _ := (ContMDiffAt.subtypeVal_comp_iff O _ x).1
    ((A.contMDiffAt_chart p.index x (p.isRegularPoint hx).1
      (p.isRegularPoint hx).2).congr_of_eventuallyEq (p.coe_chart_eventuallyEq hx))
  bijective_mfderiv p x hx _ := by
    have h1 : ContMDiffAt 𝓘(ℝ, Coord n) I ∞ p.chart x := (ContMDiffAt.subtypeVal_comp_iff O _ x).1
      ((A.contMDiffAt_chart p.index x (p.isRegularPoint hx).1
        (p.isRegularPoint hx).2).congr_of_eventuallyEq (p.coe_chart_eventuallyEq hx))
    have h2 := A.bijective_mfderiv p.index x (p.isRegularPoint hx).1 (p.isRegularPoint hx).2
    rw [← (p.coe_chart_eventuallyEq hx).mfderiv_eq, mfderiv_comp x
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (h1.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val] at h2
    exact h2
  exists_lift p q x hx y hy h := by
    have h1 : A.chart p.index x = A.chart q.index y := by
      rw [← p.coe_chart hx, ← q.coe_chart hy, h]
    obtain ⟨U, ψ, hU, hxU, hUp, rfl, hψ, hs, he⟩ := A.exists_lift p.index q.index x
      (p.isRegularPoint hx).1 y (q.isRegularPoint hy).1 h1
    refine ⟨U ∩ ψ ⁻¹' q.domain ∩ p.domain, ψ,
      (hs.continuousOn.isOpen_inter_preimage hU q.isOpen_domain).inter p.isOpen_domain,
      ⟨⟨hxU, hy⟩, hx⟩, fun r hr => hr.2, rfl, fun r hr => hr.1.2, hs.mono fun r hr => hr.1.1,
      fun r hr => Subtype.ext ?_⟩
    rw [p.coe_chart hr.2, q.coe_chart hr.1.2, he r hr.1.1]

variable {A O} (hO : Disjoint (O : Set M) S)

/-- Changes of charts of the part are changes of charts of the bifold. -/
theorem isLift_of_atlas {p q : Piece A O} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : (atlas A O hO).IsLift p q U ψ) : A.IsLift p.index q.index U ψ :=
  ⟨h.1, fun _ hx => (p.isRegularPoint (h.2.1 hx)).1, fun _ hx => (q.isRegularPoint (h.2.2.1 hx)).1,
    h.2.2.2.1, fun r hr => by
      rw [← p.coe_chart (h.2.1 hr), ← q.coe_chart (h.2.2.1 hr)]
      exact congrArg Subtype.val (h.2.2.2.2 r hr)⟩

/-- Over the same point of the part lie points over the same point. -/
theorem chart_eq_of_atlas {p q : Piece A O} {x y : Coord n} (hx : x ∈ p.domain) (hy : y ∈ q.domain)
    (h : p.chart x = q.chart y) : A.chart p.index x = A.chart q.index y := by
  rw [← p.coe_chart hx, ← q.coe_chart hy, h]

/-- The part of an oriented bifold is oriented. -/
theorem isOriented_atlas (h : A.IsOriented) : (atlas A O hO).IsOriented :=
  fun p q U ψ hψ => h p.index q.index U ψ (isLift_of_atlas hO hψ)

/-- **The metric** of the part. -/
def metric (g : BifoldMetric A) : BifoldMetric (atlas A O hO) where
  gram p := g.gram p.index
  contDiffOn_gram p μ ν := (g.contDiffOn_gram p.index μ ν).mono fun _ hx => (p.isRegularPoint hx).1
  posDef_gram p x hx := g.posDef_gram p.index x (p.isRegularPoint hx).1
  gram_lift p q U ψ h := g.gram_lift p.index q.index U ψ (isLift_of_atlas hO h)

variable (A) in
/-- The regular part of a bifold. -/
def regularPart : Opens M where
  carrier := Sᶜ
  is_open' := isOpen_iff_forall_mem_open.2 fun m hm => by
    obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
    refine ⟨A.chart i '' (A.domain i ∩ {x | IsFree (A.axes i) x}), ?_,
      A.isOpen_image i _ ((A.isOpen_domain i).inter (GaugeAnalysis.isOpen_setOf_isFree _))
        inter_subset_left, x, ⟨hx, not_not.1 fun h => hm ((A.chart_mem_iff i x hx).2 h)⟩, rfl⟩
    rintro _ ⟨y, hy, rfl⟩ h
    exact (A.chart_mem_iff i y hy.1).1 h hy.2

variable (A) in
theorem disjoint_regularPart : Disjoint (regularPart A : Set M) S := disjoint_compl_left

end FurtherProofs.BifoldPart
