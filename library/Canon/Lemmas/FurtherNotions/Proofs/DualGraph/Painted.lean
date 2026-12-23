/-
The colours at a coupon of a graph in a bordism from the colours of the points near it.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph
import Canon.Lemmas.Bordism.StableInvariance.Puncture
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.ClosedChart
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.StandardForms.SkeinBaseChange.LegColours

/-!
# Graphs in a bordism with other colours

If the colours of the ribbons of a graph in a bordism are changed, the new colours are those of the
points of the bordism.  The objects at the bases of a coupon are determined by the coloured points
near it.

## Main definitions

* `FurtherNotions.DualGraph.paint κ F`: the points of a figure with the colours `κ`.
* `FurtherNotions.DualGraph.dataWith T χ`: the data of a graph with the colouring `χ`.

## Main results

* `FurtherNotions.DualGraph.mem_image_iff_mem_paint`: the points of a graph with other colours.
* `FurtherNotions.DualGraph.baseColour_eq_of_points`: the objects at a base from the points near it.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Filter DGGPR
open LatticeConjectures.Skein (shapePoints shapeFigure strand_mem_shapePoints)
open StandardForms.SkeinBaseChange (HasLegs map_signedLeg_eq_of_image baseColour_eq_of_signedLeg)

noncomputable section

universe v u v' u'

namespace FurtherNotions.DualGraph

section Bases

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {ψ ψ' : ℝ × ℝ × ℝ → M} {S S' : Shape V}

/-- **The objects at a base from the points near a coupon.** Data of ribbon graphs placed in a
manifold that have a common coupon and near it the same coloured points have there the same
objects. -/
theorem baseColour_eq_of_points (hS : HasLegs S) (hS' : HasLegs S') {c : Fin S.graph.coupons}
    {c' : Fin S'.graph.coupons}
    (hsame : IsSameCoupon (ψ ∘ unitSquare.domRestrict (S.plaque c))
      (ψ' ∘ unitSquare.domRestrict (S'.plaque c')))
    (hinj : InjOn ψ (shapePoints S)) (hinj' : InjOn ψ' (shapePoints S'))
    (hcont : ContinuousOn ψ (shapePoints S)) (hcont' : ContinuousOn ψ' (shapePoints S'))
    (hψ : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (S.plaque c q))
    (hψ' : ∀ q ∈ unitSquare, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (S'.plaque c' q) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ' (S'.plaque c' q)))
    {U : Set M} (hU : IsOpen U) (hc : ∀ q ∈ unitSquare, ψ (S.plaque c q) ∈ U)
    (h : ∀ z : Σ x : M, TangentSpace I x × TangentSpace I x × V, z.1 ∈ U →
      (z ∈ (Figure.image I ψ (shapeFigure S)).1 ↔ z ∈ (Figure.image I ψ' (shapeFigure S')).1))
    (top : Bool) :
    S'.graph.baseColour S'.colouring.ribbon c' top =
      S.graph.baseColour S.colouring.ribbon c top := by
  refine baseColour_eq_of_signedLeg (map_signedLeg_eq_of_image hS hS' hsame hinj hinj' hcont' hψ
    hψ' (fun q hq => ?_) (fun z hz hzU => (h z hzU).1 hz) (fun z hz hr => (h z ?_).2 hz) top)
  · exact (hcont _ (LatticeConjectures.Skein.plaque_mem_shapePoints c hq)).eventually
      (hU.mem_nhds (hc q hq))
  · rw [hsame.range_eq] at hr
    obtain ⟨q, hq⟩ := hr
    exact hq ▸ hc q q.2

end Bases

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {T : CobordismGraph (S := S) (S' := S') W} {ψ : ℝ × ℝ × ℝ → W.carrier}

/-- Only the points of a drawing in the open cube go to the interior of the bordism. -/
theorem IsClosedChart.mem_openCube (hψ : IsClosedChart T ψ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ T.diagram.support) (h : ψ p ∈ (𝓡∂ (2 + 1)).interior W.carrier) : p ∈ openCube := by
  refine (mem_openCube_or_face T.diagram hp).resolve_right ?_
  rintro ⟨top, a, ha, rfl⟩
  refine Set.disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := W.carrier)) h ?_
  cases top
  · obtain ⟨p, -, h', he⟩ := T.bottom_end a ha
    rw [hψ.bottom_eq a ha p h' he]
    exact inEnd_mem_boundary W _
  · obtain ⟨p, -, h', he⟩ := T.top_end a ha
    rw [hψ.top_eq a ha p h' he]
    exact outEnd_mem_boundary W _

/-- The points of a drawing in the open cube go to the interior of the bordism. -/
theorem IsClosedChart.mem_interior (hψ : IsClosedChart T ψ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ T.diagram.support) (hc : p ∈ openCube) :
    ψ p ∈ (𝓡∂ (2 + 1)).interior W.carrier := by
  have hn := T.support_subset_nhd ⟨hp, hc⟩
  rw [hψ.eqOn ⟨p, hn⟩ hc]
  by_contra h
  rw [← mem_compl_iff, ModelWithCorners.compl_interior, ← W.range_boundaryMap] at h
  obtain ⟨y, hy⟩ := h
  exact T.chart_ne_boundaryMap _ hn y hy.symm

/-- In the open cube the continued embedding is an immersion at the drawing. -/
theorem IsClosedChart.mdifferentiableAt (hψ : IsClosedChart T ψ) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ T.diagram.support) (hc : p ∈ openCube) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ p ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ p) := by
  have hn := T.support_subset_nhd ⟨hp, hc⟩
  have hev : ψ =ᶠ[𝓝 p] T.chart ⟨p, hn⟩ :=
    (hψ.eqOn _).eventuallyEq_of_mem (isOpen_openCube.mem_nhds hc)
  refine ⟨(T.mdifferentiableAt_chart _ hn).congr_of_eventuallyEq hev, ?_⟩
  rw [hev.mfderiv_eq]
  exact (T.bijective_mfderiv_chart _ hn).injective

/-- The coupons of the figure of a graph. -/
theorem IsClosedChart.mem_figure_snd_iff (hψ : IsClosedChart T ψ)
    (w : (unitSquare → W.carrier) × Arrow C) :
    w ∈ T.figure.2 ↔ ∃ c, w.2 = Arrow.mk (T.diagram.colouring.coupon c) ∧
      IsSameCoupon (ψ ∘ unitSquare.domRestrict (T.diagram.plaque c)) w.1 := by
  have e : ∀ h c, T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c) =
      ψ ∘ unitSquare.domRestrict (T.diagram.plaque c) := fun h c =>
    funext fun q => (hψ.eqOn h (T.diagram.plaque_mem_openCube c q q.2)).symm
  rw [T.mem_figure_snd_iff]
  constructor
  · rintro ⟨h, _, ⟨c, rfl⟩, h2, hs⟩
    exact ⟨c, h2, e h c ▸ hs⟩
  · rintro ⟨c, h2, hs⟩
    have hq : (0 : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    have h : T.nhd.Nonempty := ⟨_, T.support_subset_nhd
      ⟨T.diagram.plaque_mem_support c hq, T.diagram.plaque_mem_openCube c _ hq⟩⟩
    exact ⟨h, _, ⟨c, rfl⟩, h2, (e h c).symm ▸ hs⟩

variable {V : Type u'} [Category.{v'} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The points of a figure in the bordism with the colours that `κ` gives to points. -/
def paint (κ : W.carrier → V)
    (F : Set (Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) :
    Set (Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V) :=
  (fun z => ⟨z.1, z.2.1, z.2.2.1, κ z.1⟩) '' F

/-- The data of the graph `T` with the colouring `χ`. -/
abbrev dataWith (T : CobordismGraph (S := S) (S' := S') W) (χ : T.diagram.graph.Colouring V) :
    Shape V :=
  ⟨T.diagram.graph, χ, T.diagram.strand, T.diagram.framing, T.diagram.plaque⟩

/-- **The points of a graph with other colours.** -/
theorem mem_image_iff_mem_paint (hψ : IsClosedChart T ψ) (χ : T.diagram.graph.Colouring V)
    {κ : W.carrier → V}
    {z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V}
    (hz : z.1 ∈ (𝓡∂ (2 + 1)).interior W.carrier)
    (hκ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ψ (T.diagram.strand r s) = z.1 → κ z.1 = χ.ribbon r) :
    z ∈ (Figure.image (𝓡∂ (2 + 1)) ψ (shapeFigure (dataWith T χ))).1 ↔
      z ∈ paint κ T.figure.1 := by
  have hpush : ∀ (h : T.nhd.Nonempty) (w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
      w.1 ∈ openCube → pushPoint ψ w = pushPoint (T.chart h) w := fun h w hw =>
    pushPoint_congr w ((hψ.eqOn h).eventuallyEq_of_mem (isOpen_openCube.mem_nhds hw))
  constructor
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    have hcube := hψ.mem_openCube (T.diagram.strand_mem_support r hs) hz
    have h : T.nhd.Nonempty := ⟨_, T.support_subset_nhd ⟨T.diagram.strand_mem_support r hs, hcube⟩⟩
    refine ⟨_, (T.mem_figure_fst_iff _).2 ⟨h, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hcube, rfl⟩, ?_⟩
    rw [← hpush h _ hcube]
    exact congrArg (fun X => (⟨_, _, _, X⟩ :
      Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V))
      (hκ r s hs rfl)
  · rintro ⟨_, hz₀, rfl⟩
    obtain ⟨h, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hcube, rfl⟩ := (T.mem_figure_fst_iff _).1 hz₀
    refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
    rw [← hpush h _ hcube] at hκ ⊢
    exact congrArg (fun X => (⟨_, _, _, X⟩ :
      Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × V))
      (hκ r s hs rfl).symm

end FurtherNotions.DualGraph

end
