/-
A frame of the tangent bundle of a toric threefold on every component of a curve, off a finite set.
-/
import Canon.Lemmas.GromovWitten.ToricSpace.InvariantCurves

/-!
# A triangle for every component of a curve

A holomorphic curve in the toric threefold of a triangulation leaves the chart of a suitable
triangle only at isolated points.  So the frame of this chart is one of the pulled back tangent
bundle off a finite set.

## Main definitions

* `GromovWitten.ToricTriangulation.IsGenericTriangle`: a choice of triangles.

## Main results

* `GromovWitten.ToricTriangulation.exists_isGenericTriangle`
* `GromovWitten.ToricTriangulation.IsGenericTriangle.finite`: the exceptional points.
-/

open Filter Set Topology
open scoped Manifold

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {f : Y → X.ComplexPoints} {σ : Y → Fin X.numTriangles}

/-- Next to a point a holomorphic curve lies in the divisor of a vertex, or off it. -/
theorem eventually_notMem_piece_or [RiemannSurface Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (p : ℤ × ℤ) (y : Y) :
    (∀ᶠ z in 𝓝 y, f z ∉ X.piece {p}ᶜ) ∨ ∀ᶠ z in 𝓝[≠] y, f z ∈ X.piece {p}ᶜ := by
  obtain ⟨τ, hτ⟩ := exists_mem_piece (f y)
  have hW : IsOpen (f ⁻¹' X.piece (range (X.vertex τ))) := (isOpen_piece _).preimage hf.continuous
  by_cases hp : p ∈ range (X.vertex τ)
  · obtain ⟨i, rfl⟩ := hp
    have hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => chart τ (f z) i)
        (f ⁻¹' X.piece (range (X.vertex τ))) := fun z hz =>
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).mdifferentiableAt).comp z
        ((mdifferentiableAt_chart hz).comp z (hf z))).mdifferentiableWithinAt
    by_cases h : ∃ᶠ z in 𝓝[≠] y, chart τ (f z) i = 0
    · left
      filter_upwards [hW.mem_nhds hτ, RiemannSurface.eventually_eq_of_frequently hW hg hτ h]
        with z hz hz0
      rw [mem_piece_compl_iff hz, not_not, hz0]
    · right
      filter_upwards [not_frequently.1 h, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hτ)] with z hz hzτ
      exact (mem_piece_compl_iff hzτ i).2 hz
  · right
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hτ)] with z hz
    exact piece_mono (subset_compl_singleton_iff.2 hp) hz

/-- A **choice of triangles**, one for every component of a curve, such that the curve leaves the
chart of its triangle only at isolated points. -/
structure IsGenericTriangle (f : Y → X.ComplexPoints) (σ : Y → Fin X.numTriangles) : Prop where
  eventually_eq : ∀ y, ∀ᶠ x in 𝓝 y, σ x = σ y
  eventually_mem : ∀ y, ∀ᶠ x in 𝓝[≠] y, f x ∈ (chart (σ y)).source

/-- **Every component of a curve has a triangle.** -/
theorem exists_isGenericTriangle [RiemannSurface Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) :
    ∃ σ : Y → Fin X.numTriangles, IsGenericTriangle f σ := by
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  let r : ConnectedComponents Y → Y := Function.surjInv ConnectedComponents.surjective_coe
  have hr : ∀ y : Y, r y ∈ connectedComponent y := fun y =>
    ConnectedComponents.coe_eq_coe'.1 (Function.surjInv_eq ConnectedComponents.surjective_coe _)
  choose σ hσ using fun K => exists_mem_piece (f (r K))
  refine ⟨fun y => σ y, fun y => eventually_of_mem
    (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun x hx =>
      congrArg σ (ConnectedComponents.coe_eq_coe'.2 hx), fun y => ?_⟩
  have h1 : ∀ p : X.Vertex, ∀ᶠ x in 𝓝[≠] y, p.1 ∉ range (X.vertex (σ y)) →
      f x ∈ X.piece {p.1}ᶜ := fun p => by
    by_cases hp : p.1 ∈ range (X.vertex (σ y))
    · exact .of_forall fun x h => absurd hp h
    · refine ((eventually_notMem_piece_or hf p y).resolve_left fun h => ?_).mono fun x hx _ => hx
      exact ((isClopen_setOf_eventually_notMem_piece hf p).connectedComponent_subset h
        (hr y)).self_of_nhds (piece_mono (subset_compl_singleton_iff.2 hp) (hσ y))
  filter_upwards [eventually_all.2 h1] with x hx
  rw [chart_source]
  obtain ⟨z, hz⟩ := point_surjective (f x)
  rw [← hz] at hx ⊢
  exact point_mem_piece.2 fun p hp => point_mem_piece.1 (hx p hp) p fun h => h rfl

omit [ChartedSpace ℂ Y] in
/-- On a compact curve there are finitely many exceptional points. -/
theorem IsGenericTriangle.finite [CompactSpace Y] (h : IsGenericTriangle f σ) :
    {y | f y ∉ (chart (σ y)).source}.Finite := by
  by_contra hS
  obtain ⟨y, hy⟩ := Set.Infinite.exists_accPt_principal hS
  obtain ⟨x, hx, h1, h2⟩ := ((accPt_iff_frequently_nhdsNE.1 hy).and_eventually
    ((h.eventually_mem y).and (mem_nhdsWithin_of_mem_nhds (h.eventually_eq y)))).exists
  exact hx (by rwa [h2])

end GromovWitten.ToricTriangulation
