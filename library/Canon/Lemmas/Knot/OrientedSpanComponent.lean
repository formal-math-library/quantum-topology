/-
The component of the knot in a compact two-sided surface.
-/
import Canon.Lemmas.Knot.OrientedSpan

/-!
# The component of the knot in a compact two-sided surface

Cutting and pasting a spanning surface of a knot along a disc or a sphere gives a compact
two-sided surface with boundary the knot which need not be connected.  The connected component
that contains the knot is again such a surface, and it is connected: it is a two-sided spanning
surface of the knot.

The point is that a surface is locally connected: the part of the surface in a small chart
neighbourhood of one of its points is the image of a convex piece of a plane or of a half-plane,
so it lies in one component.  Hence a flattening chart of the whole surface restricts to a
flattening chart of the component.

## Main statements

* `Knot.IsSurfaceAt.connectedComponentIn`, `Knot.IsSurfaceWithEdgeAt.connectedComponentIn`: a
  connected component of a surface is a surface near each of its points, with the same boundary
  curve.
* `Knot.carrier_subset_connectedComponentIn`: a knot lies in one connected component of each set
  that contains it.
* `Knot.IsOrientedSpan.of_connectedComponentIn`: the component of the knot in a compact two-sided
  surface with boundary the knot is a two-sided spanning surface of the knot.
-/

open scoped Manifold ContDiff
open Set

namespace Knot

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {G : Set (EuclideanSpace ℝ (Fin 3))} {x₀ p : EuclideanSpace ℝ (Fin 3)}

/-- If a chart carries the part of `S` in its source onto the part of its target in `P`, and `T`
is a set with the same trace as `S` on the open set `U`, then the chart restricted to `U` carries
the part of `T` in its source onto the part of its target in `P`. -/
private theorem image_restr_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph X Y) {U S T : Set X} {P : Set Y} (hU : IsOpen U)
    (hT : T ∩ U = S ∩ U) (h : φ '' (φ.source ∩ S) = φ.target ∩ P) :
    φ.restr U '' ((φ.restr U).source ∩ T) = (φ.restr U).target ∩ P := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hxT⟩, rfl⟩
    refine ⟨(φ.restr U).map_source hx, ?_⟩
    rw [φ.restr_source' U hU] at hx
    have hxS : x ∈ S := ((hT ▸ ⟨hxT, hx.2⟩ : x ∈ S ∩ U)).1
    have h1 : φ x ∈ φ.target ∩ P := h ▸ mem_image_of_mem φ ⟨hx.1, hxS⟩
    exact h1.2
  · rintro y ⟨hy, hyP⟩
    have hy' : y ∈ φ.target ∩ φ.symm ⁻¹' U := by
      have := hy
      rwa [φ.restr_target, hU.interior_eq] at this
    have h1 : y ∈ φ '' (φ.source ∩ S) := h ▸ ⟨hy'.1, hyP⟩
    obtain ⟨x, ⟨hx, hxS⟩, rfl⟩ := h1
    have hxU : x ∈ U := by
      have := hy'.2
      rwa [mem_preimage, φ.left_inv hx] at this
    have hxT : x ∈ T := ((hT.symm ▸ ⟨hxS, hxU⟩ : x ∈ T ∩ U)).1
    exact ⟨x, ⟨by rw [φ.restr_source' U hU]; exact ⟨hx, hxU⟩, hxT⟩, rfl⟩

/-- A set that a chart flattens onto a convex set is locally connected at the points of the
source of the chart: each such point of a connected component of the set has an open
neighbourhood on which the component and the set have the same trace. -/
theorem exists_isOpen_connectedComponentIn_inter_eq
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex ℝ P) (hp : p ∈ φ.source)
    (hpC : p ∈ connectedComponentIn G x₀) (h : φ '' (φ.source ∩ G) = φ.target ∩ P) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ p ∈ U ∧ connectedComponentIn G x₀ ∩ U = G ∩ U := by
  have hpG : p ∈ G := connectedComponentIn_subset G x₀ hpC
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp φ.open_target (φ p) (φ.map_source hp)
  have hφp : φ p ∈ φ.target ∩ P := h ▸ mem_image_of_mem φ ⟨hp, hpG⟩
  have hpb : φ p ∈ Metric.ball (φ p) r := Metric.mem_ball_self hr
  -- the part of the set in the chart neighbourhood is the image of a convex set
  have hsub : φ.symm '' (Metric.ball (φ p) r ∩ P) ⊆ G := by
    rintro _ ⟨y, ⟨hy, hyP⟩, rfl⟩
    have h1 : y ∈ φ '' (φ.source ∩ G) := h ▸ ⟨hball hy, hyP⟩
    obtain ⟨x, ⟨hx, hxG⟩, rfl⟩ := h1
    rwa [φ.left_inv hx]
  have hconn : IsPreconnected (φ.symm '' (Metric.ball (φ p) r ∩ P)) :=
    ((convex_ball (φ p) r).inter hP).isPreconnected.image _
      (φ.continuousOn_symm.mono (inter_subset_left.trans hball))
  have hpmem : p ∈ φ.symm '' (Metric.ball (φ p) r ∩ P) :=
    ⟨φ p, ⟨hpb, hφp.2⟩, φ.left_inv hp⟩
  have hC : φ.symm '' (Metric.ball (φ p) r ∩ P) ⊆ connectedComponentIn G x₀ := by
    rw [connectedComponentIn_eq hpC]
    exact hconn.subset_connectedComponentIn hpmem hsub
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p) r, φ.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hp, hpb⟩, ?_⟩
  apply Subset.antisymm
  · exact fun x hx => ⟨connectedComponentIn_subset G x₀ hx.1, hx.2⟩
  · rintro x ⟨hxG, hx, hxb⟩
    have h1 : φ x ∈ φ.target ∩ P := h ▸ mem_image_of_mem φ ⟨hx, hxG⟩
    exact ⟨hC ⟨φ x, ⟨hxb, h1.2⟩, φ.left_inv hx⟩, hx, hxb⟩

/-- The coordinate plane `y₀ = 0` is convex. -/
theorem convex_plane : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
  intro x hx y hy a b _ _ _
  have hx' : x 0 = 0 := hx
  have hy' : y 0 = 0 := hy
  simp [hx', hy']

/-- The closed half-plane `y₀ = 0`, `y₁ ≥ 0` is convex. -/
theorem convex_halfPlane :
    Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0 ∧ 0 ≤ y 1} := by
  intro x hx y hy a b ha hb _
  have hx' : x 0 = 0 := hx.1
  have hy' : y 0 = 0 := hy.1
  have hx1 : 0 ≤ x 1 := hx.2
  have hy1 : 0 ≤ y 1 := hy.2
  refine ⟨by simp [hx', hy'], ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  positivity

/-- A connected component of a set that is a smooth surface near one of the points of the
component is a smooth surface near that point. -/
theorem IsSurfaceAt.connectedComponentIn (h : IsSurfaceAt G p)
    (hp : p ∈ connectedComponentIn G x₀) : IsSurfaceAt (connectedComponentIn G x₀) p := by
  obtain ⟨φ, hφ, hpφ, hF⟩ := h
  obtain ⟨U, hU, hpU, hCU⟩ := exists_isOpen_connectedComponentIn_inter_eq convex_plane hpφ hp hF
  refine ⟨φ.restr U, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ hU, ?_,
    image_restr_eq φ hU hCU hF⟩
  rw [φ.restr_source' U hU]
  exact ⟨hpφ, hpU⟩

/-- A connected component of a set that is a smooth surface with boundary curve `C` near one of
the points of the component is a smooth surface with boundary curve `C` near that point. -/
theorem IsSurfaceWithEdgeAt.connectedComponentIn {C : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSurfaceWithEdgeAt G C p) (hp : p ∈ connectedComponentIn G x₀) :
    IsSurfaceWithEdgeAt (connectedComponentIn G x₀) C p := by
  obtain ⟨φ, hφ, hpφ, hF, hC⟩ := h
  obtain ⟨U, hU, hpU, hCU⟩ :=
    exists_isOpen_connectedComponentIn_inter_eq convex_halfPlane hpφ hp hF
  refine ⟨φ.restr U, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ hU, ?_,
    image_restr_eq φ hU hCU hF, image_restr_eq φ hU rfl hC⟩
  rw [φ.restr_source' U hU]
  exact ⟨hpφ, hpU⟩

/-- A knot lies in the connected component of its base point `K 0 0` in every set that contains
the knot. -/
theorem carrier_subset_connectedComponentIn (hK : K.carrier ⊆ G) :
    K.carrier ⊆ connectedComponentIn G (K 0 0) := by
  have hrange : K.carrier = range (K 0) := by
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range]
    exact ⟨fun ⟨i, t, ht⟩ => ⟨t, by rwa [Subsingleton.elim 0 i]⟩, fun ⟨t, ht⟩ => ⟨0, t, ht⟩⟩
  rw [hrange] at hK ⊢
  exact (isPreconnected_range (K.contMDiff 0).continuous).subset_connectedComponentIn
    (mem_range_self 0) hK

/-- Let `G` be a compact set that is a smooth surface with boundary curve the knot `K` (near
its points off the knot and along the knot), with a continuous field of unit normals, but not
assumed connected.  Then the connected component of `G` that contains the knot is a two-sided
spanning surface of `K`. -/
theorem IsOrientedSpan.of_connectedComponentIn (hG : IsCompact G)
    (h1 : ∀ p ∈ G \ K.carrier, IsSurfaceAt G p)
    (h2 : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt G K.carrier p)
    (hc : ContinuousOn ν G) (hn : ∀ p ∈ G, ‖ν p‖ = 1)
    (h0 : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ G) → HasDerivWithinAt γ w (Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0) :
    IsOrientedSpan K (connectedComponentIn G (K 0 0)) ν := by
  have hKG : K.carrier ⊆ G := fun p hp => (h2 p hp).mem hp
  have hKC : K.carrier ⊆ connectedComponentIn G (K 0 0) := carrier_subset_connectedComponentIn hKG
  have hCG : connectedComponentIn G (K 0 0) ⊆ G := connectedComponentIn_subset G (K 0 0)
  have hx₀ : K 0 0 ∈ G := hKG (mem_iUnion.mpr ⟨0, mem_range_self 0⟩)
  have hclosed : IsClosed (connectedComponentIn G (K 0 0)) := by
    rw [connectedComponentIn_eq_image hx₀]
    exact hG.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  exact
    { isCompact := hG.of_isClosed_subset hclosed hCG
      isConnected := isConnected_connectedComponentIn_iff.mpr hx₀
      isSurfaceAt := fun p hp => (h1 p ⟨hCG hp.1, hp.2⟩).connectedComponentIn hp.1
      isSurfaceWithEdgeAt := fun p hp => (h2 p hp).connectedComponentIn (hKC hp)
      continuousOn := hc.mono hCG
      norm_eq_one := fun p hp => hn p (hCG hp)
      inner_eq_zero := fun γ w hγ hw => h0 γ w (fun s hs => hCG (hγ s hs)) hw }

end Knot
