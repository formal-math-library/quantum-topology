/-
Charts of the orbit space of a region bounded by planes.
-/
import Canon.Lemmas.GeodesicBoundary.Orbit
import Mathlib.Topology.PartialHomeomorph.Basic

/-!
# Charts of an orbit space

Let `M` be identified with the orbit space of a closed convex region `D` of hyperbolic 3-space `H³`,
bounded by totally geodesic planes, under a group `Γ` of isometries that acts freely and properly
discontinuously.  The local inverses of the projection `D → M` on small balls of `D` are charts of
`M`: their images are relatively open subsets of closed half-spaces, and two of them differ by one
element of `Γ`.
-/

open Set Filter Topology Metric
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace ComparisonTheorems.GeodesicBoundary

variable {M : Type*} [TopologicalSpace M] (S : GeodesicBoundaryStructure M)

/-- On an open subset of the region on which the projection is injective it has an inverse, as a
partial homeomorphism from the manifold to hyperbolic 3-space. -/
theorem exists_localInverse {U : Set S.domain} (hU : IsOpen U) (hinj : InjOn (proj S) U) :
    ∃ φ : PartialHomeomorph M UpperHalfSpace, φ.source = proj S '' U ∧
      φ.target = Subtype.val '' U ∧ ∀ q ∈ U, φ (proj S q) = q := by
  let := S.domainAction
  have : Nonempty S.domain := S.interior_nonempty.mono interior_subset |>.to_subtype
  have hq := isQuotientCoveringMap_proj S
  let e : OpenPartialHomeomorph S.domain M :=
    OpenPartialHomeomorph.ofContinuousOpen (hinj.toPartialEquiv (proj S) U)
      hq.continuous.continuousOn hq.isOpenQuotientMap.isOpenMap hU
  have hes : ∀ q ∈ U, e.symm (proj S q) = q := fun q hq => e.left_inv hq
  have hext : ∀ q : S.domain, Function.extend Subtype.val (proj S)
      (fun _ => proj S (Classical.arbitrary _)) (q : UpperHalfSpace) = proj S q :=
    fun q => Subtype.val_injective.extend_apply _ _ q
  refine ⟨{ toFun := fun x => e.symm x
            invFun := Function.extend Subtype.val (proj S) fun _ => proj S (Classical.arbitrary _)
            source := proj S '' U
            target := Subtype.val '' U
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            continuousOn_toFun := continuous_subtype_val.comp_continuousOn e.continuousOn_symm
            continuousOn_invFun := ?_ }, rfl, rfl, fun q hq => congrArg Subtype.val (hes q hq)⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq, congrArg Subtype.val (hes q hq).symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq, (hext q).symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [hes q hq, hext]
  · rintro _ ⟨q, hq, rfl⟩
    rw [hext, hes q hq]
  · have h : ContinuousOn (Function.extend Subtype.val (proj S)
        fun _ => proj S (Classical.arbitrary _)) S.domain := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hq.continuous.congr fun q => (hext q).symm
    exact h.mono (by rintro _ ⟨q, -, rfl⟩; exact q.2)

/-- Every point of the region has a small ball: the region is a half-space in the ball about it, and
the radius is small compared with the distances by which the elements of the group move the
point. -/
theorem exists_smallBall (p : S.domain) : ∃ r > 0,
    (∀ τ ∈ S.Γ, τ ≠ 1 → 4 * r ≤ dist (p : UpperHalfSpace) (τ p)) ∧
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, S.domain ⊆ g '' side ∧
      ball (p : UpperHalfSpace) r ∩ g '' side ⊆ S.domain := by
  obtain ⟨g, -, hside, hnear⟩ := exists_halfSpace S p.2
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  -- the elements that move the point by at most `1`
  set F := {τ : UpperHalfSpace ≃ᵢ UpperHalfSpace | τ ∈ S.Γ ∧ dist (p : UpperHalfSpace) (τ p) ≤ 1}
  have hF : (F \ {1}).Finite := by
    refine ((S.properlyDiscontinuous p 1).subset ?_).sdiff
    rintro τ ⟨hτ, h⟩
    exact ⟨hτ, τ p, ⟨p, mem_closedBall_self zero_le_one, rfl⟩, by rwa [mem_closedBall, dist_comm]⟩
  obtain ⟨δ, hδ, hδF⟩ : ∃ δ > (0 : ℝ), ∀ τ ∈ F \ {1}, δ ≤ dist (p : UpperHalfSpace) (τ p) := by
    rcases (F \ {1}).eq_empty_or_nonempty with hE | hne
    · exact ⟨1, one_pos, fun τ hτ => absurd (hE ▸ hτ) (notMem_empty τ)⟩
    · obtain ⟨τ, hτ, hmin⟩ := (F \ {1}).exists_min_image (fun τ => dist (p : UpperHalfSpace) (τ p))
        hF hne
      exact ⟨_, dist_pos.2 fun h => hτ.2 (S.free τ hτ.1.1 p h.symm), hmin⟩
  refine ⟨min r (min (1 / 4) (δ / 4)), by positivity, fun τ hτ hne => ?_, g,
    fun x hx => ⟨g.symm x, hside x hx, g.apply_symm_apply x⟩, ?_⟩
  · by_cases h : dist (p : UpperHalfSpace) (τ p) ≤ 1
    · have := hδF τ ⟨⟨hτ, h⟩, hne⟩
      have := (min_le_right r _).trans (min_le_right (1 / 4) (δ / 4))
      linarith
    · have := (min_le_right r _).trans (min_le_left (1 / 4) (δ / 4))
      linarith
  · rintro x ⟨hx, y, hy, rfl⟩
    exact hball (g y) (ball_subset_ball (min_le_left _ _) hx) (by rwa [g.symm_apply_apply])

/-- **Charts of the orbit space.** The manifold is covered by local inverses of the projection,
each a homeomorphism from an open subset of the manifold onto a relatively open subset of a closed
half-space, such that any two of them differ by one element of the group. -/
theorem exists_charts : ∃ A : Set (PartialHomeomorph M UpperHalfSpace),
    (∀ φ ∈ A, IsOpen φ.source) ∧
    (∀ φ ∈ A, ∃ U : Set UpperHalfSpace, IsOpen U ∧
      ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, φ.target = U ∩ g '' side) ∧
    (∀ x, ∃ φ ∈ A, x ∈ φ.source) ∧
    (∀ φ ∈ A, ∀ p, proj S p ∈ φ.source →
      ∃ g ∈ S.Γ, ∀ᶠ q : S.domain in 𝓝 p, (q : UpperHalfSpace) = g (φ (proj S q))) ∧
    ∀ φ ∈ A, ∀ ψ ∈ A, ∃ g ∈ S.Γ, ∀ x ∈ φ.source ∩ ψ.source, ψ x = g (φ x) := by
  let := S.domainAction
  have hq := isQuotientCoveringMap_proj S
  refine ⟨{φ | ∃ p : S.domain, ∃ r > 0,
    (∀ τ ∈ S.Γ, τ ≠ 1 → 4 * r ≤ dist (p : UpperHalfSpace) (τ p)) ∧
    (∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, S.domain ⊆ g '' side ∧
      ball (p : UpperHalfSpace) r ∩ g '' side ⊆ S.domain) ∧
    φ.source = proj S '' ball p r ∧ φ.target = Subtype.val '' ball p r ∧
    ∀ q ∈ ball p r, φ (proj S q) = q}, ?_, ?_, fun x => ?_, ?_, ?_⟩
  · rintro φ ⟨p, r, hr, -, -, hs, -⟩
    rw [hs]
    exact hq.isOpenQuotientMap.isOpenMap _ isOpen_ball
  · rintro φ ⟨p, r, hr, -, ⟨g, hg, hg'⟩, -, ht, -⟩
    refine ⟨ball p r, isOpen_ball, g, ?_⟩
    rw [ht]
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hq, hg q.2⟩
    · intro hy
      exact ⟨⟨y, hg' hy⟩, hy.1, rfl⟩
  · obtain ⟨p, rfl⟩ := surjective_proj S x
    obtain ⟨r, hr, hdisp, hhalf⟩ := exists_smallBall S p
    have hinj : InjOn (proj S) (ball p r) := by
      intro a ha b hb hab
      obtain ⟨τ, hτ, h⟩ := (proj_eq_proj_iff S).1 hab
      by_cases h1 : τ = 1
      · exact Subtype.ext (by rw [← h, h1]; rfl)
      · have ha' : dist (a : UpperHalfSpace) p < r := ha
        have hb' : dist (b : UpperHalfSpace) p < r := hb
        have h2 := dist_triangle (p : UpperHalfSpace) b (τ p)
        rw [dist_comm (p : UpperHalfSpace) b, ← h, τ.dist_eq, h] at h2
        linarith [hdisp τ hτ h1]
    obtain ⟨φ, hs, ht, hφ⟩ := exists_localInverse S isOpen_ball hinj
    exact ⟨φ, ⟨p, r, hr, hdisp, hhalf, hs, ht, hφ⟩, hs.superset ⟨p, mem_ball_self hr, rfl⟩⟩
  · rintro φ ⟨p, r, hr, -, -, hs, -, hφ⟩ a ha
    obtain ⟨b, hb, hab⟩ := hs.subset ha
    obtain ⟨τ, hτ, hτb⟩ := (proj_eq_proj_iff S).1 hab
    refine ⟨τ, hτ, ?_⟩
    -- near `a` the element of the orbit in the ball is the image under one element of the group
    have hmem : ∀ᶠ q : S.domain in 𝓝 a, (⟨τ⁻¹, inv_mem hτ⟩ : S.Γ) • q ∈ ball p r := by
      refine ((hq.continuous_const_smul _).tendsto a).eventually (isOpen_ball.eventually_mem ?_)
      convert hb using 1
      refine Subtype.ext ?_
      change τ⁻¹ (a : UpperHalfSpace) = b
      rw [← hτb, IsometryEquiv.inv_apply_self]
    filter_upwards [hmem] with q hq'
    rw [← hq.map_smul ⟨τ⁻¹, inv_mem hτ⟩ (e := q), hφ _ hq']
    exact (IsometryEquiv.apply_inv_self τ (q : UpperHalfSpace)).symm
  · rintro φ ⟨p, r, hr, hp, -, hs, -, hφ⟩ ψ ⟨p', r', hr', hp', -, hs', -, hψ⟩
    -- over each common point the two charts differ by an element of the group
    have key : ∀ x ∈ φ.source ∩ ψ.source, ∃ τ ∈ S.Γ, ψ x = τ (φ x) ∧
        dist (φ x) p < r ∧ dist (ψ x) p' < r' := by
      rintro x ⟨hx, hx'⟩
      obtain ⟨q, hq, rfl⟩ := hs.subset hx
      obtain ⟨q', hq', h⟩ := hs'.subset hx'
      obtain ⟨τ, hτ, h'⟩ := (proj_eq_proj_iff S).1 h.symm
      exact ⟨τ, hτ, by rw [hφ q hq, ← h, hψ q' hq', h'], by rwa [hφ q hq],
        by rwa [← h, hψ q' hq']⟩
    rcases (φ.source ∩ ψ.source).eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
    · exact ⟨1, one_mem _, fun x hx => absurd (hE ▸ hx) (notMem_empty x)⟩
    obtain ⟨τ, hτ, e, h1, h2⟩ := key x₀ hx₀
    refine ⟨τ, hτ, fun x hx => ?_⟩
    obtain ⟨σ, hσ, e', h1', h2'⟩ := key x hx
    suffices σ = τ by rw [e', this]
    by_contra hne
    rw [e] at h2
    rw [e'] at h2'
    set u := φ x₀
    set v := φ x
    have d1 := hp (σ⁻¹ * τ) (mul_mem (inv_mem hσ) hτ) fun h => hne (inv_mul_eq_one.1 h)
    have d2 := hp' (τ * σ⁻¹) (mul_mem hτ (inv_mem hσ)) fun h => hne (mul_inv_eq_one.1 h).symm
    rw [← σ.dist_eq, IsometryEquiv.mul_apply, IsometryEquiv.apply_inv_self] at d1
    rw [← τ⁻¹.dist_eq, IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] at d2
    have e1 : dist (τ⁻¹ (p' : UpperHalfSpace)) u = dist (τ u) p' := by
      rw [← τ.dist_eq, IsometryEquiv.apply_inv_self, dist_comm]
    have e2 : dist v (σ⁻¹ (p' : UpperHalfSpace)) = dist (σ v) p' := by
      rw [← σ.dist_eq, IsometryEquiv.apply_inv_self]
    have t1 := dist_triangle4 (σ (p : UpperHalfSpace)) (σ v) (τ u) (τ p)
    have t2 := dist_triangle_right (σ v) (τ u) (p' : UpperHalfSpace)
    have t3 := dist_triangle4 (τ⁻¹ (p' : UpperHalfSpace)) u v (σ⁻¹ (p' : UpperHalfSpace))
    have t4 := dist_triangle_right u v (p : UpperHalfSpace)
    rw [σ.dist_eq, τ.dist_eq, dist_comm (p : UpperHalfSpace) v] at t1
    linarith

end ComparisonTheorems.GeodesicBoundary
