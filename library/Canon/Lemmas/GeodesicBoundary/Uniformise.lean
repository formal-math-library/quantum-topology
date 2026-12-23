/-
Complete spaces with totally geodesic boundary are orbit spaces of regions bounded by planes.
-/
import Canon.Hyperbolic.GeodesicBoundary
import Canon.Lemmas.GeodesicBoundary.Motion
import Canon.Lemmas.GeodesicBoundary.Region
import Canon.Lemmas.Topology.CompactQuotient
import Mathlib.Topology.Covering.Quotient

/-!
# From the developing map to the orbit space

Let a group `G` act on a complete space `E` so that `p : E → M` is the quotient covering map, and
let `dev : E → H³` be a developing map onto half-balls on which `G` acts through isometries.  Then
`dev` identifies `E` with a closed convex region bounded by planes, and `M` with the orbit space of
this region by the holonomy group, which acts freely and properly discontinuously on `H³`.

* `ComparisonTheorems.GeodesicBoundary.IsLocalSide.exists_structure`.
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace

namespace ComparisonTheorems.GeodesicBoundary.IsLocalSide

variable {E M G : Type*} [MetricSpace E] [CompleteSpace E] [TopologicalSpace M] [Group G]
  [MulAction G E] {p : E → M} {dev : E → UpperHalfSpace}
  {hol : G →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **A complete space with totally geodesic boundary is an orbit space.** The region is the image
of the developing map, the group is the holonomy group, and the developing map covers the
identification of `M` with the orbit space. -/
theorem exists_structure (hE : HasPointsBetween E) (h : IsLocalSide dev)
    (hp : IsQuotientCoveringMap p G) (hhol : ∀ (γ : G) (e : E), dev (γ • e) = hol γ (dev e))
    (hfr : (frontier (range dev)).Nonempty) :
    ∃ S : GeodesicBoundaryStructure M, S.domain = range dev ∧ S.Γ = hol.range ∧
      ∀ (e : E) (he : dev e ∈ S.domain), S.homeomorph (p e) = Quot.mk _ ⟨dev e, he⟩ := by
  have hiso := isometry hE h
  have hprop : ProperSpace E := by
    have := h.weaklyLocallyCompactSpace
    exact hE.properSpace
  obtain ⟨e₀⟩ : Nonempty E := by
    obtain ⟨x, hx⟩ := hfr
    obtain ⟨e, -⟩ := (isClosed_range hE h).frontier_subset hx
    exact ⟨e⟩
  have himage : ∀ g ∈ hol.range, g '' range dev = range dev := by
    rintro _ ⟨γ, rfl⟩
    ext x
    constructor
    · rintro ⟨_, ⟨e, rfl⟩, rfl⟩
      exact ⟨γ • e, hhol γ e⟩
    · rintro ⟨e, rfl⟩
      exact ⟨dev (γ⁻¹ • e), mem_range_self _, by rw [← hhol, smul_inv_smul]⟩
  have hfree : ∀ g ∈ hol.range, ∀ x : UpperHalfSpace, g x = x → g = 1 := by
    rintro _ ⟨γ, rfl⟩ x hx
    obtain ⟨_, ⟨e, rfl⟩, he⟩ := exists_fixedPoint_mem (range_nonempty_iff_nonempty.2 ⟨e₀⟩)
      (isClosed_range hE h) (convex_range hE h) (himage _ ⟨γ, rfl⟩) hx
    have := hp.isCancelSMul
    have h1 : γ • e = (1 : G) • e := by
      rw [one_smul]
      exact hiso.injective (by rw [hhol, he])
    rw [IsCancelSMul.right_cancel γ 1 e h1, map_one]
  have hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      g ∈ hol.range ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
    refine finite_closedBall_of_orbit (Γ := hol.range) (a := dev e₀) fun R => ?_
    -- the orbit of `e₀` is uniformly discrete
    obtain ⟨U, hU, hUγ⟩ := hp.disjoint e₀
    obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
    have hsmul : ∀ (γ : G) (a b : E), dist (γ • a) (γ • b) = dist a b := fun γ a b => by
      rw [← hiso.dist_eq, hhol, hhol, (hol γ).dist_eq, hiso.dist_eq]
    have hsep : ∀ γ γ' : G, dist (γ • e₀) (γ' • e₀) < δ → γ • e₀ = γ' • e₀ := by
      intro γ γ' hd
      have h1 : γ'⁻¹ * γ = 1 := by
        refine hUγ _ ⟨(γ'⁻¹ * γ) • e₀, ⟨e₀, mem_of_mem_nhds hU, rfl⟩, hδU ?_⟩
        rw [mem_ball, mul_smul, ← hsmul γ', smul_inv_smul]
        exact hd
      rw [inv_mul_eq_one.1 h1]
    have hfin : (range (fun γ : G => γ • e₀) ∩ closedBall e₀ R).Finite := by
      obtain ⟨t, -, htfin, htcover⟩ := finite_cover_balls_of_compact (isCompact_closedBall e₀ R)
        (half_pos hδ)
      refine (htfin.biUnion fun z _ => Set.Subsingleton.finite
        (s := range (fun γ : G => γ • e₀) ∩ ball z (δ / 2)) ?_).subset ?_
      · rintro _ ⟨⟨γ, rfl⟩, hγ⟩ _ ⟨⟨γ', rfl⟩, hγ'⟩
        refine hsep γ γ' ?_
        have := dist_triangle_right (γ • e₀) (γ' • e₀) z
        rw [mem_ball] at hγ hγ'
        linarith
      · rintro x ⟨hx, hxR⟩
        obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (htcover hxR)
        exact mem_iUnion₂.2 ⟨z, hz, hx, hxz⟩
    refine Set.Finite.of_finite_image (f := fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g (dev e₀))
      ((hfin.image dev).subset ?_) ?_
    · rintro _ ⟨_, ⟨⟨γ, rfl⟩, hγ⟩, rfl⟩
      refine ⟨γ • e₀, ⟨⟨γ, rfl⟩, ?_⟩, hhol γ e₀⟩
      rw [mem_closedBall, dist_comm, ← hiso.dist_eq, hhol]
      exact hγ
    · rintro g ⟨hg, -⟩ g' ⟨hg', -⟩ (e : g (dev e₀) = g' (dev e₀))
      refine inv_mul_eq_one.1 (hfree _ (hol.range.mul_mem (hol.range.inv_mem hg) hg') (dev e₀) ?_)
      rw [IsometryEquiv.mul_apply, ← e, IsometryEquiv.inv_apply_self]
  have : Nonempty E := ⟨e₀⟩
  -- the two quotients of `E`
  set rel := fun x y : range dev => ∃ g ∈ hol.range, g (x : UpperHalfSpace) = (y : UpperHalfSpace)
  have hequiv : Equivalence rel := by
    refine ⟨fun x => ⟨1, one_mem _, rfl⟩, ?_, ?_⟩
    · rintro x y ⟨g, hg, h⟩
      exact ⟨g⁻¹, inv_mem hg, by rw [← h]; exact g.symm_apply_apply _⟩
    · rintro x y z ⟨g, hg, h⟩ ⟨k, hk, h'⟩
      exact ⟨k * g, mul_mem hk hg, by rw [IsometryEquiv.mul_apply, h, h']⟩
  let D : E → range dev := fun e => ⟨dev e, mem_range_self e⟩
  have hD : IsQuotientMap (fun e => Quot.mk rel (D e)) :=
    isQuotientMap_quot_mk.comp (hiso.isEmbedding.toHomeomorph.isQuotientMap)
  have hker : ∀ a b : E, p a = p b ↔ Quot.mk rel (D a) = Quot.mk rel (D b) := by
    intro a b
    rw [hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨γ, rfl⟩
      exact (Quot.sound ⟨hol γ, ⟨γ, rfl⟩, (hhol γ b).symm⟩).symm
    · intro hab
      obtain ⟨_, ⟨γ, rfl⟩, hg⟩ := hequiv.eqvGen_iff.1 (Quot.eqvGen_exact hab.symm)
      exact ⟨γ, hiso.injective ((hhol γ b).trans hg)⟩
  refine ⟨{ domain := range dev
            Γ := hol.range
            isClosed := isClosed_range hE h
            interior_nonempty := interior_range_nonempty hE h
            convex := convex_range hE h
            frontier_nonempty := hfr
            exists_plane := fun x hx => by
              obtain ⟨g, h1, -, h2⟩ := exists_plane hE h hx
              exact ⟨g, h1, h2⟩
            image_domain := himage
            free := hfree
            properlyDiscontinuous := hpd
            homeomorph := hp.toIsQuotientMap.homeomorphOfKerEq hD hker },
    rfl, rfl, fun e he => hp.toIsQuotientMap.homeomorphOfKerEq_apply hD hker e⟩

end ComparisonTheorems.GeodesicBoundary.IsLocalSide
