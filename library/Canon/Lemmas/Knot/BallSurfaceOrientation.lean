/-
Maps between surfaces in the four-ball that fix the boundary preserve the orientation.
-/
import Canon.Lemmas.Knot.BallSurfaceChart
import Canon.Lemmas.Knot.Cobordism.OrientedMap
import Canon.Lemmas.Surface.TypeCompact

/-!
# Isotopies rel boundary match the orientations of surfaces in the four-ball

Two cobordisms from a knot to the empty link give oriented surfaces in the four-ball with the same
oriented boundary.  A continuous injective map of the first connected surface into the second that
fixes the knot pointwise extends by the identity over the cylinder below the knot, where both
surfaces have the same orientation, so it preserves orientation everywhere.

## Main results

* `Knot.LinkCobordism.isOrientationPreservingAt_of_fix_sphere`: the statement for one map.
* `Knot.TopologicallyIsotopicRelBoundary.exists_orientationPreserving`,
  `Knot.SmoothlyIsotopicRelBoundary.exists_orientationPreserving`: an isotopy rel boundary carries
  one surface onto the other with the orientations matching.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace Knot

/-- Space times time. -/
private abbrev Slab : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The space of the ball. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

namespace LinkCobordism

variable {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
  {C C' : LinkCobordism L E}

/-- A cobordism to the empty link has no point above the time `1`. -/
theorem mem_surface_of_nonneg (C : LinkCobordism L E) {p : Slab} (hp : p ∈ C.carrier)
    (h0 : 0 ≤ p.2) : p ∈ C.surface := by
  refine ⟨hp, h0, not_lt.1 fun h1 => ?_⟩
  obtain ⟨δ, hδ, ht⟩ := C.top'
  obtain ⟨i, -⟩ := mem_iUnion.1 (((ht p.2 (by linarith)).1 p.1).1 hp)
  exact i.elim0

/-- A continuous injective map between the surfaces of two cobordisms from a knot to the empty link,
the first of them connected, preserves orientation if it fixes the knot pointwise. -/
theorem preservesSurfaceOrientationAt_of_fix_bottom (hC : IsPreconnected C.surface)
    {k : Slab → Slab} (hk : ContinuousOn k C.surface) (hi : InjOn k C.surface)
    (hm : MapsTo k C.surface C'.surface) (hfix : ∀ p ∈ C.surface, p.2 = 0 → k p = p) {p : Slab}
    (hp : p ∈ C.surface) :
    PreservesSurfaceOrientationAt C.carrier C.coframe C'.carrier C'.coframe
      (fun p => if 0 ≤ p.2 then k p else p) p := by
  obtain ⟨ε, hε, hb⟩ := C.bottom'
  obtain ⟨ε', hε', hb'⟩ := C'.bottom'
  have hlow : ∀ p : Slab, p.2 ≤ 0 → (p ∈ C.carrier ↔ p ∈ C'.carrier) := fun p hp =>
    ((hb p.2 (hp.trans_lt hε)).1 p.1).trans ((hb' p.2 (hp.trans_lt hε')).1 p.1).symm
  have hsurf : ∀ p ∈ C.carrier, 0 ≤ p.2 → p ∈ C.surface := fun p => C.mem_surface_of_nonneg
  have hF : ContinuousOn (fun p : Slab => if 0 ≤ p.2 then k p else p) C.carrier := by
    refine ContinuousOn.if (fun p hp => ?_) (hk.mono fun p hp => ?_) continuousOn_id
    · have h0 := (frontier_le_subset_eq continuous_const continuous_snd hp.2).symm
      exact hfix p (hsurf p hp.1 h0.ge) h0
    · rw [(isClosed_le continuous_const continuous_snd).closure_eq] at hp
      exact hsurf p hp.1 hp.2
  have hFm : MapsTo (fun p : Slab => if 0 ≤ p.2 then k p else p) C.carrier C'.carrier := by
    intro p hp
    show (if 0 ≤ p.2 then k p else p) ∈ C'.carrier
    split_ifs with h0
    · exact (hm (hsurf p hp h0)).1
    · exact (hlow p (not_le.1 h0).le).1 hp
  have hFi : InjOn (fun p : Slab => if 0 ≤ p.2 then k p else p) C.carrier := by
    intro p hp r hr (h : (if 0 ≤ p.2 then k p else p) = if 0 ≤ r.2 then k r else r)
    split_ifs at h with h0 h1 h1
    · exact hi (hsurf p hp h0) (hsurf r hr h1) h
    · exact absurd (h ▸ (hm (hsurf p hp h0)).2.1) h1
    · exact absurd (h ▸ (hm (hsurf r hr h1)).2.1) h0
    · exact h
  -- a segment of the cylinder below a point of the knot
  have hL : ∀ t : ℝ, t ≤ 0 → (L 0 0, t) ∈ C.carrier := fun t ht =>
    ((hb t (ht.trans_lt hε)).1 _).2 (mem_iUnion.2 ⟨0, 0, rfl⟩)
  have hT : IsPreconnected (C.surface ∪ (fun t : ℝ => (L 0 0, t)) '' Icc (-1) 0) :=
    hC.union (L 0 0, 0) ⟨hL 0 le_rfl, le_rfl, zero_le_one⟩ ⟨0, by norm_num, rfl⟩
      (isPreconnected_Icc.image _ (by fun_prop))
  refine PreservesSurfaceOrientationAt.of_isPreconnected hF hFi hFm C.exists_chart' C'.exists_chart'
    hT (union_subset (fun p hp => hp.1) ?_) (p := (L 0 0, -1)) (Or.inr ⟨-1, by norm_num, rfl⟩)
    (Or.inl hp) ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact hL t ht.2
  -- there the map is the identity and the two surfaces have the same orientation
  obtain ⟨V, φ, hφ, q, hq, hqp⟩ := C.exists_chart' _ (hL (-1) (by norm_num))
  have hopen : IsOpen (V ∩ φ ⁻¹' {p | p.2 < 0}) :=
    hφ.contDiffOn.continuousOn.isOpen_inter_preimage hφ.isOpen
      (isOpen_lt continuous_snd continuous_const)
  have hφ₀ := hφ.mono inter_subset_left hopen
  have hq₀ : q ∈ V ∩ φ ⁻¹' {p | p.2 < 0} := ⟨hq, by rw [mem_preimage, hqp]; norm_num⟩
  refine ⟨_, _, φ, φ, q, id, hφ₀, hφ₀.of_inter_eq (isOpen_lt continuous_snd continuous_const)
    (U₀ := {p | p.2 < 0}) ?_ (fun r hr => hr.2) (fun r hr => ?_), hq₀, hqp, ?_,
    isOrientationPreservingAt_id q⟩
  · ext p
    exact and_congr_left fun h => hlow p (le_of_lt h)
  · have h0 : (φ r).2 < 0 := hr.2
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 (((hb (φ r).2 (h0.trans hε)).1 _).1 (hφ₀.mapsTo hr))
    have h1 : φ r = (L i s, (φ r).2) := Prod.ext hs.symm rfl
    rw [h1, (hb _ (h0.trans hε)).2, (hb' _ (h0.trans hε')).2]
  · filter_upwards [hopen.mem_nhds hq₀] with r hr
    exact ⟨hr, (if_neg (not_le.2 hr.2)).symm⟩

/-- **A map that fixes the boundary preserves the orientation.**  Let `f` be a continuous injective
map from the surface in the ball of a cobordism `C` to that of `C'`, the first of them connected,
that fixes the points of the unit sphere.  In positive parametrizations of the two surfaces it is a
map `g` of the plane of local degree one. -/
theorem isOrientationPreservingAt_of_fix_sphere (hC : IsPreconnected C.ballSurface) {f : E4 → E4}
    (hf : ContinuousOn f C.ballSurface) (hi : InjOn f C.ballSurface)
    (hm : MapsTo f C.ballSurface C'.ballSurface) (hfix : ∀ x ∈ C.ballSurface, ‖x‖ = 1 → f x = x)
    {V V' : Set (ℝ × ℝ)} {φ φ' : ℝ × ℝ → Slab} (hφ : IsPositiveChart C.carrier C.coframe V φ)
    (hφ' : IsPositiveChart C'.carrier C'.coframe V' φ') {q : ℝ × ℝ} (hq : q ∈ V) (h0 : 0 < (φ q).2)
    {g : ℝ × ℝ → ℝ × ℝ}
    (hg : ∀ᶠ r in 𝓝 q, g r ∈ V' ∧ slabToBall (φ' (g r)) = f (slabToBall (φ r))) :
    IsOrientationPreservingAt g q := by
  classical
  have hnorm : ∀ p : Slab, p.2 < 2 → ‖slabToBall p‖ = 1 - p.2 / 2 := fun p hp => by
    rw [slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hlt : ∀ p : Slab, p.2 ≤ 1 → p.2 < 2 := fun p hp => hp.trans_lt one_lt_two
  have hball : ∀ p ∈ C.surface, slabToBall p ∈ C.ballSurface := fun p hp => ⟨p, hp, rfl⟩
  -- the map in the coordinates of the slab
  set k : Slab → Slab := fun p => if hp : p ∈ C.surface then
    (C'.ballSurfaceHomeomorph.symm ⟨f (slabToBall p), hm (hball p hp)⟩ : Slab) else p with hkdef
  have hk : ∀ p ∈ C.surface, k p ∈ C'.surface ∧ slabToBall (k p) = f (slabToBall p) :=
    fun p hp => by
      simp only [hkdef, dif_pos hp]
      exact ⟨Subtype.coe_prop _, congrArg Subtype.val (C'.ballSurfaceHomeomorph.apply_symm_apply
        ⟨f (slabToBall p), hm (hball p hp)⟩)⟩
  have hkc : ContinuousOn k C.surface := by
    have h1 : Continuous fun p : C.surface =>
        (C'.ballSurfaceHomeomorph.symm ⟨f (slabToBall p), hm (hball p p.2)⟩ : Slab) :=
      continuous_subtype_val.comp (C'.ballSurfaceHomeomorph.symm.continuous.comp
        ((hf.comp_continuous (f := fun p : C.surface => slabToBall p)
          (contDiff_slabToBall.continuous.comp continuous_subtype_val)
          fun p => hball p p.2).subtype_mk _))
    rw [continuousOn_iff_continuous_domRestrict]
    refine h1.congr fun p => ?_
    simp only [domRestrict_apply, hkdef, dif_pos p.2]
  have hCs : IsPreconnected C.surface := by
    have : PreconnectedSpace C.ballSurface := isPreconnected_iff_preconnectedSpace.1 hC
    have : PreconnectedSpace C.surface :=
      C.ballSurfaceHomeomorph.symm.surjective.denseRange.preconnectedSpace
        C.ballSurfaceHomeomorph.symm.continuous
    exact isPreconnected_iff_preconnectedSpace.2 this
  have hp := preservesSurfaceOrientationAt_of_fix_bottom (C' := C') hCs hkc
    (fun p hp r hr h => injOn_slabToBall (hlt p hp.2.2) (hlt r hr.2.2) (hi (hball p hp)
      (hball r hr) (by rw [← (hk p hp).2, ← (hk r hr).2, h]))) (fun p hp => (hk p hp).1)
    (fun p hp h => injOn_slabToBall (hlt _ (hk p hp).1.2.2) (hlt p hp.2.2) (by
      rw [(hk p hp).2, hfix _ (hball p hp) (by rw [hnorm p (hlt p hp.2.2), h]; norm_num)]))
    (C.mem_surface_of_nonneg (hφ.mapsTo hq) h0.le)
  refine hp.isOrientationPreservingAt hφ hφ' hq rfl ?_
  have hpos : ∀ᶠ r in 𝓝 q, 0 < (φ r).2 :=
    (continuous_snd.continuousAt.comp (hφ.differentiableAt hq).continuousAt).eventually
      (lt_mem_nhds h0)
  filter_upwards [hg, hpos, hφ.isOpen.mem_nhds hq] with r hr hr0 hrV
  refine ⟨hr.1, ?_⟩
  have hrs := C.mem_surface_of_nonneg (hφ.mapsTo hrV) hr0.le
  show φ' (g r) = if 0 ≤ (φ r).2 then k (φ r) else φ r
  rw [if_pos hr0.le]
  have h2 : (φ' (g r)).2 < 2 := by
    rcases le_or_gt 0 (φ' (g r)).2 with h | h
    · exact hlt _ (C'.mem_surface_of_nonneg (hφ'.mapsTo hr.1) h).2.2
    · linarith
  exact injOn_slabToBall h2 (hlt _ (hk _ hrs).1.2.2) (by rw [hr.2, (hk _ hrs).2])

end LinkCobordism

/-- **The orientations match.**  A topological isotopy rel boundary between the surfaces in the ball
of two cobordisms from a knot to the empty link carries the first surface, if it is connected, onto
the second with the orientations matching: in positive parametrizations of the two surfaces the
homeomorphism of the ball at the end of the isotopy is a map `g` of the plane of local degree
one. -/
theorem TopologicallyIsotopicRelBoundary.exists_orientationPreserving
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    {C C' : LinkCobordism L E} {n : ℕ}
    (hC : IsProperBallSurface L.toSphere C.ballSurface n)
    (h : TopologicallyIsotopicRelBoundary C.ballSurface C'.ballSurface) :
    ∃ h : unitInterval → closedBall (0 : E4) 1 ≃ₜ closedBall (0 : E4) 1,
      Continuous (fun p : unitInterval × closedBall (0 : E4) 1 => h p.1 p.2) ∧
        h 0 = Homeomorph.refl _ ∧
        (∀ (t : unitInterval) (x : closedBall (0 : E4) 1), ‖(x : E4)‖ = 1 → h t x = x) ∧
        (fun x => (h 1 x : E4)) '' (Subtype.val ⁻¹' C.ballSurface) = C'.ballSurface ∧
        ∀ (V V' : Set (ℝ × ℝ)) (φ φ' : ℝ × ℝ → Slab) (q : ℝ × ℝ) (g : ℝ × ℝ → ℝ × ℝ),
          IsPositiveChart C.carrier C.coframe V φ → IsPositiveChart C'.carrier C'.coframe V' φ' →
          q ∈ V → 0 < (φ q).2 →
          (∀ᶠ r in 𝓝 q, g r ∈ V' ∧ ∃ x : closedBall (0 : E4) 1, (x : E4) = slabToBall (φ r) ∧
            slabToBall (φ' (g r)) = h 1 x) →
          IsOrientationPreservingAt g q := by
  classical
  obtain ⟨hS, hS', h, hc, h0, hfix, himage⟩ := h
  refine ⟨h, hc, h0, hfix, himage, fun V V' φ φ' q g hφ hφ' hq hq0 hg => ?_⟩
  let f : E4 → E4 := fun x => if hx : x ∈ closedBall (0 : E4) 1 then (h 1 ⟨x, hx⟩ : E4) else x
  have hfx : ∀ x : closedBall (0 : E4) 1, f x = h 1 x := fun x => dif_pos x.2
  have hfc : ContinuousOn f (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (h 1).continuous).congr fun x => (hfx x).symm
  have hfi : InjOn f (closedBall 0 1) := fun x hx y hy e => by
    rw [hfx ⟨x, hx⟩, hfx ⟨y, hy⟩] at e
    exact congrArg Subtype.val ((h 1).injective (Subtype.ext e))
  have hconn : IsPreconnected C.ballSurface :=
    haveI := hC.2.2.connectedSpace
    isPreconnected_iff_preconnectedSpace.2 inferInstance
  refine LinkCobordism.isOrientationPreservingAt_of_fix_sphere hconn (hfc.mono hS) (hfi.mono hS)
    (fun x hx => ?_) (fun x hx hx1 => ?_) hφ hφ' hq hq0 (hg.mono fun r hr => ⟨hr.1, ?_⟩)
  · rw [← himage, hfx ⟨x, hS hx⟩]
    exact ⟨⟨x, hS hx⟩, hx, rfl⟩
  · rw [hfx ⟨x, hS hx⟩, hfix 1 ⟨x, hS hx⟩ hx1]
  · obtain ⟨x, hx, hx'⟩ := hr.2
    rw [hx', ← hx, hfx]

/-- The same for a smooth isotopy rel boundary. -/
theorem SmoothlyIsotopicRelBoundary.exists_orientationPreserving
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    {C C' : LinkCobordism L E} {n : ℕ}
    (hC : IsProperBallSurface L.toSphere C.ballSurface n)
    (h : SmoothlyIsotopicRelBoundary C.ballSurface C'.ballSurface) :
    ∃ ψ, IsBallIsotopy ψ ∧ (∀ t, ∀ x ∈ sphere (0 : E4) 1, ψ t x = x) ∧
      ψ 1 '' C.ballSurface = C'.ballSurface ∧
      ∀ (V V' : Set (ℝ × ℝ)) (φ φ' : ℝ × ℝ → Slab) (q : ℝ × ℝ) (g : ℝ × ℝ → ℝ × ℝ),
        IsPositiveChart C.carrier C.coframe V φ → IsPositiveChart C'.carrier C'.coframe V' φ' →
        q ∈ V → 0 < (φ q).2 →
        (∀ᶠ r in 𝓝 q, g r ∈ V' ∧ slabToBall (φ' (g r)) = ψ 1 (slabToBall (φ r))) →
        IsOrientationPreservingAt g q := by
  obtain ⟨hS, -, ψ, hψ, hfix, himage⟩ := h
  refine ⟨ψ, hψ, hfix, himage, fun V V' φ φ' q g hφ hφ' hq hq0 hg => ?_⟩
  obtain ⟨χ, -, -, hχ⟩ := (hψ.2.2 1).2
  have hconn : IsPreconnected C.ballSurface :=
    haveI := hC.2.2.connectedSpace
    isPreconnected_iff_preconnectedSpace.2 inferInstance
  have hc : ContinuousOn (ψ 1) (closedBall 0 1) :=
    hψ.1.continuousOn.comp (f := fun x => (1, x)) (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩
  exact LinkCobordism.isOrientationPreservingAt_of_fix_sphere hconn (hc.mono hS)
    (fun x hx y hy e => by rw [← (hχ x (hS hx)).1, e, (hχ y (hS hy)).1])
    (fun x hx => himage ▸ mem_image_of_mem _ hx)
    (fun x _ hx1 => hfix 1 x (mem_sphere_zero_iff_norm.2 hx1)) hφ hφ' hq hq0 hg

end Knot
