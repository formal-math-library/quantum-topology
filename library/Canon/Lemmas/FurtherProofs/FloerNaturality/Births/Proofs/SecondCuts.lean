/-
Two disjoint circles that are cut one after the other: the caps and the arcs of dual circles.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Parity
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualArcs

/-!
# Cuts along a second circle

Two disjoint circles can be cut in either order, and the surfaces that arise are diffeomorphic. The
diffeomorphism carries the caps of the first circle to the caps of its image. When a further
diffeomorphism carries the second handle to the first one, it carries the arcs of their dual circles
to each other on the surface without handles.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsSquare.eventually_apply_disc`;
* `FurtherProofs.FloerNaturality.Cut.Dual.IsCarried.image_arc`.
-/

noncomputable section

open Set Filter Topology Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface}

namespace Cut

/-- The image of a point that is read on the capped surface. -/
theorem Induces.apply_invFun {K : Cut F} {K' : Cut F'} {g : Diffeo F F'}
    {h : Diffeo K.base K'.base} (hK : K.Induces K' g h) {y : K.base} (hy : y ∉ K.cap.centres) :
    g (K.cap.invFun y) = K'.cap.invFun (h y) := by
  have hx := K.cap.mapsTo_invFun hy
  have h1 := hK.apply_toFun _ hx
  rw [K.cap.rightInvOn hy] at h1
  rw [h1, K'.cap.leftInvOn]
  rw [← hK.image_curve]
  rintro ⟨x, hx', h2⟩
  exact hx (g.toDiffeomorph.injective h2 ▸ hx')

variable {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base} {h : Diffeo L'.base L.base} {r : ℝ}

/-- **After surgery on the second circle** the caps of the first one are the caps of its image. -/
theorem IsSquare.eventually_apply_disc (hK : K.IsSquare K' L' L h) (hL : K'.IsAlong K L r)
    (hd : Disjoint K.cap.centres L'.curve.range) (b : Bool) :
    ∀ᶠ v in 𝓝 0, h (L'.cap.toFun (K.disc b v)) = L.disc b v := by
  have h1 : ∀ᶠ v in 𝓝[≠] 0, h (L'.cap.toFun (K.disc b v)) = L.disc b v := by
    filter_upwards [hL.eventually_exists_map_eq (L' := L') b] with v ⟨x, hx, h1, h2⟩
    refine (congrArg h h1).symm.trans ((hK.apply_toFun x hx).trans h2)
  have h0 : K.disc b 0 ∉ L'.curve.range := fun h' =>
    Set.disjoint_left.1 hd (K.range_disc_zero ▸ ⟨b, rfl⟩) h'
  have hc : ContinuousAt (fun v => h (L'.cap.toFun (K.disc b v))) 0 :=
    h.toDiffeomorph.continuous.continuousAt.comp
      ((CutAndCap.contMDiffAt_toFun h0).continuousAt.comp
        (K.isLocalDiffeomorph_disc b 0).contMDiffAt.continuousAt)
  have hc' : ContinuousAt (L.disc b) 0 := (L.isLocalDiffeomorph_disc b 0).contMDiffAt.continuousAt
  have h2 : h (L'.cap.toFun (K.disc b 0)) = L.disc b 0 := tendsto_nhds_unique
    ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' h1)
    (hc'.tendsto.mono_left nhdsWithin_le_nhds)
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [h1] with v hv
  by_cases hv0 : v = 0
  · rw [hv0, h2]
  · exact hv hv0

/-- Two circles that are cut one after the other do not separate the surface together. -/
theorem IsAlong.isConnected (h : K.IsAlong K' L' r) :
    IsConnected (K.curve.range ∪ K'.curve.range)ᶜ := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have h1 : (K.curve.range ∪ K'.curve.range)ᶜ =
      IsAlong.inv K L' '' (Set.range fun i => IsAlong.discs K L' i 0)ᶜ :=
    Subset.antisymm (fun x hx => ⟨_, h.mapsTo_map hx, h.leftInvOn_inv hx⟩)
      (image_subset_iff.2 h.mapsTo_inv)
  refine ⟨⟨F.point, fun hp => hp.elim K.notMem K'.notMem⟩, ?_⟩
  rw [h1, compl_eq_univ_sdiff]
  refine IsPreconnected.image (isPreconnected_diff_finite hrank isOpen_univ isPreconnected_univ
    (finite_range _)) _ fun y hy => ?_
  exact (IsAlong.contMDiffAt_inv hy.2).continuousAt.continuousWithinAt

variable {m : K.Dual} {d : L.Dual}

/-- The arc of a dual circle of the first cut that is carried past the second one is off the second
circle. -/
theorem Dual.IsCarried.disjoint_arc (hm : m.IsCarried d) (hs : K.IsSquare K' L' L h)
    (hd : Disjoint K.cap.centres L'.curve.range) : Disjoint m.arc L'.curve.range := by
  refine Set.disjoint_left.2 ?_
  rintro y (hy | ⟨x, hx, rfl⟩) hy'
  · exact Set.disjoint_left.1 hd hy hy'
  · rw [← hs.image_curve'] at hy'
    obtain ⟨z, hz, hzx⟩ := hy'
    have hzK : z ∉ K.curve.range := fun h => Set.disjoint_left.1 hs.disjoint h hz
    exact Set.disjoint_left.1 hm.disjoint hx.1 (K.cap.leftInvOn.injOn hzK hx.2 hzx ▸ hz)

/-- **The arcs of two handles.** The diffeomorphism `t` of the surface without handles carries the
feet of the second handle to those of the first one, so it comes from `σ`. When `σ` carries the dual
circle `c` to the image of `m`, then `t` carries the arc of `c` to that of `m`. -/
theorem Dual.IsCarried.image_arc (hm : m.IsCarried d) (hs : K.IsSquare K' L' L h)
    {t : Diffeo L'.base L'.base} {σ : Diffeo K.base K'.base} (hσ : L'.Induces L σ (t.trans h))
    {c : L'.Dual} (hc : σ '' c.curve.range = d.curve.range)
    (hd : ∀ b, L'.cap.toFun (K.disc b 0) = t (L'.disc b 0)) :
    L'.cap.toFun '' m.arc = t '' c.arc := by
  have hL : ∀ x ∉ K'.curve.range, K'.cap.toFun x ∈ L.curve.range ↔ x ∈ K.curve.range := by
    intro x hx
    rw [← hs.image_curve]
    refine ⟨fun ⟨z, hz, h⟩ => ?_, mem_image_of_mem _⟩
    exact K'.cap.leftInvOn.injOn (fun h => Set.disjoint_left.1 hs.disjoint hz h) hx h ▸ hz
  -- the points off the feet
  have key : ∀ x ∉ K'.curve.range, ∀ z, K'.cap.toFun x = σ z → (x ∉ K.curve.range ↔
      z ∉ L'.curve.range) ∧ (x ∉ K.curve.range →
        L'.cap.toFun (K.cap.toFun x) = t (L'.cap.toFun z)) := by
    intro x hx z hz
    have h1 : x ∈ K.curve.range ↔ z ∈ L'.curve.range := by
      rw [← hL x hx, hz, ← hσ.image_curve]
      exact σ.toDiffeomorph.injective.mem_set_image
    refine ⟨not_congr h1, fun hxK => h.toDiffeomorph.injective ?_⟩
    refine (hs.apply_toFun x fun h => h.elim hxK hx).trans ?_
    rw [hz]
    exact (hσ.apply_toFun z fun h => hxK (h1.2 h)).symm
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, hy | ⟨x, hx, rfl⟩, rfl⟩
    · rw [← K.range_disc_zero] at hy
      obtain ⟨b, rfl⟩ := hy
      exact ⟨_, .inl (L'.range_disc_zero ▸ ⟨b, rfl⟩), (hd b).symm⟩
    · have hxK' : x ∉ K'.curve.range := fun h => Set.disjoint_left.1 hm.disjoint hx.1 h
      obtain ⟨z, hz, hzx⟩ : K'.cap.toFun x ∈ σ '' c.curve.range := by
        rw [hc, ← hm.image_curve]
        exact mem_image_of_mem _ hx.1
      obtain ⟨h1, h2⟩ := key x hxK' z hzx.symm
      exact ⟨_, .inr ⟨z, ⟨hz, h1.1 hx.2⟩, rfl⟩, (h2 hx.2).symm⟩
  · rintro _ ⟨y, hy | ⟨z, hz, rfl⟩, rfl⟩
    · rw [← L'.range_disc_zero] at hy
      obtain ⟨b, rfl⟩ := hy
      exact ⟨_, .inl (K.range_disc_zero ▸ ⟨b, rfl⟩), hd b⟩
    · obtain ⟨x, hx, hxz⟩ : σ z ∈ K'.cap.toFun '' m.curve.range := by
        rw [hm.image_curve, ← hc]
        exact mem_image_of_mem _ hz.1
      have hxK' : x ∉ K'.curve.range := fun h => Set.disjoint_left.1 hm.disjoint hx h
      obtain ⟨h1, h2⟩ := key x hxK' z hxz
      exact ⟨_, .inr ⟨x, ⟨hx, h1.2 hz.2⟩, rfl⟩, h2 (h1.2 hz.2)⟩

end Cut

end FurtherProofs.FloerNaturality

end
