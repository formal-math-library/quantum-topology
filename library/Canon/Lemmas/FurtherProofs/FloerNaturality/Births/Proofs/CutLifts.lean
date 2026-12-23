/-
Diffeomorphisms of a capped surface that fix the new discs come from the surface before surgery.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualArcs

/-!
# Lifting diffeomorphisms of a capped surface

A based diffeomorphism of the capped surface that is the identity near the two new points is induced
by a based diffeomorphism of the old surface that is the identity near the circle. It carries dual
circles to dual circles.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_induces_of_eventually_eq`: the lift;
* `FurtherProofs.FloerNaturality.Cut.Dual.exists_image`, `Cut.Dual.image_arc`: images of dual
  circles and of their arcs.
-/

noncomputable section

open Set Filter Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

section Lift

open SimpleClosedCurve.CutAndCap

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier} {c : γ.CutAndCap}

/-- Points near the circle come close to the new points. -/
theorem eventually_toFun_mem {U : Set c.surface.carrier} (hU : ∀ z ∈ c.centres, U ∈ 𝓝 z)
    {x : S.carrier} (hx : x ∈ γ.range) : ∀ᶠ y in 𝓝 x, y ∉ γ.range → c.toFun y ∈ U := by
  obtain ⟨t, rfl⟩ := hx
  have hn : map c.band (𝓝 (t, 0)) = 𝓝 (γ t) := by
    rw [← c.band_core t]
    exact c.isAnnularBand_band.isLocalDiffeomorph.isLocalHomeomorph.map_nhds_eq _
  rw [← hn, eventually_map]
  have h0 : ∀ {d : EuclideanSpace ℝ (Fin 2) → c.surface.carrier}, Continuous d →
      d 0 ∈ c.centres → ∀ᶠ v in 𝓝 0, d v ∈ U :=
    fun hd h => hd.continuousAt.preimage_mem_nhds (hU _ h)
  have h1 := h0 c.isLocalDiffeomorph_disc₁.contMDiff.continuous (.inl rfl)
  have h2 := h0 c.isLocalDiffeomorph_disc₂.contMDiff.continuous (.inr rfl)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have hs : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, 0), |q.2| < r :=
    (continuous_snd.abs.tendsto' _ 0 (by simp)).eventually (gt_mem_nhds hr)
  filter_upwards [hs] with q hq hc
  rcases lt_trichotomy q.2 0 with h | h | h
  · rw [c.toFun_band_neg q h]
    exact (hr' _ (by simpa [norm_turnPolar] using hq)).2
  · exact absurd ⟨q.1, by rw [← c.band_core, ← h]⟩ hc
  · rw [c.toFun_band_pos q h]
    exact (hr' _ (by simpa [norm_turnPolar] using hq)).1

open Classical in
variable (c) in
/-- A self-map of the capped surface read on the old surface, the identity on the circle. -/
def liftFun (h : c.surface.carrier → c.surface.carrier) (x : S.carrier) : S.carrier :=
  if x ∈ γ.range then x else c.invFun (h (c.toFun x))

variable {h h' : c.surface.carrier → c.surface.carrier}

/-- The lift off the circle. -/
theorem liftFun_of_notMem {x : S.carrier} (hx : x ∉ γ.range) :
    liftFun c h x = c.invFun (h (c.toFun x)) :=
  if_neg hx

/-- The lift is the identity near the circle. -/
theorem eventually_liftFun_eq (hh : ∀ z ∈ c.centres, ∀ᶠ y in 𝓝 z, h y = y) {x : S.carrier}
    (hx : x ∈ γ.range) : ∀ᶠ y in 𝓝 x, liftFun c h y = y := by
  filter_upwards [eventually_toFun_mem hh hx] with y hy
  by_cases hc : y ∈ γ.range
  · exact if_pos hc
  · rw [liftFun_of_notMem hc, hy hc, c.leftInvOn hc]

/-- The lift of a smooth map is smooth. -/
theorem contMDiff_liftFun (hh : ∀ z ∈ c.centres, ∀ᶠ y in 𝓝 z, h y = y)
    (hc : MapsTo h c.centresᶜ c.centresᶜ) (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ h) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (liftFun c h) := fun x => by
  by_cases hx : x ∈ γ.range
  · exact contMDiffAt_id.congr_of_eventuallyEq (eventually_liftFun_eq hh hx)
  · have hev : liftFun c h =ᶠ[𝓝 x] c.invFun ∘ h ∘ c.toFun :=
      eventually_of_mem (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx)
        fun y hy => liftFun_of_notMem hy
    exact (ContMDiffAt.comp (f := h ∘ c.toFun) x (contMDiffAt_invFun (hc (c.mapsTo_toFun hx)))
      (hs.contMDiffAt.comp x (contMDiffAt_toFun hx))).congr_of_eventuallyEq hev

/-- The lift of a map that preserves orientation preserves orientation. -/
theorem isOrientationPreserving_liftFun (hh : ∀ z ∈ c.centres, ∀ᶠ y in 𝓝 z, h y = y)
    (hc : MapsTo h c.centresᶜ c.centresᶜ) (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ h)
    (ho : IsOrientationPreserving c.surface.orientation c.surface.orientation h) :
    IsOrientationPreserving S.orientation S.orientation (liftFun c h) := fun x => by
  by_cases hx : x ∈ γ.range
  · exact (preservesOrientationAt_id x).congr (eventually_liftFun_eq hh hx)
  · have hx' := hc (c.mapsTo_toFun hx)
    refine PreservesOrientationAt.congr ?_
      (eventually_of_mem (γ.isCompact_range.isClosed.isOpen_compl.mem_nhds hx)
        fun y hy => liftFun_of_notMem hy : liftFun c h =ᶠ[𝓝 x] c.invFun ∘ h ∘ c.toFun)
    exact PreservesOrientationAt.comp (f := h ∘ c.toFun) (o' := c.surface.orientation)
      (preservesOrientationAt_invFun hx')
      (PreservesOrientationAt.comp (ho _) (c.preservesOrientationAt x hx)
        (hs.mdifferentiableAt (by simp)) ((contMDiffAt_toFun hx).mdifferentiableAt (by simp)))
      ((contMDiffAt_invFun hx').mdifferentiableAt (by simp))
      ((hs.contMDiffAt.comp x (contMDiffAt_toFun hx)).mdifferentiableAt (by simp))

/-- Inverse maps have inverse lifts. -/
theorem liftFun_liftFun (hc : MapsTo h c.centresᶜ c.centresᶜ) (hi : ∀ y, h' (h y) = y)
    (x : S.carrier) : liftFun c h' (liftFun c h x) = x := by
  by_cases hx : x ∈ γ.range
  · rw [show liftFun c h x = x from if_pos hx]
    exact if_pos hx
  · have hx' := hc (c.mapsTo_toFun hx)
    rw [liftFun_of_notMem hx, liftFun_of_notMem (c.mapsTo_invFun hx'), c.rightInvOn hx', hi,
      c.leftInvOn hx]

end Lift

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- **Lifting a diffeomorphism.** A based diffeomorphism of the capped surface that is the identity
near the new points is induced by one that is the identity near the circle. -/
theorem Cut.exists_induces_of_eventually_eq (h : Diffeo K.base K.base)
    (hh : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h y = y) :
    ∃ g : Diffeo F F, K.Induces K g h ∧ ∀ x ∈ K.curve.range, ∀ᶠ y in 𝓝 x, g y = y := by
  have hc : MapsTo h K.cap.centresᶜ K.cap.centresᶜ := fun y hy hy' => hy (by
    rwa [h.toDiffeomorph.injective (hh _ hy').self_of_nhds] at hy')
  have hh' : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h.symm y = y := fun z hz => by
    have hz' : h.symm z = z := (congrArg h.symm (hh z hz).self_of_nhds.symm).trans
      (h.toDiffeomorph.symm_apply_apply z)
    have hn : Tendsto h.symm (𝓝 z) (𝓝 z) := by
      have := h.symm.toDiffeomorph.continuous.tendsto z
      rwa [hz'] at this
    filter_upwards [hn.eventually (hh z hz)] with y hy
    exact hy.symm.trans (h.toDiffeomorph.apply_symm_apply y)
  have hc' : MapsTo h.symm K.cap.centresᶜ K.cap.centresᶜ := fun y hy hy' => hy (by
    rwa [h.symm.toDiffeomorph.injective (hh' _ hy').self_of_nhds] at hy')
  let g : Diffeo F F :=
    { toDiffeomorph :=
        { toFun := liftFun K.cap h
          invFun := liftFun K.cap h.symm
          left_inv := liftFun_liftFun hc h.toDiffeomorph.symm_apply_apply
          right_inv := liftFun_liftFun hc' h.toDiffeomorph.apply_symm_apply
          contMDiff_toFun := contMDiff_liftFun hh hc h.toDiffeomorph.contMDiff
          contMDiff_invFun := contMDiff_liftFun hh' hc' h.symm.toDiffeomorph.contMDiff }
      isOrientationPreserving := isOrientationPreserving_liftFun hh hc h.toDiffeomorph.contMDiff
        h.isOrientationPreserving
      map_point := by
        refine (liftFun_of_notMem K.notMem).trans ?_
        rw [show h (K.cap.toFun F.point) = K.cap.toFun F.point from h.map_point]
        exact K.cap.leftInvOn K.notMem }
  have hg : ∀ x ∈ K.curve.range, g x = x := fun x hx => if_pos hx
  refine ⟨g, ⟨?_, fun x hx => ?_⟩, fun x hx => eventually_liftFun_eq hh hx⟩
  · exact (image_congr hg).trans (image_id' _)
  · exact (K.cap.rightInvOn (hc (K.cap.mapsTo_toFun hx))).symm.trans
      (congrArg K.cap.toFun (liftFun_of_notMem hx).symm)

/-- A diffeomorphism that fixes the circle carries dual circles to dual circles. -/
theorem Cut.Dual.exists_image (e : K.Dual) {g : Diffeo F F} (hg : ∀ x ∈ K.curve.range, g x = x) :
    ∃ e' : K.Dual, g '' e.curve.range = e'.curve.range := by
  have hr := e.curve.range_mapDiffeomorph g.toDiffeomorph
  have hK : K.curve.mapDiffeomorph g.toDiffeomorph = K.curve := by
    have hext : ∀ {a b : SimpleClosedCurve (𝓡 2) F}, a.toFun = b.toFun → a = b := by
      rintro ⟨⟩ ⟨⟩ h
      cases h
      rfl
    exact hext (funext fun t => hg _ ⟨t, rfl⟩)
  refine ⟨⟨e.curve.mapDiffeomorph g.toDiffeomorph, ?_, ?_, ?_⟩, hr.symm⟩
  · rw [hr]
    rintro ⟨x, hx, h⟩
    exact e.notMem (g.toDiffeomorph.injective (h.trans g.map_point.symm) ▸ hx)
  · have h := e.isTransverse.mapDiffeomorph g.toDiffeomorph
    rwa [hK] at h
  · obtain ⟨x, hx⟩ := e.crossing
    refine ⟨g x, ?_⟩
    rw [← image_singleton, ← hx, hr, image_inter (f := g) g.toDiffeomorph.injective]
    exact congrArg (· ∩ _) ((image_congr hg).trans (image_id' _)).symm

/-- The arc of the image of a dual circle is the image of its arc. -/
theorem Cut.Dual.image_arc {e e' : K.Dual} {g : Diffeo F F} {h : Diffeo K.base K.base}
    (hK : K.Induces K g h) (hh : ∀ z ∈ K.cap.centres, h z = z)
    (he : g '' e.curve.range = e'.curve.range) : h '' e.arc = e'.arc := by
  have hd : g '' (e.curve.range \ K.curve.range) = e'.curve.range \ K.curve.range := by
    rw [image_sdiff (f := g) g.toDiffeomorph.injective, hK.image_curve, he]
  have key : ∀ φ : K.cap.surface.carrier → K.cap.surface.carrier, (∀ z ∈ K.cap.centres, φ z = z) →
      (∀ x ∉ K.curve.range, φ (K.cap.toFun x) = K.cap.toFun (g x)) →
      φ '' (K.cap.centres ∪ K.cap.toFun '' (e.curve.range \ K.curve.range)) =
        K.cap.centres ∪ K.cap.toFun '' (e'.curve.range \ K.curve.range) := fun φ h1 h2 => by
    rw [image_union, (image_congr h1).trans (image_id' _), ← hd, image_image, image_image]
    exact congrArg _ (image_congr fun x hx => h2 x hx.2)
  exact key h hh hK.apply_toFun

end FurtherProofs.FloerNaturality

end
