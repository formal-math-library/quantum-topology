/-
Bands about curves of extended surfaces and the turns carried by them.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.Lemmas.BordismPresentation.Markings.Connected.PieceModel
import Canon.Lemmas.FurtherTheory.SMoveTorus.Orientation
import Canon.Lemmas.Topology.PlanarSignFamily
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twist.Extend
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twist.Turn

/-!
# Bands

A band about a curve is an orientation-preserving embedding of the ring `1/2 ≤ ‖z‖ ≤ 2` into the
interior with the unit circle going onto the curve.  Families of maps of the ring extend through
it; turns carried by it respect the discs, and those by two profiles are isotopic.

## Main definitions

* `BordismPresentation.ModularFunctor.IsTwistBand T c φ`, `IsTurnOn φ f h`.

## Main results

* `BordismPresentation.ModularFunctor.exists_path_on`, `exists_turn_on`.
* `BordismPresentation.ModularFunctor.isDiscHomeo_of_isTurnOn`, `isotopic_of_isTurnOn`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Set Metric Function Filter

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {T : ParametrizedSurface}

/-- A band about the curve `c`. -/
structure IsTwistBand (T : ParametrizedSurface) (c : Set T.surface.carrier)
    (φ : ℂ → T.surface.carrier) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn φ (closedRing (1 / 2) 2)
  /-- It is injective. -/
  injOn : InjOn φ (closedRing (1 / 2) 2)
  /-- It lies in the interior. -/
  mapsTo : MapsTo φ (closedRing (1 / 2) 2) T.openBody
  /-- It preserves orientation. -/
  preserves : ∀ z ∈ openRing (1 / 2) 2,
    Surface.PreservesOrientationAt T.surface.orientation φ z
  /-- The unit circle goes onto the curve. -/
  image_sphere : φ '' sphere 0 1 = c

/-- The map `h` is the turn by `f` carried by `φ`. -/
def IsTurnOn (φ : ℂ → T.surface.carrier) (f : ℝ → ℝ)
    (h : T.surface.carrier → T.surface.carrier) : Prop :=
  (∀ z ∈ closedRing (1 / 2) 2, h (φ z) = φ (turnBy f z)) ∧
    ∀ x ∉ φ '' openRing (1 / 2) 2, h x = x

variable {c : Set T.surface.carrier} {φ : ℂ → T.surface.carrier}

theorem sphere_subset_openRing : sphere (0 : ℂ) 1 ⊆ openRing (1 / 2) 2 := fun z hz => by
  rw [mem_openRing, mem_sphere_zero_iff_norm.1 hz]
  norm_num

theorem IsTwistBand.isOpen_image (hφ : IsTwistBand T c φ) {U : Set ℂ} (hU : IsOpen U)
    (hU' : U ⊆ closedRing (1 / 2) 2) : IsOpen (φ '' U) :=
  Markings.isOpen_image_planeMap (𝓡 2) finrank_euclideanSpace_fin hU (hφ.continuousOn.mono hU')
    (hφ.injOn.mono hU')

/-- A family of bijections of the plane, fixed off the open ring, acts through a band. -/
theorem exists_path_on (hφ : IsTwistBand T c φ) {K : unitInterval → ℂ → ℂ}
    (hK : Continuous (uncurry K)) (hb : ∀ t, Bijective (K t))
    (hfix : ∀ t, ∀ z ∉ openRing (1 / 2) 2, K t z = z) :
    ∃ H : C(unitInterval × T.surface.carrier, T.surface.carrier),
      (∀ t, Bijective fun x => H (t, x)) ∧
      (∀ t, ∀ z ∈ closedRing (1 / 2) 2, H (t, φ z) = φ (K t z)) ∧
      (∀ t, ∀ x ∉ φ '' openRing (1 / 2) 2, H (t, x) = x) ∧
      ∀ t, ∀ x ∉ T.openBody, H (t, x) = x := by
  have hbij : ∀ t, BijOn (K t) (closedRing (1 / 2) 2) (closedRing (1 / 2) 2) := fun t => by
    refine ⟨fun z hz => ?_, (hb t).injective.injOn, fun y hy => ?_⟩
    · by_contra h
      have e := (hb t).injective (hfix t _ fun h' => h (openRing_subset_closedRing h'))
      exact h (by rwa [e])
    · obtain ⟨z, rfl⟩ := (hb t).surjective y
      by_cases hz : z ∈ openRing (1 / 2) 2
      · exact ⟨z, openRing_subset_closedRing hz, rfl⟩
      · exact ⟨z, by rwa [hfix t z hz] at hy, rfl⟩
  obtain ⟨H, hH, hH'⟩ := exists_extension (P := unitInterval) (g := K) isCompact_closedRing
    openRing_subset_closedRing hφ.continuousOn hφ.injOn
    (hφ.isOpen_image isOpen_openRing openRing_subset_closedRing) hK.continuousOn
    (fun t => (hbij t).mapsTo) fun t z hz => hfix t z hz.2
  exact ⟨H, fun t => bijective_extension (g := K) (p := t) (H := H) hφ.injOn
    openRing_subset_closedRing (hbij t) (hH t) (hH' t), hH, hH', fun t x hx => hH' t x fun h =>
      hx (hφ.mapsTo.image_subset (image_mono openRing_subset_closedRing h))⟩

/-- A turn on a band exists. -/
theorem exists_turn_on (hφ : IsTwistBand T c φ) {f : ℝ → ℝ} (hf : IsTwistProfile f (1 / 2) 2) :
    ∃ h : T.surface.carrier ≃ₜ T.surface.carrier, IsTurnOn φ f h := by
  obtain ⟨H, hb, hH, hH', -⟩ := exists_path_on hφ (K := fun _ => turnBy f)
    ((continuous_turnBy (P := unitInterval) (F := fun _ => f) (hf.1.comp continuous_snd)))
    (fun _ => bijective_turnBy f) fun _ z hz => hf.turnBy_eq hz
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := _root_.Equiv.ofBijective _ (hb 0))
    (H.continuous.comp (continuous_const.prodMk continuous_id)), hH 0, hH' 0⟩

theorem IsTurnOn.fix_openBody (hφ : IsTwistBand T c φ) {f : ℝ → ℝ}
    {h : T.surface.carrier → T.surface.carrier} (hh : IsTurnOn φ f h) :
    ∀ x ∉ T.openBody, h x = x :=
  fun x hx => hh.2 x fun hm =>
    hx (hφ.mapsTo.image_subset (image_mono openRing_subset_closedRing hm))

theorem IsTurnOn.eq {f : ℝ → ℝ}
    {h h' : T.surface.carrier → T.surface.carrier} (hh : IsTurnOn φ f h)
    (hh' : IsTurnOn φ f h') : h = h' := by
  funext x
  by_cases hx : x ∈ φ '' openRing (1 / 2) 2
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [hh.1 z (openRing_subset_closedRing hz), hh'.1 z (openRing_subset_closedRing hz)]
  · rw [hh.2 x hx, hh'.2 x hx]

/-- Two profiles give a path of turns. -/
theorem exists_path_of_profiles (hφ : IsTwistBand T c φ) {f g : ℝ → ℝ}
    (hf : IsTwistProfile f (1 / 2) 2) (hg : IsTwistProfile g (1 / 2) 2)
    {h h' : T.surface.carrier ≃ₜ T.surface.carrier} (hh : IsTurnOn φ f h)
    (hh' : IsTurnOn φ g h') :
    ∃ H : C(unitInterval × T.surface.carrier, T.surface.carrier),
      (∀ t, Bijective fun x => H (t, x)) ∧ (∀ x, H (0, x) = h x) ∧ (∀ x, H (1, x) = h' x) ∧
      ∀ t, ∀ x ∉ T.openBody, H (t, x) = x := by
  let F : unitInterval → ℝ → ℝ := fun t r => (1 - t) * f r + t * g r
  have hF : ∀ t, IsTwistProfile (F t) (1 / 2) 2 := fun t =>
    ⟨(continuous_const.mul hf.1).add (continuous_const.mul hg.1),
      fun r hr => by simp only [F, hf.2.1 r hr, hg.2.1 r hr]; ring,
      fun r hr => by simp only [F, hf.2.2 r hr, hg.2.2 r hr]; ring⟩
  have hFc : Continuous (uncurry F) := by
    have := hf.1
    have := hg.1
    simp only [F]
    fun_prop
  obtain ⟨H, hb, hH, hH', hfix⟩ := exists_path_on (K := fun t => turnBy (F t)) hφ
    (continuous_turnBy hFc)
    (fun t => bijective_turnBy _) fun t z hz => (hF t).turnBy_eq hz
  refine ⟨H, hb, congrFun (?_ : (fun x => H (0, x)) = h), congrFun (?_ : (fun x => H (1, x)) = h'),
    hfix⟩
  · exact IsTurnOn.eq ⟨fun z hz => by simp [hH 0 z hz, F, turnBy], hH' 0⟩ hh
  · exact IsTurnOn.eq ⟨fun z hz => by simp [hH 1 z hz, F, turnBy], hH' 1⟩ hh'

/-- A turn of the plane by a continuous profile preserves orientation off the origin. -/
theorem isOrientationPreservingAt_turnBy {f : ℝ → ℝ} (hf : Continuous f) (z : ℂ) :
    IsOrientationPreservingAt (turnBy f) z := by
  have hc : Continuous fun q : ℝ × ℂ => turnBy (fun r => q.1 * f r) q.2 :=
    continuous_turnBy (P := ℝ) (F := fun s r => s * f r)
      (continuous_fst.mul (hf.comp continuous_snd))
  have h := Complex.isOrientationPreservingAt_of_family
    (H := fun q : ℝ × ℂ => turnBy (fun r => q.1 * f r) q.2) (p := z) one_pos hc.continuousOn
    (fun t _ a _ b _ h => (bijective_turnBy _).injective h)
    ((isOrientationPreservingAt_id z).congr (Eventually.of_forall fun w => by
      simp [turnBy]))
  simpa using h

/-- **A turn on a band respects the discs.** -/
theorem isDiscHomeo_of_isTurnOn (hφ : IsTwistBand T c φ) {f : ℝ → ℝ}
    (hf : IsTwistProfile f (1 / 2) 2) {h : T.surface.carrier ≃ₜ T.surface.carrier}
    (hh : IsTurnOn φ f h) : IsDiscHomeo (_root_.Equiv.refl T.index) h := by
  have hg : IsTwistProfile (fun r => 2 * Real.pi * Surface.Planar.profile (3 / 4) (5 / 4) r)
      (3 / 4) (5 / 4) := isTwistProfile_profile (by norm_num)
  obtain ⟨h₀, hh₀⟩ := exists_turn_on hφ (hg.mono (by norm_num) (by norm_num))
  have h₀d : IsDiscHomeo (_root_.Equiv.refl T.index) h₀ := by
    refine ⟨homeomorphPreserves_of_forall_chart fun x => ?_,
      fun i z hz => apply_disc_of_fixed (IsTurnOn.fix_openBody hφ hh₀) i hz⟩
    by_cases hx : x ∈ φ '' openRing (1 / 2) 2
    · obtain ⟨z, hz, rfl⟩ := hx
      refine ⟨φ, openRing (1 / 2) 2, z, isOpen_openRing, hz,
        hφ.continuousOn.mono openRing_subset_closedRing,
        hφ.injOn.mono openRing_subset_closedRing, rfl, hφ.preserves z hz, ?_⟩
      refine ((hφ.preserves _ ?_).comp_right (isOrientationPreservingAt_turnBy hg.1 z)).congr ?_
      · rwa [mem_openRing, norm_turnBy, ← mem_openRing]
      · filter_upwards [isOpen_openRing.mem_nhds hz] with w hw
        exact (hh₀.1 w (openRing_subset_closedRing hw)).symm
    · obtain ⟨ψ, U, z, hU, hz, hc', hi, rfl, hψ⟩ :=
        exists_preservesOrientationAt T.surface.orientation x
      refine ⟨ψ, U, z, hU, hz, hc', hi, rfl, hψ, hψ.congr ?_⟩
      have hsub : closedRing (3 / 4) (5 / 4) ⊆ openRing (1 / 2) 2 := fun w hw => by
        obtain ⟨h1, h2⟩ := mem_closedRing.1 hw
        exact mem_openRing.2 ⟨by linarith, by linarith⟩
      have hK : IsClosed (φ '' closedRing (3 / 4) (5 / 4)) :=
        (isCompact_closedRing.image_of_continuousOn
          (hφ.continuousOn.mono (hsub.trans openRing_subset_closedRing))).isClosed
      filter_upwards [(hc'.continuousAt (hU.mem_nhds hz)).preimage_mem_nhds
        (hK.isOpen_compl.mem_nhds fun h => hx (image_mono hsub h))] with w hw
      show ψ w = h₀ (ψ w)
      by_cases hw' : ψ w ∈ φ '' openRing (1 / 2) 2
      · obtain ⟨u, hu, e⟩ := hw'
        rw [← e, hh₀.1 u (openRing_subset_closedRing hu), hg.turnBy_eq fun h =>
          hw ⟨u, openRing_subset_closedRing h, e⟩]
      · rw [hh₀.2 _ hw']
  obtain ⟨H, hb, h0, h1, hfix⟩ :=
    exists_path_of_profiles hφ (hg.mono (by norm_num) (by norm_num)) hf hh₀ hh
  exact (isotopic_of_path h₀d H hb h0 h1 hfix).1

/-- Turns on one band by two profiles are isotopic. -/
theorem isotopic_of_isTurnOn (hφ : IsTwistBand T c φ) {f g : ℝ → ℝ}
    (hf : IsTwistProfile f (1 / 2) 2) (hg : IsTwistProfile g (1 / 2) 2)
    {h h' : T.surface.carrier ≃ₜ T.surface.carrier} (hh : IsTurnOn φ f h)
    (hh' : IsTurnOn φ g h') :
    Isotopic ⟨h, isDiscHomeo_of_isTurnOn hφ hf hh⟩ ⟨h', isDiscHomeo_of_isTurnOn hφ hg hh'⟩ := by
  obtain ⟨H, hb, h0, h1, hfix⟩ := exists_path_of_profiles hφ hf hg hh hh'
  exact (isotopic_of_path _ H hb h0 h1 hfix).2

end BordismPresentation.ModularFunctor

end
