/-
Dehn twists about one curve are isotopic.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twist.Band
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twist.Planar

/-!
# Uniqueness of twists

Two Dehn twists about one curve respect the discs and are isotopic through homeomorphisms which
respect them, so they give one morphism of each weight; a conjugate of a twist is a twist about
the image of the curve.

## Main results

* `BordismPresentation.ModularFunctor.isDiscHomeo_of_isTwistAlong`.
* `BordismPresentation.ModularFunctor.isotopic_of_isTwistAlong`, `morphism_eq_of_isTwistAlong`.
* `BordismPresentation.ModularFunctor.isTwistAlong_conj`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Set Metric Function Filter

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {c : Set T.surface.carrier}
  {h h' : T.surface.carrier ≃ₜ T.surface.carrier}

/-- Isotopy is transitive. -/
theorem isotopic_trans {σ : S.index ≃ T.index} {f g k : DiscHomeo σ} (hfg : Isotopic f g)
    (hgk : Isotopic g k) : Isotopic f k := by
  obtain ⟨H, h0, h1, hl⟩ := hfg
  obtain ⟨H', h0', h1', hl'⟩ := hgk
  let A : (f.1 : C(S.surface.carrier, T.surface.carrier)).Homotopy
      (g.1 : C(S.surface.carrier, T.surface.carrier)) :=
    { toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }
  let B : (g.1 : C(S.surface.carrier, T.surface.carrier)).Homotopy
      (k.1 : C(S.surface.carrier, T.surface.carrier)) :=
    { toContinuousMap := H', map_zero_left := h0', map_one_left := h1' }
  refine ⟨(A.trans B).toContinuousMap, fun x => (A.trans B).apply_zero x,
    fun x => (A.trans B).apply_one x, fun t => ?_⟩
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · obtain ⟨m, hm⟩ := hl ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩
    refine ⟨m, fun x => ?_⟩
    show (A.trans B) (t, x) = m.1 x
    rw [ContinuousMap.Homotopy.trans_apply, dif_pos ht]
    exact hm x
  · obtain ⟨m, hm⟩ := hl' ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
      ⟨(not_le.1 ht).le, t.2.2⟩⟩
    refine ⟨m, fun x => ?_⟩
    show (A.trans B) (t, x) = m.1 x
    rw [ContinuousMap.Homotopy.trans_apply, dif_neg ht]
    exact hm x

/-- The radii of the ring `1/2 ≤ r ≤ 2` spread to those of the ring `1 ≤ r ≤ 2`. -/
def spread (r : ℝ) : ℝ :=
  min (r + 1 / 2) (1 + r / 2)

theorem isRadialChange_spread : IsRadialChange spread :=
  ⟨(continuous_id.add continuous_const).min (continuous_const.add (continuous_id.div_const 2)),
    fun a _ b _ hab => lt_min ((min_le_left _ _).trans_lt (by linarith))
      ((min_le_right _ _).trans_lt (by linarith)),
    fun _ hr => lt_min (by linarith) (by linarith)⟩

/-- A twist is a turn carried by a band. -/
theorem exists_band_of_isTwistAlong (ht : T.IsTwistAlong c h) :
    ∃ (φ : ℂ → T.surface.carrier) (f : ℝ → ℝ),
      IsTwistBand T c φ ∧ IsTwistProfile f (1 / 2) 2 ∧ IsTurnOn φ f h := by
  obtain ⟨φ, hc, hi, hor, hm, himg, hturn, hout⟩ := ht
  have h0 : ∀ z ∈ closedRing (1 / 2) 2, z ≠ 0 := fun z hz =>
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (mem_closedRing.1 hz).1)
  have hto : MapsTo (radialMap spread) (closedRing (1 / 2) 2) (closedRing 1 2) := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_closedRing.1 hz
    rw [mem_closedRing, isRadialChange_spread.norm_map]
    exact ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
  have hto' : MapsTo (radialMap spread) (openRing (1 / 2) 2) (openRing 1 2) := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_openRing.1 hz
    rw [mem_openRing, isRadialChange_spread.norm_map]
    exact ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hinj : InjOn (radialMap spread) (closedRing (1 / 2) 2) :=
    isRadialChange_spread.injOn.mono h0
  have hone : spread 1 = 3 / 2 := by norm_num [spread]
  have hsurj : ∀ y ∈ openRing 1 2, ∃ z ∈ openRing (1 / 2) 2,
      (radialMap spread) z = y := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_openRing.1 hy
    set r := max (‖y‖ - 1 / 2) (2 * ‖y‖ - 2)
    have hr : spread r = ‖y‖ := by
      rcases le_total ‖y‖ (3 / 2) with h | h
      · have e : r = ‖y‖ - 1 / 2 := max_eq_left (by linarith)
        rw [e, spread, min_eq_left (by linarith)]
        ring
      · have e : r = 2 * ‖y‖ - 2 := max_eq_right (by linarith)
        rw [e, spread, min_eq_right (by linarith)]
        ring
    have hr1 : 1 / 2 < r := lt_max_of_lt_left (by linarith)
    have hr2 : r < 2 := max_lt (by linarith) (by linarith)
    refine ⟨(r : ℂ) * Jordan.dir y, ?_, ?_⟩
    · rw [mem_openRing, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      exact ⟨hr1, hr2⟩
    · rw [radialMap, Jordan.dir_ofReal_mul (by linarith), norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith), hr]
      exact Jordan.norm_mul_dir (norm_pos_iff.1 (by linarith))
  refine ⟨φ ∘ (radialMap spread), fun r => 2 * Real.pi * Surface.Planar.profile 1 2 (spread r),
    ⟨hc.comp (isRadialChange_spread.continuousOn.mono h0) hto, hi.comp hinj hto, hm.comp hto,
      fun z hz => (hor _ (hto' hz)).comp_right
        (isRadialChange_spread.isOrientationPreservingAt
          (h0 z (openRing_subset_closedRing hz))), ?_⟩, ?_,
    fun z hz => ?_, fun x hx => ?_⟩
  · rw [image_comp, ← himg]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm, isRadialChange_spread.norm_map,
        mem_sphere_zero_iff_norm.1 hz, hone]
    · intro hy
      rw [mem_sphere_zero_iff_norm] at hy
      refine ⟨Jordan.dir y, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _), ?_⟩
      have := Jordan.dir_ofReal_mul one_pos (Jordan.dir y)
      rw [Complex.ofReal_one, one_mul] at this
      rw [radialMap, this, Circle.norm_coe, hone, ← hy]
      exact Jordan.norm_mul_dir (norm_pos_iff.1 (by linarith))
  · have hp := isTwistProfile_profile (show (1 : ℝ) < 2 by norm_num)
    refine ⟨hp.1.comp ((continuous_id.add continuous_const).min
      (continuous_const.add (continuous_id.div_const 2))), fun r hr => hp.2.1 _ ?_,
      fun r hr => hp.2.2 _ ?_⟩
    · exact (min_le_left _ _).trans (by linarith)
    · exact le_min (by linarith) (by linarith)
  · show h (φ ((radialMap spread) z)) = φ _
    rw [hturn _ (hto hz)]
    congr 1
    have hne : turnBy (fun r => 2 * Real.pi * Surface.Planar.profile 1 2 (spread r)) z ≠ 0 :=
      norm_pos_iff.1 (by rw [norm_turnBy]; exact norm_pos_iff.2 (h0 z hz))
    have hd : ∀ u : Circle, Jordan.dir (z * u) = Jordan.dir z * u := fun u => by
      conv_lhs => rw [← Jordan.norm_mul_dir (h0 z hz), mul_assoc, ← Circle.coe_mul]
      exact Jordan.dir_ofReal_mul (norm_pos_iff.2 (h0 z hz)) _
    conv_rhs => rw [radialMap, norm_turnBy, turnBy, hd, Circle.coe_mul, ← mul_assoc, ← radialMap]
    rw [Surface.Planar.turn, sub_zero, zero_add, isRadialChange_spread.norm_map, Circle.coe_exp]
  · by_cases hK : x ∈ φ '' (closedBall 0 2 \ ball 0 1)
    · obtain ⟨y, hy, rfl⟩ := hK
      rw [hturn y hy]
      congr 1
      have hy' : y ∉ openRing 1 2 := fun hy' => by
        obtain ⟨z, hz, rfl⟩ := hsurj y hy'
        exact hx ⟨z, hz, rfl⟩
      have hp := (isTwistProfile_profile (show (1 : ℝ) < 2 by norm_num)).turnBy_eq hy'
      rw [turnBy, Circle.coe_exp] at hp
      rw [Surface.Planar.turn, sub_zero, zero_add]
      exact hp
    · exact hout x hK

/-- A Dehn twist respects the discs. -/
theorem isDiscHomeo_of_isTwistAlong (ht : T.IsTwistAlong c h) :
    IsDiscHomeo (_root_.Equiv.refl T.index) h := by
  obtain ⟨φ, f, hφ, hf, hh⟩ := exists_band_of_isTwistAlong ht
  exact isDiscHomeo_of_isTurnOn hφ hf hh

/-- A closed part of a ring which misses the unit circle misses a thinner ring. -/
theorem exists_ring_disjoint {Z : Set ℂ} (hZ : IsCompact Z) (h1 : ∀ z ∈ Z, 1 < ‖z‖) {b : ℝ}
    (hb : 1 < b) : ∃ β, 1 < β ∧ β ≤ b ∧ Disjoint (closedRing 1 β) Z := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · exact ⟨b, hb, le_rfl, disjoint_empty _⟩
  · obtain ⟨z, hz, hmin⟩ := hZ.exists_isMinOn hne continuous_norm.continuousOn
    refine ⟨min b ((1 + ‖z‖) / 2), lt_min hb (by linarith [h1 z hz]), min_le_left _ _,
      disjoint_left.2 fun w hw hwZ => ?_⟩
    have h2 : ‖z‖ ≤ ‖w‖ := hmin hwZ
    linarith [(mem_closedRing.1 hw).2.trans (min_le_right _ _), h1 z hz]

/-- Turns on two bands about one curve are isotopic when near the curve the outer side of the
first lies in that of the second. -/
theorem isotopic_of_outer {φ φ' : ℂ → T.surface.carrier} (hφ : IsTwistBand T c φ)
    (hφ' : IsTwistBand T c φ') {β : ℝ} (hβ : 1 < β) (hβ2 : β ≤ 2)
    (hout : MapsTo φ (closedRing 1 β) (φ' '' (openRing (1 / 2) 2 ∩ {w | 1 ≤ ‖w‖})))
    {f g : ℝ → ℝ} (hf : IsTwistProfile f (1 / 2) 2) (hg : IsTwistProfile g (1 / 2) 2)
    (hh : IsTurnOn φ f h) (hh' : IsTurnOn φ' g h') :
    Isotopic ⟨h, isDiscHomeo_of_isTurnOn hφ hf hh⟩
      ⟨h', isDiscHomeo_of_isTurnOn hφ' hg hh'⟩ := by
  have hsub : closedRing 1 β ⊆ closedRing (1 / 2) 2 := closedRing_subset (by norm_num) hβ2
  set ψ : ℂ → ℂ := fun z => invFunOn φ' (closedRing (1 / 2) 2) (φ z)
  have hin : ∀ z ∈ closedRing 1 β, φ z ∈ φ' '' closedRing (1 / 2) 2 := fun z hz =>
    image_mono (inter_subset_left.trans openRing_subset_closedRing) (hout hz)
  have hψ : ∀ z ∈ closedRing 1 β, φ' (ψ z) = φ z := fun z hz => invFunOn_eq (hin z hz)
  have hψmem : ∀ z ∈ closedRing 1 β, ψ z ∈ openRing (1 / 2) 2 ∧ 1 ≤ ‖ψ z‖ := fun z hz => by
    obtain ⟨w, hw, e⟩ := hout hz
    have : ψ z = w := by
      simp only [ψ, ← e]
      exact hφ'.injOn.leftInvOn_invFunOn (openRing_subset_closedRing hw.1)
    rw [this]
    exact hw
  have hψc : ContinuousOn ψ (closedRing 1 β) :=
    (Jordan.continuousOn_invFunOn isCompact_closedRing hφ'.continuousOn hφ'.injOn).comp
      (hφ.continuousOn.mono hsub) hin
  have hψi : InjOn ψ (closedRing 1 β) := fun a ha b hb hab => hφ.injOn (hsub ha) (hsub hb) (by
    rw [← hψ a ha, ← hψ b hb, hab])
  have hψS : MapsTo ψ (sphere 0 1) (sphere 0 1) := fun z hz => by
    have hzr : z ∈ closedRing 1 β := mem_closedRing.2
      ⟨(mem_sphere_zero_iff_norm.1 hz).ge, (mem_sphere_zero_iff_norm.1 hz).le.trans hβ.le⟩
    have hcz : φ z ∈ c := hφ.image_sphere ▸ mem_image_of_mem φ hz
    rw [← hφ'.image_sphere] at hcz
    obtain ⟨w, hw, e⟩ := hcz
    have : ψ z = w := by
      simp only [ψ, ← e]
      exact hφ'.injOn.leftInvOn_invFunOn (openRing_subset_closedRing (sphere_subset_openRing hw))
    rwa [this]
  have hψo : ∀ z ∈ openRing 1 β, IsOrientationPreservingAt ψ z := fun z hz => by
    refine (preservesOrientationAt_comp_iff
      (hφ'.preserves _ (hψmem z (openRing_subset_closedRing hz)).1) isOpen_openRing
      (hψc.mono openRing_subset_closedRing) (hψi.mono openRing_subset_closedRing) hz).1
      ((hφ.preserves z ?_).congr ?_)
    · obtain ⟨h1, h2⟩ := mem_openRing.1 hz
      exact mem_openRing.2 ⟨by linarith, by linarith⟩
    · filter_upwards [isOpen_openRing.mem_nhds hz] with w hw
      exact (hψ w (openRing_subset_closedRing hw)).symm
  obtain ⟨β', k, K, hβ'1, hβ'β, hβ'4, hk, hKc, hKb, hKfix, hK0, hK0', hK1⟩ :=
    exists_family_of_embedding hβ hψc hψi hψS (fun z hz => (hψmem z hz).2) hψo
  have hsub' : closedRing 1 β' ⊆ closedRing 1 β := closedRing_subset le_rfl hβ'β
  have hk' : IsTwistProfile k (1 / 2) 2 := hk.mono (by norm_num) (by linarith)
  obtain ⟨a, ha⟩ := exists_turn_on hφ hk'
  obtain ⟨b, hb⟩ := exists_turn_on hφ' hk'
  obtain ⟨H, hHb, hH, hH', hHfix⟩ := exists_path_on hφ' hKc hKb hKfix
  have h0 : ∀ x, H (0, x) = a x := fun x => by
    by_cases hx : x ∈ φ '' closedRing 1 β'
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [← hψ z (hsub' hz), hH 0 _ (openRing_subset_closedRing (hψmem z (hsub' hz)).1),
        hK0 z hz, hψ z (hsub' hz), hψ _ (hsub' ((bijOn_turnBy k 1 β').mapsTo hz)),
        ha.1 z (hsub (hsub' hz))]
    · have hax : a x = x := by
        by_cases hx' : x ∈ φ '' openRing (1 / 2) 2
        · obtain ⟨z, hz, rfl⟩ := hx'
          rw [ha.1 z (openRing_subset_closedRing hz), hk.turnBy_eq fun h =>
            hx (mem_image_of_mem φ (openRing_subset_closedRing h))]
        · exact ha.2 x hx'
      rw [hax]
      by_cases hx' : x ∈ φ' '' openRing (1 / 2) 2
      · obtain ⟨y, hy, rfl⟩ := hx'
        rw [hH 0 y (openRing_subset_closedRing hy), hK0' y]
        rintro ⟨z, hz, rfl⟩
        exact hx ⟨z, hz, (hψ z (hsub' hz)).symm⟩
      · exact hH' 0 x hx'
  have h1 : ∀ x, H (1, x) = b x := congrFun <| (IsTurnOn.eq (h := fun x => H (1, x))
    ⟨fun z hz => by rw [← hK1 z]; exact hH 1 z hz, hH' 1⟩ hb)
  obtain ⟨_, hab⟩ := isotopic_of_path (isDiscHomeo_of_isTurnOn hφ hk' ha) H hHb h0 h1 hHfix
  exact isotopic_trans (isotopic_of_isTurnOn hφ hf hk' hh ha)
    (isotopic_trans hab (isotopic_of_isTurnOn hφ' hk' hg hb hh'))

/-- A band run from the other side, with its twists. -/
theorem exists_flip {φ : ℂ → T.surface.carrier} (hφ : IsTwistBand T c φ) {f : ℝ → ℝ}
    (hf : IsTwistProfile f (1 / 2) 2) (hh : IsTurnOn φ f h) :
    ∃ g : ℝ → ℝ, IsTwistBand T c (φ ∘ fun z => z⁻¹) ∧ IsTwistProfile g (1 / 2) 2 ∧
      IsTurnOn (φ ∘ fun z => z⁻¹) g h := by
  have h0 : ∀ z ∈ closedRing (1 / 2) 2, z ≠ 0 := fun z hz =>
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (mem_closedRing.1 hz).1)
  have hto : MapsTo (fun z : ℂ => z⁻¹) (closedRing (1 / 2) 2) (closedRing (1 / 2) 2) :=
    fun z hz => by
      obtain ⟨h1, h2⟩ := mem_closedRing.1 hz
      have := norm_pos_iff.2 (h0 z hz)
      rw [mem_closedRing, norm_inv, ← one_div, div_le_div_iff₀ two_pos this, div_le_iff₀ this]
      constructor <;> linarith
  have hto' : MapsTo (fun z : ℂ => z⁻¹) (openRing (1 / 2) 2) (openRing (1 / 2) 2) := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_openRing.1 hz
    have := norm_pos_iff.2 (h0 z (openRing_subset_closedRing hz))
    rw [mem_openRing, norm_inv, ← one_div, div_lt_div_iff₀ two_pos this, div_lt_iff₀ this]
    constructor <;> linarith
  refine ⟨fun r => 2 * Real.pi - f (1 / max r (1 / 2)),
    ⟨hφ.continuousOn.comp (continuousOn_inv₀.mono h0) hto,
      hφ.injOn.comp inv_injective.injOn hto, hφ.mapsTo.comp hto,
      fun z hz => (hφ.preserves _ (hto' hz)).comp_right ?_, ?_⟩, ⟨?_, ?_, ?_⟩, fun z hz => ?_,
    fun x hx => hh.2 x ?_⟩
  · have hz0 := h0 z (openRing_subset_closedRing hz)
    exact Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_inv hz0)
      (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hz0)))
      (eventually_of_mem (isOpen_compl_singleton.mem_nhds hz0) fun w hw => continuousAt_inv₀ hw)
  · rw [image_comp, ← hφ.image_sphere]
    congr 1
    ext y
    simp
  · refine continuous_const.sub (hf.1.comp (continuous_const.div
      (continuous_id.max continuous_const) fun r => ?_))
    exact (lt_max_of_lt_right (by norm_num)).ne'
  · intro r hr
    dsimp only
    rw [max_eq_right hr, hf.2.2 _ (by norm_num), sub_zero]
  · intro r hr
    have h1 : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hr
    dsimp only
    rw [max_eq_left (by linarith), hf.2.1 _ h1, sub_self]
  · show h (φ z⁻¹) = φ _
    rw [hh.1 _ (hto hz)]
    congr 1
    have h1 : 1 / 2 ≤ ‖z‖ := (mem_closedRing.1 hz).1
    simp only [turnBy, norm_inv, max_eq_left h1]
    simp only [mul_inv, Circle.exp_sub, Circle.exp_two_pi, one_div, ← Circle.coe_inv, inv_inv]
  · rintro ⟨z, hz, rfl⟩
    exact hx ⟨z⁻¹, hto' hz, congrArg φ (inv_inv z)⟩

/-- The half-open ring outside the unit circle is connected. -/
theorem isPreconnected_outerRing (β : ℝ) : IsPreconnected {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ ≤ β} := by
  have e : {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ ≤ β} =
      (fun q : ℝ × Circle => (q.1 : ℂ) * q.2) '' (Ioc 1 β ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, Jordan.dir z), ⟨hz, trivial⟩,
        Jordan.norm_mul_dir (norm_pos_iff.1 (zero_lt_one.trans hz.1))⟩
    · rintro ⟨⟨r, u⟩, ⟨hr, -⟩, rfl⟩
      show 1 < ‖(r : ℂ) * u‖ ∧ ‖(r : ℂ) * u‖ ≤ β
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans hr.1.le)]
      exact hr
  have hc : IsPreconnected (univ : Set Circle) :=
    (range_eq_univ.2 Circle.exp_surjective) ▸ isPreconnected_range Circle.exp.continuous
  rw [e]
  exact (isPreconnected_Ioc.prod hc).image _ (by fun_prop)

/-- Turns on two bands about one curve are isotopic. -/
theorem isotopic_of_bands {φ φ' : ℂ → T.surface.carrier} (hφ : IsTwistBand T c φ)
    (hφ' : IsTwistBand T c φ') {f g : ℝ → ℝ} (hf : IsTwistProfile f (1 / 2) 2)
    (hg : IsTwistProfile g (1 / 2) 2) (hh : IsTurnOn φ f h) (hh' : IsTurnOn φ' g h') :
    Isotopic ⟨h, isDiscHomeo_of_isTurnOn hφ hf hh⟩
      ⟨h', isDiscHomeo_of_isTurnOn hφ' hg hh'⟩ := by
  have hWo := hφ'.isOpen_image isOpen_openRing openRing_subset_closedRing
  have hring : closedRing (1 : ℝ) 2 ⊆ closedRing (1 / 2) 2 :=
    closedRing_subset (by norm_num) le_rfl
  have hZc : IsCompact (closedRing 1 2 ∩ φ ⁻¹' (φ' '' openRing (1 / 2) 2)ᶜ) :=
    isCompact_closedRing.of_isClosed_subset
      ((hφ.continuousOn.mono hring).preimage_isClosed_of_isClosed
      isCompact_closedRing.isClosed hWo.isClosed_compl) inter_subset_left
  have hZ1 : ∀ z ∈ closedRing 1 2 ∩ φ ⁻¹' (φ' '' openRing (1 / 2) 2)ᶜ, 1 < ‖z‖ := fun z hz => by
    refine lt_of_le_of_ne (mem_closedRing.1 hz.1).1 fun e => hz.2 ?_
    have : φ z ∈ c := hφ.image_sphere ▸ mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 e.symm)
    rw [← hφ'.image_sphere] at this
    exact image_mono sphere_subset_openRing this
  obtain ⟨β, hβ, hβ2, hdis⟩ := exists_ring_disjoint hZc hZ1 one_lt_two
  have hmem : ∀ z ∈ closedRing 1 β, φ z ∈ φ' '' openRing (1 / 2) 2 := fun z hz =>
    not_not.1 fun hn => disjoint_left.1 hdis hz ⟨closedRing_subset le_rfl hβ2 hz, hn⟩
  have hsub : closedRing 1 β ⊆ closedRing (1 / 2) 2 := closedRing_subset (by norm_num) hβ2
  have hsphere : ∀ z, ‖z‖ = 1 → φ z ∈ φ' '' sphere 0 1 := fun z hz => by
    rw [hφ'.image_sphere, ← hφ.image_sphere]
    exact mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 hz)
  set A := φ' '' (openRing (1 / 2) 2 ∩ {w | 1 < ‖w‖}) with hA
  set B := φ' '' (openRing (1 / 2) 2 ∩ {w | ‖w‖ < 1}) with hB
  have hAo : IsOpen A := hφ'.isOpen_image
    (isOpen_openRing.inter (isOpen_lt continuous_const continuous_norm))
    (inter_subset_left.trans openRing_subset_closedRing)
  have hBo : IsOpen B := hφ'.isOpen_image
    (isOpen_openRing.inter (isOpen_lt continuous_norm continuous_const))
    (inter_subset_left.trans openRing_subset_closedRing)
  have hAB : Disjoint A B := disjoint_left.2 fun x ⟨a, ha, ea⟩ ⟨b, hb, eb⟩ => by
    have := hφ'.injOn (openRing_subset_closedRing ha.1) (openRing_subset_closedRing hb.1)
      (ea.trans eb.symm)
    rw [this] at ha
    obtain ⟨-, ha2⟩ := ha
    obtain ⟨-, hb2⟩ := hb
    simp only [mem_ofPred_eq] at ha2 hb2
    linarith
  have hsplit : φ '' {z | 1 < ‖z‖ ∧ ‖z‖ ≤ β} ⊆ A ∪ B := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, e⟩ := hmem z (mem_closedRing.2 ⟨hz.1.le, hz.2⟩)
    rcases lt_trichotomy ‖w‖ 1 with h3 | h3 | h3
    · exact .inr ⟨w, ⟨hw, h3⟩, e⟩
    · have : φ z ∈ φ '' sphere 0 1 := by
        rw [hφ.image_sphere, ← hφ'.image_sphere, ← e]
        exact mem_image_of_mem φ' (mem_sphere_zero_iff_norm.2 h3)
      obtain ⟨v, hv, ev⟩ := this
      have := hφ.injOn (openRing_subset_closedRing (sphere_subset_openRing hv))
        (hsub (mem_closedRing.2 ⟨hz.1.le, hz.2⟩)) ev
      rw [this, mem_sphere_zero_iff_norm] at hv
      exact absurd hv hz.1.ne'
    · exact .inl ⟨w, ⟨hw, h3⟩, e⟩
  have hpc : IsPreconnected (φ '' {z | 1 < ‖z‖ ∧ ‖z‖ ≤ β}) :=
    (isPreconnected_outerRing β).image _ (hφ.continuousOn.mono fun z hz =>
      hsub (mem_closedRing.2 ⟨hz.1.le, hz.2⟩))
  rcases (isPreconnected_iff_subset_of_disjoint.1 hpc) A B hAo hBo hsplit
    (by rw [hAB.inter_eq, inter_empty]) with hs | hs
  · refine isotopic_of_outer hφ hφ' hβ hβ2 (fun z hz => ?_) hf hg hh hh'
    rcases (mem_closedRing.1 hz).1.lt_or_eq with h3 | h3
    · obtain ⟨w, ⟨hw1, hw2⟩, e⟩ := hs ⟨z, ⟨h3, (mem_closedRing.1 hz).2⟩, rfl⟩
      simp only [mem_ofPred_eq] at hw2
      exact ⟨w, ⟨hw1, hw2.le⟩, e⟩
    · obtain ⟨w, hw, e⟩ := hsphere z h3.symm
      exact ⟨w, ⟨sphere_subset_openRing hw, (mem_sphere_zero_iff_norm.1 hw).ge⟩, e⟩
  · obtain ⟨g', hφ'', hg', hh''⟩ := exists_flip hφ' hg hh'
    refine isotopic_of_outer hφ hφ'' hβ hβ2 (fun z hz => ?_) hf hg' hh hh''
    have key : ∀ w ∈ openRing (1 / 2) 2, ‖w‖ ≤ 1 → φ' w = φ z →
        φ z ∈ (φ' ∘ fun z => z⁻¹) '' (openRing (1 / 2) 2 ∩ {w | 1 ≤ ‖w‖}) := fun w hw hw1 e => by
      obtain ⟨h3, h4⟩ := mem_openRing.1 hw
      have hw0 : 0 < ‖w‖ := by linarith
      refine ⟨w⁻¹, ⟨?_, ?_⟩, by simp [e]⟩
      · rw [mem_openRing, norm_inv, ← one_div, div_lt_div_iff₀ two_pos hw0, div_lt_iff₀ hw0]
        constructor <;> linarith
      · show 1 ≤ ‖w⁻¹‖
        rw [norm_inv]
        exact (one_le_inv₀ hw0).2 hw1
    rcases (mem_closedRing.1 hz).1.lt_or_eq with h3 | h3
    · obtain ⟨w, ⟨hw1, hw2⟩, e⟩ := hs ⟨z, ⟨h3, (mem_closedRing.1 hz).2⟩, rfl⟩
      simp only [mem_ofPred_eq] at hw2
      exact key w hw1 hw2.le e
    · obtain ⟨w, hw, e⟩ := hsphere z h3.symm
      exact key w (sphere_subset_openRing hw) (mem_sphere_zero_iff_norm.1 hw).le e

/-- **Uniqueness of twists.** Two twists about one curve are isotopic. -/
theorem isotopic_of_isTwistAlong (h1 : T.IsTwistAlong c h) (h2 : T.IsTwistAlong c h') :
    Isotopic ⟨h, isDiscHomeo_of_isTwistAlong h1⟩ ⟨h', isDiscHomeo_of_isTwistAlong h2⟩ := by
  obtain ⟨φ, f, hφ, hf, hh⟩ := exists_band_of_isTwistAlong h1
  obtain ⟨φ', g, hφ', hg, hh'⟩ := exists_band_of_isTwistAlong h2
  exact isotopic_of_bands hφ hφ' hf hg hh hh'

/-- Twists about one curve give one morphism of each weight. -/
theorem morphism_eq_of_isTwistAlong (h1 : T.IsTwistAlong c h) (h2 : T.IsTwistAlong c h')
    {f g : Morphism T T} (hf : f.IsRepresentedBy h) (hg : g.IsRepresentedBy h')
    (hw : f.weight = g.weight) : f = g :=
  morphism_eq_of_isotopic (isotopic_of_isTwistAlong h1 h2) hf hg hw

/-- **Conjugates of twists are twists.** -/
theorem isTwistAlong_conj {σ : S.index ≃ T.index} {k : S.surface.carrier ≃ₜ T.surface.carrier}
    (hk : IsDiscHomeo σ k) {d : Set S.surface.carrier} {t : S.surface.carrier ≃ₜ S.surface.carrier}
    (ht : S.IsTwistAlong d t) : T.IsTwistAlong (k '' d) ((k.symm.trans t).trans k) := by
  obtain ⟨φ, hc, hi, hor, hm, himg, hturn, hout⟩ := ht
  refine ⟨k ∘ φ, k.continuous.comp_continuousOn hc, k.injective.comp_injOn hi,
    fun z hz => (hor z hz).comp_homeomorph ?_ hk.1, fun z hz hmem => ?_,
    by rw [image_comp, himg], fun z hz => ?_, fun x hx => ?_⟩
  · refine hc.continuousAt
      (mem_of_superset ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hz) ?_)
    exact fun w hw => ⟨ball_subset_closedBall hw.1, fun h => hw.2 (ball_subset_closedBall h)⟩
  · obtain ⟨j, w, hw, e⟩ := mem_iUnion.1 hmem
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [← hk.2 i w hw] at e
    exact hm hz (mem_iUnion.2 ⟨i, w, hw, k.injective e⟩)
  · simp [hturn z hz]
  · have : t (k.symm x) = k.symm x := hout _ fun ⟨z, hz, e⟩ =>
      hx ⟨z, hz, by simp [e]⟩
    simp [this]

end BordismPresentation.ModularFunctor

end
