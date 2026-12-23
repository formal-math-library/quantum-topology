/-
The rigid discs of a realised kind as marked discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitAction
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeenDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.KindDiscs

/-!
# Realised discs as marked discs

The discs of a kind are discs of a setting of compactness.  A map that agrees with such a disc on
the open half plane, and is continuous off the punctures, is this disc.  So regular marked discs
that agree with discs of the kind are marked discs of it.

## Main results

* `KnotContact.Compactness.IsEndDisc.congr`, `KnotContact.Compactness.IsDoubleDisc.congr`
* `KnotContact.DiscKind.IsRealised.isMarked`, `KnotContact.DiscKind.IsRealisedDouble.isMarked`
-/

open Set Filter Topology Bornology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

/-- A map that is continuous off the punctures of a disc and equal to it on the open half plane is a
disc. -/
theorem Compactness.IsEndDisc.congr {ι κ : Type*} {T : Target} {L : Set Phase} {R : ℝ}
    {V : Cylinders ι} {b : κ → ℝ} {c : ι} {e : κ → ι} {w w' : ℂ → Phase}
    (hw : IsEndDisc T L R V b c e w) (hc : ContinuousOn w' {z ∈ upperHalf | ∀ i, z ≠ b i})
    (h : ∀ z : ℍ, w' z = w z) : IsEndDisc T L R V b c e w' := by
  obtain ⟨hb, Z, e', hZ, he, hw⟩ := hw
  have h1 : EqOn w' w ({z | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf) :=
    EqOn.of_subset_closure (s := {z : ℂ | 0 < z.im}) (fun z hz => h ⟨z, hz⟩)
      (hc.mono fun z hz => ⟨hz.2, fun i => hz.1 _ (Finset.mem_coe.1 (hZ ▸ mem_range_self i))⟩)
      hw.contDiffOn.continuousOn (fun z (hz : 0 < z.im) => ⟨fun a _ h => by simp [h] at hz, hz.le⟩)
      fun z hz => (Complex.closure_setOfPred_lt_im 0).ge hz.2
  have h2 : ∀ z ∈ {z | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf, w' =ᶠ[𝓝[upperHalf] z] w := fun z hz =>
    eventually_nhdsWithin_iff.2 (mem_of_superset (hw.isOpen.mem_nhds hz.1) fun y hy hy' =>
      h1 ⟨hy, hy'⟩)
  have h3 (x r : ℝ) (hr : 0 ≤ r) (hx : ∀ a ∈ Z, |a - x| ≠ r) :
      T.halfAction w' x r = T.halfAction w x r := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le Real.pi_pos.le] at ht
    have hz : (x + r * Complex.exp (t * Complex.I) : ℂ) ∈
        {z | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf := by
      refine ⟨fun a ha h4 => hx a ha ?_, halfCircle_mem hr ht x⟩
      have h5 := congrArg (fun y => ‖y - (x : ℂ)‖) h4.symm
      simpa [← Complex.ofReal_sub, abs_of_nonneg hr, Complex.norm_exp_ofReal_mul_I] using h5
    simp only [(h2 _ hz).fderivWithin_eq (h1 hz), h1 hz]
  refine ⟨hb, Z, e', hZ, he, {
    isOpen := hw.isOpen
    contDiffOn := hw.contDiffOn.congr h1
    mapsTo := hw.mapsTo.congr h1.symm
    holomorphic := fun z hz => ?_
    boundary := ?_
    norm_le := fun z hz => h1 hz ▸ hw.norm_le z hz
    top := ?_
    top_action := ?_
    ends := ?_
    ends_action := ?_ }⟩
  · rw [(h2 z hz).fderivWithin_eq (h1 hz), h1 hz]
    exact hw.holomorphic z hz
  · exact hw.boundary.congr fun z hz => (h1 ⟨hz.1, isClosed_upperHalf.frontier_subset hz.2⟩).symm
  · obtain ⟨s, hs, h4⟩ := hw.top
    refine ⟨s, hs, h4.congr' ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _), ((eventually_all_finset Z).2
      fun a _ => eventually_ne_cobounded (a : ℂ)).filter_mono inf_le_left] with z hz hz'
    rw [h1 ⟨hz', hz⟩]
  · refine hw.top_action.congr' ?_
    filter_upwards [eventually_ge_atTop 0, (eventually_all_finset Z).2
      fun a _ => eventually_gt_atTop |a|] with r hr hr'
    exact (h3 0 r hr fun a ha => by simpa using (hr' a ha).ne).symm
  · intro a ha
    obtain ⟨s, hs, h4⟩ := hw.ends a ha
    refine ⟨s, hs, h4.congr' ?_⟩
    have h5 : ∀ᶠ z : ℂ in 𝓝 a, ∀ a' ∈ Z, a' ≠ a → z ≠ a' := (eventually_all_finset Z).2
      fun a' _ => eventually_imp_distrib_left.2 fun h =>
        eventually_ne_nhds (Complex.ofReal_injective.ne h.symm)
    filter_upwards [self_mem_nhdsWithin, h5.filter_mono nhdsWithin_le_nhds] with z hz hz'
    rw [h1 ⟨fun a' ha' => ?_, hz.1⟩]
    by_cases h : a' = a
    · exact h ▸ hz.2
    · exact hz' a' ha' h
  · intro a ha
    refine (hw.ends_action a ha).congr' ?_
    have h5 : ∀ᶠ r : ℝ in 𝓝 0, ∀ a' ∈ Z, a' ≠ a → r ≠ |a' - a| := (eventually_all_finset Z).2
      fun a' _ => eventually_imp_distrib_left.2 fun h =>
        eventually_ne_nhds (abs_pos.2 (sub_ne_zero.2 h)).ne
    filter_upwards [self_mem_nhdsWithin, h5.filter_mono nhdsWithin_le_nhds] with r hr hr'
    refine (h3 a r (le_of_lt hr) fun a' ha' h => ?_).symm
    by_cases h6 : a' = a
    · exact hr.ne (by simpa [h6] using h)
    · exact hr' a' ha' h6 h.symm

/-- A map that is continuous off the punctures of a disc with two positive ends and equal to it on
the open half plane is such a disc. -/
theorem Compactness.IsDoubleDisc.congr {K : SpaceKnot} {p : Space} {ι : Type} {T : Target}
    {L : Set Phase} {R : ℝ} {V : Cylinders ι} {k : ℕ} {b : Fin k → ℝ} {b' : ℝ} {c : ι}
    {e : Fin k → ι} {e' : ι} {w w' : ℂ → Phase} (hw : IsDoubleDisc K p T L R V b b' c e e' w)
    (hc : ContinuousOn w' (puncturedHalf (Fin.snoc b b' : Fin (k + 1) → ℝ)))
    (h : ∀ z : ℍ, w' z = w z) : IsDoubleDisc K p T L R V b b' c e e' w' := by
  obtain ⟨hb, hd, h1⟩ := hw
  have h2 : EqOn w' w (puncturedHalf (Fin.snoc b b' : Fin (k + 1) → ℝ)) :=
    EqOn.of_subset_closure (s := {z : ℂ | 0 < z.im}) (fun z hz => h ⟨z, hz⟩) hc hd.continuousOn.1
      (fun z (hz : 0 < z.im) => ⟨hz.le, fun i => UpperHalfPlane.ne_ofReal ⟨z, hz⟩ _⟩)
      fun z hz => (Complex.closure_setOfPred_lt_im 0).ge hz.1
  have h3 : ∀ s : ℝ, (∀ i, s ≠ (Fin.snoc b b' : Fin (k + 1) → ℝ) i) → w' s = w s := fun s hs =>
    h2 ⟨by simp, fun i hi => hs i (by exact_mod_cast hi)⟩
  exact ⟨hb, hd.congr hc h, h1.action_neg, h1.action_pos,
    fun s hs hs' => h3 s hs' ▸ h1.right s hs hs', fun s hs hs' => h3 s hs' ▸ h1.left s hs hs'⟩

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι X Y : Type} {𝒟 : DiscKind X Y}
  {back : HalfMap → HalfMap} {𝒯 : Set Target} {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι}
  {F : ι → S.FramedChord} {κ : ℤ →+ ℤ} {N : Phase → Phase} {x : X → ι} {y : Y → ι}

/-- **Realised discs as marked discs.** -/
theorem DiscKind.IsRealised.isMarked (h𝒟 : 𝒟.IsRealised back T L R V F κ x y) {d : 𝒟.Disc} {n : ℕ}
    {D : MarkedDisc (𝒟.arity d) n} (hT : D.target = T) (hp : D.point = 𝒟.puncture d)
    (hD : ∀ z : ℍ, back (𝒟.map d) z = D.map z) (hc : ContinuousOn D.map (puncturedHalf D.point))
    (hreg : D.IsRegular 𝒯 L N)
    (hn : 𝒟.scalings = ⊥ ∧ n = 2 ∨ 𝒟.scalings = Units.posSubgroup ℝ ∧ n = 3)
    (hlt : 𝒟.scalings ≠ ⊥ → 𝒟.arity d = 1 →
      ∑ i, V.action (y (𝒟.chord d i)) < V.action (x (𝒟.top d))) :
    𝒟.IsMarked back 𝒯 T L R V N x y d D := by
  refine ⟨hT, hp, hD, ?_, hreg, hn, hlt⟩
  obtain ⟨-, u, hu, hu', -⟩ := h𝒟.exists_isEndDisc d
  rw [← hp] at hu'
  exact hu'.congr hc fun z => (hD z).symm.trans (hu z)

/-- **Realised discs with two positive ends as marked discs.** -/
theorem DiscKind.IsRealisedDouble.isMarked {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ}
    {flip : ι → ι} (h𝒟 : 𝒟.IsRealisedDouble second back T L R V F flip x y) {d : 𝒟.Disc}
    {n : ℕ} {D : MarkedDisc (𝒟.arity d + 1) n} (hT : D.target = T)
    (hp : D.point = (Fin.snoc (𝒟.puncture d) (second d) : Fin (𝒟.arity d + 1) → ℝ))
    (hD : ∀ z : ℍ, back (𝒟.map d) z = D.map z) (hc : ContinuousOn D.map (puncturedHalf D.point))
    (hreg : D.IsRegular 𝒯 L N)
    (hn : 𝒟.scalings = ⊥ ∧ n = 2 ∨ 𝒟.scalings = Units.posSubgroup ℝ ∧ n = 3) :
    IsMarkedDouble second back K p 𝒯 T L R V flip N x y d D := by
  obtain ⟨u, hu, hu', -⟩ := h𝒟.exists_isDoubleDisc d
  exact ⟨hT, hp, hD, hu'.congr (hp ▸ hc) fun z => (hD z).symm.trans (hu z), hreg, hn⟩

end KnotContact

end
