/-
The ends of discs of cobordisms.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ExponentialEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LiftedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ChordCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearTrivial

/-!
# The ends of discs of cobordisms

The covectors of a curve that tends to a cylinder are small at a lower end and large at an upper
one, so it is holomorphic for the structure of the lower or of the upper data there.  If the chord
is nondegenerate, the curve converges exponentially.

## Main results

* `KnotContact.Cobordism.isAsymptoticToCylinder_lower`,
  `KnotContact.Cobordism.isAsymptoticToCylinder_upper`: the two ends.
* `KnotContact.Cobordism.exists_isStrip`: curves with two ends are discs.
-/

open Set Filter Topology Metric Bornology
open scoped ContDiff

noncomputable section

namespace KnotContact.Cobordism

open Compactness Gluing

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) {u : ℂ → Phase} {s : ℝ}

/-- **Lower ends.**  A curve that tends to the cylinder over a nondegenerate chord of the lower data
at the origin does so exponentially. -/
theorem isAsymptoticToCylinder_lower (hJ₀ : IsCylindrical J₀) (hp₀ : ∀ s, K₀ 0 s ≠ p₀)
    {b : LinkChord K₀ p₀} (hb : b.IsNondegenerate)
    (hu : IsCurve C.acs (conormalCone K₀ ∪ fibreCone p₀) upperHalf {0}ᶜ u)
    (h : Tendsto (fun z => relDist (u z) (b.cylinder false (halfLog z)))
      (𝓝[upperHalf \ {0}] 0) (𝓝 0)) :
    IsAsymptoticToCylinder u 0 (-1) (b.cylinder false) := by
  have hL := isLagrangianCone_union hp₀
  obtain ⟨R, hR⟩ := exists_norm_fst_le K₀ p₀
  set i : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool := (Chord.ofLinkChord b, false)
  have hl : ∀ᶠ z in 𝓝[upperHalf \ {0}] (0 : ℂ), z ∈ upperHalf ∧ z ≠ 0 := self_mem_nhdsWithin
  have h0 : Tendsto (fun z => relDist (u z) (scaleFibre 1 ((chordCylinders _).map i z)))
      (𝓝[upperHalf \ {0}] 0) (𝓝 0) := by
    simp only [scaleFibre, one_smul]
    exact h
  obtain ⟨m, -, M, hM, h1⟩ := (isConicMap_chordCylinders hJ₀ hL hR i).eventually_norm_bounds
    one_pos (a := 0) (by simpa using hl) (by simpa using h0)
  have h2 := eventually_norm_le (a := 0) hR (by simpa using h0) (by simpa using hl) one_pos
  have hκ : 0 < (chordCylinders _).action i / Real.pi := div_pos b.length_pos Real.pi_pos
  have h3 : Tendsto (fun z : ℂ => M * ‖z - 0‖ ^ ((chordCylinders _).action i / Real.pi))
      (𝓝[upperHalf \ {0}] 0) (𝓝 0) := by
    have h4 : ContinuousAt (fun z : ℂ => M * ‖z - 0‖ ^ ((chordCylinders _).action i / Real.pi)) 0 :=
      continuousAt_const.mul ((by fun_prop : ContinuousAt (fun z : ℂ => ‖z - 0‖) 0).rpow_const
        (.inr hκ.le))
    simpa [ContinuousAt, Real.zero_rpow hκ.ne'] using h4.tendsto.mono_left
      (nhdsWithin_le_nhds (s := upperHalf \ {0}))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhdsWithin_iff.1
    (h1.and (h2.and (h3.eventually_le_const one_pos)))
  have h4 {z : ℂ} (hz : z ∈ (ball ((0 : ℝ) : ℂ) r \ {((0 : ℝ) : ℂ)}) ∩ upperHalf) :
      z ∈ {0}ᶜ ∩ upperHalf ∧ ‖(u z).1‖ ≤ R + 1 ∧ ‖(u z).2‖ ≤ 1 := by
    rw [Complex.ofReal_zero] at hz
    obtain ⟨h5, h6, h7⟩ := hr' ⟨hz.1.1, hz.2, hz.1.2⟩
    exact ⟨⟨hz.1.2, hz.2⟩, h6, h5.2.trans h7⟩
  refine isAsymptoticToCylinder_of_tendsto (T := ⟨J₀, fun x => ‖x.2‖⁻¹⟩) (R := R + 1) (a := 0)
    (i := i) hJ₀ hL (Chord.isNondegenerate_of_linkChord hp₀ rfl rfl hb)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hr one_pos
    ⟨⟨isOpen_ball.sdiff isClosed_singleton, hu.contDiffOn.mono fun z hz => (h4 hz).1,
      fun z hz => hu.mapsTo (h4 hz).1, fun z hz => ?_, fun z hz => ?_⟩, fun z hz => (h4 hz).2.1⟩
    (by simpa using h0)
  · change _ + J₀ (u z) _ = 0
    rw [← C.lower _ (hu.mapsTo (h4 hz).1) (h4 hz).2.2]
    exact hu.holomorphic z (h4 hz).1
  · exact hu.boundary ⟨by simpa using hz.1.2, hz.2⟩

/-- **Upper ends.**  A curve whose image in the upper data tends to a translate of the cylinder over
a nondegenerate chord at infinity does so exponentially. -/
theorem isAsymptoticToCylinder_upper (hJ₁ : IsCylindrical J₁) (hp₁ : ∀ s, K₁ 0 s ≠ p₁)
    {a : LinkChord K₁ p₁} (ha : a.IsNondegenerate) (hs : 0 < s)
    (hu : IsCurve C.acs (conormalCone K₀ ∪ fibreCone p₀) upperHalf {0}ᶜ u)
    (h : Tendsto (fun z => relDist (cotangentLift C.map (u z))
      (scaleFibre s (a.cylinder false (halfLog z)))) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) :
    IsAsymptoticToCylinder u 0 1 (C.upperCylinder a false) := by
  have hL := isLagrangianCone_union hp₁
  obtain ⟨R, hR⟩ := exists_norm_fst_le K₁ p₁
  set i : Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool := (Chord.ofLinkChord a, false)
  have hl : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ∈ upperHalf ∧ z ≠ 0 :=
    (eventually_inf_principal.2 (.of_forall fun _ => id)).and
      ((eventually_ne_cobounded 0).filter_mono inf_le_left)
  have h0 : Tendsto (fun z => relDist (cotangentLift C.map (u z))
      (scaleFibre s ((chordCylinders _).map i z))) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := h
  obtain ⟨m, hm, M, -, h1⟩ := (isConicMap_chordCylinders hJ₁ hL hR i).eventually_norm_bounds
    hs (a := 0) (by simpa using hl) (by simpa using h0)
  have h2 := eventually_norm_le (a := 0) (u := cotangentLift C.map ∘ u) hR (by simpa using h0)
    (by simpa using hl) one_pos
  have hκ : 0 < (chordCylinders _).action i / Real.pi := div_pos a.length_pos Real.pi_pos
  have h3 : Tendsto (fun z : ℂ => m * ‖z - 0‖ ^ ((chordCylinders _).action i / Real.pi))
      (cobounded ℂ ⊓ 𝓟 upperHalf) atTop := by
    simp only [sub_zero]
    exact (((tendsto_rpow_atTop hκ).comp tendsto_norm_cobounded_atTop).const_mul_atTop hm).mono_left
      inf_le_left
  obtain ⟨r, -, hr⟩ := ((hasBasis_cobounded_compl_closedBall (0 : ℂ)).inf_principal
    upperHalf).eventually_iff.1 (h1.and (h2.and (hl.and (h3.eventually_ge_atTop C.ratio))))
  have h4 : IsCurve (pullBack (cotangentLift C.map) J₁)
      (cotangentLift C.map ⁻¹' (conormalCone K₁ ∪ fibreCone p₁)) upperHalf (closedBall 0 r)ᶜ u := by
    have h5 {z : ℂ} (hz : z ∈ (closedBall 0 r)ᶜ ∩ upperHalf) : z ∈ {0}ᶜ ∩ upperHalf :=
      ⟨(hr hz).2.2.1.2, hz.2⟩
    refine ⟨isClosed_closedBall.isOpen_compl, hu.contDiffOn.mono fun z => h5,
      fun z hz => hu.mapsTo (h5 hz), fun z hz => ?_, fun z hz => ?_⟩
    · rw [← C.upper _ ((hr hz).2.2.2.trans (hr hz).1.1)]
      exact hu.holomorphic z (h5 hz)
    · rw [C.preimage_union]
      exact hu.boundary ⟨(h5 ⟨hz.1, isClosed_upperHalf.frontier_subset hz.2⟩).1, hz.2⟩
  have h5 := isAsymptoticToCylinder_of_tendsto_infinity (T := ⟨J₁, fun x => ‖x.2‖⁻¹⟩) (R := R + 1)
    (i := i) hJ₁ hL (Chord.isNondegenerate_of_linkChord hp₁ rfl rfl ha)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hs
    ⟨(isCurve_pullBack_iff C.map uniqueDiffOn_upperHalf).1 h4, fun z hz => (hr hz).2.1⟩ h0
  have h6 : a.start.2 ≠ 0 := norm_ne_zero_iff.1 ((Chord.ofLinkChord a).norm_start ▸ one_ne_zero)
  refine (isAsymptoticToCylinder_lift_iff C.map (.inl rfl) (R := 0) h6 ?_).2 h5
  exact hu.contDiffOn.comp (contDiff_const.add Complex.contDiff_exp).contDiffOn fun w hw =>
    ⟨by simp, exp_mem_upperHalf hw.1 0⟩

/-- **A strip.**  A curve near a cylinder below at the origin, and near a cylinder above at infinity
after a dilation, is a disc of the cobordism. -/
theorem exists_isStrip (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁) (hp₀ : ∀ s, K₀ 0 s ≠ p₀)
    {a : LinkChord K₁ p₁} (ha : a.IsNondegenerate) {b : LinkChord K₀ p₀} (hb : b.IsNondegenerate)
    (hs : 0 < s) (hu : IsCurve C.acs (conormalCone K₀ ∪ fibreCone p₀) upperHalf {0}ᶜ u)
    (hlow : Tendsto (fun z => relDist (u z) (b.cylinder false (halfLog z)))
      (𝓝[upperHalf \ {0}] 0) (𝓝 0))
    (hup : Tendsto (fun z => relDist (cotangentLift C.map (u (s * z)))
      (a.cylinder false (halfLog z))) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) :
    ∃ D : C.Disc, D.IsStrip a b := by
  have hp₁ (t : ℝ) : K₁ 0 t ≠ p₁ := fun h =>
    hp₀ t (C.map.injective ((C.map_knot t).trans (h.trans C.map_point.symm)))
  have h0 {z : ℂ} (hz : z ∈ puncturedHalf fun _ : Fin 1 => 0) : z ∈ {0}ᶜ ∩ upperHalf :=
    ⟨by simpa using hz.2 0, hz.1⟩
  obtain ⟨R, hR⟩ := exists_norm_fst_le K₁ p₁
  have h1 := isConicMap_chordCylinders hJ₁ (isLagrangianCone_union hp₁) hR
    (Chord.ofLinkChord a, false)
  set κ := (chordCylinders (conormalCone K₁ ∪ fibreCone p₁)).action (Chord.ofLinkChord a, false) /
    Real.pi
  have h2 : Tendsto (fun z : ℂ => ((s⁻¹ : ℝ) : ℂ) * z) (cobounded ℂ ⊓ 𝓟 upperHalf)
      (cobounded ℂ ⊓ 𝓟 upperHalf) := by
    refine tendsto_inf.2 ⟨(tendsto_mul_left_cobounded (by simpa using hs.ne')).mono_left
      inf_le_left, tendsto_principal.2 (eventually_inf_principal.2 (.of_forall fun z hz => ?_))⟩
    simpa [upperHalf] using mul_nonneg (inv_nonneg.2 hs.le) hz
  have h3 : Tendsto (fun z => relDist (cotangentLift C.map (u z))
      (scaleFibre (s⁻¹ ^ κ) (a.cylinder false (halfLog z)))) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
    refine (hup.comp h2).congr' ?_
    filter_upwards [eventually_inf_principal.2 (.of_forall fun _ => id),
      (eventually_ne_cobounded 0).filter_mono inf_le_left] with z hz hz0
    have h4 := h1.map_mul s⁻¹ (inv_pos.2 hs) z hz hz0
    have h5 : (s : ℂ) * ((s⁻¹ : ℝ) * z) = z := by
      rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hs.ne')]
    rw [Function.comp_apply, h5]
    exact congrArg (relDist _) h4
  exact ⟨{
    arity := 1
    puncture := fun _ => 0
    toFun := u
    top := a
    chord := fun _ => .inl b
    isDisc := {
      strictMono := Subsingleton.strictMono _
      contDiffOn := hu.contDiffOn.mono fun z => h0
      fibre_ne_zero := fun z hz => hu.mapsTo (h0 hz)
      holomorphic := fun z hz => hu.holomorphic z (h0 hz)
      boundary := fun t ht => hu.boundary ⟨by simpa using ht 0, by simp [frontier_upperHalf]⟩
      asymptotic_top := C.isAsymptoticToCylinder_upper hJ₁ hp₁ ha (by positivity) hu h3
      asymptotic := fun _ => C.isAsymptoticToCylinder_lower hJ₀ hp₀ hb hu hlow } },
    rfl, rfl, fun _ => rfl⟩

end KnotContact.Cobordism
