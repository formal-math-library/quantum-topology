/-
The cokernel of the linearised equation when the cylindrical structure varies.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.ReebComponents
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.AnnihilatedBumps
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic

/-!
# The cokernel for varying cylindrical structures

When a cylindrical structure varies, the equation of a holomorphic map changes by arbitrary vectors
of the contact planes.  A functional which annihilates the linearised equation and these vectors
vanishes, since the linearised equation of a field in the contact planes has any components along
the Reeb direction and that of the symplectisation where the map is not tangent to both.

## Main result

* `KnotContact.eq_zero_of_annihilates_contact`
-/

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace KnotContact

open ContactCurves.ConormalDGA

variable {J : Phase → Phase →L[ℝ] Phase}

/-- The horizontal component of `J v` along the covector. -/
theorem inner_fst_apply (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    ⟪x.2, (J x v).1⟫ = ⟪x.2, v.2⟫ * ‖x.2‖⁻¹ := by
  have h := norm_ne_zero_iff.2 hx
  have h1 := inner_apply_fst hJ hx v
  field_simp at h1 ⊢
  exact h1

/-- The radial component of `J v`. -/
theorem inner_snd_apply (hJ : IsCylindrical J) {x : Phase} (hx : x.2 ≠ 0) (v : Phase) :
    ⟪x.2, (J x v).2⟫ = -(‖x.2‖ * ⟪x.2, v.1⟫) := by
  have h := norm_ne_zero_iff.2 hx
  have h1 := inner_apply_snd hJ hx v
  field_simp at h1 ⊢
  exact h1

/-- The components of the linearised equation along the fibre. -/
theorem inner_linearised (hJ : IsCylindrical J) {x V A A' Y Y' : Phase} (hx : x.2 ≠ 0)
    (hV : V ∈ contactSpace x) (h : A + J x Y = 0) :
    ⟪x.2, (A' + J x Y' + fderiv ℝ J x V Y).1⟫ = ⟪V.2, A.1⟫ + ⟪x.2, A'.1⟫ +
        (⟪V.2, Y.2⟫ + ⟪x.2, Y'.2⟫) * ‖x.2‖⁻¹ ∧
      ⟪x.2, (A' + J x Y' + fderiv ℝ J x V Y).2⟫ = ⟪V.2, A.2⟫ + ⟪x.2, A'.2⟫ -
        ‖x.2‖ * (⟪V.2, Y.1⟫ + ⟪x.2, Y'.1⟫) := by
  have hn := norm_ne_zero_iff.2 hx
  -- the equation along the line from `x` in the direction `V`
  have hc : HasDerivAt (fun s : ℝ => x + s • V) V 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add x
  have hp : HasDerivAt (fun s : ℝ => x.2 + s • V.2) V.2 0 := hc.snd
  have hY : HasDerivAt (fun s : ℝ => Y + s • Y') Y' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Y').const_add Y
  have hA : HasDerivAt (fun s : ℝ => A + s • A') A' 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A').const_add A
  have hJx : HasFDerivAt J (fderiv ℝ J x) (x + (0 : ℝ) • V) := by
    rw [zero_smul, add_zero]
    exact ((hJ.contDiffOn.contDiffAt ((isOpen_compl_singleton.preimage continuous_snd).mem_nhds
      hx)).differentiableAt (by simp)).hasFDerivAt
  have hJc : HasDerivAt (fun s : ℝ => J (x + s • V)) (fderiv ℝ J x V) 0 :=
    hJx.comp_hasDerivAt (0 : ℝ) hc
  have hJY := hJc.clm_apply hY
  rw [zero_smul, zero_smul, add_zero, add_zero] at hJY
  have hG : HasDerivAt (fun s : ℝ => A + s • A' + J (x + s • V) (Y + s • Y'))
      (A' + J x Y' + fderiv ℝ J x V Y) 0 := by
    rw [add_assoc, add_comm (J x Y')]
    exact hA.add hJY
  have hnorm : HasDerivAt (fun s : ℝ => ‖x.2 + s • V.2‖) 0 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ‖x.2 + s • V.2‖ ^ 2) 0 0 := by
      simpa [hV.2] using hp.norm_sq
    have h2 := h1.sqrt (by simpa using hn)
    simpa using h2
  have hinv : HasDerivAt (fun s : ℝ => ‖x.2 + s • V.2‖⁻¹) 0 0 := by
    simpa using hnorm.fun_inv (by simpa using hn)
  have hne : ∀ᶠ s : ℝ in 𝓝 0, x.2 + s • V.2 ≠ 0 :=
    hp.continuousAt.eventually_ne (by simpa using hx)
  constructor
  · have h1 := hp.inner ℝ hG.fst
    have h2 := (hp.inner ℝ hA.fst).add ((hp.inner ℝ hY.snd).mul hinv)
    have h3 := h1.unique (h2.congr_of_eventuallyEq ?_)
    · simp only [zero_smul, add_zero, h, Prod.fst_zero, inner_zero_right, mul_zero] at h3
      linarith
    filter_upwards [hne] with s hs
    exact (inner_add_right _ _ _).trans
      (congrArg _ (inner_fst_apply hJ (x := x + s • V) hs (Y + s • Y')))
  · have h1 := hp.inner ℝ hG.snd
    have h2 := (hp.inner ℝ hA.snd).sub (hnorm.mul (hp.inner ℝ hY.fst))
    have h3 := h1.unique (h2.congr_of_eventuallyEq ?_)
    · simp only [zero_smul, add_zero, h, Prod.snd_zero, inner_zero_right, zero_mul] at h3
      linarith
    filter_upwards [hne] with s hs
    exact ((inner_add_right _ _ _).trans (congrArg _ (inner_snd_apply hJ (x := x + s • V) hs
      (Y + s • Y')))).trans (sub_eq_add_neg _ _).symm

/-- The part in the contact planes along a map is smooth. -/
theorem contDiffAt_contactPart {f : ℂ → Phase} {z : ℂ} {n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f z)
    (h0 : (f z).2 ≠ 0) (v : Phase) : ContDiffAt ℝ n (fun z => contactPart (f z) v) z := by
  have h1 := norm_ne_zero_iff.2 h0
  have hn : ContDiffAt ℝ n (fun z => ‖(f z).2‖) z := hf.snd.norm ℝ h0
  exact (contDiffAt_const.sub (((hf.snd.inner ℝ contDiffAt_const).div (hn.pow 2)
    (pow_ne_zero 2 h1)).smul (contDiffAt_const.prodMk hf.snd))).sub
      (((hf.snd.inner ℝ contDiffAt_const).mul (hn.inv h1)).smul
        (((hn.inv h1).smul hf.snd).prodMk contDiffAt_const))

/-- The derivative of a field in the contact planes along a map. -/
theorem inner_fderiv_of_contact {u V : ℂ → Phase} {y : ℂ} (hu : DifferentiableAt ℝ u y)
    (hV : DifferentiableAt ℝ V y) (h : ∀ᶠ z in 𝓝 y, V z ∈ contactSpace (u z)) (c : ℂ) :
    ⟪(u y).2, (fderiv ℝ V y c).1⟫ = -⟪(fderiv ℝ u y c).2, (V y).1⟫ ∧
      ⟪(u y).2, (fderiv ℝ V y c).2⟫ = -⟪(fderiv ℝ u y c).2, (V y).2⟫ := by
  have h1 : fderiv ℝ (fun z => ⟪(u z).2, (V z).1⟫) y c = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) (h.mono fun z hz => hz.1)]
    simp
  have h2 : fderiv ℝ (fun z => ⟪(u z).2, (V z).2⟫) y c = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) (h.mono fun z hz => hz.2)]
    simp
  rw [fderiv_inner_apply ℝ hu.snd hV.fst, fderiv.snd hu, fderiv.fst hV] at h1
  rw [fderiv_inner_apply ℝ hu.snd hV.snd, fderiv.snd hu, fderiv.snd hV] at h2
  exact ⟨eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2⟩

/-- The linearised equation for a field in the contact planes. -/
theorem inner_linearised_of_contact (hJ : IsCylindrical J) {u V : ℂ → Phase} {y : ℂ}
    (hu : DifferentiableAt ℝ u y) (hV : DifferentiableAt ℝ V y) (h0 : (u y).2 ≠ 0)
    (h : ∀ᶠ z in 𝓝 y, V z ∈ contactSpace (u z))
    (hol : fderiv ℝ u y 1 + J (u y) (fderiv ℝ u y Complex.I) = 0) {D : Phase}
    (hD : D = fderiv ℝ V y 1 + J (u y) (fderiv ℝ V y Complex.I) +
      fderiv ℝ J (u y) (V y) (fderiv ℝ u y Complex.I)) :
    ⟪(u y).2, D.1⟫ = liouvillePairing (V y) (fderiv ℝ u y 1) ∧
      ⟪(u y).2, D.2⟫ = -(‖(u y).2‖ * liouvillePairing (V y) (fderiv ℝ u y Complex.I)) := by
  have h1 := inner_linearised hJ h0 h.self_of_nhds hol (A' := fderiv ℝ V y 1)
    (Y' := fderiv ℝ V y Complex.I)
  have h2 := inner_fderiv_of_contact hu hV h 1
  have h3 := inner_fderiv_of_contact hu hV h Complex.I
  rw [← hD, h2.1, h2.2, h3.1, h3.2] at h1
  rw [h1.1, h1.2, liouvillePairing, liouvillePairing, real_inner_comm _ (V y).2,
    real_inner_comm _ (V y).2, real_inner_comm _ (V y).2, real_inner_comm _ (V y).2]
  constructor <;> ring

/-- The pairing with a contact vector only sees the part in the contact plane. -/
theorem liouvillePairing_eq {x V v w : Phase} (hV : V ∈ contactSpace x) {a b : ℝ}
    (h : v = w + (a • x.2, b • x.2)) : liouvillePairing V v = liouvillePairing V w := by
  have h1 := hV.1
  have h2 := hV.2
  rw [real_inner_comm] at h2
  simp only [h, liouvillePairing, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h1, h2]
  ring

/-- A covector that vanishes on the contact plane and on the values of the linearised equation is
zero, if the map is not tangent to the Reeb plane. -/
theorem eq_zero_of_contact (hJ : IsCylindrical J) {x Y : Phase} (hx : x.2 ≠ 0)
    (hY : Y ∉ reebPlane x) {θ : Phase →L[ℝ] ℝ} (h0 : ∀ v ∈ contactSpace x, θ v = 0)
    (h1 : ∀ V ∈ contactSpace x, ∃ D : Phase, θ D = 0 ∧
      ⟪x.2, D.1⟫ = liouvillePairing V (-J x Y) ∧ ⟪x.2, D.2⟫ = -(‖x.2‖ * liouvillePairing V Y)) :
    θ = 0 := by
  have hn := norm_ne_zero_iff.2 hx
  have hθ (v : Phase) : θ v * ‖x.2‖ ^ 2 = ⟪x.2, v.2⟫ * θ (0, x.2) + ⟪x.2, v.1⟫ * θ (x.2, 0) := by
    have h2 := h0 _ (contactPart_mem hx v)
    rw [contactPart, show ((‖x.2‖⁻¹ • x.2, 0) : Phase) = ‖x.2‖⁻¹ • (x.2, 0) by simp, map_sub,
      map_sub, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h2
    field_simp at h2
    linarith
  set h := contactPart x Y with hh
  have hc : h ∈ contactSpace x := contactPart_mem hx Y
  have hYh : Y = h + ((⟪x.2, Y.1⟫ * ‖x.2‖⁻¹ * ‖x.2‖⁻¹) • x.2, (⟪x.2, Y.2⟫ / ‖x.2‖ ^ 2) • x.2) := by
    ext <;> simp [hh, contactPart, mul_smul]
  have hne : h ≠ 0 := fun h2 => hY (mem_reebPlane.2 ⟨_, _, by simpa [h2] using hYh⟩)
  have hJY : J x Y = J x h + ((⟪x.2, Y.2⟫ / ‖x.2‖ ^ 2 * ‖x.2‖⁻¹) • x.2,
      (-(⟪x.2, Y.1⟫ * ‖x.2‖⁻¹)) • x.2) := by
    rw [apply_eq hJ hx Y]
    ext <;> simp [hh, mul_smul]
    ring
  have hpos := hJ.pairing_pos x hx h hc hne
  have hneg (V w : Phase) : liouvillePairing V (-w) = -liouvillePairing V w := by
    simp [liouvillePairing]
    ring
  have hself (w : Phase) : liouvillePairing w w = 0 := sub_self _
  have h2 : θ (x.2, 0) = 0 := by
    obtain ⟨D, hD, hD1, hD2⟩ := h1 h hc
    have h3 := hθ D
    rw [hD, hD1, hD2, hneg, liouvillePairing_eq hc hYh, liouvillePairing_eq hc hJY, hself, zero_mul,
      mul_zero, neg_zero, zero_mul, zero_add, eq_comm] at h3
    exact (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 hpos.ne')
  have h3 : θ (0, x.2) = 0 := by
    have hc' := hJ.mapsTo_contact x hx h hc
    obtain ⟨D, hD, -, hD2⟩ := h1 (J x h) hc'
    have h3 := hθ D
    rw [hD, h2, hD2, liouvillePairing_eq hc' hYh, zero_mul, mul_zero, add_zero, eq_comm] at h3
    refine (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 (mul_ne_zero hn ?_))
    rw [liouvillePairing, ← neg_sub, neg_ne_zero]
    exact hpos.ne'
  refine ContinuousLinearMap.ext fun v => ?_
  have h4 := hθ v
  rw [h2, h3, mul_zero, mul_zero, add_zero] at h4
  exact (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 hn)

/-- **The cokernel vanishes.**  A functional that annihilates the linearised equation of a
holomorphic map, and near the points of an open set all fields with values in the contact planes,
is zero, if the map is nowhere tangent to the Reeb plane on this set. -/
theorem eq_zero_of_annihilates_contact (hJ : IsCylindrical J) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) {u : ℂ → Phase} (hu : HolomorphicCurve.IsHolomorphicOn J u Ω)
    (hne : ∀ z ∈ Ω, (u z).2 ≠ 0) {l : FloerAnalysis.continuousTests Phase Ω →ₗ[ℝ] ℝ} {q : ℝ≥0}
    (hq : 2 ≤ q) {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → Phase) q volume).toReal)
    (hker : ∀ ξ : ℂ → Phase, ContDiff ℝ 1 ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ω →
      ∀ f : FloerAnalysis.continuousTests Phase Ω, (∀ z, (f : ℂ → Phase) z =
        fderiv ℝ ξ z 1 + J (u z) (fderiv ℝ ξ z Complex.I) +
          fderiv ℝ J (u z) (ξ z) (fderiv ℝ u z Complex.I)) → l f = 0)
    {U : Set ℂ} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    (hUc : ∀ z ∈ U, fderiv ℝ u z Complex.I ∉ reebPlane (u z))
    (hpert : ∀ z ∈ U, ∀ v ∈ contactSpace (u z), ∃ w : ℂ → Phase, ContinuousAt w z ∧ w z = v ∧
      ∀ W ∈ 𝓝 z, ∃ β : ℂ → ℝ, (∀ y, 0 ≤ β y) ∧ 0 < β z ∧ Continuous (fun y => β y • w y) ∧
        HasCompactSupport (fun y => β y • w y) ∧ tsupport (fun y => β y • w y) ⊆ W ∧
        ∀ f : FloerAnalysis.continuousTests Phase Ω, (f : ℂ → Phase) = (fun y => β y • w y) →
          l f = 0) :
    l = 0 := by
  have hJo : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_compl_singleton.preimage continuous_snd
  have ha : ContDiffOn ℝ 1 (fun z => J (u z)) Ω := (hJ.contDiffOn.comp hu.1 hne).of_le (by simp)
  have ha2 : ∀ z ∈ Ω, ∀ x, J (u z) (J (u z) x) = -x := fun z hz => hJ.apply_apply _ (hne z hz)
  have hu' : ContinuousOn (fun z => fderiv ℝ u z Complex.I) Ω :=
    (hu.1.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
  have hJ' : ContinuousOn (fun z => fderiv ℝ J (u z)) Ω :=
    (hJ.contDiffOn.continuousOn_fderiv_of_isOpen hJo (by simp)).comp hu.1.continuousOn hne
  have hB : ContinuousOn (fun z => (fderiv ℝ J (u z)).flip (fderiv ℝ u z Complex.I)) Ω :=
    ((ContinuousLinearMap.flipₗᵢ ℝ Phase Phase Phase).continuous.comp_continuousOn hJ').clm_apply
      hu'
  refine FloerAnalysis.eq_zero_on_continuousTests hΩ hΩc ha ha2 hB hq hC hl hker
    ⟨U, hU, hUne, hUΩ, fun z hz v => ?_⟩
  obtain ⟨⟨r, hr, hrΩ, η, hη, hrep⟩, -⟩ :=
    FloerAnalysis.exists_local_density hΩ ha ha2 hB hq hC hl hker (hUΩ hz)
  have hO : IsOpen (U ∩ ball z r) := hU.inter isOpen_ball
  -- the density vanishes on the contact planes
  have hcontact : ∀ y ∈ U ∩ ball z r, ∀ v ∈ contactSpace (u y), η y v = 0 := fun y hy v hv => by
    obtain ⟨w, hw, rfl, hb⟩ := hpert y hy.1 v hv
    exact FloerAnalysis.density_apply_eq_zero hrΩ hη hrep hy.2 hw hb
  -- and so it vanishes
  have hη0 : ∀ y ∈ U ∩ ball z r, η y = 0 := fun y hy => by
    have hyΩ := hUΩ hy.1
    refine eq_zero_of_contact hJ (hne y hyΩ) (hUc y hy.1) (hcontact y hy) fun V hV => ?_
    -- a field in the contact planes and its linearised equation
    set w : ℂ → Phase := fun ζ => contactPart (u ζ) V with hwdef
    have hw : ContDiffOn ℝ ∞ w Ω := fun ζ hζ => (contDiffAt_contactPart
      (hu.1.contDiffAt (hΩ.mem_nhds hζ)) (hne ζ hζ) V).contDiffWithinAt
    have hwc : ∀ ζ ∈ Ω, w ζ ∈ contactSpace (u ζ) := fun ζ hζ => contactPart_mem (hne ζ hζ) V
    have hwV : w y = V :=
      Prod.ext (by simp [hwdef, contactPart, hV.1, hV.2]) (by simp [hwdef, contactPart, hV.1, hV.2])
    have h1 := inner_linearised_of_contact hJ
      ((hu.1.contDiffAt (hΩ.mem_nhds hyΩ)).differentiableAt (by simp))
      ((hw.contDiffAt (hΩ.mem_nhds hyΩ)).differentiableAt (by simp)) (hne y hyΩ)
      (Filter.mem_of_superset (hΩ.mem_nhds hyΩ) hwc) (hu.2 y hyΩ) rfl
    rw [eq_neg_of_add_eq_zero_left (hu.2 y hyΩ)] at h1
    rw [← hwV]
    exact ⟨_, FloerAnalysis.density_apply_linearised hΩ ha.continuousOn hB hker hrΩ hη hrep
      (hw.of_le (by simp)) hO inter_subset_right (fun ζ hζ => ⟨hcontact ζ hζ _ (hwc ζ (hUΩ hζ.1)),
        hcontact ζ hζ _ (hJ.mapsTo_contact _ (hne ζ (hUΩ hζ.1)) _ (hwc ζ (hUΩ hζ.1)))⟩) hy, h1⟩
  refine ⟨fun _ => v, continuousAt_const, rfl, fun W hW => ?_⟩
  obtain ⟨β, hβs, hβc, hβ, hβr, hβz⟩ := exists_contDiff_tsupport_subset (n := 1)
    (inter_mem hW (hO.mem_nhds ⟨hz, mem_ball_self hr⟩))
  have hs : tsupport (fun y => β y • v) ⊆ tsupport β := tsupport_smul_subset_left _ _
  refine ⟨β, fun y => (hβr (mem_range_self y)).1, hβz ▸ one_pos, hβ.continuous.smul continuous_const,
    hβc.smul_right, hs.trans (hβs.trans inter_subset_left), fun f hf => ?_⟩
  rw [hrep f (hf ▸ hs.trans (hβs.trans (inter_subset_right.trans (inter_subset_right.trans
    ball_subset_closedBall))))]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  rw [hf]
  by_cases hy : y ∈ tsupport β
  · simp [hη0 y (hβs hy).2]
  · simp [image_eq_zero_of_notMem_tsupport hy]

end KnotContact
