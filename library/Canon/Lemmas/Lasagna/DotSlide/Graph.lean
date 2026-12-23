/-
Balls which meet a surface in a flat disc.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Lasagna.DotSlide.ChartExists

/-!
# Flattening a surface near a disc

Let a positive embedding of a neighbourhood of the closed unit ball of `ℝ⁴` carry exactly the flat
disc to points of a surface, all off its boundary.  The values off the closed ball are arbitrary,
but near the disc the surface is the graph of a function over the plane that vanishes on the disc.
Shearing by this function gives a map with the same values on the closed ball that carries, on a
larger open ball, exactly the plane to the surface.

## Main results

* `Lasagna.DotSlide.exists_flattened`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric

noncomputable section

namespace Lasagna.DotSlide

/-- The point of the plane under a point is in the plane. -/
theorem planeFoot_mem (x : Space) : planeFoot x ∈ flatPlane := by
  simp [mem_flatPlane, planeFoot]

/-- A point of the plane is its own foot. -/
theorem planeFoot_eq_self {x : Space} (hx : x ∈ flatPlane) : planeFoot x = x := by
  ext i
  fin_cases i <;> simp [planeFoot, hx.1, hx.2]

/-- The foot of a sum. -/
theorem planeFoot_add (x y : Space) : planeFoot (x + y) = planeFoot x + planeFoot y := by
  ext i
  fin_cases i <;> simp [planeFoot]

/-- The foot does not increase the norm. -/
theorem norm_planeFoot_le (x : Space) : ‖planeFoot x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp [Fin.sum_univ_four, planeFoot]
  nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]

/-- The projection to the plane. -/
def planeProj : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := planeFoot
      map_add' := planeFoot_add
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [planeFoot] }

theorem planeProj_apply (x : Space) : planeProj x = planeFoot x := rfl

/-- A member of the flat disc is a point of the plane in the closed ball. -/
theorem mem_flatDisc_iff {x : Space} :
    x ∈ Lasagna.flatDisc ↔ x ∈ closedBall (0 : Space) 1 ∧ x ∈ flatPlane := by
  simp [Lasagna.flatDisc, mem_flatPlane]

variable {S : SurfaceInSpace} {O U : Set Space} {φ : Space → Space}

/-- Near a point of the disc the surface is a graph over the plane. -/
private theorem exists_localGraph (hO : IsOpen O) (hOb : ∀ y ∈ O, y ∉ S.boundary) (hU : IsOpen U)
    (hUb : closedBall (0 : Space) 1 ⊆ U) (hsm : ContDiffOn ℝ ∞ φ U)
    (hder : ∀ x ∈ U, Bijective (fderiv ℝ φ x)) (hφO : φ '' closedBall 0 1 ⊆ O)
    (hmem : ∀ x ∈ closedBall (0 : Space) 1, φ x ∈ S.carrier ↔ x ∈ flatPlane)
    {x : Space} (hx : x ∈ closedBall (0 : Space) 1) (hxP : x ∈ flatPlane) :
    ∃ (r₁ r₂ : ℝ) (g : Space → Space), 0 < r₁ ∧ 0 < r₂ ∧ ContDiffOn ℝ ∞ g (ball x r₂) ∧
      (∀ z ∈ ball x r₂, planeFoot (g z) = 0) ∧ g x = 0 ∧
      ∀ y, planeFoot y ∈ ball x r₂ → ‖y - planeFoot y‖ < r₁ →
        y ∈ U ∧ (φ y ∈ S.carrier ↔ y - planeFoot y = g (planeFoot y)) := by
  classical
  have hyO := hφO (mem_image_of_mem φ hx)
  obtain ⟨Ψ, V, hΨ, h0V, hΨ0, -⟩ :=
    exists_sheetChart S hO ((hmem x hx).2 hxP) hyO (hOb _ hyO)
  obtain ⟨hVo, hinv⟩ :=
    Manifold.contDiffOn_invFunOn_of_bijective_fderiv hΨ.isOpen hΨ.contDiffOn hΨ.injOn
      hΨ.bijective_fderiv
  set N : Set Space := U ∩ φ ⁻¹' (Ψ '' V)
  have hN : IsOpen N := hsm.continuousOn.isOpen_inter_preimage hU hVo
  set H : Space → Space := fun y => invFunOn Ψ V (φ y)
  have hxN : x ∈ N := ⟨hUb hx, 0, h0V, hΨ0⟩
  have hH : ContDiffOn ℝ ∞ H N := hinv.comp (hsm.mono inter_subset_left) fun y hy => hy.2
  have hΨH : ∀ y ∈ N, Ψ (H y) = φ y := fun y hy => invFunOn_eq hy.2
  have hHV : ∀ y ∈ N, H y ∈ V := fun y hy => invFunOn_mem hy.2
  have hiff : ∀ y ∈ N, φ y ∈ S.carrier ↔ H y ∈ flatPlane := fun y hy => by
    rw [← hΨH y hy, hΨ.mem_iff _ (hHV y hy)]
  have hHd : ∀ y ∈ N, DifferentiableAt ℝ H y := fun y hy =>
    (hH.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
  have hinjH : Function.Injective (fderiv ℝ H x) := by
    intro v w h
    refine (hder x (hUb hx)).1 ?_
    have e : fderiv ℝ φ x = (fderiv ℝ Ψ (H x)).comp (fderiv ℝ H x) := by
      rw [← fderiv_comp x (hΨ.differentiableAt (hHV x hxN)) (hHd x hxN)]
      refine EventuallyEq.fderiv_eq ?_
      filter_upwards [hN.mem_nhds hxN] with y hy using (hΨH y hy).symm
    rw [e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]
  -- the differential keeps the plane
  have hHP : ∀ a ∈ flatPlane, fderiv ℝ H x a ∈ flatPlane := by
    intro a ha
    have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, t • x ∈ N ∧ fderiv ℝ H (t • x) a ∈ flatPlane := by
      have hc : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
        have h : Continuous fun t : ℝ => t • x := by fun_prop
        simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
      filter_upwards [hc.eventually (hN.eventually_mem hxN), self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one' ℝ))] with t htN ht1 ht0
      have hlt : ‖t • x‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
        have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
        have h2 : t < 1 := ht1
        exact (mul_le_of_le_one_right (show (0 : ℝ) < t from ht0).le h1).trans_lt h2
      refine ⟨htN, fderiv_mem_of_mapsTo (hHd _ htN) (flatPlane.smul_mem t hxP) ?_ ha⟩
      filter_upwards [hN.mem_nhds htN, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)]
        with y hyN hy hyP
      exact (hiff y hyN).1 ((hmem y (ball_subset_closedBall hy)).2 hyP)
    have hc : Tendsto (fun t : ℝ => fderiv ℝ H (t • x) a) (𝓝[<] 1) (𝓝 (fderiv ℝ H x a)) := by
      have h1 : ContinuousAt (fun y => fderiv ℝ H y a) x :=
        ((hH.continuousOn_fderiv_of_isOpen hN (by simp)).clm_apply continuousOn_const).continuousAt
          (hN.mem_nhds hxN)
      have h2 : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
        have h : Continuous fun t : ℝ => t • x := by fun_prop
        simpa using (h.tendsto 1).mono_left nhdsWithin_le_nhds
      exact h1.tendsto.comp h2
    exact (Submodule.closed_of_finiteDimensional flatPlane).mem_of_tendsto hc
      (hev.mono fun t ht => ht.2)
  -- the coordinates
  set K : Space → Space := fun y => planeFoot y + (H y - planeFoot (H y))
  have hK : ContDiffOn ℝ ∞ K N :=
    planeProj.contDiff.contDiffOn.add (hH.sub (planeProj.contDiff.comp_contDiffOn hH))
  have hKd : HasFDerivAt K (planeProj + (fderiv ℝ H x - planeProj.comp (fderiv ℝ H x))) x :=
    planeProj.hasFDerivAt.add ((hHd x hxN).hasFDerivAt.sub
      (planeProj.hasFDerivAt.comp x (hHd x hxN).hasFDerivAt))
  have hKinj : Function.Injective
      (planeProj + (fderiv ℝ H x - planeProj.comp (fderiv ℝ H x))) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hi : ∀ i : Fin 4, planeFoot v i + (fderiv ℝ H x v i - planeFoot (fderiv ℝ H x v) i) = 0 :=
      fun i => by
      have := congrArg (fun z : Space => z i) hv
      simpa [planeProj_apply] using this
    have h0 : v 0 = 0 := by simpa [planeFoot] using hi 0
    have h1 : v 1 = 0 := by simpa [planeFoot] using hi 1
    have hP : fderiv ℝ H x v ∈ flatPlane :=
      ⟨by simpa [planeFoot] using hi 2, by simpa [planeFoot] using hi 3⟩
    obtain ⟨a, ha, he⟩ := exists_preimage_mem (L := (fderiv ℝ H x : Space →ₗ[ℝ] Space)) hinjH hHP hP
    obtain rfl : a = v := hinjH he
    ext i
    fin_cases i <;> simp [h0, h1, ha.1, ha.2]
  obtain ⟨Γ, hxΓ, hΓN, hΓK, -, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hN hxN hK
    (A := (LinearEquiv.ofBijective _ ⟨hKinj, LinearMap.injective_iff_surjective.1 hKinj⟩
      ).toContinuousLinearEquiv) (hKd.congr_fderiv (ContinuousLinearMap.ext fun v => rfl))
  have hKfoot : ∀ y, planeFoot (K y) = planeFoot y := fun y => by
    ext i
    fin_cases i <;> simp [K, planeFoot]
  have hKmem : ∀ y, K y ∈ flatPlane ↔ H y ∈ flatPlane := fun y => by
    simp [mem_flatPlane, K, planeFoot]
  have hxx : planeFoot x = x := planeFoot_eq_self hxP
  have hKx : K x = x := by
    have h := (hiff x hxN).1 ((hmem x hx).2 hxP)
    simp [K, hxx, planeFoot_eq_self h]
  -- the boxes
  obtain ⟨r, hr, hrΓ⟩ := Metric.nhds_basis_ball.mem_iff.1 (Γ.open_source.mem_nhds hxΓ)
  have hxt : x ∈ Γ.target := by
    have h := Γ.map_source hxΓ
    rwa [hΓK, hKx] at h
  set sec : Space → Space := fun z => Γ.symm z - z
  have hsec0 : Γ.symm x = x := by
    conv_lhs => rw [← hKx, ← hΓK]
    exact Γ.left_inv hxΓ
  have hev : ∀ᶠ z in 𝓝 x, planeFoot z ∈ Γ.target ∧ ‖sec (planeFoot z)‖ < r / 2 := by
    have hc : ContinuousAt planeFoot x := planeProj.continuous.continuousAt
    have hs : ContinuousAt (fun z => ‖sec z‖) x :=
      ((Γ.continuousAt_symm hxt).sub continuousAt_id).norm
    have h1 : ∀ᶠ z in 𝓝 (planeFoot x), z ∈ Γ.target ∧ ‖sec z‖ < r / 2 := by
      rw [hxx]
      exact (Γ.open_target.eventually_mem hxt).and
        (hs.eventually_lt continuousAt_const (by simp [sec, hsec0, hr]))
    exact hc.eventually h1
  obtain ⟨r', hr', hball⟩ := Metric.nhds_basis_ball.mem_iff.1 hev
  refine ⟨r / 2, min r' (r / 2), fun z => sec (planeFoot z), half_pos hr,
    lt_min hr' (half_pos hr), ?_, fun z hz => ?_, by simp [hxx, sec, hsec0], fun y hy hy' => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ sec Γ.target := hΓs.sub contDiffOn_id
    exact h1.comp planeProj.contDiff.contDiffOn fun z hz =>
      (hball (ball_subset_ball (min_le_left _ _) hz)).1
  · have hz' := (hball (ball_subset_ball (min_le_left _ _) hz)).1
    have e := hKfoot (Γ.symm (planeFoot z))
    rw [← hΓK, Γ.right_inv hz', planeFoot_eq_self (planeFoot_mem z)] at e
    show planeProj (Γ.symm (planeFoot z) - planeFoot z) = 0
    rw [map_sub, planeProj_apply, planeProj_apply, ← e, planeFoot_eq_self (planeFoot_mem z),
      sub_self]
  · have hsrc : ∀ v : Space, ‖v - planeFoot y‖ < r / 2 → v ∈ Γ.source := fun v hv => hrΓ (by
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖planeFoot y - x‖ < r / 2 := by
        rw [← dist_eq_norm]
        exact lt_of_lt_of_le hy (min_le_right _ _)
      calc ‖v - x‖ = ‖(v - planeFoot y) + (planeFoot y - x)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖v - planeFoot y‖ + ‖planeFoot y - x‖ := norm_add_le _ _
        _ < r := by linarith)
    have hyΓ := hsrc y hy'
    obtain ⟨hft, hfs⟩ := hball (ball_subset_ball (min_le_left _ _) hy)
    rw [planeFoot_eq_self (planeFoot_mem y)] at hft hfs
    refine ⟨(hΓN hyΓ).1, ?_⟩
    rw [hiff y (hΓN hyΓ), ← hKmem]
    show _ ↔ y - planeFoot y = Γ.symm (planeFoot (planeFoot y)) - planeFoot (planeFoot y)
    rw [planeFoot_eq_self (planeFoot_mem y)]
    rw [sub_left_inj]
    constructor
    · intro h
      have e : Γ y = planeFoot y := by rw [hΓK, ← planeFoot_eq_self h, hKfoot]
      rw [← e, Γ.left_inv hyΓ]
    · intro h
      rw [h, ← hΓK, Γ.right_inv hft]
      exact planeFoot_mem y

/-- **The flattened ball.**  A map with the same values on the closed unit ball which on a larger
open ball carries exactly the points of the plane to the surface. -/
theorem exists_flattened (hO : IsOpen O) (hOb : ∀ y ∈ O, y ∉ S.boundary) (hU : IsOpen U)
    (hUb : closedBall (0 : Space) 1 ⊆ U) (hsm : ContDiffOn ℝ ∞ φ U) (hinj : InjOn φ U)
    (hdet : ∀ x ∈ U, 0 < (fderiv ℝ φ x).det) (hφO : φ '' closedBall 0 1 ⊆ O)
    (hmem : ∀ x ∈ closedBall (0 : Space) 1, φ x ∈ S.carrier ↔ x ∈ flatPlane) :
    ∃ (Φ : Space → Space) (ρ : ℝ), 1 < ρ ∧ EqOn Φ φ (closedBall 0 1) ∧
      ContDiffOn ℝ ∞ Φ (ball 0 ρ) ∧ InjOn Φ (ball 0 ρ) ∧
      (∀ x ∈ ball (0 : Space) ρ, Bijective (fderiv ℝ Φ x)) ∧
      (∀ x ∈ ball (0 : Space) ρ, 0 < (fderiv ℝ Φ x).det) ∧ MapsTo Φ (ball 0 ρ) O ∧
      ∀ x ∈ ball (0 : Space) ρ, Φ x ∈ S.carrier ↔ x ∈ flatPlane := by
  classical
  have hder : ∀ x ∈ U, Bijective (fderiv ℝ φ x) := fun x hx => by
    have hi : Function.Injective (fderiv ℝ φ x) :=
      (LinearMap.equivOfDetNeZero (fderiv ℝ φ x : Space →ₗ[ℝ] Space) (hdet x hx).ne').injective
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  let D : Set Space := {x | x ∈ closedBall (0 : Space) 1 ∧ x ∈ flatPlane}
  have hDc : IsCompact D :=
    (isCompact_closedBall 0 1).inter_right (Submodule.closed_of_finiteDimensional flatPlane)
  choose r₁ r₂ g hr₁ hr₂ hg hgfoot hgx hgiff using fun x : D =>
    exists_localGraph hO hOb hU hUb hsm hder hφO hmem x.2.1 x.2.2
  obtain ⟨t, ht⟩ := hDc.elim_finite_subcover (fun x : D => ball (x : Space) (r₂ x))
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr₂ ⟨x, hx⟩)⟩
  obtain ⟨δ, hδ, hδt⟩ : ∃ δ > 0, ∀ x ∈ t, δ ≤ r₁ x := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := t.exists_min_image r₁ hne
      exact ⟨r₁ x₀, hr₁ x₀, hmin⟩
  let Good : D → Set Space := fun x =>
    {z | z ∈ ball (x : Space) (r₂ x) ∧ ‖g x z‖ < δ}
  have hGood : ∀ x, IsOpen (Good x) := fun x =>
    (hg x).continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
  set V : Set Space := ⋃ x ∈ t, planeFoot ⁻¹' Good x
  have hV : IsOpen V :=
    isOpen_biUnion fun x _ => (hGood x).preimage planeProj.continuous
  have hVGood : ∀ y, planeFoot y ∈ V → ∃ x ∈ t, planeFoot y ∈ Good x := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
    rw [mem_preimage, planeFoot_eq_self (planeFoot_mem y)] at hyx
    exact ⟨x, hx, hyx⟩
  have hzero : ∀ x : D, ∀ z ∈ D, z ∈ ball (x : Space) (r₂ x) → g x z = 0 := fun x z hz hzx => by
    have hf := planeFoot_eq_self hz.2
    have h := ((hgiff x z (by rwa [hf]) (by simp [hf, hr₁])).2).1 ((hmem z hz.1).2 hz.2)
    rw [hf, sub_self] at h
    exact h.symm
  have hDV : D ⊆ V := fun z hz => by
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht hz)
    refine mem_biUnion hxt ?_
    show planeFoot z ∈ Good x
    rw [planeFoot_eq_self hz.2]
    exact ⟨hzx, by rw [hzero x z hz hzx, norm_zero]; exact hδ⟩
  -- the glued function
  have huniq : ∀ x ∈ t, ∀ x' ∈ t, ∀ z ∈ Good x, planeFoot z = z → z ∈ Good x' → g x z = g x' z := by
    intro x hx x' hx' z hz hzz hz'
    have hf : planeFoot (z + g x z) = z := by
      rw [planeFoot_add, hgfoot x z hz.1, add_zero, hzz]
    have h1 := hgiff x (z + g x z) (by rw [hf]; exact hz.1) (by
      rw [hf, add_sub_cancel_left]
      exact lt_of_lt_of_le hz.2 (hδt x hx))
    have h2 := hgiff x' (z + g x z) (by rw [hf]; exact hz'.1) (by
      rw [hf, add_sub_cancel_left]
      exact lt_of_lt_of_le hz.2 (hδt x' hx'))
    rw [hf, add_sub_cancel_left] at h1 h2
    exact h2.2.1 (h1.2.2 rfl)
  let G : Space → Space := fun z =>
    if h : ∃ x ∈ t, planeFoot z ∈ Good x then g h.choose (planeFoot z) else 0
  have hG : ∀ x ∈ t, ∀ z, planeFoot z ∈ Good x → G z = g x (planeFoot z) := fun x hx z hz => by
    have h : ∃ x' ∈ t, planeFoot z ∈ Good x' := ⟨x, hx, hz⟩
    simp only [G, dif_pos h]
    exact huniq _ h.choose_spec.1 x hx _ h.choose_spec.2 (planeFoot_eq_self (planeFoot_mem z)) hz
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCV, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hDc hV hDV
  obtain ⟨V₁, hV₁, hDV₁, hV₁χ⟩ : ∃ V₁, IsOpen V₁ ∧ D ⊆ V₁ ∧ ∀ z ∈ V₁, χ z = 1 := by
    obtain ⟨V₁, hV₁, hD₁, h⟩ := mem_nhdsSet_iff_exists.1 hχ1
    exact ⟨V₁, hV₁, hD₁, fun z hz => h hz⟩
  let τ : Space → Space := fun y => y + χ (planeFoot y) • G y
  have hGsm : ∀ y ∈ planeFoot ⁻¹' V, ContDiffAt ℝ ∞ G y := fun y hy => by
    obtain ⟨x, hx, hyx'⟩ := hVGood y (mem_preimage.1 hy)
    refine (ContDiffAt.comp y (g := g x) ((hg x).contDiffAt (isOpen_ball.mem_nhds hyx'.1))
      planeProj.contDiff.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [((hGood x).preimage planeProj.continuous).mem_nhds hyx'] with z hz
      using hG x hx z hz
  have hτ : ContDiff ℝ ∞ τ := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : planeFoot y ∈ V
    · exact contDiffAt_id.add
        ((hχ.contDiffAt.comp y planeProj.contDiff.contDiffAt).smul (hGsm y hy))
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(hC.isClosed.isOpen_compl.preimage planeProj.continuous).mem_nhds
        fun h => hy (hCV h)] with z hz
      simp [τ, hχ0 _ (show planeFoot z ∉ C from hz)]
  have hGfoot : ∀ y, planeFoot (G y) = 0 := fun y => by
    simp only [G]
    split_ifs with h
    · exact hgfoot _ _ h.choose_spec.2.1
    · ext i; fin_cases i <;> simp [planeFoot]
  have hτfoot : ∀ y, planeFoot (τ y) = planeFoot y := fun y => by
    simp only [τ]
    rw [planeFoot_add, ← planeProj_apply (χ (planeFoot y) • G y), map_smul, planeProj_apply,
      hGfoot, smul_zero, add_zero]
  have hGf : ∀ y, G y = G (planeFoot y) := fun y => by
    simp only [G, planeFoot_eq_self (planeFoot_mem y)]
  have hτinj : Function.Injective τ := fun a b h => by
    have e : planeFoot a = planeFoot b := by rw [← hτfoot a, ← hτfoot b, h]
    simp only [τ] at h
    rw [hGf a, hGf b, e] at h
    exact add_right_cancel h
  have hτd : ∀ y, Bijective (fderiv ℝ τ y) := fun y => by
    have hinj' : Function.Injective (fderiv ℝ τ y) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hd : HasFDerivAt τ (fderiv ℝ τ y) y := (hτ.differentiable (by simp) y).hasFDerivAt
      have hf : planeFoot (fderiv ℝ τ y v) = planeFoot v := by
        have h1 := planeProj.hasFDerivAt.comp y hd
        have h2 : (planeProj ∘ τ) = planeProj := funext hτfoot
        rw [h2] at h1
        exact congrArg (fun L : Space →L[ℝ] Space => L v) (h1.unique planeProj.hasFDerivAt)
      rw [hv] at hf
      have hv0 : planeFoot v = 0 := by
        rw [← hf]
        exact (map_zero planeProj : planeProj 0 = 0)
      -- along a vector over a fixed foot the map is a translation
      have hline : ∀ s : ℝ, τ (y + s • v) = τ y + s • v := fun s => by
        have e : planeFoot (y + s • v) = planeFoot y := by
          rw [planeFoot_add, ← planeProj_apply (s • v), map_smul, planeProj_apply, hv0, smul_zero,
            add_zero]
        simp only [τ]
        rw [hGf (y + s • v), hGf y, e]
        abel
      have h1 : HasDerivAt (fun s : ℝ => τ (y + s • v)) (fderiv ℝ τ y v) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y) (by simp)
      have h2 : HasDerivAt (fun s : ℝ => τ (y + s • v)) v 0 := by
        simp only [hline]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (τ y)
      rw [hv] at h1
      exact h2.unique h1
    exact ⟨hinj', LinearMap.injective_iff_surjective.1 hinj'⟩
  have hτB : ∀ y ∈ closedBall (0 : Space) 1, τ y = y := fun y hy => by
    have hfD : planeFoot y ∈ D := ⟨mem_closedBall_zero_iff.2 ((norm_planeFoot_le y).trans
      (mem_closedBall_zero_iff.1 hy)), planeFoot_mem y⟩
    obtain ⟨x, hx, hyx'⟩ := hVGood y (hDV hfD)
    simp [τ, hG x hx y hyx', hzero x _ hfD hyx'.1]
  -- the domain
  have hcl : IsClosed S.carrier := by
    obtain ⟨X, _, _, _, _, _, oX, j, ν, hj, -, -, -, -, -, hc, -, -, -⟩ :=
      S.exists_parametrization'
    exact hc ▸ (isCompact_range hj.continuous).isClosed
  set U' : Set Space := U ∩ φ ⁻¹' O
  have hU' : IsOpen U' := hsm.continuousOn.isOpen_inter_preimage hU hO
  set W : Set Space := (τ ⁻¹' U' ∩ planeFoot ⁻¹' (V ∩ V₁)) ∩
    ({y | ‖τ y - planeFoot y‖ < δ} ∪ τ ⁻¹' (U ∩ φ ⁻¹' S.carrierᶜ))
  have hW : IsOpen W := ((hU'.preimage hτ.continuous).inter
      ((hV.inter hV₁).preimage planeProj.continuous)).inter
    ((isOpen_lt (hτ.continuous.sub planeProj.continuous).norm continuous_const).union
      ((hsm.continuousOn.isOpen_inter_preimage hU hcl.isOpen_compl).preimage hτ.continuous))
  have hBW : closedBall (0 : Space) 1 ⊆ W := fun y hy => by
    have hfD : planeFoot y ∈ D := ⟨mem_closedBall_zero_iff.2 ((norm_planeFoot_le y).trans
      (mem_closedBall_zero_iff.1 hy)), planeFoot_mem y⟩
    refine ⟨⟨?_, hDV hfD, hDV₁ hfD⟩, ?_⟩
    · show τ y ∈ U'
      rw [hτB y hy]
      exact ⟨hUb hy, hφO (mem_image_of_mem φ hy)⟩
    · by_cases hyP : y ∈ flatPlane
      · exact Or.inl (by simp [hτB y hy, planeFoot_eq_self hyP, hδ])
      · refine Or.inr ?_
        show τ y ∈ U ∩ φ ⁻¹' S.carrierᶜ
        rw [hτB y hy]
        exact ⟨hUb hy, fun h => hyP ((hmem y hy).1 h)⟩
  obtain ⟨ε, hε, hεW⟩ := (isCompact_closedBall (0 : Space) 1).exists_thickening_subset_open hW hBW
  rw [thickening_closedBall hε zero_le_one] at hεW
  have hτΦ : ∀ y ∈ W, τ y ∈ U := fun y hy => hy.1.1.1
  have hΦd : ∀ y ∈ W, fderiv ℝ (φ ∘ τ) y = (fderiv ℝ φ (τ y)).comp (fderiv ℝ τ y) := fun y hy =>
    fderiv_comp y ((hsm.contDiffAt (hU.mem_nhds (hτΦ y hy))).differentiableAt (by simp))
      (hτ.differentiable (by simp) y)
  have hΦb : ∀ y ∈ W, Bijective (fderiv ℝ (φ ∘ τ) y) := fun y hy => by
    rw [hΦd y hy]
    exact (hder _ (hτΦ y hy)).comp (hτd y)
  refine ⟨φ ∘ τ, ε + 1, lt_add_of_pos_left _ hε, fun y hy => congrArg φ (hτB y hy),
    hsm.comp hτ.contDiffOn fun y hy => hτΦ y (hεW hy),
    hinj.comp (hτinj.injOn) fun y hy => hτΦ y (hεW hy),
    fun y hy => hΦb y (hεW hy), fun y hy => ?_, fun y hy => (hεW hy).1.1.2, fun y hy => ?_⟩
  · have hne : ∀ z ∈ ball (0 : Space) (ε + 1), (fderiv ℝ (φ ∘ τ) z).det ≠ 0 := fun z hz h0 =>
      (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (fderiv ℝ (φ ∘ τ) z : Space →ₗ[ℝ] Space)
        (hΦb z (hεW hz)))).ne_zero h0
    have h0mem : (0 : Space) ∈ ball (0 : Space) (ε + 1) := mem_ball_self (add_pos hε zero_lt_one)
    have hpos : 0 < (fderiv ℝ (φ ∘ τ) 0).det := by
      have e : φ ∘ τ =ᶠ[𝓝 (0 : Space)] φ := by
        filter_upwards [closedBall_mem_nhds (0 : Space) one_pos] with z hz
        exact congrArg φ (hτB z hz)
      rw [e.fderiv_eq]
      exact hdet 0 (hUb (mem_closedBall_self zero_le_one))
    have hc : ContinuousOn (fun z => (fderiv ℝ (φ ∘ τ) z).det) (ball (0 : Space) (ε + 1)) :=
      ContinuousLinearMap.continuous_det.comp_continuousOn
        ((hsm.comp hτ.contDiffOn fun z hz => hτΦ z (hεW hz)).continuousOn_fderiv_of_isOpen
          isOpen_ball (by simp))
    by_contra hle
    obtain ⟨z, hz, hz0⟩ := (convex_ball (0 : Space) (ε + 1)).isPreconnected.intermediate_value
      hy h0mem hc ⟨not_lt.1 hle, hpos.le⟩
    exact hne z hz hz0
  · obtain ⟨⟨-, hyV, hyV₁⟩, hor⟩ := hεW hy
    obtain ⟨x, hx, hyx'⟩ := hVGood y hyV
    have hχy : χ (planeFoot y) = 1 := hV₁χ _ hyV₁
    have hτy : τ y - planeFoot y = (y - planeFoot y) + g x (planeFoot y) := by
      simp only [τ, hχy, one_smul, hG x hx y hyx']
      abel
    show φ (τ y) ∈ S.carrier ↔ _
    constructor
    · intro hS
      rcases hor with h | h
      · have h1 := ((hgiff x (τ y) (by rw [hτfoot]; exact hyx'.1)
          (by rw [hτfoot]; exact lt_of_lt_of_le h (hδt x hx))).2).1 hS
        rw [hτfoot, hτy, add_eq_right, sub_eq_zero] at h1
        rw [h1]
        exact planeFoot_mem y
      · exact absurd hS h.2
    · intro hyP
      have h0 : y - planeFoot y = 0 := by rw [planeFoot_eq_self hyP, sub_self]
      rw [h0, zero_add] at hτy
      refine ((hgiff x (τ y) (by rw [hτfoot]; exact hyx'.1) ?_).2).2 (by rw [hτfoot, hτy])
      rw [hτfoot, hτy]
      exact lt_of_lt_of_le hyx'.2 (hδt x hx)

end Lasagna.DotSlide

end
