/-
The band swept out by a circle under a flow that never brings it back.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.TranslateField

/-!
# Bands swept out by flows

Let a circle have a height function, let the field increase it and vanish off the union of the
circle and two disjoint open sets, one holding the points near the circle of positive height and
one those of negative height.  Then no orbit returns to the circle, so the circle and the time are
coordinates of a band of any width.  A compact set along whose orbits some function increases,
and which backward orbits can only leave through the circle, lies in these coordinates.

## Main results

* `FloerTheory.AbsoluteGrading.hasDerivAt_comp_orbit`: a function along an orbit.
* `FloerTheory.AbsoluteGrading.mem_sweep_of_increasing`: compact sets reached by the flow.
* `FloerTheory.AbsoluteGrading.exists_flowBand`: the flow and the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter FloerAnalysis HeegaardFloer
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {V : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x}
  {Θ : ℝ → S → S}

/-- The derivative of a function along an orbit is its rate along the field. -/
theorem hasDerivAt_comp_orbit {O : Set S} (hO : IsOpen O) {f : S → ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ f O) {γ : ℝ → S} (hγ : IsMIntegralCurve γ V) {t : ℝ}
    (ht : γ t ∈ O) : HasDerivAt (fun s => f (γ s)) (rate f (γ t) (V (γ t))) t := by
  have h1 := ((hf.contMDiffAt (hO.mem_nhds ht)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
    (hγ t)
  let D : ℝ →L[ℝ] ℝ :=
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) f (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t)))
  have h2 : HasFDerivAt (fun s => f (γ s)) D t := hasMFDerivAt_iff_hasFDerivAt.1 h1
  refine h2.hasDerivAt.congr_deriv ?_
  show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) f (γ t)) ((1 : ℝ) • V (γ t)) = _
  rw [one_smul]
  rfl

variable [RiemannSurface S]

/-- **A set reached by the flow from the circle.**  Along the orbits in a compact set some
function increases, and a backward orbit cannot leave it but at the circle. -/
theorem mem_sweep_of_increasing {Z K O : Set S} {y : S → ℝ}
    (hΘ : ∀ x, IsMIntegralCurve (fun t => Θ t x) V) (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hV : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ)).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, ℂ) S)))
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hy : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ y O)
    (hpos : ∀ x ∈ K, 0 < rate y x (V x))
    (hin : ∀ x ∈ K, x ∉ Z → ∀ᶠ τ in 𝓝[>] (0 : ℝ), Θ (-τ) x ∈ K) {p : S} (hp : p ∈ K) :
    ∃ t, ∃ x ∈ Z, Θ t x = p := by
  have := SmoothEmbedding.isManifold_real S
  by_contra hno
  push Not at hno
  have hoff : ∀ σ, Θ (-σ) p ∉ Z := fun σ h => hno σ _ h (by rw [← hΘadd]; simp [hΘ0])
  have hcont : Continuous fun σ => Θ (-σ) p := (hΘ p).continuous.comp continuous_neg
  have hall : ∀ T : ℝ, 0 ≤ T → ∀ σ ∈ Icc 0 T, Θ (-σ) p ∈ K := fun T hT => by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := (fun σ => Θ (-σ) p) ⁻¹' K)
      ((hK.isClosed.preimage hcont).inter isClosed_Icc) (by simpa [hΘ0] using hp) ?_
    rintro σ ⟨hσ, -⟩
    have h := hin _ hσ (hoff σ)
    have hsub : Tendsto (fun r => r - σ) (𝓝[>] σ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(show Tendsto (fun r => r - σ) (𝓝 σ) (𝓝 0) by
          simpa using (continuous_sub_right σ).tendsto σ).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun r hr => sub_pos.2 (mem_Ioi.1 hr)⟩
    filter_upwards [hsub.eventually h] with r hr
    show Θ (-r) p ∈ K
    rwa [← hΘadd, show -(r - σ) + -σ = -r by ring] at hr
  -- the rate is bounded below
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ x ∈ K, c ≤ rate y x (V x) := by
    have hcont : ContinuousOn (fun x => rate y x (V x)) O := by
      have h1 := ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous.comp_continuousOn
        (hy.continuousOn_tangentMapWithin (by simp) hO.uniqueMDiffOn)).comp
          hV.continuous.continuousOn (fun x hx => hx) |>.snd
      refine h1.congr fun x hx => ?_
      simp only [comp_apply, rate, tangentMapWithin, mfderivWithin_of_isOpen hO hx]
      rfl
    obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn ⟨p, hp⟩ (hcont.mono hKO)
    exact ⟨_, hpos x hx, fun z hz => hmin hz⟩
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hy.continuousOn.mono hKO)
  set T : ℝ := (2 * B + 1) / c
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p hp)
  have hT : 0 < T := by positivity
  obtain ⟨σ, hσ, hval⟩ := exists_hasDerivAt_eq_slope (fun σ => y (Θ σ p))
    (fun σ => rate y (Θ σ p) (V (Θ σ p))) (neg_neg_iff_pos.2 hT) (fun σ hσ =>
      (hasDerivAt_comp_orbit hO hy (hΘ p) (hKO (by
        simpa using hall T hT.le (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩))).continuousAt
          |>.continuousWithinAt)
    fun σ hσ => hasDerivAt_comp_orbit hO hy (hΘ p) (hKO (by
      simpa using hall T hT.le (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩))
  have hmem : Θ σ p ∈ K := by
    simpa using hall T hT.le (-σ) ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have h1 := (hcK _ hmem).trans_eq hval
  rw [le_div_iff₀ (by linarith), hΘ0] at h1
  have h2 := abs_le.1 (hB p hp)
  have h3 := abs_le.1 (hB _ (hall T hT.le T ⟨hT.le, le_rfl⟩))
  have h4 : c * T = 2 * B + 1 := mul_div_cancel₀ _ hc.ne'
  simp only [sub_neg_eq_add, zero_add] at h1
  linarith

/-- **The band swept out by a circle.** -/
theorem exists_flowBand [CompactSpace S] {γ : ℝ → S} {O Np Nm L : Set S} {h : S → ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ) (hγp : Periodic γ (2 * π))
    (hγi : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * π))
    (hγd : ∀ s, curveVelocity γ s ≠ 0) (hO : IsOpen O) (hγO : range γ ⊆ O)
    (hh : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h O) (h0 : ∀ s, h (γ s) = 0)
    (hV : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ)).tangent ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, ℂ) S)))
    (hpos : ∀ s, 0 < rate h (γ s) (V (γ s))) (hNp : IsOpen Np) (hNm : IsOpen Nm)
    (hd : Disjoint Np Nm) (hp : ∀ x ∈ O, 0 < h x → x ∈ Np) (hm : ∀ x ∈ O, h x < 0 → x ∈ Nm)
    (hL : IsCompact L) (hVL : ∀ x ∉ L, V x = 0) (hLN : L \ range γ ⊆ Np ∪ Nm) :
    ∃ Θ : ℝ → S → S, (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ x, IsMIntegralCurve (fun t => Θ t x) V) ∧
      (∀ s t, Θ t (γ s) ∈ L) ∧
      ∀ T : ℝ, 0 < T → IsBand fun p => Θ (T * p.2) (γ p.1) := by
  have := SmoothEmbedding.isManifold_real S
  obtain ⟨Θ, hΘs, hΘ0, hΘc, hΘadd, -, hΘL, -⟩ := Manifold.exists_contMDiff_flow (I := 𝓘(ℝ, ℂ)) hV hL
    (fun x _ => BoundarylessManifold.isInteriorPoint) hVL
  have hγL : ∀ s, γ s ∈ L := fun s => by_contra fun hs => by
    have := hpos s
    rw [rate, hVL _ hs, map_zero] at this
    exact lt_irrefl _ this
  have horb : ∀ s t, Θ t (γ s) ∈ L := fun s t => hΘL t _ (hγL s)
  have hev : ∀ {τ s s'}, Θ τ (γ s) = γ s' →
      ∀ᶠ σ in 𝓝 τ, Θ σ (γ s) ∈ O ∧ ((τ < σ → Θ σ (γ s) ∈ Np) ∧ (σ < τ → Θ σ (γ s) ∈ Nm)) := by
    intro τ s s' he
    have hd' := hasDerivAt_comp_orbit hO hh (hΘc (γ s)) (t := τ) (by
      simpa only [he] using hγO (mem_range_self s'))
    rw [he] at hd'
    have hsgn := hd'.tendsto_slope.eventually (lt_mem_nhds (hpos s'))
    rw [eventually_nhdsWithin_iff] at hsgn
    filter_upwards [hsgn, (hΘc (γ s)).continuous.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by simpa only [he] using hγO (mem_range_self s')))] with σ hσ hσO
    refine ⟨hσO, fun hlt => hp _ hσO ?_, fun hlt => hm _ hσO ?_⟩
    · have := hσ hlt.ne'
      rw [slope_def_field, he, h0, sub_zero] at this
      exact (div_pos_iff.1 this).elim And.left fun h => absurd h.2 (by linarith)
    · have := hσ hlt.ne
      rw [slope_def_field, he, h0, sub_zero] at this
      exact (div_pos_iff.1 this).elim (fun h => absurd h.2 (by linarith)) And.left
  have hafter : ∀ {τ s s'}, Θ τ (γ s) = γ s' → ∀ᶠ σ in 𝓝[>] τ, Θ σ (γ s) ∈ Np := fun he =>
    eventually_nhdsWithin_of_eventually_nhds ((hev he).mono fun σ hσ => hσ.2.1) |>.mp
      (eventually_mem_nhdsWithin.mono fun σ hσ h => h hσ)
  have hbefore : ∀ {τ s s'}, Θ τ (γ s) = γ s' → ∀ᶠ σ in 𝓝[<] τ, Θ σ (γ s) ∈ Nm := fun he =>
    eventually_nhdsWithin_of_eventually_nhds ((hev he).mono fun σ hσ => hσ.2.2) |>.mp
      (eventually_mem_nhdsWithin.mono fun σ hσ h => h hσ)
  have hnoret : ∀ s τ, 0 < τ → Θ τ (γ s) ∉ range γ := by
    intro s τ hτ hmem
    have hc : IsClosed (range γ) :=
      (hγp.compact_of_continuous (by positivity) hγ.continuous).isClosed
    -- no return right after the start
    obtain ⟨δ, hδ, hδs⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (hafter (hΘ0 (γ s)))
    have hnotNp : ∀ σ, Θ σ (γ s) ∈ range γ → Θ σ (γ s) ∉ Np := by
      rintro σ ⟨s', hs'⟩ hN
      obtain ⟨r, hr, hr'⟩ := ((hbefore hs'.symm).and (eventually_nhdsWithin_of_eventually_nhds
        ((hΘc (γ s)).continuous.continuousAt.eventually_mem (hNp.mem_nhds hN)))).exists
      exact hd.notMem_of_mem_left hr' hr
    set B := (Icc δ τ ∩ (fun σ => Θ σ (γ s)) ⁻¹' range γ)
    have hδτ : δ ≤ τ := not_lt.1 fun hlt => hnotNp τ hmem (hδs ⟨hτ, hlt⟩)
    obtain ⟨τ₀, ⟨hI, s', hs'⟩, hmin⟩ := (isCompact_Icc.inter_right
      (hc.preimage (hΘc (γ s)).continuous)).exists_isMinOn (s := B)
      ⟨τ, ⟨hδτ, le_rfl⟩, hmem⟩ continuousOn_id
    have hτ₀ : 0 < τ₀ := hδ.trans_le hI.1
    have hsub : (fun σ => Θ σ (γ s)) '' Ioo 0 τ₀ ⊆ Np := by
      refine (isPreconnected_Ioo.image _ (hΘc (γ s)).continuous.continuousOn
        ).subset_left_of_subset_union hNp hNm hd ?_ ?_
      · rintro _ ⟨σ, hσ, rfl⟩
        refine hLN ⟨horb s σ, fun hσb => ?_⟩
        rcases lt_or_ge σ δ with hl | hl
        · exact hnotNp σ hσb (hδs ⟨hσ.1, hl⟩)
        · exact absurd (hmin ⟨⟨hl, hσ.2.le.trans hI.2⟩, hσb⟩) (not_le.2 hσ.2)
      · obtain ⟨r, hr⟩ := exists_between hδ
        exact ⟨_, mem_image_of_mem _ ⟨hr.1, hr.2.trans_le hI.1⟩, hδs hr⟩
    obtain ⟨r, hr, hr'⟩ :=
      ((hbefore hs'.symm).and (Ioo_mem_nhdsLT hτ₀)).exists
    exact hd.notMem_of_mem_left (hsub (mem_image_of_mem _ hr')) hr
  refine ⟨Θ, hΘ0, hΘadd, hΘc, horb, fun T hT => ⟨hΘs.comp ((contMDiff_const.mul
    contDiff_snd.contMDiff).prodMk (hγ.comp contDiff_fst.contMDiff)), fun s t => by
      simp only [hγp s], fun p _ => ?_, fun p q _ _ he => ?_⟩⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun q => (hΘs.comp ((contMDiff_const.mul
        contDiff_snd.contMDiff).prodMk (hγ.comp contDiff_fst.contMDiff))) q) ?_
    have hΘm : ∀ c, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Θ c) := fun c =>
      hΘs.comp (contMDiff_const.prodMk contMDiff_id)
    set c := T * p.2
    set F : ℝ × ℝ → S := fun q => Θ (T * q.2 - c) (γ q.1)
    have hF : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ F :=
      hΘs.comp ((((contDiff_const.mul contDiff_snd).sub contDiff_const).contMDiff).prodMk
        (hγ.comp contDiff_fst.contMDiff))
    have hFp : F p = γ p.1 := by simp [F, c, hΘ0]
    rw [show (fun q : ℝ × ℝ => Θ (T * q.2) (γ q.1)) = Θ c ∘ F from funext fun q => by
      simp only [comp_apply, F, ← hΘadd, add_sub_cancel]]
    rw [mfderiv_comp p ((hΘm c).mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))]
    refine Bijective.comp (g := ⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Θ c) (F p)))
      (f := ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F p)) ?_ ?_
    · let e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S :=
        { toFun := Θ c, invFun := Θ (-c)
          left_inv := fun x => by rw [← hΘadd, neg_add_cancel, hΘ0]
          right_inv := fun x => by rw [← hΘadd, add_neg_cancel, hΘ0]
          contMDiff_toFun := hΘm c, contMDiff_invFun := hΘm (-c) }
      exact (e.isLocalDiffeomorph (F p)).bijective_mfderiv (by simp)
    let D : ℝ × ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) F p
    suffices Injective D from
      ⟨this, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).1 this⟩
    have hpO : F p ∈ O := hFp ▸ hγO (mem_range_self _)
    have hfd : HasFDerivAt (h ∘ F) (fderiv ℝ (h ∘ F) p) p := by
      refine ((mdifferentiableAt_iff_differentiableAt).1 ?_).hasFDerivAt
      exact ((hh.contMDiffAt (hO.mem_nhds hpO)).mdifferentiableAt (by simp)).comp p
        (hF.mdifferentiableAt (by simp))
    have hv : ∀ v, fderiv ℝ (h ∘ F) p v = rate h (F p) (D v) := fun v => by
      rw [← mfderiv_eq_fderiv, mfderiv_comp p
        ((hh.contMDiffAt (hO.mem_nhds hpO)).mdifferentiableAt (by simp))
        (hF.mdifferentiableAt (by simp))]
      rfl
    have hrow : fderiv ℝ (h ∘ F) p (1, 0) = 0 := by
      refine (hfd.comp_hasDerivAt_of_eq p.1 (f := fun r : ℝ => (r, p.2))
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)) rfl).unique ?_
      refine (hasDerivAt_const p.1 (0 : ℝ)).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun r => by simp [F, c, hΘ0, h0]
    have hcol : fderiv ℝ (h ∘ F) p (0, 1) = T * rate h (γ p.1) (V (γ p.1)) := by
      refine (hfd.comp_hasDerivAt_of_eq p.2 (f := fun r : ℝ => (p.1, r))
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl).unique ?_
      have h1 := hasDerivAt_comp_orbit hO hh (hΘc (γ p.1)) (t := 0) (by
        simpa only [hΘ0] using hγO (mem_range_self p.1))
      rw [hΘ0] at h1
      have h2 : HasDerivAt (fun r => T * r - c) T p.2 := by
        simpa using ((hasDerivAt_id p.2).const_mul T).sub_const c
      simpa [mul_comm, comp_def, F] using h1.comp_of_eq p.2 h2 (sub_self c).symm
    refine (injective_iff_map_eq_zero D).2 fun ⟨u, w⟩ huw => ?_
    have huw' : ((u, w) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (1 : ℝ)) := by simp
    have hsum := hv (u, w)
    rw [huw, huw', map_add, map_smul, map_smul, hrow, hcol] at hsum
    simp only [rate, smul_eq_mul, mul_zero, zero_add] at hsum
    replace hsum : w * (T * rate h (γ p.1) (V (γ p.1))) = 0 := hsum.trans (map_zero _)
    obtain rfl : w = 0 := by
      rcases mul_eq_zero.1 hsum with h1 | h1
      · exact h1
      · exact absurd h1 (mul_ne_zero hT.ne' (hpos p.1).ne')
    have hu : u • D (1, 0) = 0 := by rw [← map_smul]; simpa using huw
    rcases smul_eq_zero.1 hu with rfl | h1
    · rfl
    refine absurd ?_ (hγd p.1)
    have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ => (r, p.2)) p.1 :=
      (differentiableAt_id.prodMk (differentiableAt_const _)).mdifferentiableAt
    have hγF : γ = F ∘ fun r : ℝ => (r, p.2) := funext fun r => by simp [F, c, hΘ0]
    have e := mfderiv_comp p.1 (hF.mdifferentiableAt (by simp) (x := p)) hl
    rw [← hγF] at e
    have he : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun r : ℝ => (r, p.2)) p.1 (1 : ℝ) =
        ((1 : ℝ), (0 : ℝ)) := by
      rw [mfderiv_eq_fderiv]
      exact (fderiv_apply_one_eq_deriv (f := fun r : ℝ => (r, p.2))).trans
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).deriv
    rw [curveVelocity, e]
    exact (congrArg D he).trans h1
  · have key : ∀ {s s' t t' : ℝ}, t ≤ t' → Θ t (γ s) = Θ t' (γ s') → t = t' ∧ γ s = γ s' := by
      intro s s' t t' ht he
      have h1 : γ s = Θ (t' - t) (γ s') := by
        have := congrArg (Θ (-t)) he
        rwa [← hΘadd, ← hΘadd, neg_add_cancel, hΘ0, neg_add_eq_sub] at this
      rcases ht.lt_or_eq with hlt | rfl
      · exact absurd ⟨s, h1⟩ (hnoret s' _ (sub_pos.2 hlt))
      · exact ⟨rfl, by simpa [hΘ0] using h1⟩
    have hres : T * p.2 = T * q.2 ∧ γ p.1 = γ q.1 := by
      rcases le_total (T * p.2) (T * q.2) with hle | hle
      · exact key hle he
      · exact ⟨(key hle he.symm).1.symm, (key hle he.symm).2.symm⟩
    exact ⟨mul_left_cancel₀ hT.ne' hres.1, hγi _ _ hres.2⟩

end FloerTheory.AbsoluteGrading
