/-
Fans of the turned framing.
-/
import Canon.Lemmas.Kuperberg.FanNear
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedFrame

/-!
# Fans of the turned framing

A fan of the upper half of the open book with trivial monodromy arrives at the page `0` along the
normal.  So over a compact part of a thin slab its lines are almost vertical, and they stay a fan
when the framing is turned in the pages.

## Main results

* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.exists_isOpen_vertical`: near the moved part
  of the page `0` the lines of a fan are almost vertical.
* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.IsTurn.isFan`: a fan is a fan of the turned
  framing.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FarFloer.Contact (spaceCoord)
open Manifold.SpunDomain (Space)
open Kuperberg.IsPresentedFraming

noncomputable section

namespace FurtherProofs.KuperbergHennings.TrivialBookDiagram

variable {n : ℕ} (D : TrivialBookDiagram n)

/-- A vector which is normal to the surface at a point of the page `0` is vertical. -/
theorem eq_zero_of_normal {x : Space} (hx : (spaceCoord x).1 ∈ movedPart n) (hx2 : x 2 = 0)
    {ν : Space}
    (hν : ∀ c : ℝ → D.space.carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c →
      (∀ t, c t ∈ {y | 0 ≤ D.level y} ∩ {y | D.level y ≤ 0}) → c 0 = D.slabChart x →
        inner ℝ ν ((D.frame (D.slabChart x)).symm (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ))) = 0) :
    ν 0 = 0 ∧ ν 1 = 0 := by
  have hxK : x ∈ slabBox (movedPart n) D.height := ⟨hx, by rw [hx2, abs_zero]; exact D.height_pos⟩
  have hxQ : x ∈ slabBox D.region D.height := ⟨D.movedPart_subset hx, hxK.2⟩
  have key : ∀ w : ℂ, inner ℝ ν (spaceCoord.symm (w, 0)) = 0 := by
    intro w
    obtain ⟨ρ, hρ, hball⟩ :=
      Metric.isOpen_iff.1 (isOpen_slabBox D.isSlabChart.isOpen D.height) x hxQ
    set u : Space := spaceCoord.symm (D.direction (x 2) * w, 0) with hu
    set r : ℝ := ρ / (‖u‖ + 1) with hr
    have hr0 : 0 < r := by positivity
    let b : ℝ → Space := fun t => x + (r * Real.sin t) • u
    have hb : ContDiff ℝ ∞ b :=
      contDiff_const.add ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)
    have hbQ : ∀ t, b t ∈ slabBox D.region D.height := fun t => by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos hr0]
      have h1 := Real.abs_sin_le_one t
      calc r * |Real.sin t| * ‖u‖ ≤ r * 1 * ‖u‖ := by gcongr
        _ < r * (‖u‖ + 1) := by linarith
        _ = ρ := div_mul_cancel₀ _ (by positivity)
    have hb2 : ∀ t, b t 2 = 0 := fun t => by simp [b, hx2, hu, spaceCoord_symm_apply]
    have hb0 : b 0 = x := by simp [b]
    have h1 := hν (D.slabChart ∘ b) (fun t => (D.isSlabChart.isLocalDiffeomorphAt _
      (hbQ t)).contMDiffAt.comp t hb.contMDiff.contMDiffAt) (fun t => ?_) (congrArg _ hb0)
    · have h2 : HasDerivAt b (r • u) 0 := by
        have := (((Real.hasDerivAt_sin 0).const_mul r).smul_const u).const_add x
        rwa [Real.cos_zero, mul_one] at this
      have h3 := mfderiv_comp (0 : ℝ) ((D.isSlabChart.isLocalDiffeomorphAt _
        (hbQ 0)).mdifferentiableAt (by simp)) (hb.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      have h4 : ∀ z : Space, z = x → (mfderiv (𝓡 3) (𝓡 3) D.slabChart z : Space →L[ℝ] Space) =
          mfderiv (𝓡 3) (𝓡 3) D.slabChart x := by
        rintro z rfl
        rfl
      have h5 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (D.slabChart ∘ b) 0 (1 : ℝ) : Space) =
          r • (mfderiv (𝓡 3) (𝓡 3) D.slabChart x u : Space) := by
        refine (DFunLike.congr_fun h3 (1 : ℝ)).trans ?_
        refine (DFunLike.congr_fun (h4 (b 0) hb0) _).trans ?_
        have h9 : fderiv ℝ b 0 (1 : ℝ) = r • u := fderiv_apply_one_eq_deriv.trans h2.deriv
        have h6 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) b 0 (1 : ℝ) : Space) = r • u := by
          rw [mfderiv_eq_fderiv]
          exact h9
        refine (congrArg (mfderiv (𝓡 3) (𝓡 3) D.slabChart x : Space →L[ℝ] Space) h6).trans ?_
        exact map_smul (mfderiv (𝓡 3) (𝓡 3) D.slabChart x : Space →L[ℝ] Space) r u
      have h7 : ((D.frame (D.slabChart x)).symm
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (D.slabChart ∘ b) 0 (1 : ℝ)) : Space) =
          r • spaceCoord.symm (w, 0) := by
        refine (congrArg (D.frame (D.slabChart x)).symm h5).trans ?_
        exact ((D.frame (D.slabChart x)).symm.map_smul r _).trans
          (congrArg (r • ·) (D.frame_symm_slabChart hxK w))
      have h8 := (congrArg (inner ℝ ν) h7).symm.trans h1
      rw [inner_smul_right] at h8
      exact (mul_eq_zero.1 h8).resolve_left hr0.ne'
    · have h2 := D.isSlabChart.apply_eq _ (hbQ t)
      rw [hb2] at h2
      exact ⟨h2.ge, h2.le⟩
  constructor
  · have := key 1
    simpa [PiLp.inner_apply, Fin.sum_univ_three, spaceCoord_symm_apply] using this
  · have := key Complex.I
    simpa [PiLp.inner_apply, Fin.sum_univ_three, spaceCoord_symm_apply] using this

/-- The length of the inversion of a vector. -/
theorem norm_fanInversion_eq (v : Space) : ‖fanInversion v‖ = ‖v‖⁻¹ := by
  have h : ‖(!₂[-v 0, v 1, v 2] : Space)‖ = ‖v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp
  rw [fanInversion, norm_smul, norm_inv, norm_pow, norm_norm, h, sq, mul_inv, mul_assoc]
  rcases eq_or_ne ‖v‖ 0 with hv | hv
  · rw [hv]
    simp
  · rw [inv_mul_cancel₀ hv, mul_one]

/-- The lines of a fan have a velocity. -/
theorem fanVelocity_ne_zero {F : (y : D.space.carrier) → Space ≃ₗ[ℝ] TangentSpace (𝓡 3) y}
    {Θ : Space → D.space.carrier} {v : Space} (h : Function.Bijective (mfderiv (𝓡 3) (𝓡 3) Θ v)) :
    fanVelocity F Θ v ≠ 0 := by
  intro h0
  have h1 := (LinearEquiv.map_eq_zero_iff _).1 h0
  have h2 : (EuclideanSpace.single 2 1 : Space) = 0 := h.1 (h1.trans (map_zero _).symm)
  have h3 := congrArg (fun v : Space => v 2) h2
  simp at h3

/-- Near the part of the page `0` in which monodromies move points the lines of a fan of the upper
half are almost vertical. -/
theorem exists_isOpen_vertical {e Θ : Space → D.space.carrier}
    (hΘ : IsFan D.frame {y | 0 ≤ D.level y} {y | D.level y ≤ 0} D.upper 1 e Θ)
    (he : ContinuousAt e 0) (he' : e 0 ∉ D.slabChart '' slabBox (movedPart n) D.height) :
    ∃ (ε : ℝ) (U : Set D.space.carrier), 0 < ε ∧ ε < D.height ∧ IsOpen U ∧
      D.slabChart '' {x | (spaceCoord x).1 ∈ movedPart n ∧ |x 2| ≤ ε} ⊆ U ∧
      ∀ v, 0 < v 2 → Θ v ∈ U → 1 / 2 * ‖fanVelocity D.frame Θ v‖ < |fanVelocity D.frame Θ v 2| := by
  obtain ⟨hcont, hsmooth, hinj, hbij, ⟨d, hd, -, hopen, hplane⟩, hfar, hopp, harr, -⟩ := hΘ
  simp only [one_mul] at hcont hsmooth hinj hbij hopen hfar hopp harr
  set B : Set Space :=
    {v | 0 < v 2 ∧ |fanVelocity D.frame Θ v 2| ≤ 1 / 2 * ‖fanVelocity D.frame Θ v‖} with hB
  set U : Set D.space.carrier := (closure (Θ '' B))ᶜ with hU
  have hUo : IsOpen U := isClosed_closure.isOpen_compl
  have key : ∀ x ∈ slabBox (movedPart n) D.height, x 2 = 0 → D.slabChart x ∈ U := by
    intro x hx hx2 hmem
    have hxQ : x ∈ slabBox D.region D.height := ⟨D.movedPart_subset hx.1, hx.2⟩
    obtain ⟨u, hu, hux⟩ := mem_closure_iff_ultrafilter.1 hmem
    set V := Ultrafilter.ofComapInfPrincipal hu with hV
    have hVB : B ∈ V := Ultrafilter.ofComapInfPrincipal_mem hu
    have hVm : Tendsto Θ V (𝓝 (D.slabChart x)) := by
      have : Ultrafilter.map Θ V = u := Ultrafilter.ofComapInfPrincipal_eq_of_map hu
      rw [← this] at hux
      exact hux
    have hne : e 0 ≠ D.slabChart x := fun h => he' ⟨x, hx, h.symm⟩
    obtain ⟨N₁, N₂, hN₁, hN₂, hdisj⟩ := t2_separation_nhds hne
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (he hN₁)
    have hbd : Metric.closedBall (0 : Space) (max 2 r⁻¹) ∩ {v | 0 ≤ v 2} ∈ V := by
      filter_upwards [hVB, hVm hN₂] with v hv hv'
      refine ⟨?_, hv.1.le⟩
      rw [mem_closedBall_zero_iff, le_max_iff]
      by_contra hc
      push Not at hc
      have h1 : fanInversion v ∈ Metric.ball (0 : Space) r := by
        rw [mem_ball_zero_iff, norm_fanInversion_eq]
        exact inv_lt_of_inv_lt₀ hr hc.2
      have h2 : Θ v ∈ N₁ := by
        rw [hfar v hv.1.le hc.1.le]
        exact hball h1
      exact Set.disjoint_left.1 hdisj h2 hv'
    have hcpt : IsCompact (Metric.closedBall (0 : Space) (max 2 r⁻¹) ∩ {v | 0 ≤ v 2}) :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop))
    obtain ⟨z, hz, hVz⟩ := hcpt.ultrafilter_le_nhds' V hbd
    have hVz' : (V : Filter Space) ≤ 𝓝[{v | 0 < v 2}] z :=
      le_inf hVz (le_principal_iff.2 (mem_of_superset hVB fun v hv => hv.1))
    have hsub : ({v | 0 < v 2} : Set Space) ⊆ {v | 0 ≤ v 2} :=
      fun v (hv : 0 < v 2) => hv.le
    have hΘz : Θ z = D.slabChart x := tendsto_nhds_unique
      ((Tendsto.mono_left (hcont z hz.2) (nhdsWithin_mono _ hsub)).mono_left hVz') hVm
    have hz2 : z 2 = 0 := by
      refine le_antisymm (not_lt.1 fun h => ?_) hz.2
      have h1 : Θ z ∈ Θ '' {v | 0 < v 2} := ⟨z, h, rfl⟩
      rw [hopen, hΘz] at h1
      exact h1.1.2 ((D.isSlabChart.apply_eq x hxQ).trans hx2).le
    have hzb : ∀ j, Θ z ≠ D.upper j 1 := by
      intro j h
      obtain ⟨t₀, t₁, y, ht₀, -, ht₁, -, -, -, -, hout⟩ := D.upper_passesDown j
      refine hout 0 ⟨⟨le_rfl, by positivity⟩, fun h => h.1.not_gt ht₀⟩ ?_
      rw [Circle.exp_zero, ← h, hΘz]
      exact ⟨x, hx, rfl⟩
    obtain ⟨ν, hν, -, hort, -⟩ := harr z hz2 hzb
    have hν' := hν.mono_left hVz'
    have hnorm : ‖ν‖ = 1 := by
      refine tendsto_nhds_unique hν'.norm ((tendsto_congr' ?_).2 tendsto_const_nhds)
      filter_upwards [hVB] with v hv
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (D.fanVelocity_ne_zero (hbij v hv.1)))
    have hle : |ν 2| ≤ 1 / 2 := by
      refine le_of_tendsto (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto ν).comp
        hν').abs ?_
      filter_upwards [hVB] with v hv
      have h1 : 0 < ‖fanVelocity D.frame Θ v‖ :=
        norm_pos_iff.2 (D.fanVelocity_ne_zero (hbij v hv.1))
      change |‖fanVelocity D.frame Θ v‖⁻¹ * fanVelocity D.frame Θ v 2| ≤ 1 / 2
      rw [abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ h1, mul_comm]
      exact hv.2
    rw [hΘz] at hort
    have h0 := D.eq_zero_of_normal hx.1 hx2 hort
    have h1 : ‖ν‖ ^ 2 = ν 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h0.1, h0.2]
      simp
    rw [hnorm, ← sq_abs (ν 2)] at h1
    nlinarith [abs_nonneg (ν 2)]
  set W : Set (ℂ × ℝ) := spaceCoord.symm ⁻¹'
    (slabBox D.region D.height ∩ D.slabChart ⁻¹' U) with hW
  have hWo : IsOpen W := (ContinuousOn.isOpen_inter_preimage (fun x hx =>
    (D.isSlabChart.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt.continuousWithinAt)
      (isOpen_slabBox D.isSlabChart.isOpen _) hUo).preimage spaceCoord.symm.continuous
  have hsub : movedPart n ×ˢ {(0 : ℝ)} ⊆ W := by
    rintro ⟨p, t⟩ ⟨hp, rfl⟩
    have h1 : spaceCoord.symm (p, (0 : ℝ)) ∈ slabBox (movedPart n) D.height :=
      ⟨hp, lt_of_eq_of_lt abs_zero D.height_pos⟩
    exact ⟨⟨D.movedPart_subset h1.1, h1.2⟩, key _ h1 rfl⟩
  obtain ⟨A, B', -, hBo, hA, hB0, hAB⟩ :=
    generalized_tube_lemma (isCompact_movedPart n) isCompact_singleton hWo hsub
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hBo 0 (hB0 rfl)
  refine ⟨min (ρ / 2) (D.height / 2), U, by have := D.height_pos; positivity,
    (min_le_right _ _).trans_lt (half_lt_self D.height_pos), hUo, ?_, fun v hv hvU => ?_⟩
  · rintro _ ⟨x, ⟨hx, hx2⟩, rfl⟩
    have h1 : x 2 ∈ B' := hball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (hx2.trans (min_le_left _ _)).trans_lt (half_lt_self hρ))
    have h2 : ((spaceCoord x).1, x 2) ∈ W := hAB ⟨hA hx, h1⟩
    have h3 : spaceCoord.symm ((spaceCoord x).1, x 2) = x := spaceCoord.symm_apply_apply x
    rw [← h3]
    exact h2.2
  · by_contra hc
    exact hvU (subset_closure ⟨v, ⟨hv, not_lt.1 hc⟩, rfl⟩)

/-- The maps by which the framing is turned keep the third coordinate. -/
theorem planeTurn_two (c : ℂˣ) (A : ℂ ≃ₗ[ℝ] ℂ) (v : Space) : planeTurn c A v 2 = v 2 := by
  rw [planeTurn_apply]
  rfl

/-- The maps by which the framing is turned keep the third vector. -/
theorem planeTurn_eq_self (c : ℂˣ) (A : ℂ ≃ₗ[ℝ] ℂ) {v : Space} (h0 : v 0 = 0) (h1 : v 1 = 0) :
    planeTurn c A v = v := by
  have h : (spaceCoord v).1 = 0 := Complex.ext h0 h1
  rw [planeTurn_apply, h, mul_zero, map_zero, mul_zero, ContinuousLinearEquiv.symm_apply_eq]
  exact Prod.ext h.symm rfl

/-- A vector whose third coordinate does not vanish does not have the direction of the first
coordinate vector. -/
theorem apply_zero_lt_norm {v : Space} (h : v 2 ≠ 0) : v 0 < ‖v‖ := by
  have h1 : v 0 ^ 2 < ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have := sq_nonneg (v 1)
    have := sq_pos_of_ne_zero h
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

variable {D} in
/-- **The fan of the upper half is a fan of the turned framing**, if the framing is turned close to
the page `0` only. -/
theorem IsTurn.isFan {Ψ : PageIsotopy n} {ε : ℝ} {G : D.space.carrier → Space ≃ₗ[ℝ] Space}
    (hG : D.IsTurn Ψ ε G) (hε : ε < D.height) {e Θ : Space → D.space.carrier}
    (hΘ : IsFan D.frame {y | 0 ≤ D.level y} {y | D.level y ≤ 0} D.upper 1 e Θ)
    {U : Set D.space.carrier} (hU : IsOpen U)
    (hsub : D.slabChart '' {x | (spaceCoord x).1 ∈ movedPart n ∧ |x 2| ≤ ε} ⊆ U)
    (hvert : ∀ v, 0 < v 2 → Θ v ∈ U →
      1 / 2 * ‖fanVelocity D.frame Θ v‖ < |fanVelocity D.frame Θ v 2|) :
    IsFan (fun y => (G y).trans (D.frame y)) {y | 0 ≤ D.level y} {y | D.level y ≤ 0} D.upper 1 e
      Θ := by
  obtain ⟨hcont, hsmooth, hinj, hbij, hdisc, hfar, hopp, harr, hnear⟩ := hΘ
  have h2 : ∀ y v, (G y).symm v 2 = v 2 := by
    intro y v
    obtain ⟨c, A, h⟩ := hG.exists_planeTurn y
    rw [h]
    exact planeTurn_two c A v
  have hvel : ∀ v, fanVelocity (fun y => (G y).trans (D.frame y)) Θ v =
      (G (Θ v)).symm (fanVelocity D.frame Θ v) := fun v => rfl
  refine ⟨hcont, hsmooth, hinj, hbij, hdisc, hfar, fun v hv => ?_, fun x hx hxb => ?_,
    fun j => (hnear j).congr hcont ?_⟩
  · by_cases hvK : Θ v ∈ D.slabChart '' {x | (spaceCoord x).1 ∈ movedPart n ∧ |x 2| ≤ ε}
    · rw [one_mul] at hv ⊢
      have h3 := hvert v hv (hsub hvK)
      rw [hvel]
      refine apply_zero_lt_norm ?_
      rw [h2]
      intro h0
      rw [h0, abs_zero] at h3
      linarith [norm_nonneg (fanVelocity D.frame Θ v)]
    · rw [hvel, hG.eq_refl _ hvK]
      exact hopp v hv
  · obtain ⟨ν, hν, hν0, hort, hdisc'⟩ := harr x hx hxb
    have hne : (𝓝[{v : Space | 0 < 1 * v 2}] x).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot]
      have h := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).isOpenMap fun r =>
        ⟨EuclideanSpace.single 2 r, by simp⟩).preimage_closure_eq_closure_preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous (Ioi 0)
      have h' : {v : Space | 0 < 1 * v 2} = EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) ⁻¹' Ioi 0 := by
        ext v
        simp
      rw [h', ← h, closure_Ioi]
      exact hx.ge
    have hmem : ∀ᶠ v in 𝓝[{v : Space | 0 < 1 * v 2}] x, 0 < ‖fanVelocity D.frame Θ v‖ := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact norm_pos_iff.2 (D.fanVelocity_ne_zero (hbij v hv))
    have hnorm : ‖ν‖ = 1 := by
      refine tendsto_nhds_unique hν.norm ((tendsto_congr' ?_).2 tendsto_const_nhds)
      filter_upwards [hmem] with v hv
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hv.ne'
    set L := (G (Θ x)).symm with hL
    have hLν : L ν ≠ 0 := fun h => by
      rw [LinearEquiv.map_eq_zero_iff] at h
      rw [h, norm_zero] at hnorm
      exact one_ne_zero hnorm.symm
    have hcont' : Tendsto Θ (𝓝[{v : Space | 0 < 1 * v 2}] x) (𝓝 (Θ x)) :=
      (hcont x (by simp [hx])).mono_left (nhdsWithin_mono _ fun v (hv : 0 < 1 * v 2) => hv.le)
    have h3 : Tendsto (fun v => (G (Θ v)).symm
        (‖fanVelocity D.frame Θ v‖⁻¹ • fanVelocity D.frame Θ v))
          (𝓝[{v : Space | 0 < 1 * v 2}] x) (𝓝 (L ν)) :=
      (hG.continuous_symm.tendsto (Θ x, ν)).comp (hcont'.prodMk_nhds hν)
    refine ⟨‖L ν‖⁻¹ • L ν, ?_, ?_, fun c hc hcS hc0 => ?_, fun hxS => ?_⟩
    · refine ((h3.norm.inv₀ (norm_ne_zero_iff.2 hLν)).smul h3).congr' ?_
      filter_upwards [hmem] with v hv
      rw [hvel, map_smul, norm_smul, norm_inv, norm_norm, mul_inv, inv_inv, smul_smul]
      congr 1
      field_simp
    · rw [one_mul]
      change ‖L ν‖⁻¹ * L ν 0 < 1
      rw [inv_mul_lt_iff₀ (norm_pos_iff.2 hLν), mul_one]
      by_cases hK : Θ x ∈ D.slabChart '' {x | (spaceCoord x).1 ∈ movedPart n ∧ |x 2| ≤ ε}
      · refine apply_zero_lt_norm ?_
        rw [h2]
        have h4 : 1 / 2 ≤ |ν 2| := by
          refine ge_of_tendsto (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.tendsto
            ν).comp hν).abs ?_
          filter_upwards [hmem, self_mem_nhdsWithin, hcont' (hU.mem_nhds (hsub hK))]
            with v hv hv2 hvU
          change 1 / 2 ≤ |‖fanVelocity D.frame Θ v‖⁻¹ * fanVelocity D.frame Θ v 2|
          rw [abs_mul, abs_inv, abs_norm, le_inv_mul_iff₀ hv, mul_comm]
          exact (hvert v (by simpa using hv2) hvU).le
        intro h0
        rw [h0, abs_zero] at h4
        norm_num at h4
      · rw [hL, hG.eq_refl _ hK]
        change ν 0 < ‖ν‖
        rwa [hnorm, ← one_mul (ν 0)]
    · rw [inner_smul_left]
      refine mul_eq_zero_of_right _ ?_
      have h4 := hort c hc hcS hc0
      by_cases hK : Θ x ∈ D.slabChart '' {x | (spaceCoord x).1 ∈ movedPart n ∧ |x 2| ≤ ε}
      · obtain ⟨x', ⟨hx', hx'2⟩, hxx⟩ := hK
        have h5 : D.level (D.slabChart x') = x' 2 :=
          D.isSlabChart.apply_eq x' ⟨D.movedPart_subset hx', hx'2.trans_lt hε⟩
        have h6 : D.level (c 0) = 0 := le_antisymm (hcS 0).2 (hcS 0).1
        rw [hc0, ← hxx, h5] at h6
        rw [← hxx] at hort
        obtain ⟨hν0, hν1⟩ := D.eq_zero_of_normal hx' h6 hort
        have h7 : L ν = ν := by
          obtain ⟨a, A, h⟩ := hG.exists_planeTurn (Θ x)
          rw [hL, h]
          exact planeTurn_eq_self a A hν0 hν1
        have h8 : ∀ w : Space, inner ℝ ν w = w 2 * ν 2 := fun w => by
          simp [PiLp.inner_apply, Fin.sum_univ_three, hν0, hν1]
        rw [h7, h8]
        rw [h8] at h4
        exact (congrArg (· * ν 2) (h2 _ _)).trans h4
      · have h7 : ∀ w, L w = w := fun w => by
          rw [hL, hG.eq_refl _ hK]
          rfl
        exact (congrArg₂ (inner ℝ) (h7 ν) (h7 _)).trans h4
    · obtain ⟨h4, h5⟩ := hdisc' hxS
      refine ⟨h4, fun w r hw => ?_⟩
      have h6 : L (planeVelocity D.frame Θ x w) = L ((r * ‖L ν‖⁻¹) • ν) := by
        rw [map_smul, mul_smul]
        exact hw
      exact h5 w _ (L.injective h6)
  · have h3 : IsClosed (D.slabChart '' {x | (spaceCoord x).1 ∈ movedPart n ∧ |x 2| ≤ ε}) :=
      D.isSlabChart.isClosed_image (isCompact_movedPart n) D.movedPart_subset hε
    obtain ⟨t₀, t₁, y, ht₀, -, ht₁, -, -, -, -, hout⟩ := D.upper_passesDown j
    have h4 := hout 0 ⟨⟨le_rfl, by positivity⟩, fun h => h.1.not_gt ht₀⟩
    rw [Circle.exp_zero] at h4
    filter_upwards [h3.isOpen_compl.mem_nhds fun ⟨x, hx, hxj⟩ =>
      h4 ⟨x, ⟨hx.1, hx.2.trans_lt hε⟩, hxj⟩] with q hq
    rw [hG.eq_refl _ hq]
    rfl

end FurtherProofs.KuperbergHennings.TrivialBookDiagram
