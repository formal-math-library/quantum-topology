/-
Discs in the zeros of a function moved into an open set.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ConnectedRim
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.TurningMove

/-!
# Discs moved into an open set

A disc in the zeros of a function lies in a smooth plane there.  In this plane it is shrunk towards
a point, and the point is moved into a given open set.  Where a map to the circle is constant on the
open set, the disc can return to it with any number of turns of the map.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsPlaneIn`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_isMoveIn_disc`: a disc is moved into an open set.
* `FurtherTheorems.ZeroSurgery.IsPlaneIn.exists_return`: a disc returns with a number of turns.
-/

noncomputable section

open Set Metric Filter Function Topology WaldhausenSphere Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A smooth plane in the zeros of a function, with smooth left inverses. -/
structure IsPlaneIn (h : N → ℝ) (c : ℂ → N) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ c
  injective : Injective c
  exists_left : ∀ z, ∃ P : N → ℂ,
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (c z) ∧ ∀ᶠ v in 𝓝 z, P (c v) = v
  apply_eq : ∀ z, h (c z) = 0

variable {h : N → ℝ} {φ : N → ℂ} {O V W : Set N} {c : ℂ → N} {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}

namespace IsPlaneIn

/-- A plane stays one when its parameter is rescaled. -/
theorem comp_smul (hc : IsPlaneIn h c) {r : ℝ} (hr : r ≠ 0) : IsPlaneIn h fun z => c (r • z) where
  contMDiff := hc.contMDiff.comp (contDiff_id.const_smul r).contMDiff
  injective _ _ e := smul_right_injective ℂ hr (hc.injective e)
  exists_left z := by
    obtain ⟨P, hP, hPc⟩ := hc.exists_left (r • z)
    refine ⟨fun y => r⁻¹ • P y, (contDiff_id.const_smul r⁻¹).contMDiff.contMDiffAt.comp _ hP, ?_⟩
    filter_upwards [((continuous_const_smul r).tendsto z).eventually hPc] with v hv
    rw [hv, inv_smul_smul₀ hr]
  apply_eq _ := hc.apply_eq _

/-- A move takes planes to planes. -/
theorem comp_move (hc : IsPlaneIn h c) (hΦ : IsMoveIn h O Φ) : IsPlaneIn h (Φ ∘ c) where
  contMDiff := Φ.contMDiff.comp hc.contMDiff
  injective := Φ.injective.comp hc.injective
  exists_left z := by
    obtain ⟨P, hP, hPc⟩ := hc.exists_left z
    refine ⟨P ∘ Φ.symm, ContMDiffAt.comp _ (by rwa [comp_apply, Φ.symm_apply_apply])
      Φ.symm.contMDiff.contMDiffAt, ?_⟩
    filter_upwards [hPc] with v hv
    rw [comp_apply, comp_apply, Φ.symm_apply_apply, hv]
  apply_eq z := (hΦ.apply_eq _).trans (hc.apply_eq z)

end IsPlaneIn

variable [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]

/-- A disc in a plane is shrunk into an open set about its centre. -/
theorem IsPlaneIn.exists_shrink (hc : IsPlaneIn h c) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hO : IsOpen O)
    (hcO : MapsTo c (closedBall 0 2) O) (hW : IsOpen W) (h0 : c 0 ∈ W) :
    ∃ S : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, IsMoveIn h O S ∧ S (c 0) = c 0 ∧
      MapsTo (S ∘ c) (closedBall 0 1) W := by
  obtain ⟨O', hO', hcO', hO'O⟩ := normal_exists_closure_subset
    ((isCompact_closedBall (0 : ℂ) 2).image hc.contMDiff.continuous).isClosed hO hcO.image_subset
  obtain ⟨Φ, hΦ, hΦ0, hΦK⟩ := exists_levelSqueeze hh hreg hO' hW.isClosed_compl (fun _ : Unit => c)
    (fun _ => hc.contMDiff.contMDiffOn) (fun _ => hc.injective.injOn)
    (fun _ z _ => hc.exists_left z) (fun _ z _ => hc.apply_eq z)
    (fun _ => (image_mono ball_subset_closedBall).trans hcO')
    (fun i j hij => absurd rfl hij) fun _ hn => hn h0
  refine ⟨Φ.symm, hΦ.symm.isMoveIn hO'O, ?_, fun z hz => by_contra fun hn => ?_⟩
  · conv_lhs => rw [← hΦ0 ()]
    exact Φ.symm_apply_apply _
  · exact disjoint_left.1 (hΦK ()) ⟨_, hn, Φ.apply_symm_apply _⟩ (mem_image_of_mem c hz)

/-- A disc in the zeros of a function lies in a disc of a smooth plane there. -/
theorem exists_isPlaneIn (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hO : IsOpen O) {f : ℂ → N}
    (hf : ContinuousOn f (closedBall 0 1)) (hfi : InjOn f (closedBall 0 1))
    (hfO : MapsTo f (closedBall 0 1) ({x | h x = 0} ∩ O)) :
    ∃ c, IsPlaneIn h c ∧ range c ⊆ O ∧ f '' closedBall 0 1 ⊆ c '' closedBall 0 1 := by
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros hh hreg
  have := hι.isManifold
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : SecondCountableTopology {x // h x = 0} :=
    TopologicalSpace.Subtype.secondCountableTopology {x | h x = 0}
  set g : ℂ → {x // h x = 0} := fun v =>
    if hv : h (f v) = 0 then ⟨f v, hv⟩ else ⟨f 0, (hfO (mem_closedBall_self zero_le_one)).1⟩
  have hg (v : ℂ) (hv : v ∈ closedBall (0 : ℂ) 1) : (g v : N) = f v := by
    simp only [g, dif_pos (show h (f v) = 0 from (hfO hv).1)]
  have hgd : IsDiscMap g := ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hf.congr hg),
    fun v hv w hw e => hfi hv hw (by rw [← hg v hv, ← hg w hw, e])⟩
  obtain ⟨e, he, hes, hd, hge, heO⟩ := hgd.exists_smooth_plane (hO.preimage continuous_subtype_val)
    (by rintro _ ⟨v, hv, rfl⟩; rw [mem_preimage, hg v hv]; exact (hfO hv).2)
  have hc : IsPlaneIn h fun z => (e z : N) := by
    refine ⟨hι.contMDiff.comp hes, Subtype.val_injective.comp he.injective, fun z => ?_,
      fun z => (e z).2⟩
    obtain ⟨O', r, hO', hzO', hr, hrι⟩ := hι.exists_retraction (e z)
    obtain ⟨Ψ, hzΨ, heΨ⟩ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ e z :=
      isLocalDiffeomorphAt_of_injOn isOpen_univ hes.contMDiffOn he.injective.injOn
        (fun w _ => ⟨hd w, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
            mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e w).toLinearMap)
          (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])).1 (hd w)⟩)
        (mem_univ z)
    refine ⟨Ψ.symm ∘ r, ?_, ?_⟩
    · refine ContMDiffAt.comp _ ?_ (hr.contMDiffAt (hO'.mem_nhds hzO'))
      rw [hrι _ hzO', heΨ hzΨ]
      exact Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds (Ψ.map_source hzΨ))
    · filter_upwards [Ψ.open_source.mem_nhds hzΨ, (continuous_subtype_val.comp
        he.continuous).continuousAt.preimage_mem_nhds (hO'.mem_nhds hzO')] with v hv hvO
      rw [comp_apply, hrι _ hvO, heΨ hv]
      exact Ψ.left_inv hv
  obtain ⟨R, hR⟩ := ((he.isInducing.isCompact_preimage_iff hge).2
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      hgd.continuousOn)).isBounded.subset_closedBall 0
  have hR' : 0 < max R 1 := lt_max_of_lt_right one_pos
  refine ⟨_, hc.comp_smul hR'.ne', ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact heO (mem_range_self _)
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw⟩ := hge (mem_image_of_mem g hv)
    refine ⟨(max R 1)⁻¹ • w, ?_, ?_⟩
    · have hwR : ‖w‖ ≤ R := mem_closedBall_zero_iff.1 (hR ⟨v, hv, hw.symm⟩)
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR']
      exact inv_mul_le_one_of_le₀ (hwR.trans (le_max_left _ _)) hR'.le
    · show (e _ : N) = _
      rw [smul_inv_smul₀ hR'.ne', hw, hg v hv]

/-- **A disc moved into an open set.**  A disc in a connected piece of the zeros is moved into any
open set that meets the piece, together with a plane about it. -/
theorem exists_isMoveIn_disc (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hO : IsOpen O)
    (hE : IsPreconnected ({x | h x = 0} ∩ O)) {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1))
    (hfi : InjOn f (closedBall 0 1)) (hfO : MapsTo f (closedBall 0 1) ({x | h x = 0} ∩ O))
    (hV : IsOpen V) (hne : (({x | h x = 0} ∩ O) ∩ V).Nonempty) :
    ∃ Ψ c, IsMoveIn h O Ψ ∧ IsPlaneIn h c ∧ MapsTo c (closedBall 0 2) V ∧
      MapsTo (Ψ ∘ f) (closedBall 0 1) (c '' closedBall 0 1) := by
  obtain ⟨c, hc, hcO, hfc⟩ := exists_isPlaneIn hh hreg hO hf hfi hfO
  obtain ⟨y, hyE, hyV⟩ := hne
  obtain ⟨Λ, hΛ, hΛy⟩ := exists_isMoveIn hh hreg hO hE (x := c 0)
    ⟨hc.apply_eq 0, hcO (mem_range_self 0)⟩ hyE
  obtain ⟨S, hS, -, hSW⟩ := (hc.comp_smul two_ne_zero).exists_shrink hh hreg hO
    (fun z _ => hcO (mem_range_self _)) (hV.preimage Λ.continuous)
    (by rw [mem_preimage, smul_zero, hΛy]; exact hyV)
  refine ⟨S.trans Λ, (S.trans Λ) ∘ c, hS.trans hΛ, hc.comp_move (hS.trans hΛ), fun z hz => ?_,
    fun z hz => ?_⟩
  · have := hSW (x := (2⁻¹ : ℝ) • z) (by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_smul, norm_inv, Real.norm_ofNat]
      linarith)
    rwa [comp_apply, smul_inv_smul₀ two_ne_zero] at this
  · obtain ⟨w, hw, hwz⟩ := hfc (mem_image_of_mem f hz)
    exact ⟨w, hw, congrArg (S.trans Λ) hwz⟩

/-- **A disc returned with a number of turns.**  Where a map to the circle is constant on an open
set, a disc of a plane there is moved back into the set such that its values turn a given number of
times. -/
theorem IsPlaneIn.exists_return (hc : IsPlaneIn h c) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hφ : Continuous φ)
    (h1 : ∀ x, 0 ≤ h x → ‖φ x‖ = 1) (hO : IsOpen O)
    (hC : IsPreconnected {p : N × ℝ | p.1 ∈ {x | h x = 0} ∩ O ∧ (Circle.exp p.2 : ℂ) = φ p.1})
    (hV : IsOpen V) (hVO : V ⊆ O) (hcV : MapsTo c (closedBall 0 2) V) {θ : ℝ}
    (hφV : ∀ x ∈ V, φ x = (Circle.exp θ : ℂ)) (m : ℤ) :
    ∃ T u, IsTurnIn h φ O T u ∧ MapsTo (T ∘ c) (closedBall 0 1) V ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, u (c z) = m * (2 * π) := by
  have h0V : c 0 ∈ V := hcV (mem_closedBall_self zero_le_two)
  have hC0 (n : ℤ) : (c 0, θ + n * (2 * π)) ∈
      {p : N × ℝ | p.1 ∈ {x | h x = 0} ∩ O ∧ (Circle.exp p.2 : ℂ) = φ p.1} :=
    ⟨⟨hc.apply_eq 0, hVO h0V⟩, by
      rw [hφV _ h0V, Circle.exp_eq_exp.2 ⟨n, rfl⟩]⟩
  obtain ⟨Λ, w, hΛ, hΛ0, hw0⟩ :=
    exists_isTurnIn hh hreg hφ h1 hO hC (fun p hp => hp) (hC0 0) (hC0 m)
  obtain ⟨S, hS, hS0, hSW⟩ := hc.exists_shrink hh hreg hV hcV (hV.inter (hV.preimage Λ.continuous))
    ⟨h0V, by rw [mem_preimage, hΛ0]; exact h0V⟩
  have hS' : IsTurnIn h φ O S 0 := ⟨hS.mono hVO, continuousOn_const, fun _ _ => rfl, fun x _ => by
    rw [Pi.zero_apply, Circle.exp_zero, Circle.coe_one, mul_one]
    by_cases hx : x ∈ V
    · rw [hφV x hx, hφV _ (hS.mem_iff.2 hx)]
    · rw [hS.eq_self hx]⟩
  refine ⟨S.trans Λ, _, hS'.trans hΛ, fun z hz => (hSW hz).2, fun z hz => ?_⟩
  have hint : ∀ y ∈ (S ∘ c) '' closedBall 0 1, ∃ n : ℤ, w y / (2 * π) = n := by
    rintro _ ⟨v, hv, rfl⟩
    have h2 := hΛ.turn (S (c v)) ((hS.apply_eq _).trans (hc.apply_eq v)).ge
    rw [hφV (S (c v)) (hSW hv).1, hφV (Λ (S (c v))) (hSW hv).2, ← Circle.coe_mul,
      ← Circle.exp_add] at h2
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.ext h2)
    refine ⟨-n, ?_⟩
    rw [div_eq_iff (by positivity), comp_apply]
    push_cast
    linarith
  have := eq_of_isPreconnected_of_int (((convex_closedBall (0 : ℂ) 1).isPreconnected).image _
    (S.continuous.comp hc.contMDiff.continuous).continuousOn) ((hΛ.continuousOn.mono (by
      rintro _ ⟨v, -, rfl⟩
      exact ((hS.apply_eq _).trans (hc.apply_eq v)).ge)).div_const _) hint
    (mem_image_of_mem _ hz) (mem_image_of_mem _ (mem_closedBall_self zero_le_one))
  rw [div_left_inj' (by positivity), comp_apply, comp_apply, hS0, hw0] at this
  show (0 : N → ℝ) (c z) + w (S (c z)) = _
  rw [this, Pi.zero_apply]
  push_cast
  ring

end FurtherTheorems.ZeroSurgery
