/-
The lines of a fan near the surface and the discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanCurve
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.FanBall
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.NeatDisc
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SideAngle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PushOffTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ShearedPath

/-!
# The lines of a fan near the surface and the discs

A fan is a chart of the handlebody without the discs. Near the surface and the discs the part of a
line of the fan below a point is short, and the fan points away from the surface and the discs.

## Main results

* `exists_fanChart`: the chart.
* `eventually_of_notMem_fan`, `exists_pos_of_notMem_fan`: what holds where the fan arrives at a
  point of the surface or of a disc holds near this point.
* `eventually_below_fan`: the lines of the fan are short there.
* `exists_le_inner_surface`, `exists_le_mul_inner_disc`: the direction of the fan.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity fanInversion planeVelocity)
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

/-- The norm of an inverted point. -/
theorem norm_fanInversion (v : VecThree) : ‖fanInversion v‖ = ‖v‖⁻¹ := by
  by_cases hv : v = 0
  · simp [hv, fanInversion]
  · exact (fanInversion_fanInversion hv).1

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ e : EuclideanSpace ℝ (Fin 3) → M} {B S : Set M}
  {E F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ}

/-- **Where a fan arrives**: points of the open half space whose images approach a point of the
surface or of a disc accumulate at the boundary plane, unless the fan starts at this point. -/
theorem exists_le_nhdsWithin_of_fan [T2Space M] (hσ : σ ≠ 0) {c : VecThree} (hχ : ContinuousAt χ c)
    (hΘ : IsFan F B S γ σ (fun q => χ (c + q)) Θ) {b : M} (hb : b ∉ Θ '' {v | 0 < σ * v 2})
    (hbc : b ≠ χ c) {u : Ultrafilter VecThree} (hu : ↑u ≤ comap Θ (𝓝 b) ⊓ 𝓟 {v | 0 < σ * v 2}) :
    ∃ x : VecThree, x 2 = 0 ∧ Θ x = b ∧ ↑u ≤ 𝓝[{v | 0 < σ * v 2}] x := by
  have hopen : ∀ᶠ v in (u : Filter VecThree), 0 < σ * v 2 :=
    le_principal_iff.1 (hu.trans inf_le_right)
  have hlim : Tendsto Θ u (𝓝 b) := tendsto_iff_comap.2 (hu.trans inf_le_left)
  obtain ⟨hc, -, -, -, -, hfar, -⟩ := id hΘ
  obtain ⟨R, hR⟩ : ∃ R, closedBall (0 : VecThree) R ∈ u := by
    by_contra! hout
    have hinf : Tendsto (fun v : VecThree => ‖v‖) u atTop := tendsto_atTop.2 fun R => by
      filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 (hout R)] with v hv
      exact (not_le.1 fun h => hv (mem_closedBall_zero_iff.2 h)).le
    have h0 : Tendsto fanInversion u (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_fanInversion]
      exact tendsto_inv_atTop_zero.comp hinf
    have h1 : Tendsto (fun v => χ (c + fanInversion v)) u (𝓝 (χ c)) := by
      refine hχ.tendsto.comp ?_
      simpa using h0.const_add c
    refine hbc (tendsto_nhds_unique hlim (h1.congr' ?_))
    filter_upwards [hopen, hinf.eventually_ge_atTop 2] with v hv hv2
    exact (hfar v hv.le hv2).symm
  obtain ⟨x, -, hx⟩ := isCompact_iff_ultrafilter_le_nhds.1
    (isCompact_closedBall (0 : VecThree) R) u (le_principal_iff.2 hR)
  have hx' : (u : Filter VecThree) ≤ 𝓝[{v | 0 < σ * v 2}] x := le_inf hx (le_principal_iff.2 hopen)
  have hx0 : 0 ≤ σ * x 2 := ge_of_tendsto (((continuous_const.mul
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).tendsto x).mono_left hx)
    (hopen.mono fun v hv => hv.le)
  have hΘx : Θ x = b := tendsto_nhds_unique
    (((hc x hx0).mono_left (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le)).mono_left hx')
    hlim
  refine ⟨x, ?_, hΘx, hx'⟩
  by_contra hx2
  exact hb ⟨x, hx0.lt_of_ne' (mul_ne_zero hσ hx2), hΘx⟩

/-- What holds along a fan where it arrives at a point of the surface or of a disc holds near this
point, unless the fan starts there. -/
theorem eventually_of_notMem_fan [T2Space M] (hσ : σ ≠ 0) {c : VecThree} (hχ : ContinuousAt χ c)
    (hΘ : IsFan F B S γ σ (fun q => χ (c + q)) Θ) {b : M} (hb : b ∉ Θ '' {v | 0 < σ * v 2})
    (hbc : b ≠ χ c) {P : VecThree → Prop}
    (hP : ∀ x, x 2 = 0 → Θ x = b → ∀ᶠ v in 𝓝[{v | 0 < σ * v 2}] x, P v) :
    ∀ᶠ p in 𝓝 b, ∀ v, 0 < σ * v 2 → Θ v = p → P v := by
  have hlim : ∀ᶠ v in comap Θ (𝓝 b) ⊓ 𝓟 {v | 0 < σ * v 2}, P v :=
    mem_iff_ultrafilter.2 fun u hu => by
      obtain ⟨x, hx, hxb, hux⟩ := exists_le_nhdsWithin_of_fan hσ hχ hΘ hb hbc hu
      exact hux (hP x hx hxb)
  filter_upwards [eventually_comap.1 (eventually_inf_principal.1 hlim)] with p hp v hv hvp
  exact hp v hvp hv

/-- A function which is bounded below by positive numbers where a fan arrives at a point of the
surface or of a disc is bounded below by one of them near this point. -/
theorem exists_pos_of_notMem_fan [T2Space M] (hσ : σ ≠ 0) {c : VecThree} (hχ : ContinuousAt χ c)
    (hΘ : IsFan F B S γ σ (fun q => χ (c + q)) Θ) {b : M} (hb : b ∉ Θ '' {v | 0 < σ * v 2})
    (hbc : b ≠ χ c) {R : VecThree → ℝ}
    (hR : ∀ x, x 2 = 0 → Θ x = b → ∃ μ > 0, ∀ᶠ v in 𝓝[{v | 0 < σ * v 2}] x, μ ≤ R v) :
    ∃ m > 0, ∀ᶠ p in 𝓝 b, ∀ v, 0 < σ * v 2 → Θ v = p → m ≤ R v := by
  by_contra! hcon
  let L : ℕ → Filter VecThree := fun n =>
    comap Θ (𝓝 b) ⊓ 𝓟 {v | 0 < σ * v 2} ⊓ 𝓟 {v | R v < 1 / (n + 1)}
  have hL : ∀ n, (L n).NeBot := fun n => by
    refine frequently_mem_iff_neBot.1 fun hev => hcon (1 / (n + 1)) (by positivity) ?_
    filter_upwards [eventually_comap.1 (eventually_inf_principal.1 hev)] with p hp ⟨v, hv, hvp, hlt⟩
    exact hp v hvp hv hlt
  have hdir : Directed (· ≥ ·) L := directed_of_isDirected_le fun m n hmn =>
    inf_le_inf_left _ (principal_mono.2 fun v (hv : R v < 1 / (n + 1)) =>
      hv.trans_le (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hmn)))
  have := iInf_neBot_of_directed hdir hL
  let u := Ultrafilter.of (⨅ n, L n)
  have hu : ∀ n, (u : Filter VecThree) ≤ L n := fun n => (Ultrafilter.of_le _).trans (iInf_le L n)
  obtain ⟨x, hx, hxb, hux⟩ := exists_le_nhdsWithin_of_fan hσ hχ hΘ hb hbc ((hu 0).trans inf_le_left)
  obtain ⟨μ, hμ, hμR⟩ := hR x hx hxb
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hμ
  have h1 : ∀ᶠ v in (u : Filter VecThree), R v < 1 / (n + 1) :=
    le_principal_iff.1 ((hu n).trans inf_le_right)
  obtain ⟨v, hv1, hv2⟩ := ((hμR.filter_mono hux).and h1).exists
  exact (hv1.trans_lt hv2).not_gt hn

/-- **The lines of a fan are short near the surface and the discs**: the part of such a line below a
point near a point of the surface or of a disc stays near there. -/
theorem eventually_below_fan [T2Space M] (hσ : σ = 1 ∨ σ = -1) {c : VecThree}
    (hχ : ContinuousAt χ c) (hΘ : IsFan F B S γ σ (fun q => χ (c + q)) Θ) {b : M}
    (hb : b ∉ Θ '' {v | 0 < σ * v 2}) (hbc : b ≠ χ c) {O : Set M} (hO : O ∈ 𝓝 b) :
    ∀ᶠ p in 𝓝 b, ∀ v, 0 < σ * v 2 → Θ v = p →
      ∀ r : ℝ, 0 ≤ r → 0 < σ * (v - r • EuclideanSpace.single 2 σ : VecThree) 2 →
        Θ (v - r • EuclideanSpace.single 2 σ) ∈ O := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  refine eventually_of_notMem_fan hσ0 hχ hΘ hb hbc fun x hx hxb => ?_
  have h1 : Θ ⁻¹' O ∈ 𝓝[{v | 0 ≤ σ * v 2}] x :=
    hΘ.1 x (show 0 ≤ σ * x 2 by rw [hx, mul_zero]) (hxb ▸ hO)
  obtain ⟨ε, hε, hball⟩ := mem_nhdsWithin_iff.1 h1
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x hε)]
    with v hv hvx r hr hrv
  refine hball ⟨?_, hrv.le⟩
  rw [mem_ball, dist_eq_norm] at hvx ⊢
  refine lt_of_le_of_lt ?_ hvx
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  fin_cases i
  · simp
  · simp
  · have h2 : 0 < σ * v 2 - r := by
      have h3 : σ * (v - r • EuclideanSpace.single 2 σ : VecThree) 2 = σ * v 2 - r * (σ * σ) := by
        simp
        ring
      rwa [h3, hσ2, mul_one] at hrv
    have h3 : (v - r • EuclideanSpace.single 2 σ - x : VecThree) 2 = v 2 - r * σ := by simp [hx]
    have h4 : (v - x : VecThree) 2 = v 2 := by simp [hx]
    show (v - r • EuclideanSpace.single 2 σ - x : VecThree) 2 ^ 2 ≤ (v - x : VecThree) 2 ^ 2
    rw [h3, h4]
    have h5 : (v 2 - r * σ) ^ 2 = (σ * v 2 - r) ^ 2 := by linear_combination (r ^ 2 - v 2 ^ 2) * hσ2
    have h6 : v 2 ^ 2 = (σ * v 2) ^ 2 := by linear_combination (-v 2 ^ 2) * hσ2
    rw [h5, h6]
    exact pow_le_pow_left₀ h2.le (by linarith) 2

/-- The derivative of a function along a line of a fan. -/
theorem hasDerivAt_fanLine (E : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    {K : M → ℝ} {v : VecThree} {r : ℝ}
    (hΘ : MDifferentiableAt (𝓡 3) (𝓡 3) Θ (v + r • EuclideanSpace.single 2 σ))
    (hK : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) K (Θ (v + r • EuclideanSpace.single 2 σ))) :
    HasDerivAt (fun r : ℝ => K (Θ (v + r • EuclideanSpace.single 2 σ)))
      (σ * inner ℝ (gradVec E K (Θ (v + r • EuclideanSpace.single 2 σ)))
        (fanVelocity E Θ (v + r • EuclideanSpace.single 2 σ))) r := by
  have h1 : HasDerivAt (fun r : ℝ => v + r • (EuclideanSpace.single 2 σ : VecThree))
      (EuclideanSpace.single 2 σ) r := by
    simpa using ((hasDerivAt_id r).smul_const (EuclideanSpace.single 2 σ : VecThree)).const_add v
  have h2 := (mdifferentiableAt_iff_differentiableAt.1
    (hK.comp _ hΘ)).hasFDerivAt.comp_hasDerivAt r h1
  refine h2.congr_deriv ?_
  have h3 : fderiv ℝ (K ∘ Θ) (v + r • EuclideanSpace.single 2 σ) (EuclideanSpace.single 2 1) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) K (Θ (v + r • EuclideanSpace.single 2 σ))
        (mfderiv (𝓡 3) (𝓡 3) Θ (v + r • EuclideanSpace.single 2 σ) (EuclideanSpace.single 2 1)) :=
    congrArg (fun L : VecThree →L[ℝ] ℝ => L (EuclideanSpace.single 2 1))
      (mfderiv_eq_fderiv.symm.trans (mfderiv_comp _ hK hΘ))
  have h4 : EuclideanSpace.single 2 σ = σ • (EuclideanSpace.single 2 1 : VecThree) := by
    ext i
    fin_cases i <;> simp
  have h5 : fderiv ℝ (K ∘ Θ) (v + r • EuclideanSpace.single 2 σ) (EuclideanSpace.single 2 σ) =
      σ * fderiv ℝ (K ∘ Θ) (v + r • EuclideanSpace.single 2 σ) (EuclideanSpace.single 2 1) := by
    rw [← smul_eq_mul, ← map_smul]
    exact congrArg _ h4
  rw [h5, h3, mfderiv_eq_inner_gradVec E, real_inner_comm]
  rfl

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A fan is a chart** of the handlebody without the discs. -/
theorem exists_fanChart (hΘ : IsFan F B S γ σ e Θ) :
    ∃ w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, w.source = Θ '' {v | 0 < σ * v 2} ∧
      w.target = {v | 0 < σ * v 2} ∧ ∀ v, w.symm v = Θ v := by
  obtain ⟨-, hsm, hinj, hbij, -⟩ := hΘ
  have hsm' : ∀ v, 0 < σ * v 2 → ContMDiffAt (𝓡 3) (𝓡 3) ∞ Θ v := fun v hv =>
    (hsm v hv).contMDiffAt ((isOpen_half σ).mem_nhds hv)
  let θ : OpenPartialHomeomorph VecThree M := .ofContinuousOpenRestrict
    (hinj.toPartialEquiv Θ _) hsm.continuousOn (isOpenMap_iff_nhds_le.2 fun v => by
      have h1 : map Subtype.val (𝓝 v) = 𝓝 (v : VecThree) := map_nhds_subtype_coe_eq_nhds v.2
        ((isOpen_half σ).mem_nhds v.2)
      have h2 := map_nhds_eq_of_bijective_mfderiv ((hsm' v v.2).of_le (by simp)) (hbij v v.2)
      rw [← h1, map_map] at h2
      exact h2.ge) (isOpen_half σ)
  refine ⟨θ.symm, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (fun q hq =>
    ContMDiffAt.contMDiffWithinAt ?_) hsm, rfl, rfl, fun v => rfl⟩
  have hv : 0 < σ * θ.symm q 2 := θ.map_target hq
  have hloc := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (eventually_of_mem ((isOpen_half σ).mem_nhds hv)
      fun w hw => hsm' w hw) (hbij _ hv)
  have h1 := hloc.localInverse_contMDiffAt
  have h2 := hloc.localInverse_eventuallyEq_right
  have h3 := hloc.localInverse_left_inv hloc.localInverse_mem_target
  rw [show Θ (θ.symm q) = q from θ.right_inv hq] at h1 h2 h3
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h2, h1.continuousAt.preimage_mem_nhds
    (h3.symm ▸ (isOpen_half σ).mem_nhds hv)] with x hx hx'
  exact (congrArg θ.symm hx.symm).trans (θ.left_inv hx')

/-- The lengths of tangent vectors in two framings are comparable near a point. -/
theorem exists_norm_symm_le (hE : IsFraming o E) (hF : IsFraming o F) (p : M) :
    ∃ C > 0, ∀ᶠ q in 𝓝 p, ∀ w : TangentSpace (𝓡 3) q, ‖(E q).symm w‖ ≤ C * ‖(F q).symm w‖ := by
  let A : M → Fin 3 → VecThree := fun q i => (E q).symm (F q (EuclideanSpace.single i 1))
  have hA : Continuous fun q => ∑ i, ‖A q i‖ := continuous_finsetSum _ fun i _ =>
    (hE.continuous_symm.comp (hF.1.comp (Continuous.prodMk_left _))).norm
  refine ⟨∑ i, ‖A p i‖ + 1, by positivity, ?_⟩
  filter_upwards [hA.continuousAt.eventually (gt_mem_nhds (lt_add_one _))] with q hq w
  obtain ⟨ξ, rfl⟩ := (F q).surjective w
  have h1 : ξ = ∑ i, ξ i • (EuclideanSpace.single i 1 : VecThree) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  have h2 : (E q).symm (F q ξ) = ∑ i, ξ i • A q i := by
    conv_lhs => rw [h1]
    simp only [A, map_smul, map_sum]
  rw [h2, (F q).symm_apply_apply]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hq.le (norm_nonneg ξ)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ i) (norm_nonneg _)

/-- **A fan points away from the surface**, also near the circles but not near their base points. -/
theorem exists_le_inner_surface [T2Space M] (hσ : σ = 1 ∨ σ = -1) (hE : IsFraming o E)
    (hF : IsFraming o F) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {c : VecThree} (hχ : ContinuousAt χ c)
    (hΘ : IsFan F {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (c + q)) Θ) {p : M}
    (hp : h p = 0) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hpc : p ≠ χ c) (hγ : ∀ j, p ≠ γ j 1) :
    ∃ m > 0, ∀ᶠ q in 𝓝 p, ∀ v, 0 < σ * v 2 → Θ v = q →
      m * ‖fanVelocity E Θ v‖ ≤ inner ℝ (gradVec E h q) (fanVelocity E Θ v) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨ψ, hψ, rfl⟩ := exists_isSurfaceChart o hh hp hreg
  obtain ⟨C, hC, hCE⟩ := exists_norm_symm_le hE hF (ψ 0)
  have hN : gradVec F h (ψ 0) ≠ 0 := gradVec_ne_zero hreg
  have hN0 : 0 < ‖gradVec F h (ψ 0)‖ := norm_pos_iff.2 hN
  have hb : ψ 0 ∉ Θ '' {v | 0 < σ * v 2} := fun hb => by
    obtain ⟨-, -, -, -, ⟨d, -, -, hop, -⟩, -⟩ := id hΘ
    exact (hop.subset hb).1.2 (by simp [hp])
  have hev := eventually_of_notMem_fan hσ0 hχ hΘ hb hpc (P := fun v =>
      ‖gradVec F h (ψ 0)‖ / 2 < inner ℝ (gradVec F h (Θ v))
        (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v)) fun x hx hxp => by
    have h1 := tendsto_fanVelocity hF hh hσ hψ hΘ (y := 0) (by simp) hγ hN hx hxp
    have h2 : Tendsto Θ (𝓝[{v | 0 < σ * v 2}] x) (𝓝 (ψ 0)) := hxp ▸
      (hΘ.1 x (show 0 ≤ σ * x 2 by rw [hx, mul_zero])).mono_left
        (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le)
    refine ((((continuous_gradVec hF hh).tendsto _).comp h2).inner h1).eventually (lt_mem_nhds ?_)
    nth_rw 2 [← norm_smul_unitNormal hN]
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitNormal hN]
    linarith
  refine ⟨‖gradVec F h (ψ 0)‖ / 2 / C, by positivity, ?_⟩
  filter_upwards [hev, hCE] with q hq hqE v hv hvq
  subst hvq
  have h1 := hq v hv rfl
  have h2 : fanVelocity F Θ v ≠ 0 := fanVelocity_ne_zero (hΘ.2.2.2.1 v hv).1
  rw [real_inner_smul_right, inv_mul_eq_div, lt_div_iff₀ (norm_pos_iff.2 h2)] at h1
  have h3 : inner ℝ (gradVec E h (Θ v)) (fanVelocity E Θ v) =
      inner ℝ (gradVec F h (Θ v)) (fanVelocity F Θ v) :=
    inner_gradVec_symm (mfderiv (𝓡 3) (𝓡 3) Θ v (EuclideanSpace.single 2 1))
  rw [h3]
  refine le_trans ?_ h1.le
  rw [div_mul_eq_mul_div, div_le_iff₀ hC, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_comm]
  exact hqE (mfderiv (𝓡 3) (𝓡 3) Θ v (EuclideanSpace.single 2 1))

/-- A vector which is transverse to a plane is not orthogonal to the normal of the plane. -/
theorem inner_ne_zero_of_transverse {L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] VecThree} {G ν : VecThree}
    (hG : G ≠ 0) (hL : ∀ w, inner ℝ G (L w) = 0) (hν : ν ≠ 0)
    (h : ∀ (w : EuclideanSpace ℝ (Fin 2)) (r : ℝ), L w = r • ν → w = 0) : inner ℝ G ν ≠ 0 := by
  intro h0
  let T : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] VecThree := L.coprod (LinearMap.toSpanSingleton ℝ _ ν)
  have hT : Injective T := (injective_iff_map_eq_zero T).2 fun q hq => by
    have h1 : L q.1 + q.2 • ν = 0 := hq
    have h2 : q.1 = 0 := h q.1 (-q.2) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1)
    rw [h2, map_zero, zero_add, smul_eq_zero] at h1
    exact Prod.ext h2 (h1.resolve_right hν)
  obtain ⟨q, hq⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hT G
  refine hG (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
  nth_rw 2 [← hq]
  change inner ℝ G (L q.1 + q.2 • ν) = 0
  rw [inner_add_right, hL, real_inner_smul_right, h0, mul_zero, add_zero]

/-- A sign against a multiple of a number. -/
theorem le_sign_mul_of_lt {σ μ K I : ℝ} (hσ : σ = 1 ∨ σ = -1) (h1 : 0 < σ * μ * K)
    (h2 : |μ| / 2 * |μ| < μ * I) : |μ| / 2 ≤ SignType.sign K * (σ * I) := by
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · rw [sign_neg hK]
    rcases hσ with rfl | rfl <;> rcases abs_cases μ with h | h <;> simp <;> nlinarith
  · simp at h1
  · rw [sign_pos hK]
    rcases hσ with rfl | rfl <;> rcases abs_cases μ with h | h <;> simp <;> nlinarith

/-- **A fan points away from the discs.** -/
theorem exists_le_mul_inner_disc [T2Space M] (hσ : σ = 1 ∨ σ = -1) (hE : IsFraming o E)
    (hF : IsFraming o F) {c : VecThree} (hχ : ContinuousAt χ c)
    (hΘ : IsFan F B S γ σ (fun q => χ (c + q)) Θ) {p : M} (hpS : p ∉ S) (hpc : p ≠ χ c)
    (hγ : ∀ j, p ≠ γ j 1) (hp : p ∉ Θ '' {v | 0 < σ * v 2}) {K : M → ℝ}
    (hK : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 K p) (hdK : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) K p ≠ 0)
    (hK0 : ∀ᶠ q in 𝓝 p, K q = 0 ↔ q ∉ Θ '' {v | 0 < σ * v 2}) :
    ∃ m > 0, ∀ᶠ q in 𝓝 p, ∀ v, 0 < σ * v 2 → Θ v = q →
      m * |K q| * ‖fanVelocity E Θ v‖ ≤
        K q * (σ * inner ℝ (gradVec E K q) (fanVelocity E Θ v)) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨C, hC, hCE⟩ := exists_norm_symm_le hE hF p
  have hG0 : gradVec F K p ≠ 0 := gradVec_ne_zero hdK
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hc, hsm, -, hbij, ⟨d, -, -, hop, hplane⟩, -, -, harr, -⟩ := id hΘ
  -- the direction of the fan where it arrives
  have hlim : ∀ x, x 2 = 0 → Θ x = p → ∃ μ : ℝ, μ ≠ 0 ∧
      Tendsto (fun v => inner ℝ (gradVec F K (Θ v)) (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v))
        (𝓝[{v | 0 < σ * v 2}] x) (𝓝 μ) := fun x hx hxp => by
    obtain ⟨ν, hν, -, -, hdisc⟩ := harr x hx (hxp ▸ hγ)
    obtain ⟨hP, hPν⟩ := hdisc (hxp ▸ hpS)
    have := neBot_nhdsWithin_half hσ0 (show 0 ≤ σ * x 2 by rw [hx, mul_zero])
    have hν1 : ‖ν‖ = 1 := by
      refine tendsto_nhds_unique hν.norm (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (fanVelocity_ne_zero (hbij v hv).1))]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[x 0, x 1]
    let P : EuclideanSpace ℝ (Fin 2) → M := fun p => Θ !₂[p 0, p 1, 0]
    have hPy : P y = p := by
      rw [← hxp]
      refine congrArg Θ ?_
      ext i
      fin_cases i <;> simp [y, hx]
    have hKP : K ∘ P =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hP.continuousAt.eventually (hPy.symm ▸ hK0)] with z hz
      refine hz.2 fun hU => ?_
      have h1 := hop.subset hU
      exact (hplane (mem_image_of_mem Θ (show (!₂[z 0, z 1, 0] : VecThree) 2 = 0 by simp))).elim
        (fun h2 => h1.1.2 h2.2) h1.2
    have hKp : ∀ q, q = P y → ∀ w : VecThree, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) K q : VecThree →L[ℝ] ℝ) w =
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) K (P y) : VecThree →L[ℝ] ℝ) w := by
      rintro _ rfl w
      rfl
    have hzero : ∀ w, inner ℝ (gradVec F K (Θ x)) (planeVelocity F Θ x w) = 0 := fun w => by
      have h1 := mfderiv_comp y ((hPy.symm ▸ hK).mdifferentiableAt (by simp))
        (hP.mdifferentiableAt (by simp))
      rw [hKP.mfderiv_eq, mfderiv_const] at h1
      have h2 := mfderiv_eq_inner_gradVec F K (Θ x) (mfderiv (𝓡 2) (𝓡 3) P y w)
      rw [real_inner_comm] at h2
      refine h2.symm.trans ((hKp _ (hxp.trans hPy.symm) _).trans ?_)
      exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L w) h1).symm
    have h2 : Tendsto Θ (𝓝[{v | 0 < σ * v 2}] x) (𝓝 p) := hxp ▸
      (hΘ.1 x (show 0 ≤ σ * x 2 by rw [hx, mul_zero])).mono_left
        (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le)
    refine ⟨inner ℝ (gradVec F K p) ν, ?_, ((continuousAt_gradVec hF hK).tendsto.comp h2).inner hν⟩
    refine inner_ne_zero_of_transverse (L := (F (Θ x)).symm.toLinearMap ∘ₗ
      (mfderiv (𝓡 2) (𝓡 3) P y : EuclideanSpace ℝ (Fin 2) →L[ℝ] VecThree).toLinearMap) hG0
      (fun w => ?_) (norm_ne_zero_iff.1 (by rw [hν1]; exact one_ne_zero)) hPν
    rw [← hxp]
    exact hzero w
  have hKp : K p = 0 := hK0.self_of_nhds.2 hp
  have hKd : ∀ᶠ q in 𝓝 p, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) K q := by
    obtain ⟨O, hO, hKO⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hK
    filter_upwards [interior_mem_nhds.2 hO] with q hq
    exact (hKO.contMDiffAt (mem_interior_iff_mem_nhds.1 hq)).mdifferentiableAt (by simp)
  obtain ⟨m, hm, hmR⟩ := exists_pos_of_notMem_fan hσ0 hχ hΘ hp hpc
      (R := fun v => SignType.sign (K (Θ v)) * (σ * inner ℝ (gradVec F K (Θ v))
        (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v))) fun x hx hxp => by
    obtain ⟨μ, hμ, hμx⟩ := hlim x hx hxp
    have hx0 : 0 ≤ σ * x 2 := by rw [hx, mul_zero]
    have h2 : Tendsto Θ (𝓝[{v | 0 < σ * v 2}] x) (𝓝 p) := hxp ▸
      (hΘ.1 x hx0).mono_left (nhdsWithin_mono x fun v (hv : 0 < σ * v 2) => hv.le)
    have h3 := hμx.eventually (Metric.ball_mem_nhds μ (half_pos (abs_pos.2 hμ)))
    obtain ⟨ε, hε, hball⟩ := mem_nhdsWithin_iff.1 ((h2.eventually (hK0.and hKd)).and h3)
    -- the sign of the function on the part of the half space near the point
    have hin : ∀ s ∈ Ioo 0 ε, x + s • EuclideanSpace.single 2 σ ∈ ball x ε ∩ {v | 0 < σ * v 2} :=
        fun s hs => by
      have h4 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, PiLp.norm_single,
          Real.norm_eq_abs, Real.norm_eq_abs, h4, mul_one, abs_of_pos hs.1]
        exact hs.2
      · show 0 < σ * (x + s • EuclideanSpace.single 2 σ : VecThree) 2
        have h5 : σ * (x + s • EuclideanSpace.single 2 σ : VecThree) 2 = s * (σ * σ) := by
          simp [hx]
          ring
        rw [h5, hσσ, mul_one]
        exact hs.1
    have hder : ∀ s ∈ Ioo 0 ε, HasDerivAt (fun s : ℝ => K (Θ (x + s • EuclideanSpace.single 2 σ)))
        (σ * inner ℝ (gradVec F K (Θ (x + s • EuclideanSpace.single 2 σ)))
          (fanVelocity F Θ (x + s • EuclideanSpace.single 2 σ))) s := fun s hs => by
      have h4 := hin s hs
      exact hasDerivAt_fanLine F (((hsm _ h4.2).contMDiffAt
        ((isOpen_half σ).mem_nhds h4.2)).mdifferentiableAt (by simp)) (hball h4).1.2
    have h0 : x + (0 : ℝ) • EuclideanSpace.single 2 σ = x := by simp
    have hcont : ContinuousOn (fun s : ℝ => K (Θ (x + s • EuclideanSpace.single 2 σ)))
        (Icc 0 (ε / 2)) := fun s hs => by
      rcases hs.1.eq_or_lt with rfl | hs0
      · have h4 : ContinuousWithinAt (fun s : ℝ => x + s • (EuclideanSpace.single 2 σ : VecThree))
            (Icc 0 (ε / 2)) 0 := by fun_prop
        have h5 : ContinuousWithinAt (fun s : ℝ => Θ (x + s • EuclideanSpace.single 2 σ))
            (Icc 0 (ε / 2)) 0 := ContinuousWithinAt.comp (g := Θ) (t := {v | 0 ≤ σ * v 2})
          (hc _ (by rw [h0]; exact hx0)) h4 fun s hs => by
            rcases hs.1.eq_or_lt with rfl | hs0
            · rw [h0]
              exact hx0
            · exact le_of_lt (show 0 < σ * _ from (hin s ⟨hs0, by linarith [hs.2]⟩).2)
        exact ContinuousAt.comp_continuousWithinAt (g := K) (by rw [h0, hxp]; exact hK.continuousAt)
          h5
      · exact (hder s ⟨hs0, by linarith [hs.2]⟩).continuousAt.continuousWithinAt
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope _ _ (half_pos hε) hcont fun s hs =>
      hder s ⟨hs.1, by linarith [hs.2]⟩
    rw [h0, hxp, hKp, sub_zero, sub_zero] at hslope
    -- the function has there the sign of the limit
    have hinner : ∀ v ∈ ball x ε ∩ {v | 0 < σ * v 2}, |μ| / 2 * |μ| <
        μ * inner ℝ (gradVec F K (Θ v)) (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v) := by
      intro v hv
      have h4 := (hball hv).2
      rw [Real.dist_eq] at h4
      have h5 := neg_abs_le (μ * (inner ℝ (gradVec F K (Θ v))
        (‖fanVelocity F Θ v‖⁻¹ • fanVelocity F Θ v) - μ))
      rw [abs_mul] at h5
      nlinarith [abs_pos.2 hμ, abs_mul_abs_self μ]
    have hpos : 0 < σ * μ * K (Θ (x + (ε / 2) • EuclideanSpace.single 2 σ)) := by
      have h4 := hin s ⟨hs.1, by linarith [hs.2]⟩
      have h5 : 0 < ‖fanVelocity F Θ (x + s • EuclideanSpace.single 2 σ)‖⁻¹ :=
        inv_pos.2 (norm_pos_iff.2 (fanVelocity_ne_zero (hbij _ h4.2).1))
      have h6 := (by positivity : 0 ≤ |μ| / 2 * |μ|).trans_lt (hinner _ h4)
      rw [real_inner_smul_right, mul_left_comm] at h6
      have h7 := (mul_pos_iff_of_pos_left h5).1 h6
      rw [eq_div_iff (half_pos hε).ne'] at hslope
      rw [← hslope]
      have h8 : σ * μ * (σ * inner ℝ (gradVec F K (Θ (x + s • EuclideanSpace.single 2 σ)))
          (fanVelocity F Θ (x + s • EuclideanSpace.single 2 σ)) * (ε / 2)) = ε / 2 * (μ * inner ℝ
          (gradVec F K (Θ (x + s • EuclideanSpace.single 2 σ)))
          (fanVelocity F Θ (x + s • EuclideanSpace.single 2 σ))) := by
        linear_combination (μ * inner ℝ (gradVec F K (Θ (x + s • EuclideanSpace.single 2 σ)))
          (fanVelocity F Θ (x + s • EuclideanSpace.single 2 σ)) * (ε / 2)) * hσσ
      rw [h8]
      positivity
    have hpos' : ∀ v ∈ ball x ε ∩ {v | 0 < σ * v 2}, 0 < σ * μ * K (Θ v) := fun v hv => by
      by_contra! hneg
      have hconv : IsPreconnected (ball x ε ∩ {v : VecThree | 0 < σ * v 2}) := by
        refine ((convex_ball x ε).inter fun v (hv : 0 < σ * v 2) w (hw : 0 < σ * w 2) a b ha hb
          hab => ?_).isPreconnected
        show 0 < σ * (a • v + b • w : VecThree) 2
        have h4 : σ * (a • v + b • w : VecThree) 2 = a * (σ * v 2) + b * (σ * w 2) := by
          simp
          ring
        rw [h4]
        rcases ha.eq_or_lt with rfl | ha
        · rw [zero_add] at hab
          rwa [zero_mul, zero_add, hab, one_mul]
        · positivity
      have hcon : ContinuousOn (fun v => σ * μ * K (Θ v)) (ball x ε ∩ {v | 0 < σ * v 2}) :=
        continuousOn_const.mul fun v hv => ((hball hv).1.2.continuousAt.comp_continuousWithinAt
          ((hc v (le_of_lt (show 0 < σ * v 2 from hv.2))).mono fun w hw =>
            le_of_lt (show 0 < σ * w 2 from hw.2)))
      obtain ⟨w, hw, hw0⟩ := hconv.intermediate_value hv
        (hin (ε / 2) ⟨half_pos hε, by linarith⟩) hcon ⟨hneg, hpos.le⟩
      have h4 : K (Θ w) = 0 := (mul_eq_zero.1 hw0).resolve_left (mul_ne_zero hσ0 hμ)
      exact (hball hw).1.1.1 h4 (mem_image_of_mem Θ hw.2)
    refine ⟨|μ| / 2, by positivity, mem_nhdsWithin_iff.2 ⟨ε, hε, fun v hv => ?_⟩⟩
    exact le_sign_mul_of_lt hσ (hpos' v hv) (hinner v hv)
  refine ⟨m / C, div_pos hm hC, ?_⟩
  filter_upwards [hmR, hCE] with q hq hqE v hv hvq
  subst hvq
  have h1 := hq v hv rfl
  have h2 : 0 < ‖fanVelocity F Θ v‖ := norm_pos_iff.2 (fanVelocity_ne_zero (hbij v hv).1)
  have h3 : inner ℝ (gradVec E K (Θ v)) (fanVelocity E Θ v) =
      inner ℝ (gradVec F K (Θ v)) (fanVelocity F Θ v) :=
    inner_gradVec_symm (mfderiv (𝓡 3) (𝓡 3) Θ v (EuclideanSpace.single 2 1))
  have h4 : ‖fanVelocity E Θ v‖ ≤ C * ‖fanVelocity F Θ v‖ :=
    hqE (mfderiv (𝓡 3) (𝓡 3) Θ v (EuclideanSpace.single 2 1))
  have h5 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ |K (Θ v)| * ‖fanVelocity F Θ v‖)
  rw [real_inner_smul_right] at h5
  have h6 : SignType.sign (K (Θ v)) * (σ * (‖fanVelocity F Θ v‖⁻¹ * inner ℝ (gradVec F K (Θ v))
      (fanVelocity F Θ v))) * (|K (Θ v)| * ‖fanVelocity F Θ v‖) = K (Θ v) * (σ * inner ℝ
      (gradVec F K (Θ v)) (fanVelocity F Θ v)) := by
    have h7 : (SignType.sign (K (Θ v)) : ℝ) * |K (Θ v)| = K (Θ v) := sign_mul_abs _
    have h8 := inv_mul_cancel₀ h2.ne'
    linear_combination (σ * inner ℝ (gradVec F K (Θ v)) (fanVelocity F Θ v) *
      (‖fanVelocity F Θ v‖⁻¹ * ‖fanVelocity F Θ v‖)) * h7 +
      K (Θ v) * σ * inner ℝ (gradVec F K (Θ v)) (fanVelocity F Θ v) * h8
  rw [h3, ← h6]
  refine le_trans ?_ h5
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hC]
  have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ m * |K (Θ v)|)
  linarith

end FurtherProofs.KuperbergFramed
