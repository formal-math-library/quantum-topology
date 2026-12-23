/-
Hamiltonian flows on regular fibres consist of exact symplectomorphisms.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Flow
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Liouville

/-!
# Hamiltonian flows are exact

The maps of a Hamiltonian flow on a regular fibre are smooth, with smooth inverses, and change the
Liouville form by differentials of functions.

## Main results

* `SeidelSmith.IsRegularFibre.contDiffOn_flow`: a Hamiltonian flow is smooth.
* `SeidelSmith.IsRegularFibre.isExactSymplectomorphism_of_exact`: a diffeomorphism of the fibre that
  changes the Liouville form by a differential is an exact symplectomorphism.
* `SeidelSmith.IsRegularFibre.isExactSymplectomorphism_flow`: the maps of a Hamiltonian flow are.
-/

open EmbeddedKahler Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.IsRegularFibre

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : E → W} {Y : Set E} (h : IsRegularFibre G Y)
include h

/-- **Hamiltonian flows are smooth** in time and starting point. -/
theorem contDiffOn_flow {H : ℝ → E → ℝ} {Φ : ℝ → E → E} (hΦ : IsExactHamiltonianIsotopy Y H Φ) :
    ContDiffOn ℝ ∞ (uncurry Φ) (Icc 0 1 ×ˢ Y) := by
  obtain ⟨H, hH, hΦ, -⟩ := h.exists_contDiff_hamiltonian hΦ
  rintro ⟨s, y⟩ ⟨hs, hy⟩
  obtain ⟨χ, Θ, N, V, hΘ, -, -, hV, hyV, -, hΦΘ⟩ := h.exists_eq_cutoffFlow hH hΦ hy
  have h1 : ContDiff ℝ ∞ fun p : ℝ × E => Θ 0 p.1 p.2 := hΘ.contDiff.comp (contDiff_prodMk_right 0)
  refine h1.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq ?_ (hΦΘ y hyV hy s hs)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((hV.preimage continuous_snd).mem_nhds hyV)] with p hp hpV
  exact hΦΘ p.2 hpV hp.2 p.1 hp.1

/-- **Exact maps are symplectomorphisms.** -/
theorem isExactSymplectomorphism_of_exact {f g : E → E} {k : E → ℝ} (hf : ContDiffOn ℝ ∞ f Y)
    (hg : ContDiffOn ℝ ∞ g Y) (hk : ContDiffOn ℝ ∞ k Y) (hfY : MapsTo f Y Y) (hgY : MapsTo g Y Y)
    (hinv : InvOn g f Y Y)
    (hθ : ∀ y ∈ Y, ∀ v ∈ tangent Y y,
      liouvilleForm (f y) (fderivWithin ℝ f Y y v) - liouvilleForm y v = fderivWithin ℝ k Y y v) :
    IsExactSymplectomorphism Y f := by
  refine ⟨h.isSymplecticSubmanifold, hf, ⟨g, hinv, hg⟩, fun y hy v hv w hw => ?_, ⟨k, hk, hθ⟩,
    hinv.bijOn hfY hgY⟩
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  obtain ⟨F, hF, hFf⟩ := h.exists_contDiff_extension hf
  obtain ⟨κ, hκ, hκk⟩ := h.exists_contDiff_extension hk
  have hFd := hF.differentiable (by simp)
  have hκd := hκ.differentiable (by simp)
  rw [h.mem_tangent_iff hy] at hv hw
  have hGy := (h.mem_iff y).1 hy
  obtain ⟨R, hR⟩ := h.exists_rightInverse hGy
  have := FiniteDimensional.complete ℂ E
  obtain ⟨U, r, hU, hyU, hr, hr0, hr1, hr'⟩ := exists_localRetraction h.contDiff hGy hR
  have hrd : ∀ q ∈ U, ContDiffAt ℝ ∞ r q := fun q hq => hr.contDiffAt (hU.mem_nhds hq)
  have hry : r y = y := hr1 y hyU hGy
  have hrv : ∀ v, fderiv ℂ G y v = 0 → fderiv ℝ r y v = v := fun v hv => by
    rw [hr', h.fderiv_real]
    simp [hv]
  have hfw : ∀ z ∈ Y, ∀ v, fderiv ℂ G z v = 0 →
      (⟪F z, fderiv ℝ F z v⟫_ℂ).im / 2 - (⟪z, v⟫_ℂ).im / 2 = fderiv ℝ κ z v := fun z hz v hv => by
    rw [← h.fderivWithin_apply (hFd z) (eventually_nhdsWithin_of_forall hFf) hz hv,
      ← h.fderivWithin_apply (hκd z) (eventually_nhdsWithin_of_forall hκk) hz hv, hFf z hz]
    exact hθ z hz v ((h.mem_tangent_iff hz).2 hv)
  have h3 := im_inner_eq_of_exact (u := r) (u' := F ∘ r) (k := κ ∘ r) (p := y)
    ((hrd y hyU).of_le h2) ((hF.contDiffAt.comp y (hrd y hyU)).of_le h2)
    ((hκ.contDiffAt.comp y (hrd y hyU)).of_le h2) ?_ v w
  · rw [fderiv_comp y (hFd _) ((hrd y hyU).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hrv v hv, hrv w hw, hry] at h3
    rw [h.fderivWithin_apply (hFd y) (eventually_nhdsWithin_of_forall hFf) hy hv,
      h.fderivWithin_apply (hFd y) (eventually_nhdsWithin_of_forall hFf) hy hw]
    exact h3
  · filter_upwards [hU.mem_nhds hyU] with q hq w'
    have hrq := (hrd q hq).differentiableAt (by simp)
    have hz : r q ∈ Y := (h.mem_iff _).2 (hr0 q hq)
    have h4 : fderiv ℂ G (r q) (fderiv ℝ r q w') = 0 := by
      have h5 : G ∘ r =ᶠ[𝓝 q] fun _ => 0 := by
        filter_upwards [hU.mem_nhds hq] with z hz
        exact hr0 z hz
      have h6 := congrArg (fun L : E →L[ℝ] W => L w') h5.fderiv_eq
      rw [fderiv_comp q (h.contDiff.differentiable (by simp) _) hrq, h.fderiv_real] at h6
      simpa using h6
    rw [fderiv_comp q (hFd _) hrq, fderiv_comp q (hκd _) hrq]
    exact hfw _ hz _ h4

/-- The function whose differential is the change of the Liouville form under the map `Φ s` of a
Hamiltonian flow. -/
def flowPrimitive {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] (G : E → W)
    (H : ℝ → E → ℝ) (Φ : ℝ → E → E) (s : ℝ) (y : E) : ℝ :=
  ∫ t in (0 : ℝ)..1, ((⟪Φ (s * t) y, s • hamiltonianField G (Φ (s * t) y)
    (fderiv ℝ (H (s * t)) (Φ (s * t) y))⟫_ℂ).im / 2 + s * H (s * t) (Φ (s * t) y))

/-- Cartan's formula for Hamiltonian flows, at one point. -/
theorem flowPrimitive_spec {H : ℝ → E → ℝ} {Φ : ℝ → E → E} (hH : ContDiff ℝ ∞ (uncurry H))
    (hΦ : IsExactHamiltonianIsotopy Y H Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ∈ Y) :
    ContDiffWithinAt ℝ ∞ (flowPrimitive G H Φ s) Y y ∧ ∀ v ∈ tangent Y y,
      liouvilleForm (Φ s y) (fderivWithin ℝ (Φ s) Y y v) - liouvilleForm y v =
        fderivWithin ℝ (flowPrimitive G H Φ s) Y y v := by
  obtain ⟨χ, Θ, N, V, hΘ, hN, hN1, hV, hyV, hVN, hΦΘ⟩ := h.exists_eq_cutoffFlow hH hΦ hy
  have hst : ∀ t ∈ Icc (0 : ℝ) 1, s * t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨mul_nonneg hs.1 ht.1, mul_le_one₀ hs.2 ht.1 ht.2⟩
  let u : E × ℝ → E := fun p => Θ 0 (s * p.2) p.1
  let κ : E × ℝ → ℝ := fun p => s * H (s * p.2) (u p)
  have hu : ContDiff ℝ ∞ u := hΘ.contDiff.comp
    (contDiff_const.prodMk ((contDiff_const.mul contDiff_snd).prodMk contDiff_fst))
  have hκ : ContDiff ℝ ∞ κ := contDiff_const.mul
    (hH.comp ((contDiff_const.mul contDiff_snd).prodMk hu))
  have hud := hu.differentiable (by simp)
  have hκd := hκ.differentiable (by simp)
  -- the velocity of the flow near the point
  have hut : ∀ q ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ u (q, t) (0, 1) =
      s • hamiltonianField G (u (q, t)) (fderiv ℝ (H (s * t)) (u (q, t))) := fun q hq t ht => by
    have hpath : HasDerivAt (fun r : ℝ => (q, r)) ((0 : E), (1 : ℝ)) t :=
      (hasDerivAt_const t q).prodMk (hasDerivAt_id t)
    have h1 := (hud (q, t)).hasFDerivAt.comp_hasDerivAt t hpath
    have h2 := (hΘ.hasDerivAt 0 (s * t) q).scomp t ((hasDerivAt_id t).const_mul s)
    rw [hN1 _ (hVN q hq _ (hst t ht)), one_smul, mul_one] at h2
    exact h1.unique h2
  let g : E × ℝ → ℝ := fun p => (⟪u p, fderiv ℝ u p (0, 1)⟫_ℂ).im / 2 + κ p
  have hg : ContDiff ℝ ∞ g := ((((imInner E).contDiff.comp hu).clm_apply
    ((hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)).div_const 2).add hκ
  have hk : ∀ q ∈ V, q ∈ Y → flowPrimitive G H Φ s q = ∫ t in (0 : ℝ)..1, g (q, t) :=
    fun q hq hqY => by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      simp only [g, κ, hut q hq t ht, hΦΘ q hq hqY _ (hst t ht), u]
  have hkc : ContDiffAt ℝ ∞ (fun q => ∫ t in (0 : ℝ)..1, g (q, t)) y :=
    FurtherTheory.Faithful.contDiffAt_integral fun t _ => hg.contDiffAt
  have hkY : ∀ᶠ q in 𝓝[Y] y, ∫ t in (0 : ℝ)..1, g (q, t) = flowPrimitive G H Φ s q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV)] with q hq hqV
    exact (hk q hqV hq).symm
  refine ⟨hkc.contDiffWithinAt.congr_of_eventuallyEq (hkY.mono fun q hq => hq.symm) (hk y hyV hy),
    fun v hv => ?_⟩
  rw [h.mem_tangent_iff hy] at hv
  rw [h.fderivWithin_apply (hkc.differentiableAt (by simp)) hkY hy hv]
  -- moved tangent vectors are tangent
  have hur : ∀ t, DifferentiableAt ℝ (fun q => u (q, t)) y := fun t =>
    DifferentiableAt.comp (g := u) (f := fun q => (q, t)) y (hud (y, t)) (by fun_prop)
  have huv : ∀ t, fderiv ℝ u (y, t) (v, 0) = fderiv ℝ (fun q => u (q, t)) y v := fun t =>
    FurtherTheory.Faithful.fderiv_left (hud (y, t)) v
  have hvT : ∀ t, fderiv ℂ G (u (y, t)) (fderiv ℝ u (y, t) (v, 0)) = 0 := fun t => by
    have h1 : (fun q => G (u (q, t))) = G := funext fun q => hΘ.map_eq _ _ _
    have h2 := congrArg (fun L : E →L[ℝ] W => L v)
      (fderiv_comp (g := G) y (h.contDiff.differentiable (by simp) (u (y, t))) (hur t))
    rw [show (G ∘ fun q => u (q, t)) = G from h1, h.fderiv_real, h.fderiv_real] at h2
    rw [huv]
    exact h2.symm.trans hv
  have h1 := liouville_sub_eq_fderiv_integral (u := u) (k := κ) (p := y) (w := v)
    (fun t _ => hu.contDiffAt) (fun t _ => hκ.contDiffAt) fun t ht => by
      have hHd : DifferentiableAt ℝ (H (s * t)) (u (y, t)) :=
        (hH.comp (contDiff_prodMk_right (s * t))).differentiable (by simp) _
      have h2 : HasFDerivAt (fun q => s * H (s * t) (u (q, t)))
          (s • (fderiv ℝ (H (s * t)) (u (y, t))).comp (fderiv ℝ (fun q => u (q, t)) y)) y :=
        (hHd.hasFDerivAt.comp y (hur t).hasFDerivAt).const_mul s
      rw [hut y hyV t ht, FurtherTheory.Faithful.fderiv_left (hκd (y, t)), h2.fderiv,
        ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.im_ofReal_mul,
        im_inner_hamiltonianField (hvT t), huv]
      rfl
  have h0 : (fun q => u (q, 0)) = id := funext fun q => by simp [u, hΘ.self]
  have hs1 : ∀ᶠ q in 𝓝[Y] y, u (q, 1) = Φ s q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hyV)] with q hq hqV
    simp only [u, mul_one, hΦΘ q hqV hq s hs]
  rw [← h1, huv, huv, h.fderivWithin_apply (hur 1) hs1 hy hv, h0, hs1.self_of_nhdsWithin hy,
    congrFun h0 y, fderiv_id]
  rfl

/-- **Hamiltonian flows consist of exact symplectomorphisms.** -/
theorem isExactSymplectomorphism_flow {H : ℝ → E → ℝ} {Φ : ℝ → E → E}
    (hΦ : IsExactHamiltonianIsotopy Y H Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsExactSymplectomorphism Y (Φ s) := by
  obtain ⟨H, hH, hΦ, -⟩ := h.exists_contDiff_hamiltonian hΦ
  have hb := hΦ.bijOn s hs
  have hinv : InvOn (invFunOn (Φ s) Y) (Φ s) Y Y := hb.invOn_invFunOn
  refine h.isExactSymplectomorphism_of_exact (g := invFunOn (Φ s) Y)
    (k := flowPrimitive G H Φ s) ?_ ?_ (fun y hy => (h.flowPrimitive_spec hH hΦ hs hy).1) hb.mapsTo
    hb.surjOn.mapsTo_invFunOn hinv fun y hy => (h.flowPrimitive_spec hH hΦ hs hy).2
  · exact (h.contDiffOn_flow hΦ).comp (contDiff_prodMk_right s).contDiffOn fun y hy => ⟨hs, hy⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := hb.surjOn hz
    obtain ⟨χ, Θ, N, V, hΘ, -, -, hV, hyV, -, hΦΘ⟩ := h.exists_eq_cutoffFlow hH hΦ hy
    have h1 : ContDiff ℝ ∞ (Θ s 0) := hΘ.contDiff.comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hz' : Θ s 0 (Φ s y) = y := by rw [hΦΘ y hyV hy s hs, hΘ.trans, hΘ.self]
    have h2 : ∀ᶠ z in 𝓝[Y] (Φ s y), invFunOn (Φ s) Y z = Θ s 0 z := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hV.preimage h1.continuous).mem_nhds (by rwa [mem_preimage, hz']))] with z hz hzV
      have h3 := (h.bijOn_cutoffFlow hΘ s 0).mapsTo hz
      have h4 := hinv.1 h3
      rwa [hΦΘ _ hzV h3 s hs, hΘ.trans, hΘ.self] at h4
    exact h1.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq h2 (h2.self_of_nhdsWithin hz)

end SeidelSmith.IsRegularFibre
