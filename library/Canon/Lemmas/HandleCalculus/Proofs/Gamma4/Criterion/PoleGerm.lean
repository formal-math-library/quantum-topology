import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion.Frame
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.StraightenFamily

/-!
# Paths of diffeomorphisms of the ball: the germ at the pole

A path of diffeomorphisms of the ball which fixes the pole and keeps the direction of the first
axis has, in the coordinate centred at the pole, triangular derivatives with positive diagonal.
It is straightened there, parameter by parameter, and so made to fix a cap.

## Main definitions and results

* `HandleCalculus.Gamma4.poleFlip`: the reflection exchanging the poles;
* `HandleCalculus.Gamma4.exists_fix_cap`: the path fixing a cap.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The reflection of space which exchanges the poles. -/
def poleFlip : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3)).smulRight pole

/-- The coordinates of the reflected point. -/
theorem poleFlip_coord (x : E3) :
    poleFlip x 0 = x 0 ∧ poleFlip x 1 = x 1 ∧ poleFlip x 2 = -x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [poleFlip, pole]
  ring

/-- Reflecting twice. -/
theorem poleFlip_poleFlip (x : E3) : poleFlip (poleFlip x) = x := by
  obtain ⟨h0, h1, h2⟩ := poleFlip_coord x
  obtain ⟨k0, k1, k2⟩ := poleFlip_coord (poleFlip x)
  ext i
  fin_cases i
  exacts [k0.trans h0, k1.trans h1, k2.trans (by rw [h2, neg_neg]; rfl)]

/-- The reflection keeps lengths. -/
theorem norm_poleFlip (x : E3) : ‖poleFlip x‖ = ‖x‖ := by
  obtain ⟨h0, h1, h2⟩ := poleFlip_coord x
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2, neg_sq]

/-- The reflection exchanges the poles. -/
theorem poleFlip_pole : poleFlip pole = -pole := by
  simp [poleFlip, pole, two_smul]

/-- The reflection as a diffeomorphism. -/
def poleFlipDiffeo : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
  ⟨⟨poleFlip, poleFlip, poleFlip_poleFlip, poleFlip_poleFlip⟩, poleFlip.contDiff.contMDiff,
    poleFlip.contDiff.contMDiff⟩

/-- The lift of zero is the lower pole. -/
theorem coneLift_one_zero : coneLift 1 0 = -pole := by
  ext i
  fin_cases i <;> simp [coneLift, pole]

/-- The derivative of the lift along the real axis at zero. -/
theorem hasDerivAt_coneLift_ofReal :
    HasDerivAt (fun θ : ℝ => coneLift 1 (θ : ℂ)) ((2 : ℝ) • firstAxis) 0 := by
  set b : ℝ → E3 := fun θ =>
    (2 * θ) • firstAxis + (θ ^ 2 - 1) • pole
  have hc : (fun θ : ℝ => coneLift 1 (θ : ℂ)) = fun θ => (θ ^ 2 + 1)⁻¹ • b θ := funext fun θ => by
    ext i
    fin_cases i <;> simp [coneLift, b, firstAxis, pole, Complex.normSq_ofReal, pow_two]
  have hb : HasDerivAt b ((2 : ℝ) • firstAxis) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const firstAxis).fun_add
      (((hasDerivAt_pow 2 (0 : ℝ)).sub_const 1).smul_const pole)
  have hi : HasDerivAt (fun θ : ℝ => (θ ^ 2 + 1)⁻¹) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).add_const 1).fun_inv (by norm_num)
  rw [hc]
  simpa using hi.fun_smul hb

/-- **The germ at the pole.** A path of the ball fixing the pole and the direction of the first
axis there is corrected to one which fixes a cap. -/
theorem exists_fix_cap {g : E3 → E3} {Φ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3} (hΦ : IsBallPath g Φ)
    (hg : ∀ᶠ x in 𝓝ˢ (sphere (0 : E3) 1), g x = x) (hpole : ∀ t, Φ t pole = pole)
    (haxis : ∀ t, ∃ a : ℝ, 0 < a ∧ fderiv ℝ (Φ t) pole firstAxis = a • firstAxis) :
    ∃ Ψ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, IsBallPath g Ψ ∧
      ∃ a < (1 : ℝ), ∀ t, ∀ x ∈ sphere (0 : E3) 1, a < x 2 → Ψ t x = x := by
  set τ := Real.smoothTransition
  have hτ : ∀ p, τ p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨Real.smoothTransition.nonneg p, Real.smoothTransition.le_one p⟩
  have hτs : ContDiff ℝ ∞ τ := Real.smoothTransition.contDiff
  have hτ0 : τ 0 = 0 := Real.smoothTransition.zero
  have hτ1 : τ 1 = 1 := Real.smoothTransition.one
  let q : ℂ → E3 := fun z => poleFlip (coneLift 1 z)
  have hqs : ContDiff ℝ ∞ q :=
    poleFlip.contDiff.comp (contDiff_coneLift.comp (contDiff_const.prodMk contDiff_id))
  have hqS : ∀ z, q z ∈ sphere (0 : E3) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, norm_poleFlip, norm_coneLift zero_le_one]
  have hq0 : q 0 = pole := by
    show poleFlip (coneLift 1 0) = pole
    rw [coneLift_one_zero, map_neg, poleFlip_pole, neg_neg]
  have hsymm : ∀ t, (Φ t).symm pole = pole := fun t => by
    conv_lhs => rw [← hpole t]
    exact (Φ t).symm_apply_apply pole
  -- a neighbourhood of zero where the coordinate is defined
  set O₀ : Set ℂ := {z | ∀ s ∈ Icc (0 : ℝ) 1,
    poleFlip (Φ s (q z)) 2 < 1 ∧ poleFlip ((Φ s).symm (q z)) 2 < 1}
  have hproj : Continuous fun x : E3 => x 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hO₀ : O₀ ∈ 𝓝 (0 : ℂ) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have h : ∀ {W : ℝ → E3 → E3}, ContDiff ℝ ∞ (fun u : ℝ × E3 => W u.1 u.2) → W s pole = pole →
        ∀ᶠ u : ℂ × ℝ in 𝓝 (0, s), poleFlip (W u.2 (q u.1)) 2 < 1 := fun {W} hW hWp => by
      refine (hproj.comp (poleFlip.continuous.comp (hW.continuous.comp
        (continuous_snd.prodMk (hqs.continuous.comp continuous_fst))))).continuousAt.eventually
          (gt_mem_nhds ?_)
      show poleFlip (W s (q 0)) 2 < 1
      rw [hq0, hWp, (poleFlip_coord pole).2.2]
      simp [pole]
    exact (h (W := fun s x => Φ s x) hΦ.contDiff (hpole s)).and
      (h (W := fun s x => (Φ s).symm x) hΦ.contDiff_symm (hsymm s))
  obtain ⟨O, hOsub, hO, h0O⟩ := _root_.mem_nhds_iff.1 hO₀
  let pl : (E3 → E3) → ℂ → ℂ := fun W z => coneCoord (poleFlip (W (q z)))
  let f : ℝ → ℂ → ℂ := fun p => pl (Φ (τ p))
  have hnorm : ∀ t z, ‖poleFlip (Φ t (q z))‖ = 1 := fun t z => by
    rw [norm_poleFlip, mem_sphere_zero_iff_norm.1 (hΦ.mem_sphere t (hqS z))]
  have hnorm' : ∀ t z, ‖poleFlip ((Φ t).symm (q z))‖ = 1 := fun t z => by
    rw [norm_poleFlip, mem_sphere_zero_iff_norm.1 (hΦ.symm_mem_sphere t (hqS z))]
  have hback : ∀ p, ∀ z ∈ O, coneLift 1 (f p z) = poleFlip (Φ (τ p) (q z)) := fun p z hz => by
    have h := coneLift_coneCoord ((hnorm (τ p) z).symm ▸ (hOsub hz (τ p) (hτ p)).1 :
      poleFlip (Φ (τ p) (q z)) 2 < ‖poleFlip (Φ (τ p) (q z))‖)
    rwa [hnorm] at h
  have hf : ContDiffOn ℝ ∞ (fun u : ℝ × ℂ => f u.1 u.2) (univ ×ˢ O) := fun u hu => by
    refine ((contDiffAt_coneCoord ?_).comp u (poleFlip.contDiff.comp (hΦ.contDiff.comp
      ((hτs.comp contDiff_fst).prodMk (hqs.comp contDiff_snd)))).contDiffAt).contDiffWithinAt
    show poleFlip (Φ (τ u.1) (q u.2)) 2 < ‖poleFlip (Φ (τ u.1) (q u.2))‖
    rw [hnorm]
    exact (hOsub hu.2 _ (hτ _)).1
  have hcl : coneCoord (-pole) = 0 := by rw [← coneLift_one_zero, coneCoord_coneLift one_pos]
  have hf0 : ∀ p, f p 0 = 0 := fun p => by
    show coneCoord (poleFlip (Φ (τ p) (q 0))) = 0
    rw [hq0, hpole, poleFlip_pole, hcl]
  -- the derivatives at zero
  set A : ℝ → ℂ →L[ℝ] ℂ := fun p => fderiv ℝ (f p) 0
  have hfd : ∀ p, ∀ z ∈ O, DifferentiableAt ℝ (f p) z := fun p z hz =>
    ((hf.contDiffAt ((isOpen_univ.prod hO).mem_nhds
      (show ((p, z) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ O from ⟨mem_univ _, hz⟩))).comp z
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have hend : ∀ᶠ z in 𝓝 (0 : ℂ), f 0 z = z ∧ f 1 z = z := by
    obtain ⟨U, hU, hSU, hUe⟩ := eventually_nhdsSet_iff_exists.1 (hΦ.ends hg)
    filter_upwards [hqs.continuous.continuousAt.preimage_mem_nhds
      (show U ∈ 𝓝 (q 0) from hq0.symm ▸ hU.mem_nhds (hSU pole_mem_sphere))] with z hz
    show coneCoord (poleFlip (Φ (τ 0) (q z))) = z ∧ coneCoord (poleFlip (Φ (τ 1) (q z))) = z
    rw [hτ0, hτ1, (hUe _ hz).1, (hUe _ hz).2]
    simp [q, poleFlip_poleFlip, coneCoord_coneLift one_pos]
  have hC : fderiv ℝ coneCoord (-pole) ((2 : ℝ) • firstAxis) = 1 := by
    have h1 := ((contDiffAt_coneCoord (show (-pole : E3) 2 < ‖-pole‖ by
      rw [norm_neg, norm_pole]; simp [pole])).differentiableAt (by simp)).hasFDerivAt
    have h2 := h1.comp_hasDerivAt_of_eq (0 : ℝ) hasDerivAt_coneLift_ofReal
      (by simp [coneLift_one_zero])
    have h3 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) (1 : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    exact h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun θ => by
      simp [coneCoord_coneLift one_pos]))
  have hA1 : ∀ p, ∃ a : ℝ, 0 < a ∧ A p 1 = a := fun p => by
    obtain ⟨a, ha, hder⟩ := haxis (τ p)
    refine ⟨a, ha, ?_⟩
    have hq : HasDerivAt (fun θ : ℝ => q (θ : ℂ)) ((2 : ℝ) • firstAxis) 0 := by
      have h := poleFlip.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hasDerivAt_coneLift_ofReal
      have e : poleFlip ((2 : ℝ) • firstAxis) = (2 : ℝ) • firstAxis := by
        simp [poleFlip, firstAxis]
      rwa [e] at h
    have hΦd := ((Φ (τ p)).contMDiff.contDiff.differentiable (by simp) pole).hasFDerivAt
    have h1 := poleFlip.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hΦd.comp_hasDerivAt_of_eq (0 : ℝ) hq (by simp [hq0]))
    have h2 := ((contDiffAt_coneCoord (show (-pole : E3) 2 < ‖-pole‖ by
      rw [norm_neg, norm_pole]; simp [pole])).differentiableAt (by simp)).hasFDerivAt
    have h3 := h2.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp [hq0, hpole, poleFlip_pole])
    have h4 := (hfd p 0 h0O).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (f := fun θ : ℝ => (θ : ℂ)) (f' := 1) (by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp)
      (by simp)
    have h5 := h4.unique h3
    rw [h5, map_smul (fderiv ℝ (Φ (τ p)) pole), hder,
      show poleFlip ((2 : ℝ) • a • firstAxis) = a • (2 : ℝ) • firstAxis by
        rw [smul_comm]; simp [poleFlip, firstAxis],
      map_smul, hC]
    simp [Complex.real_smul]
  have hAinj : ∀ p, Injective (A p) := fun p => by
    let fi : ℂ → ℂ := pl (Φ (τ p)).symm
    have hfi : DifferentiableAt ℝ fi 0 := by
      refine ((contDiffAt_coneCoord ?_).comp (0 : ℂ) (poleFlip.contDiff.comp
        ((Φ (τ p)).symm.contMDiff.contDiff.comp hqs)).contDiffAt).differentiableAt (by simp)
      show poleFlip ((Φ (τ p)).symm (q 0)) 2 < ‖poleFlip ((Φ (τ p)).symm (q 0))‖
      rw [hnorm']
      exact (hOsub h0O _ (hτ p)).2
    have hid : fi ∘ f p =ᶠ[𝓝 0] id := by
      filter_upwards [hO.mem_nhds h0O] with z hz
      show coneCoord (poleFlip ((Φ (τ p)).symm (poleFlip (coneLift 1 (f p z))))) = z
      rw [hback p z hz, poleFlip_poleFlip, (Φ (τ p)).symm_apply_apply]
      simp [q, poleFlip_poleFlip, coneCoord_coneLift one_pos]
    have hc := ((hf0 p).symm ▸ hfi.hasFDerivAt : HasFDerivAt fi (fderiv ℝ fi 0) (f p 0)).comp
      (0 : ℂ) (hfd p 0 h0O).hasFDerivAt
    have e := hc.fderiv
    rw [hid.fderiv_eq, fderiv_id] at e
    intro v w hvw
    have hv := DFunLike.congr_fun e v
    have hw := DFunLike.congr_fun e w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
    rw [hv, hw]
    exact congrArg _ hvw
  have hdpos : ∀ p ∈ Icc (0 : ℝ) 1, 0 < (A p Complex.I).im := by
    have hne : ∀ p, (A p Complex.I).im ≠ 0 := fun p h => by
      obtain ⟨a, ha, h1⟩ := hA1 p
      have e : A p Complex.I = A p ((((A p Complex.I).re / a : ℝ)) • (1 : ℂ)) := by
        rw [map_smul, h1, Complex.real_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ ha.ne']
        exact Complex.ext (by simp) (by simp [h])
      have := congrArg Complex.im (hAinj p e)
      simp at this
    have hA1' : A 1 = ContinuousLinearMap.id ℝ ℂ := by
      have he : f 1 =ᶠ[𝓝 0] id := hend.mono fun z hz => hz.2
      show fderiv ℝ (f 1) 0 = _
      rw [he.fderiv_eq, fderiv_id]
    have hcont : Continuous fun p => (A p Complex.I).im := by
      have hF := hf.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hO) (by simp)
      have h := (hF.comp_continuous (continuous_id.prodMk continuous_const)
        fun p => (⟨mem_univ p, h0O⟩ : ((p, (0 : ℂ)) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ O)).clm_apply
          (continuous_const (y := ((0 : ℝ), Complex.I)))
      refine Complex.continuous_im.comp (h.congr fun p => ?_)
      have hFd := ((hf.contDiffAt ((isOpen_univ.prod hO).mem_nhds
        (show ((p, (0 : ℂ)) : ℝ × ℂ) ∈ (univ : Set ℝ) ×ˢ O from
          ⟨mem_univ _, h0O⟩))).differentiableAt (by simp)).hasFDerivAt
      exact (DFunLike.congr_fun ((hfd p 0 h0O).hasFDerivAt.unique
        (hFd.comp (0 : ℂ) (hasFDerivAt_prodMk_right p (0 : ℂ)))) Complex.I).symm
    intro p hp
    by_contra hle
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc hp.2 hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (A p Complex.I).im (A 1 Complex.I).im from
        ⟨not_lt.1 hle, by simp [hA1']⟩)
    exact hne r hr
  have hsum : ∀ p ∈ Icc (0 : ℝ) 1, ∀ x ∈ ({0} : Set ℂ), ∀ s ∈ Icc (0 : ℝ) 1,
      Injective ((1 - s) • fderiv ℝ (f p) x + s • ContinuousLinearMap.id ℝ ℂ) := by
    intro p hp x hx s hs
    rw [mem_singleton_iff] at hx
    subst hx
    obtain ⟨a, ha, h1⟩ := hA1 p
    have hd := hdpos p hp
    have hpos : ∀ c : ℝ, 0 < c → 0 < (1 - s) * c + s := fun c hc => by
      rcases hs.1.lt_or_eq with h | h
      · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hc.le]
      · subst h; simpa using hc
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : (1 - s) • A p v + s • v = 0 := hv
    have hAv : A p v = v.re • (a : ℂ) + v.im • A p Complex.I := by
      rw [← h1, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp [Complex.real_smul, Complex.re_add_im]
    rw [hAv] at hv'
    have him := congrArg Complex.im hv'
    have hre := congrArg Complex.re hv'
    simp only [Complex.add_im, Complex.add_re, Complex.real_smul, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im, Complex.zero_re] at him hre
    have hy : v.im = 0 := by
      refine (mul_eq_zero.1 (?_ : ((1 - s) * (A p Complex.I).im + s) * v.im = 0)).resolve_left
        (hpos _ hd).ne'
      linarith
    have hxr : v.re = 0 := by
      refine (mul_eq_zero.1 (?_ : ((1 - s) * a + s) * v.re = 0)).resolve_left (hpos _ ha).ne'
      rw [hy] at hre
      linarith
    exact Complex.ext hxr hy
  obtain ⟨Θ, hΘ, hΘ', hΘ0, hΘl, hΘr, ⟨C, hC, -, hΘC⟩, -, hev⟩ := exists_straighten_family hO hf
    isCompact_singleton (singleton_subset_iff.2 h0O) (fun p _ x hx => by
      rw [mem_singleton_iff.1 hx, hf0]) hsum (by rwa [nhdsSet_singleton]) isOpen_univ
    (subset_univ _)
  obtain ⟨M, hM⟩ := hC.isBounded.subset_closedBall 0
  obtain ⟨L, hL, hL', hLn, -, -, hLid, hLS⟩ := exists_coneLift (G := fun s p => Θ s p)
    (Gi := fun s p => (Θ s p).symm) hΘ hΘ' (fun s p => (Θ s p).symm_apply_apply)
    (fun s p => (Θ s p).apply_symm_apply) hΘ0 (R := max M 0 + 1) (by positivity)
    fun s p z hz => hΘC s p z fun h => by
      linarith [mem_closedBall_zero_iff.1 (hM h), le_max_left M 0]
  let L' : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 := fun p =>
    poleFlipDiffeo.trans ((L p).trans poleFlipDiffeo)
  have hL'a : ∀ p x, L' p x = poleFlip (L p (poleFlip x)) := fun p x => rfl
  have hpath := ((hΦ.reparam hτs hτ0 hτ1).trans (Ψ := L')
    (poleFlip.contDiff.comp (hL.comp (contDiff_fst.prodMk (poleFlip.contDiff.comp contDiff_snd))))
    (poleFlip.contDiff.comp (hL'.comp (contDiff_fst.prodMk (poleFlip.contDiff.comp contDiff_snd))))
    (fun p => ?_) (fun x => by rw [hL'a, hLid 0 hΘl, poleFlip_poleFlip])
    fun x => by rw [hL'a, hLid 1 hΘr, poleFlip_poleFlip]).reparam hτs hτ0 hτ1
  swap
  · refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun y hy =>
      ⟨(L' p).symm y, ?_, (L' p).apply_symm_apply y⟩
    · rw [mem_closedBall_zero_iff] at hx
      show L' p x ∈ closedBall (0 : E3) 1
      rw [mem_closedBall_zero_iff, hL'a, norm_poleFlip, hLn, norm_poleFlip]
      exact hx
    · rw [mem_closedBall_zero_iff] at hy ⊢
      rw [← norm_poleFlip ((L' p).symm y), ← hLn p, ← norm_poleFlip (L p _), ← hL'a,
        (L' p).apply_symm_apply]
      exact hy
  -- a cap inside the neighbourhood
  obtain ⟨U, hUO, hU, h0U⟩ := _root_.mem_nhds_iff.1
    (inter_mem (hO.mem_nhds h0O) (nhdsSet_singleton (x := (0 : ℂ)) ▸ hev))
  have hV : {x : E3 | poleFlip x 2 < 1 ∧ coneCoord (poleFlip x) ∈ U} ∈ 𝓝 pole := by
    refine inter_mem ((hproj.comp poleFlip.continuous).continuousAt.eventually
      (gt_mem_nhds ?_)) ?_
    · show poleFlip pole 2 < 1
      rw [poleFlip_pole]
      simp [pole]
    · refine ((contDiffAt_coneCoord ?_).continuousAt.comp
        poleFlip.continuous.continuousAt).preimage_mem_nhds (hU.mem_nhds ?_)
      · rw [norm_poleFlip, norm_pole, poleFlip_pole]
        simp [pole]
      · show coneCoord (poleFlip pole) ∈ U
        rwa [poleFlip_pole, hcl]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨_, hpath, 1 - ε ^ 2 / 2, by nlinarith, fun t x hx hxa => ?_⟩
  have hn := mem_sphere_zero_iff_norm.1 hx
  have hx' : x ∈ ball pole ε := by
    rw [mem_ball, dist_eq_norm, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero,
      norm_sub_sq_real, hn, norm_pole, show inner ℝ x pole = x 2 by
        simp [pole, EuclideanSpace.inner_single_right]]
    linarith
  obtain ⟨hx2, hxU⟩ := hball hx'
  set p := τ t
  set z := coneCoord (poleFlip x)
  have hzO := hUO hxU
  have hqz : q z = x := by
    have h := coneLift_coneCoord ((show ‖poleFlip x‖ = 1 by rw [norm_poleFlip, hn]).symm ▸ hx2 :
      poleFlip x 2 < ‖poleFlip x‖)
    rw [norm_poleFlip, hn] at h
    show poleFlip (coneLift 1 z) = x
    rw [h, poleFlip_poleFlip]
  show L' p (Φ (τ p) x) = x
  have hS : poleFlip (Φ (τ p) (q z)) ∈ sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.2 (hnorm _ z)
  rw [← hqz, hL'a, hLS p _ hS (hOsub hzO.1 _ (hτ p)).1]
  show poleFlip (coneLift 1 (Θ 1 p (f p z))) = q z
  rw [hzO.2 p (hτ t)]

end HandleCalculus.Gamma4

end
