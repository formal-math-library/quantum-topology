/-
A cancelling pair does not change surgery.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Closed.SplitUnknot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianPair.PairDeletion

/-!
# A cancelling pair as a meridian pair

The disc of the dotted circle of a cancelling pair, brought into space and parametrized about its
crossing with the framed circle, makes the pair a zero-framed meridian pair, so the framed links
of the two diagrams are Kirby equivalent.

## Main results

* `HandleCalculus.exists_disc_centre`: parameters of the disc about any inner point.
* `HandleCalculus.exists_meridianDisc`: the disc of the dotted circle in space.
* `HandleCalculus.exists_isKirbyEquivalent_of_isCancellingPair`
-/

noncomputable section

open scoped Manifold ContDiff ComplexConjugate
open Function Set Metric Real
open Canon (SpatialFramedLink)

namespace HandleCalculus

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Change of parameter of the closed disc that brings the inner point `z` to the centre. -/
theorem exists_disc_centre {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ (p : ℂ → ℂ) (U : Set ℂ), IsOpen U ∧ closedBall (0 : ℂ) 1 ⊆ U ∧ ContDiffOn ℝ ∞ p U ∧
      p 0 = z ∧ MapsTo p (closedBall 0 1) (closedBall 0 1) ∧ InjOn p (closedBall 0 1) ∧
      p '' sphere 0 1 = sphere 0 1 ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ p w) := by
  set U := {w : ℂ | ‖z‖ * ‖w‖ < 1}
  set p : ℂ → ℂ := fun w => (w + z) / (1 + conj z * w) with hp
  have hU : IsOpen U := isOpen_lt (continuous_const.mul continuous_norm) continuous_const
  have hcU : closedBall (0 : ℂ) 1 ⊆ U := fun w hw =>
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) (norm_nonneg z)).trans_lt
      (by rwa [mul_one])
  have hden : ∀ w ∈ U, 1 + conj z * w ≠ 0 := fun w (hw : ‖z‖ * ‖w‖ < 1) e => by
    have h := congrArg norm (eq_neg_of_add_eq_zero_left e)
    rw [norm_one, norm_neg, norm_mul, Complex.norm_conj] at h
    linarith
  have hcd : ContDiffOn ℂ ∞ p U :=
    (contDiffOn_id.add contDiffOn_const).div
      (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) hden
  -- the identity behind the invariance of the disc
  have hid : ∀ w, Complex.normSq (w + z) - Complex.normSq (1 + conj z * w) =
      (Complex.normSq w - 1) * (1 - Complex.normSq z) := fun w => by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
    ring
  have hpos : 0 < 1 - Complex.normSq z := by
    rw [← Complex.sq_norm]
    nlinarith [norm_nonneg z]
  have hmaps : MapsTo p (closedBall 0 1) (closedBall 0 1) := fun w hw => by
    have hd := hden w (hcU hw)
    rw [mem_closedBall_zero_iff, hp, norm_div, div_le_one (norm_pos_iff.2 hd),
      ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
      Complex.sq_norm, ← sub_nonpos, hid]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ hpos.le
    rw [← Complex.sq_norm, sub_nonpos]
    exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw)
  have hcirc : ∀ w ∈ closedBall (0 : ℂ) 1, ‖p w‖ = 1 ↔ ‖w‖ = 1 := fun w hw => by
    have hd := hden w (hcU hw)
    rw [hp, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hd),
      ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.sq_norm,
      ← sub_eq_zero, hid, mul_eq_zero, or_iff_left hpos.ne', sub_eq_zero, ← Complex.sq_norm,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  -- the inverse
  set q : ℂ → ℂ := fun u => (u - z) / (1 - conj z * u)
  have hnz : (1 - conj z * z : ℂ) ≠ 0 := by
    rw [← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_ne_zero]
    exact hpos.ne'
  have hqp : ∀ w ∈ U, q (p w) = w := fun w hw => by
    have hd := hden w hw
    have e₁ : p w - z = w * (1 - conj z * z) / (1 + conj z * w) := by
      simp only [hp]
      rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; ring
    have e₂ : 1 - conj z * p w = (1 - conj z * z) / (1 + conj z * w) := by
      simp only [hp]
      rw [eq_div_iff hd, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd]; ring
    show (p w - z) / (1 - conj z * p w) = w
    rw [e₁, e₂, div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ _ hnz]
  refine ⟨p, U, hU, hcU, hcd.restrict_scalars ℝ, by simp [hp], hmaps,
    fun w hw w' hw' e => by rw [← hqp w (hcU hw), e, hqp w' (hcU hw')], ?_, fun w hw => ?_⟩
  · ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact mem_sphere_zero_iff_norm.2
        ((hcirc w (sphere_subset_closedBall hw)).2 (mem_sphere_zero_iff_norm.1 hw))
    · intro hu
      rw [mem_sphere_zero_iff_norm] at hu
      have hd : 1 - conj z * u ≠ 0 := fun e => by
        have h := congrArg norm (sub_eq_zero.1 e)
        rw [norm_one, norm_mul, Complex.norm_conj, hu, mul_one] at h
        linarith
      have hq : ‖q u‖ = 1 := by
        show ‖(u - z) / (1 - conj z * u)‖ = 1
        rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hd),
          ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm,
          Complex.sq_norm]
        have h := hid (-u)
        rw [Complex.normSq_neg, ← Complex.sq_norm u, hu, one_pow, sub_self, zero_mul, sub_eq_zero,
          show -u + z = -(u - z) by ring, Complex.normSq_neg,
          show 1 + conj z * -u = 1 - conj z * u by ring] at h
        exact h
      refine ⟨q u, mem_sphere_zero_iff_norm.2 hq, ?_⟩
      have e₁ : q u + z = u * (1 - conj z * z) / (1 - conj z * u) := by
        simp only [q]
        rw [eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
      have e₂ : 1 + conj z * q u = (1 - conj z * z) / (1 - conj z * u) := by
        simp only [q]
        rw [eq_div_iff hd, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hd]; ring
      show (q u + z) / (1 + conj z * q u) = u
      rw [e₁, e₂, div_div_div_cancel_right₀ hd, mul_div_cancel_right₀ _ hnz]
  · -- the derivative of a change of parameter with an inverse is injective
    have hwU := hU.mem_nhds (hcU hw)
    have hq : DifferentiableAt ℝ q (p w) := by
      have hd : 1 - conj z * p w ≠ 0 := fun e => by
        have h := congrArg norm (sub_eq_zero.1 e)
        rw [norm_one, norm_mul, Complex.norm_conj] at h
        nlinarith [mem_closedBall_zero_iff.1 (hmaps hw), norm_nonneg z]
      exact (((differentiableAt_id.sub_const z).div
        ((differentiableAt_const 1).sub (differentiableAt_id.const_mul (conj z))) hd) :
          DifferentiableAt ℂ q (p w)).restrictScalars ℝ
    have hpd : DifferentiableAt ℝ p w :=
      ((hcd.differentiableOn (by simp)).differentiableAt hwU).restrictScalars ℝ
    have he : fderiv ℝ (q ∘ p) w = fderiv ℝ id w :=
      Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem hwU fun v hv => hqp v hv)
    rw [fderiv_comp w hq hpd, fderiv_id] at he
    exact fun v v' e => by
      have h := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) he
      have h' := congrArg (fun L : ℂ →L[ℝ] ℂ => L v') he
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h h'
      rw [← h, e, h']

/-- A smooth disc given near the closed unit disc is smooth on the plane, up to values far out. -/
theorem exists_contDiff_extend {η : ℂ → EuclideanSpace ℝ (Fin 3)} {U : Set ℂ} (hU : IsOpen U)
    (hcU : closedBall (0 : ℂ) 1 ⊆ U) (hs : ContDiffOn ℝ ∞ η U) :
    ∃ η' : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ η' ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, η' z = η z ∧ fderiv ℝ η' z = fderiv ℝ η z := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hU hcU
  rw [cthickening_closedBall hδ.le zero_le_one] at hδU
  let χ : ContDiffBump (0 : ℂ) := ⟨1 + δ / 2, 1 + δ, by linarith, by linarith⟩
  refine ⟨fun z => η (χ z • z), hs.comp_contDiff (χ.contDiff.smul contDiff_id) fun z => ?_,
    fun z hz => ?_⟩
  · refine hδU (mem_closedBall_zero_iff.2 ?_)
    by_cases hz : ‖z‖ ≤ δ + 1
    · rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg z) χ.le_one).trans hz
    · simp only [χ.zero_of_le_dist (x := z) (by simp only [dist_zero_right, χ]; linarith),
        zero_smul, norm_zero]
      linarith
  · rw [mem_closedBall_zero_iff] at hz
    have hev : (fun z => η (χ z • z)) =ᶠ[nhds z] η := by
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) (1 + δ / 2) by
        rw [mem_ball_zero_iff]; linarith)] with w hw
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hw), one_smul]
    exact ⟨hev.self_of_nhds, hev.fderiv_eq⟩

/-- In space the disc of a dotted circle which a second component crosses once is a meridian disc
of the second. -/
theorem exists_meridianDisc {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hK : L.rotate R = K.toSphere)
    {a b : Fin n} {Δ : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΔ : IsSpanningDisc L a Δ)
    (hmiss : ∀ k, k ≠ a → k ≠ b → ∀ t, L k t ∉ Δ '' closedBall 0 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {s : ℝ} (hcross : L b s = Δ z)
    (honce : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, L b t = Δ w → w = z)
    (htrans : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L b) s (1 : ℝ) ∉
      range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Δ z)) :
    ∃ η : ℂ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ η ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ η w)) ∧
      InjOn η (closedBall 0 1) ∧ range (K a) = η '' sphere 0 1 ∧
      (η 0 = K b s ∧ deriv (K b) s ∉ range (fderiv ℝ η 0)) ∧
      ∀ w ∈ closedBall (0 : ℂ) 1, w ≠ 0 → ∀ k, k ≠ a → ∀ t, η w ≠ K k t := by
  obtain ⟨hΔc, hinj, himm, hbd⟩ := hΔ
  have hR : ContMDiff (𝓡 3) (𝓡 3) ∞ (Manifold.sphereEquiv R) :=
    (Manifold.contMDiff_sphereEquiv (n := 3) R).of_le le_top
  have hKt : ∀ i t, Manifold.sphereEquiv R (L i t) = Knot.stereoInv (K i t) :=
    fun i t => congrArg (fun L : Knot.Link (𝓡 3) _ n => L i t) hK
  set d := Manifold.sphereEquiv R ∘ Δ with hd
  have hdimm : ∀ w ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) d w) := fun w hw => by
    rw [hd, mfderiv_comp w (hR.mdifferentiableAt (by simp)) (hΔc.mdifferentiableAt (by simp))]
    exact (Knot.Link.injective_mfderiv_sphereEquiv (n := 3) R (Δ w)).comp (himm w hw)
  obtain ⟨Φ, D₀, hfix, hD, hDinj, hDimm, hkey⟩ := Kirby.exists_diffeomorph_sphere_stereoInv_disc
    (hR.comp hΔc) ((Manifold.sphereEquiv R).injective.comp_injOn hinj) hdimm
    K.toSphere.isClosed_carrier (fun y hy => by
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact Knot.stereoInv_apply_three_ne_one _)
  set Ψ := Φ ∘ Manifold.sphereEquiv R with hΨ
  have hΨc : ContMDiff (𝓡 3) (𝓡 3) ∞ Ψ := Φ.contMDiff.comp hR
  have hΨK : ∀ i t, Ψ (L i t) = Knot.stereoInv (K i t) := fun i t => by
    show Φ _ = _
    rw [hKt]
    exact hfix _ (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hΨi : Injective Ψ := Φ.injective.comp (Manifold.sphereEquiv R).injective
  have hmeet : ∀ i t w, D₀ w = K i t ↔ Δ w = L i t := fun i t w => by
    rw [← Knot.stereoInv_injective.eq_iff, hkey, ← hΨK]
    exact hΨi.eq_iff
  have hKd : DifferentiableAt ℝ (K b) s := (K.contDiff b).differentiable (by simp) s
  have hDd : DifferentiableAt ℝ D₀ z := hD.differentiable (by simp) z
  have hS : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv x := fun x =>
    Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)
  have htr : deriv (K b) s ∉ range (fderiv ℝ D₀ z) := by
    rintro ⟨v, hv⟩
    refine htrans ⟨v, ?_⟩
    have hΨd : ∀ y, Injective (mfderiv (𝓡 3) (𝓡 3) Ψ y) := fun y => by
      rw [hΨ, mfderiv_comp y (Φ.contMDiff.mdifferentiableAt (by simp))
        (hR.mdifferentiableAt (by simp))]
      exact ((Φ.mfderivToContinuousLinearEquiv (by simp) _).injective).comp
        (Knot.Link.injective_mfderiv_sphereEquiv (n := 3) R y)
    have e₁ : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Knot.stereoInv ∘ D₀) z v =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Ψ ∘ Δ) z v := by
      rw [show Knot.stereoInv ∘ D₀ = Ψ ∘ Δ from funext hkey]
    have e₂ : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.stereoInv ∘ K b) s (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Ψ ∘ L b) s (1 : ℝ) := by
      rw [show Knot.stereoInv ∘ K b = Ψ ∘ L b from funext fun t => (hΨK b t).symm]
    rw [mfderiv_comp z (hS _) hDd.mdifferentiableAt, mfderiv_comp z
      (hΨc.mdifferentiableAt (by simp)) (hΔc.mdifferentiableAt (by simp))] at e₁
    rw [mfderiv_comp s (hS _) hKd.mdifferentiableAt, mfderiv_comp s
      (hΨc.mdifferentiableAt (by simp)) ((L.contMDiff b).mdifferentiableAt (by simp))] at e₂
    have hpt : D₀ z = K b s := (hmeet b s z).2 hcross.symm
    have hv' : (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) D₀ z v : EuclideanSpace ℝ (Fin 3)) =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K b) s (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) := by
      rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
      exact hv.trans fderiv_apply_one_eq_deriv.symm
    have aux : ∀ (x x' : EuclideanSpace ℝ (Fin 3)) (y y' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (u : TangentSpace (𝓡 3) x) (u' : TangentSpace (𝓡 3) x') (r : TangentSpace (𝓡 3) y)
        (r' : TangentSpace (𝓡 3) y'), x = x' → y = y' →
        (u : EuclideanSpace ℝ (Fin 3)) = (u' : EuclideanSpace ℝ (Fin 3)) →
        mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv x u = mfderiv (𝓡 3) (𝓡 3) Ψ y r →
        mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv x' u' = mfderiv (𝓡 3) (𝓡 3) Ψ y' r' →
        (r : EuclideanSpace ℝ (Fin 3)) = (r' : EuclideanSpace ℝ (Fin 3)) := by
      rintro x _ y _ u u' r r' rfl rfl rfl h₁ h₂
      exact hΨd y (h₁.symm.trans h₂)
    exact aux _ _ _ _ _ _ _ _ hpt hcross.symm hv' e₁ e₂
  obtain ⟨p, U, hU, hcU, hp, hp0, hpm, hpi, hps, hpd⟩ :=
    exists_disc_centre (mem_ball_zero_iff.1 hz)
  obtain ⟨η, hη, hηv⟩ := exists_contDiff_extend hU hcU (hD.comp_contDiffOn hp)
  have hder : ∀ w ∈ closedBall (0 : ℂ) 1,
      fderiv ℝ η w = (fderiv ℝ D₀ (p w)).comp (fderiv ℝ p w) := fun w hw => by
    rw [(hηv w hw).2, fderiv_comp w (hD.differentiable (by simp) _)
      ((hp.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hcU hw)))]
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  refine ⟨η, hη, fun w hw => ?_, fun u hu w hw e => hpi hu hw (hDinj (hpm hu) (hpm hw)
    (((hηv u hu).1.symm.trans e).trans (hηv w hw).1)), ?_, ⟨?_, ?_⟩, fun w hw hw0 k hk t e => ?_⟩
  · rw [hder w hw]
    exact (hDimm _ (hpm hw)).comp (hpd w hw)
  · rw [image_congr fun w hw => (hηv w (sphere_subset_closedBall hw)).1, image_comp, hps]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t),
        (hmeet a t _).2 (hbd t)⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff w).1 (mem_sphere_zero_iff_norm.1 hw)
      exact ⟨θ, ((hmeet a θ _).2 (hbd θ)).symm⟩
  · rw [(hηv 0 h0).1, comp_apply, hp0]
    exact (hmeet b s z).2 hcross.symm
  · rintro ⟨v, hv⟩
    rw [hder 0 h0, ContinuousLinearMap.comp_apply, hp0] at hv
    exact htr ⟨_, hv⟩
  · rw [(hηv w hw).1] at e
    by_cases hkb : k = b
    · subst hkb
      exact hw0 (hpi hw h0 ((honce _ (hpm hw) t ((hmeet k t _).1 e).symm).trans hp0.symm))
    · exact hmiss k hk hkb t ⟨p w, hpm hw, (hmeet k t _).1 e⟩

/-- **A cancelling pair gives Kirby equivalent framed links.** -/
theorem exists_isKirbyEquivalent_of_isCancellingPair {D D' : KirbyDiagram}
    (h : D.IsCancellingPair D') :
    ∃ (A G : SpatialFramedLink) (a : Fin D.numComponents ≃ Fin A.numComponents)
      (e : Fin D'.numComponents ≃ Fin G.numComponents),
      D.link.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a).toSphere ∧
      D'.link.IsotopicB (Knot.IntFramedLink.ofPeriodOne G e).toSphere ∧
      G.IsKirbyEquivalent A := by
  obtain ⟨ai, bi, ι, hab, hadot, -, hι, hsub, hfr, -, Δ, ⟨hΔ, hinj, himm, hbd⟩, hmiss, z, hz,
    s, hcross, honce, htrans⟩ := h
  obtain ⟨K, R, G, A, e, a, hK, hG, hA, hcurve, hnum, ha⟩ := exists_spatial_sublink hsub hfr
  refine ⟨A, G, a, e, hA, hG, ?_⟩
  obtain ⟨η, hη, himm', hinj', hrim, ⟨hη0, hηt⟩, hav⟩ :=
    exists_meridianDisc hK (a := ai) (b := bi) ⟨hΔ, hinj, himm, hbd⟩ hmiss hz hcross honce htrans
  have hper : ∀ x, (2 * π)⁻¹ * (2 * π * x) = x := fun x =>
    inv_mul_cancel_left₀ (by positivity) x
  have hrange : ∀ i, range (G.curve (e i)) = range (K i) := fun i =>
    (range_subset_iff.2 fun x => mem_range.2 ⟨2 * π * x, by rw [← hcurve, hper]⟩).antisymm
      (range_subset_iff.2 fun t => mem_range.2 ⟨_, hcurve i t⟩)
  -- the numbering
  obtain ⟨ec, hea, heb, hek⟩ : ∃ ec : Option (Option (Fin D.numComponents)) ≃ Fin D'.numComponents,
      ec none = ai ∧ ec (some none) = bi ∧ ∀ k, ec (some (some k)) = ι k := by
    have hne : ∀ k, ι k ≠ ai ∧ ι k ≠ bi := fun k => by
      simpa using hι.subset (mem_range_self k)
    refine ⟨Equiv.ofBijective (fun o => o.elim ai fun o => o.elim bi ι) ⟨?_, fun x => ?_⟩,
      rfl, rfl, fun k => rfl⟩
    · rintro (_ | _ | x) (_ | _ | y) hxy <;> simp at hxy <;>
        first
        | rfl
        | exact absurd hxy hab
        | exact absurd hxy.symm hab
        | exact absurd hxy (hne _).1
        | exact absurd hxy.symm (hne _).1
        | exact absurd hxy (hne _).2
        | exact absurd hxy.symm (hne _).2
        | rw [hxy]
    · rcases eq_or_ne x ai with rfl | h1
      · exact ⟨none, rfl⟩
      rcases eq_or_ne x bi with rfl | h2
      · exact ⟨some none, rfl⟩
      obtain ⟨k, rfl⟩ : x ∈ range ι := by rw [hι]; simp [h1, h2]
      exact ⟨some (some k), rfl⟩
  let ε : Option (Option (Fin A.numComponents)) ≃ Fin G.numComponents :=
    ((Equiv.optionCongr (Equiv.optionCongr a.symm)).trans ec).trans e
  have hεn : ε none = e ai := congrArg e hea
  have hεb : ε (some none) = e bi := congrArg e heb
  have hεk : ∀ k, ε (some (some (a k))) = e (ι k) := fun k => congrArg e
    ((congrArg (fun j => ec (some (some j))) (a.symm_apply_apply k)).trans (hek k))
  refine SpatialFramedLink.isKirbyEquivalent_of_meridianDisc ε (fun j => ?_) ?_ isOpen_univ
    (subset_univ _) hη.contDiffOn himm' hinj' ?_ ?_ ?_
  · obtain ⟨k, rfl⟩ := a.surjective j
    rw [hεk]
    exact ⟨congrArg range (ha k).1.symm, (ha k).2.2⟩
  · rw [hεn, hnum]
    exact D'.framing_dotted ai hadot
  · rw [hεn, hrange, hrim]
  · refine ⟨(2 * π)⁻¹ * s, ?_, fun v e' => ?_⟩
    · rw [hεb, hcurve, hη0]
    · rw [hεb] at e'
      refine hηt ⟨(2 * π)⁻¹ • v, ?_⟩
      rw [map_smul, e', show (K bi : ℝ → EuclideanSpace ℝ (Fin 3)) =
        fun x => G.curve (e bi) ((2 * π)⁻¹ * x) from funext fun x => (hcurve bi x).symm,
        deriv_comp_mul_left]
  · intro w hw hw0 x
    rintro ⟨t, ht⟩
    obtain ⟨i, hi, hie⟩ : ∃ i, i ≠ ai ∧ ε (some x) = e i := by
      rcases x with _ | j
      · exact ⟨bi, hab.symm, hεb⟩
      · obtain ⟨k, rfl⟩ := a.surjective j
        have hne : ι k ≠ ai ∧ ι k ≠ bi := by simpa using hι.subset (mem_range_self k)
        exact ⟨ι k, hne.1, hεk k⟩
    rw [hie] at ht
    exact hav w hw hw0 i hi (2 * π * t) (by rw [← hcurve, hper]; exact ht.symm)

end HandleCalculus

end
