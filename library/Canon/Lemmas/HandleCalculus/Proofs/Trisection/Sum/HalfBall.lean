/-
Balls at the boundary of a domain of a vector space.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Determinant

/-!
# Half balls

The germ at the origin of an orientation-preserving diffeomorphism of a vector space which keeps
the half space `0 ≤ ℓ` is the end of a supported family which keeps the two sides.  So two half
charts of a domain which preserve orientation agree on a ball after a diffeomorphism of the space
which keeps the domain, as soon as their centres are joined in the boundary by half charts.

## Main definitions

* `HandleCalculus.IsHalfChart ℓ D a`: `a` is a chart in which `D` is the half space.
* `HandleCalculus.IsDomainMove D F`: `F` keeps `D` and the orientation.

## Main results

* `HandleCalculus.exists_halfFamily_germ`: the germ.
* `HandleCalculus.exists_isDomainMove_eqOn`: two half charts agree on a ball after a move.
-/

open Set Function Filter Metric Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ℓ : E →L[ℝ] ℝ} {e : E}

omit [FiniteDimensional ℝ E] in
/-- A family which keeps the sides keeps the half space. -/
theorem nonneg_iff_of_keepsSides {Θ : ℝ → E → E} (h : KeepsSides ℓ 0 Θ) (t : ℝ) (x : E) :
    0 ≤ ℓ (Θ t x) ↔ 0 ≤ ℓ x := by
  have := h t x
  simp only [sub_zero] at this
  rw [← sign_nonneg_iff, this, sign_nonneg_iff]

/-- A linear map of positive determinant which keeps the hyperplane and its positive side is
joined to the identity by such maps. -/
theorem exists_halfPath (he : ℓ e = 1) {L : E →L[ℝ] E}
    (hdet : 0 < LinearMap.det (L : E →ₗ[ℝ] E)) {s : ℝ} (hs : 0 < s)
    (hL : ∀ x, ℓ (L x) = s * ℓ x) :
    ∃ M : ℝ → E →L[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => M p.1 p.2) ∧ M 0 = .id ℝ E ∧ M 1 = L ∧
      ∀ u ∈ Icc (0 : ℝ) 1, Bijective (M u) ∧ ∀ x, ℓ (M u x) = 0 ↔ ℓ x = 0 := by
  set K : Submodule ℝ E := LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)
  have hmem : ∀ x, x ∈ K ↔ ℓ x = 0 := fun x => LinearMap.mem_ker
  have hK : K ≤ K.comap (L : E →ₗ[ℝ] E) := fun x hx => by
    show L x ∈ K
    rw [hmem, hL, (hmem x).1 hx, mul_zero]
  let L₁ : K →L[ℝ] K := LinearMap.toContinuousLinearMap ((L : E →ₗ[ℝ] E).restrict hK)
  have hq : K.mapQ K (L : E →ₗ[ℝ] E) hK = s • LinearMap.id := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K y
    rw [Submodule.mapQ_apply, LinearMap.smul_apply, LinearMap.id_apply,
      ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, hmem]
    simp [hL]
  have hdet₁ : 0 < LinearMap.det (L₁ : K →ₗ[ℝ] K) := by
    have h := LinearMap.det_eq_det_mul_det K (L : E →ₗ[ℝ] E) hK
    rw [hq, LinearMap.det_smul, LinearMap.det_id, mul_one] at h
    rw [show (L₁ : K →ₗ[ℝ] K) = (L : E →ₗ[ℝ] E).restrict hK from rfl]
    rw [h] at hdet
    exact (pos_iff_pos_of_mul_pos hdet).2 (pow_pos hs _)
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family L₁ hdet₁
  let pr : E →L[ℝ] K := ((ContinuousLinearMap.id ℝ E) - ℓ.smulRight e).codRestrict K fun x => by
    rw [hmem]
    simp [he]
  have hpr : ∀ x, (pr x : E) = x - ℓ x • e := fun x => rfl
  let v : ℝ → E := fun u => u • L e + (1 - u) • e
  let M : ℝ → E →L[ℝ] E := fun u => K.subtypeL.comp ((A (1 - u)).comp pr) + ℓ.smulRight (v u)
  have hM : ∀ u x, M u x = (A (1 - u) (pr x) : E) + ℓ x • v u := fun u x => rfl
  have hℓM : ∀ u x, ℓ (M u x) = (u * s + (1 - u)) * ℓ x := fun u x => by
    have h0 : ℓ (A (1 - u) (pr x) : E) = 0 := (hmem _).1 (A (1 - u) (pr x)).2
    rw [hM, map_add, h0, map_smul]
    simp [v, hL, he]
    ring
  refine ⟨M, ?_, ?_, ?_, fun u hu => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × E => (A (1 - p.1) (pr p.2) : E) :=
      K.subtypeL.contDiff.comp (hAs.comp ((contDiff_const.sub contDiff_fst).prodMk
        (pr.contDiff.comp contDiff_snd)))
    exact h1.add ((ℓ.contDiff.comp contDiff_snd).smul
      ((contDiff_fst.smul contDiff_const).add ((contDiff_const.sub contDiff_fst).smul
        contDiff_const)))
  · refine ContinuousLinearMap.ext fun x => ?_
    simp [hM, v, hA1, hpr]
  · refine ContinuousLinearMap.ext fun x => ?_
    have h : L (x - ℓ x • e) + ℓ x • L e = L x := by
      rw [map_sub, map_smul, sub_add_cancel]
    simp only [hM, v, sub_self, hA0, one_smul, zero_smul, add_zero]
    exact h
  · have hc : 0 < u * s + (1 - u) := by
      rcases hu.1.eq_or_lt with h | h
      · simp [← h]
      · nlinarith [hu.2]
    have hz : ∀ x, ℓ (M u x) = 0 ↔ ℓ x = 0 := fun x => by simp [hℓM, hc.ne']
    have hinj : Injective (M u) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      have h0 : ℓ x = 0 := (hz x).1 (by rw [hx, map_zero])
      rw [hM, h0, zero_smul, add_zero] at hx
      have hb : Injective (A (1 - u)) := ((A (1 - u)).toContinuousLinearEquivOfDetNeZero
        (hA _).ne').injective
      have := congrArg (Subtype.val : K → E)
        (hb ((Subtype.ext hx).trans (map_zero (A (1 - u))).symm))
      simpa [hpr, h0] using this
    exact ⟨⟨hinj, (M u).toLinearMap.surjective_of_injective hinj⟩, hz⟩

omit [FiniteDimensional ℝ E] in
/-- A map with bijective differential which keeps the half space near a point keeps the
hyperplane there. -/
theorem eq_zero_iff_of_keeps_half (he : ℓ e = 1) {f : E → E} {W : Set E} (hW : IsOpen W)
    (hkeep : ∀ y ∈ W, 0 ≤ ℓ (f y) ↔ 0 ≤ ℓ y) {y : E} (hy : y ∈ W)
    (hf : DifferentiableAt ℝ f y) (hb : Bijective (fderiv ℝ f y)) :
    ℓ (f y) = 0 ↔ ℓ y = 0 := by
  have hcf : ContinuousAt (fun z => ℓ (f z)) y := ℓ.continuous.continuousAt.comp hf.continuousAt
  constructor
  · intro h0
    rcases ((hkeep y hy).1 h0.ge).eq_or_lt with h | h
    · exact h.symm
    have hmin : IsLocalMin (fun z => ℓ (f z)) y := by
      filter_upwards [hW.mem_nhds hy, ℓ.continuous.continuousAt.eventually (eventually_gt_nhds h)]
        with z hz hz'
      rw [h0]
      exact (hkeep z hz).2 hz'.le
    have hd := hmin.hasFDerivAt_eq_zero (ℓ.hasFDerivAt.comp y hf.hasFDerivAt)
    obtain ⟨v, hv⟩ := hb.2 e
    have := congrArg (fun T : E →L[ℝ] ℝ => T v) hd
    simp [hv, he] at this
  · intro h0
    refine le_antisymm (not_lt.1 fun h => ?_) ((hkeep y hy).2 h0.ge)
    have ht : Tendsto (fun t : ℝ => y + t • e) (𝓝[<] 0) (𝓝 y) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 y
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨hz, hz'⟩, htn⟩ := ((ht.eventually ((hW.eventually_mem hy).and
      (hcf.eventually (eventually_gt_nhds h)))).and eventually_mem_nhdsWithin).exists
    have := (hkeep _ hz).1 hz'.le
    simp [h0, he] at this
    exact absurd (show t < 0 from htn) (not_lt.2 this)

/-- **The germ.**  An orientation-preserving germ at the origin which keeps the half space is the
end of a family with small support which keeps the origin and the sides. -/
theorem exists_halfFamily_germ (he : ℓ e = 1) (hle : ‖ℓ‖ * ‖e‖ ≤ 1) {f : E → E} {W : Set E}
    (hW : IsOpen W) (hW0 : (0 : E) ∈ W) (hf : ContDiffOn ℝ ∞ f W) (hf0 : f 0 = 0)
    (hkeep : ∀ y ∈ W, 0 ≤ ℓ (f y) ↔ 0 ≤ ℓ y) (hdet : 0 < (fderiv ℝ f 0).det) {R : ℝ}
    (hR : 0 < R) :
    ∃ Θ, IsSupportedFamily (ball (0 : E) R) Θ ∧ KeepsSides ℓ 0 Θ ∧ (∀ t, Θ t 0 = 0) ∧
      Θ 1 =ᶠ[𝓝 0] f := by
  set L : E →L[ℝ] E := fderiv ℝ f 0 with hLdef
  set Le : E ≃L[ℝ] E := L.toContinuousLinearEquivOfDetNeZero hdet.ne'
  have hLe' : ∀ v, Le v = L v := fun v => rfl
  have hd0 : ContDiffAt ℝ ∞ f 0 := hf.contDiffAt (hW.mem_nhds hW0)
  have hfd : HasFDerivAt f (Le : E →L[ℝ] E) 0 := (hd0.differentiableAt (by simp)).hasFDerivAt
  -- a small ball
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ball (0 : E) ρ ⊆ W ∧ InjOn f (ball 0 ρ) ∧
      ∀ y ∈ ball (0 : E) ρ, Bijective (fderiv ℝ f y) := by
    let P := hd0.toOpenPartialHomeomorph f hfd (by simp)
    have hP0 : (0 : E) ∈ P.source := hd0.mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hc : ContinuousAt (fun y => (fderiv ℝ f y).det) 0 :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hf.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds hW0))
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hc.eventually
      (eventually_ne_nhds hdet.ne')).and ((hW.eventually_mem hW0).and
        (P.open_source.eventually_mem hP0)))
    refine ⟨ρ, hρ, fun y hy => (hball y hy).2.1, fun a ha b hb h => ?_, fun y hy =>
      ((fderiv ℝ f y).toContinuousLinearEquivOfDetNeZero (hball y hy).1).bijective⟩
    exact P.injOn (hball a ha).2.2 (hball b hb).2.2
      (by rw [show (P : E → E) = f from hd0.toOpenPartialHomeomorph_coe hfd (by simp)]; exact h)
  obtain ⟨hρW, hinj, hbij⟩ := hball
  have hzero : ∀ y ∈ ball (0 : E) ρ, ℓ (f y) = 0 ↔ ℓ y = 0 := fun y hy =>
    eq_zero_iff_of_keeps_half he hW hkeep (hρW hy)
      ((hf.contDiffAt (hW.mem_nhds (hρW hy))).differentiableAt (by simp)) (hbij y hy)
  -- the differential keeps the half space
  obtain ⟨s, hs, hL⟩ : ∃ s : ℝ, 0 < s ∧ ∀ x, ℓ (L x) = s * ℓ x := by
    have hline : ∀ x, HasDerivAt (fun t : ℝ => ℓ (f (t • x))) (ℓ (L x)) 0 := fun x => by
      have h : HasFDerivAt f L ((0 : ℝ) • x) := by rw [zero_smul]; exact hfd
      have h' := h.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const x)
      rw [one_smul] at h'
      exact ℓ.hasFDerivAt.comp_hasDerivAt 0 h'
    have hsmall : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), t • x ∈ ball (0 : E) ρ := fun x =>
      ((continuous_id.smul continuous_const).tendsto' 0 0 (by simp)).eventually
        (ball_mem_nhds _ hρ)
    have hker : ∀ x, ℓ x = 0 → ℓ (L x) = 0 := fun x hx => by
      refine (hline x).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hsmall x] with t ht
      exact (hzero _ ht).2 (by simp [hx])
    have hlin : ∀ x, ℓ (L x) = ℓ (L e) * ℓ x := fun x => by
      have h := hker (x - ℓ x • e) (by simp [he])
      rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul] at h
      linarith
    refine ⟨ℓ (L e), lt_of_le_of_ne (not_lt.1 fun hneg => ?_) fun h => ?_, hlin⟩
    · have ht := ((hasDerivAt_iff_tendsto_slope.1 (hline e)).mono_left
        (nhdsGT_le_nhdsNE (0 : ℝ))).eventually_lt_const hneg
      obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((ht.and ((hsmall e).filter_mono nhdsWithin_le_nhds)).and
        self_mem_nhdsWithin).exists
      have h0 : 0 ≤ ℓ (f (t • e)) := (hkeep _ (hρW h2)).2 (by simp [he, (show 0 < t from h3).le])
      rw [slope_def_field, zero_smul, hf0, map_zero, sub_zero, sub_zero] at h1
      exact absurd h1 (not_lt.2 (div_nonneg h0 (show 0 < t from h3).le))
    · obtain ⟨x, hx⟩ := Le.surjective e
      have := hlin x
      rw [← hLe', hx, he, ← h, zero_mul] at this
      exact one_ne_zero this
  obtain ⟨M, hMs, hM0, hM1, hMb⟩ := exists_halfPath he hdet hs hL
  -- a global map which agrees with the germ on the half ball
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ := exists_contDiff_eq_one_near
    (isCompact_closedBall (0 : E) (ρ / 2)) isOpen_ball (closedBall_subset_ball (half_lt_self hρ))
  set g : E → E := fun x => χ x • f x
  have hgs : ContDiff ℝ ∞ g := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ C
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hW.mem_nhds (hρW (hCU hx))))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [g, hχ0 y hy]
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hgf : ∀ x ∈ closedBall (0 : E) (ρ / 2), g =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ1) x hx] with y hy
    simp [g, hy]
  have h0mem : (0 : E) ∈ closedBall (0 : E) (ρ / 2) := mem_closedBall_self (by linarith)
  set Rf : ℝ → E → E := fun t x => Hadamard.meanFDeriv g (t • x) x
  have hRf : ContDiff ℝ ∞ fun p : ℝ × E => Rf p.1 p.2 :=
    Hadamard.contDiff_meanFDeriv_smul_apply hgs
  have hR0 : ∀ x, Rf 0 x = L x := fun x => by
    simp only [Rf, zero_smul, Hadamard.meanFDeriv_zero, (hgf 0 h0mem).fderiv_eq, L]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E) (ρ / 2),
      t • x ∈ closedBall (0 : E) (ρ / 2) := fun t ht x hx => by
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans hx
  have hin : closedBall (0 : E) (ρ / 2) ⊆ ball 0 ρ := closedBall_subset_ball (half_lt_self hρ)
  have hRt : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → ∀ x ∈ closedBall (0 : E) (ρ / 2),
      Rf t x = t⁻¹ • f (t • x) := fun t ht h x hx => by
    simp only [Rf, Hadamard.meanFDeriv_smul_apply hgs hg0 h x]
    rw [(hgf _ (hmem t ht x hx)).eq_of_nhds]
  have hRd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : E) (ρ / 2),
      HasFDerivAt (Rf t) (fderiv ℝ f (t • x)) x := by
    intro t ht x hx
    by_cases h : t = 0
    · subst h
      rw [show Rf 0 = L from funext hR0, zero_smul]
      exact L.hasFDerivAt
    · have h1 : HasFDerivAt (fun y => t⁻¹ • g (t • y))
          (t⁻¹ • (fderiv ℝ g (t • x)).comp (t • ContinuousLinearMap.id ℝ E)) x :=
        (((hgs.differentiable (by simp) (t • x)).hasFDerivAt).comp x
          ((hasFDerivAt_id x).const_smul t)).const_smul t⁻¹
      have h2 : t⁻¹ • (fderiv ℝ g (t • x)).comp (t • ContinuousLinearMap.id ℝ E) =
          fderiv ℝ g (t • x) := by
        ext v
        simp [smul_smul, inv_mul_cancel₀ h]
      rw [h2, (hgf _ (hmem t ht x hx)).fderiv_eq] at h1
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      exact Hadamard.meanFDeriv_smul_apply hgs hg0 h y
  -- the family
  set τ : ℝ → ℝ := Real.smoothTransition
  have hτI : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set F : ℝ → E → E := fun u x => M (τ u) (Le.symm (Rf (τ u) x))
  have hF : ContDiff ℝ ∞ (uncurry F) :=
    hMs.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk (Le.symm.contDiff.comp
      (hRf.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))))
  have hF0 : ∀ x, F 0 x = x := fun x => by
    simp only [F, τ, Real.smoothTransition.zero, hR0, hM0, ContinuousLinearMap.id_apply,
      ← hLe', Le.symm_apply_apply]
  have hFz : ∀ u, F u 0 = 0 := fun u => by simp [F, Rf]
  have hsymm : ∀ v, ℓ (Le.symm v) = 0 ↔ ℓ v = 0 := fun v => by
    conv_rhs => rw [← Le.apply_symm_apply v, hLe', hL]
    simp [hs.ne']
  have hFzero : ∀ u, ∀ y ∈ ball (0 : E) (ρ / 2), ℓ (F u y) = 0 ↔ ℓ y = 0 := fun u y hy => by
    have hy' := ball_subset_closedBall hy
    rw [(hMb _ (hτI u)).2, hsymm]
    by_cases h : τ u = 0
    · rw [h, hR0, hL]
      simp [hs.ne']
    · rw [hRt _ (hτI u) h y hy', map_smul, smul_eq_mul,
        mul_eq_zero_iff_left (inv_ne_zero h), hzero _ (hin (hmem _ (hτI u) y hy')), map_smul,
        smul_eq_mul, mul_eq_zero_iff_left h]
  obtain ⟨r, hr, hrρ, hrR⟩ : ∃ r > 0, r < ρ / 2 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : E) r, F u y ∈ ball (0 : E) R := by
    have h1 : ∀ᶠ y in 𝓝 (0 : E), ∀ u ∈ Icc (0 : ℝ) 1, F u y ∈ ball (0 : E) R := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun u _ => ?_
      exact ((hF.continuous.comp continuous_swap).tendsto' ((0 : E), u) 0 (hFz u)).eventually
        (ball_mem_nhds _ hR)
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
    refine ⟨min (r / 2) (ρ / 4), by positivity,
      lt_of_le_of_lt (min_le_right _ _) (by linarith), fun u hu y hy => hb y ?_ u hu⟩
    exact closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)) hy
  have hK : closedBall (0 : E) r ⊆ ball (0 : E) (ρ / 2) := closedBall_subset_ball hrρ
  obtain ⟨Θ, σ, hΘ, hkp, -, -, hσ1, -, hag⟩ := exists_supportedFamily_extending
    (isCompact_closedBall (0 : E) r) isOpen_ball hK (hF.contDiffOn) (fun y _ => hF0 y)
    isOpen_ball isOpen_empty (fun u y hy => hy.1.elim)
    (fun u _ x hx y hy h => by
      have h' := Le.symm.injective ((hMb _ (hτI u)).1.1 h)
      have hx' := ball_subset_closedBall (hK hx)
      have hy' := ball_subset_closedBall (hK hy)
      by_cases ht : τ u = 0
      · rw [ht, hR0, hR0, ← hLe', ← hLe'] at h'
        exact Le.injective h'
      · rw [hRt _ (hτI u) ht x hx', hRt _ (hτI u) ht y hy'] at h'
        exact smul_right_injective E ht (hinj (hin (hmem _ (hτI u) x hx'))
          (hin (hmem _ (hτI u) y hy')) (smul_right_injective E (inv_ne_zero ht) h')))
    (fun u _ x hx => by
      have hx' := ball_subset_closedBall (hK hx)
      have h := ((M (τ u)).hasFDerivAt.comp x
        ((Le.symm : E →L[ℝ] E).hasFDerivAt.comp x (hRd _ (hτI u) x hx')))
      rw [show F u = (M (τ u)) ∘ (Le.symm : E →L[ℝ] E) ∘ Rf (τ u) from rfl, h.fderiv]
      exact (hMb _ (hτI u)).1.comp (Le.symm.bijective.comp (hbij _ (hin (hmem _ (hτI u) x hx')))))
    fun u hu y hy => Or.inl (hrR u hu y hy)
  refine ⟨Θ, hΘ, hkp ℓ 0 e he hle fun u _ y hy => hFzero u y hy, fun t =>
    (hag.self_of_nhdsSet 0 (mem_closedBall_self hr.le) t).trans (hFz _), ?_⟩
  filter_upwards [eventually_nhdsSet_iff_forall.1 hag 0 (mem_closedBall_self hr.le),
    closedBall_mem_nhds (0 : E) (half_pos hρ)] with y hy hy'
  rw [hy 1, hσ1]
  simp only [F, τ, Real.smoothTransition.one, hM1,
    hRt 1 ⟨zero_le_one, le_rfl⟩ one_ne_zero y hy', inv_one, one_smul, ← hLe', Le.apply_symm_apply]

/-- Scaling is the end, on a given ball, of a family which keeps the sides. -/
theorem exists_halfFamily_smul (he : ℓ e = 1) (hle : ‖ℓ‖ * ‖e‖ ≤ 1) {c : ℝ} (hc : 0 < c)
    {K O : Set E} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Real.exp (u * Real.log c) • y ∈ O) :
    ∃ Θ, IsSupportedFamily O Θ ∧ KeepsSides ℓ 0 Θ ∧ ∀ y ∈ K, Θ 1 y = c • y := by
  set F : ℝ → E → E := fun u y => Real.exp (u * Real.log c) • y
  obtain ⟨Θ, σ, hΘ, hkp, -, -, hσ1, -, hag⟩ := exists_supportedFamily_extending hK isOpen_univ
    (subset_univ K) (f := F)
    ((((Real.contDiff_exp.comp (contDiff_fst.mul contDiff_const))).smul contDiff_snd).contDiffOn)
    (fun y _ => by simp [F]) hO isOpen_empty (fun u y hy => hy.1.elim)
    (fun u _ x _ y _ h => smul_right_injective E (Real.exp_pos _).ne' h)
    (fun u _ y _ => by
      rw [show fderiv ℝ (F u) y = Real.exp (u * Real.log c) • ContinuousLinearMap.id ℝ E from
        ((hasFDerivAt_id y).const_smul _).fderiv]
      exact MulAction.bijective₀ (Real.exp_pos _).ne')
    fun u hu y hy => Or.inl (hKO u hu y hy)
  refine ⟨Θ, hΘ, hkp ℓ 0 e he hle fun u _ y _ => ?_, fun y hy => ?_⟩
  · simp [F, Real.exp_ne_zero]
  · have := (eventually_nhdsSet_iff_forall.1 hag y hy).self_of_nhds 1
    rwa [hσ1, show F 1 y = c • y by simp [F, Real.exp_log hc]] at this

/-- A short move of the origin in the hyperplane. -/
theorem exists_halfFamily_translate (he : ℓ e = 1) (hle : ‖ℓ‖ * ‖e‖ ≤ 1) {v : E} (hv : ℓ v = 0) :
    ∃ Θ, IsSupportedFamily univ Θ ∧ KeepsSides ℓ 0 Θ ∧ Θ 1 0 = v := by
  obtain ⟨Θ, σ, hΘ, hkp, -, -, hσ1, -, hag⟩ := exists_supportedFamily_extending
    (isCompact_singleton (x := (0 : E))) isOpen_univ (subset_univ _)
    (f := fun u y => y + u • v)
    ((contDiff_snd.add (contDiff_fst.smul contDiff_const)).contDiffOn) (fun y _ => by simp)
    isOpen_univ isOpen_empty (fun u y hy => hy.1.elim) (fun u _ x _ y _ h => add_right_cancel h)
    (fun u _ y _ => by
      rw [fderiv_add_const, fderiv_fun_id]
      exact bijective_id)
    fun u _ y _ => Or.inl (mem_univ _)
  refine ⟨Θ, hΘ, hkp ℓ 0 e he hle fun u _ y _ => by simp [hv], ?_⟩
  have := (eventually_nhdsSet_iff_forall.1 hag 0 rfl).self_of_nhds 1
  rw [hσ1] at this
  simpa using this

/-- A chart of the space in which the domain is the half space. -/
structure IsHalfChart (ℓ : E →L[ℝ] ℝ) (D : Set E) (a : E → E) : Prop where
  /-- The chart is smooth. -/
  contDiff : ContDiff ℝ ∞ a
  /-- It is injective. -/
  injective : Injective a
  /-- Its differentials are bijective. -/
  bijective : ∀ x, Bijective (fderiv ℝ a x)
  /-- In it the domain is the half space. -/
  mem_iff : ∀ x, a x ∈ D ↔ 0 ≤ ℓ x

/-- A diffeomorphism of the space which keeps the domain and the orientation. -/
structure IsDomainMove (D : Set E) (F : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E) : Prop where
  /-- The domain is kept. -/
  mem_iff : ∀ x, F x ∈ D ↔ x ∈ D
  /-- The orientation is kept. -/
  det_pos : ∀ x, 0 < (fderiv ℝ F x).det

namespace IsDomainMove

variable {D : Set E} {F G : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}

omit [FiniteDimensional ℝ E] in
/-- Composites. -/
theorem trans (h : IsDomainMove D F) (h' : IsDomainMove D G) : IsDomainMove D (F.trans G) :=
  ⟨fun x => (h'.mem_iff (F x)).trans (h.mem_iff x), fun x => by
    show 0 < (fderiv ℝ (G ∘ F) x).det
    rw [fderiv_comp x (G.contMDiff.contDiff.differentiable (by simp) _)
      (F.contMDiff.contDiff.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (h'.det_pos _) (h.det_pos x)⟩

omit [FiniteDimensional ℝ E] in
/-- Inverses. -/
theorem symm (h : IsDomainMove D F) : IsDomainMove D F.symm :=
  ⟨fun x => by rw [← h.mem_iff, F.apply_symm_apply], fun x => by
    have e' : fderiv ℝ (F ∘ F.symm) x = ContinuousLinearMap.id ℝ E := by
      rw [show F ∘ F.symm = id from funext F.apply_symm_apply, fderiv_id]
    rw [fderiv_comp x (F.contMDiff.contDiff.differentiable (by simp) _)
      (F.symm.contMDiff.contDiff.differentiable (by simp) _)] at e'
    have := congrArg ContinuousLinearMap.det e'
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      show ((ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id from rfl,
      LinearMap.det_id] at this
    exact (pos_iff_pos_of_mul_pos (this ▸ one_pos)).1 (h.det_pos _)⟩

end IsDomainMove

omit [FiniteDimensional ℝ E] in
/-- The determinant of a chart does not vanish. -/
theorem IsHalfChart.det_ne_zero {D : Set E} {a : E → E} (ha : IsHalfChart ℓ D a) (x : E) :
    (fderiv ℝ a x).det ≠ 0 :=
  (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (fderiv ℝ a x).toLinearMap
    (ha.bijective x))).ne_zero

omit [FiniteDimensional ℝ E] in
/-- The determinant of a chart has one sign. -/
theorem IsHalfChart.det_mul_pos {D : Set E} {a : E → E}
    (ha : IsHalfChart ℓ D a) (x y : E) : 0 < (fderiv ℝ a x).det * (fderiv ℝ a y).det := by
  have hc : Continuous fun z => (fderiv ℝ a z).det :=
    ContinuousLinearMap.continuous_det.comp (ha.contDiff.continuous_fderiv (by simp))
  have hne : ∀ z, (fderiv ℝ a z).det ≠ 0 := ha.det_ne_zero
  rcases lt_or_gt_of_ne (hne x) with hx | hx <;> rcases lt_or_gt_of_ne (hne y) with hy | hy
  · exact mul_pos_of_neg_of_neg hx hy
  · obtain ⟨z, hz⟩ := intermediate_value_univ x y hc ⟨hx.le, hy.le⟩
    exact absurd hz (hne z)
  · obtain ⟨z, hz⟩ := intermediate_value_univ y x hc ⟨hy.le, hx.le⟩
    exact absurd hz (hne z)
  · exact mul_pos hx hy

variable {D : Set E} {a a' : E → E}

/-- A half chart is a local diffeomorphism. -/
theorem IsHalfChart.isLocalDiffeomorph (ha : IsHalfChart ℓ D a) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ a := fun x =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall ha.contDiff.contMDiff)
    (by rw [mfderiv_eq_fderiv]; exact ha.bijective x)

/-- A move carries half charts to half charts. -/
theorem IsHalfChart.comp_move (ha : IsHalfChart ℓ D a) {F : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (hF : IsDomainMove D F) : IsHalfChart ℓ D (F ∘ a) where
  contDiff := F.contMDiff.contDiff.comp ha.contDiff
  injective := F.injective.comp ha.injective
  bijective x := by
    rw [fderiv_comp x (F.contMDiff.contDiff.differentiable (by simp) _)
      (ha.contDiff.differentiable (by simp) _)]
    exact ((fderiv ℝ F (a x)).toContinuousLinearEquivOfDetNeZero
      (hF.det_pos _).ne').bijective.comp (ha.bijective x)
  mem_iff x := (hF.mem_iff _).trans (ha.mem_iff x)

/-- **Implanting.**  A family which keeps the sides acts through a half chart by a move. -/
theorem IsHalfChart.exists_isDomainMove (ha : IsHalfChart ℓ D a) {O : Set E} {Θ : ℝ → E → E}
    (hΘ : IsSupportedFamily O Θ) (hk : KeepsSides ℓ 0 Θ) :
    ∃ F : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, IsDomainMove D F ∧ (∀ z, F (a z) = a (Θ 1 z)) ∧
      ∀ x ∉ a '' O, F x = x := by
  have hall := hΘ
  obtain ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCO, hid⟩ := hΘ
  have hcm : ∀ Ψ : ℝ → E → E, ContDiff ℝ ∞ (uncurry Ψ) →
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × E => Ψ p.1 p.2 :=
    fun Ψ hΨ => hΨ.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  obtain ⟨Ξ, -, -, hΞq, hΞout⟩ := exists_diffeomorph_family_implant (I := 𝓘(ℝ, E))
    (J := 𝓘(ℝ, E)) ha.injective ha.isLocalDiffeomorph hC (hcm Θ h1) (hcm Θ' h3)
    (fun t x => (h4 t x).2) (fun t x => (h4 t x).1) h2 hid
  refine ⟨Ξ 1, ⟨fun x => ?_, fun x => ?_⟩, hΞq 1, fun x hx =>
    hΞout 1 x fun h => hx (image_mono hCO h)⟩
  · by_cases hx : x ∈ a '' C
    · obtain ⟨z, -, rfl⟩ := hx
      rw [hΞq, ha.mem_iff, ha.mem_iff, nonneg_iff_of_keepsSides hk]
    · rw [hΞout 1 x hx]
  · by_cases hx : x ∈ range a
    · obtain ⟨z, rfl⟩ := hx
      have h5 : fderiv ℝ (Ξ 1 ∘ a) z = fderiv ℝ (a ∘ Θ 1) z := by
        rw [show Ξ 1 ∘ a = a ∘ Θ 1 from funext (hΞq 1)]
      rw [fderiv_comp z ((Ξ 1).contMDiff.contDiff.differentiable (by simp) _)
          (ha.contDiff.differentiable (by simp) _),
        fderiv_comp z (ha.contDiff.differentiable (by simp) _)
          ((hall.contDiff 1).differentiable (by simp) _)] at h5
      have h6 := congrArg ContinuousLinearMap.det h5
      simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp] at h6
      have h7 := mul_pos (ha.det_mul_pos (Θ 1 z) z) (hall.det_fderiv_pos 1 z)
      simp only [ContinuousLinearMap.det] at h7 ⊢
      rw [mul_right_comm, ← h6] at h7
      nlinarith [mul_self_nonneg (LinearMap.det (fderiv ℝ a z : E →ₗ[ℝ] E))]
    · have hev : (Ξ 1 : E → E) =ᶠ[𝓝 x] id := by
        filter_upwards [(hC.image ha.contDiff.continuous).isClosed.isOpen_compl.mem_nhds
          fun h => hx (image_subset_range _ _ h)] with y hy
        exact hΞout 1 y hy
      rw [hev.fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]

/-- The centres of the half charts near a given one are reached from it by moves. -/
theorem IsHalfChart.eventually_exists_move (he : ℓ e = 1) (hle : ‖ℓ‖ * ‖e‖ ≤ 1)
    (ha : IsHalfChart ℓ D a) (hfr : ∀ x, a x ∈ frontier D → ℓ x = 0) :
    ∀ᶠ y in 𝓝[frontier D] a 0, ∃ F, IsDomainMove D F ∧ F (a 0) = y := by
  have hN : range a ∈ 𝓝 (a 0) :=
    (ha.isLocalDiffeomorph.isOpen_range).mem_nhds (mem_range_self 0)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hN, self_mem_nhdsWithin] with y ⟨z, hz⟩ hy
  subst hz
  obtain ⟨Θ, hΘ, hk, hv⟩ := exists_halfFamily_translate he hle (hfr z hy)
  obtain ⟨F, hF, hFa, -⟩ := ha.exists_isDomainMove hΘ hk
  exact ⟨F, hF, by rw [hFa, hv]⟩

/-- In a half chart the frontier is the hyperplane. -/
theorem IsHalfChart.mem_frontier_iff (he : ℓ e = 1) (ha : IsHalfChart ℓ D a) (x : E) :
    a x ∈ frontier D ↔ ℓ x = 0 := by
  have hmap : ∀ z, Filter.map a (𝓝 z) = 𝓝 (a z) := fun z =>
    le_antisymm (ha.contDiff.continuous.continuousAt)
      (ha.isLocalDiffeomorph.isOpenMap.nhds_le z)
  have hmem : ∀ {S : Set E}, S ∈ 𝓝 (a x) ↔ a ⁻¹' S ∈ 𝓝 x := fun {S} => by
    rw [← hmap x, Filter.mem_map]
  rw [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_nhds,
    mem_closure_iff_nhds]
  constructor
  · intro ⟨h1, h2⟩
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · obtain ⟨_, ⟨z, hz, rfl⟩, hzD⟩ := h2 (a '' {z | 0 < ℓ z})
        (hmem.2 (mem_of_superset ((isOpen_lt continuous_const ℓ.continuous).mem_nhds h)
          fun z hz => mem_image_of_mem a hz))
      exact hzD ((ha.mem_iff z).2 (le_of_lt hz))
    · obtain ⟨_, ⟨z, hz, rfl⟩, hzD⟩ := h1 (a '' {z | ℓ z < 0})
        (hmem.2 (mem_of_superset ((isOpen_lt ℓ.continuous continuous_const).mem_nhds h)
          fun z hz => mem_image_of_mem a hz))
      exact absurd ((ha.mem_iff z).1 hzD) (not_le.2 hz)
  · intro h0
    refine ⟨fun S hS => ⟨a x, mem_of_mem_nhds hS, (ha.mem_iff x).2 h0.ge⟩, fun S hS => ?_⟩
    have ht : Tendsto (fun t : ℝ => x + t • e) (𝓝[<] 0) (𝓝 x) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
        (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, htS, htn⟩ := ((ht.eventually (hmem.1 hS)).and eventually_mem_nhdsWithin).exists
    refine ⟨_, htS, fun h => ?_⟩
    have := (ha.mem_iff _).1 h
    simp [h0, he] at this
    exact absurd (show t < 0 from htn) (not_lt.2 this)

/-- Two positive half charts with one centre agree on a ball after a move. -/
theorem exists_isDomainMove_eqOn_of_eq (he : ℓ e = 1) (hle : ‖ℓ‖ * ‖e‖ ≤ 1)
    (ha : IsHalfChart ℓ D a) (ha' : IsHalfChart ℓ D a') (hd : 0 < (fderiv ℝ a 0).det)
    (hd' : 0 < (fderiv ℝ a' 0).det) (h0 : a 0 = a' 0) {r : ℝ} (hr : 0 < r) :
    ∃ F, IsDomainMove D F ∧ EqOn (F ∘ a) a' (closedBall 0 r) := by
  set W : Set E := a' ⁻¹' range a
  set f : E → E := fun z => invFunOn a univ (a' z)
  have hW : IsOpen W := ha.isLocalDiffeomorph.isOpen_range.preimage ha'.contDiff.continuous
  have hW0 : (0 : E) ∈ W := ⟨0, h0⟩
  have haf : ∀ z ∈ W, a (f z) = a' z := fun z hz =>
    invFunOn_eq (let ⟨w, hw⟩ := hz; ⟨w, mem_univ w, hw⟩)
  have hsmooth : ContDiffOn ℝ ∞ f W := fun z hz => by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (invFunOn a univ) (a' z) := by
      rw [← haf z hz]
      exact (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ ha.injective.injOn (mem_univ _)
        (ha.isLocalDiffeomorph _)).contMDiffAt
    exact ((contMDiffAt_iff_contDiffAt.1 h1).comp z
      ha'.contDiff.contDiffAt).contDiffWithinAt
  have hf0 : f 0 = 0 := ha.injective (by rw [haf 0 hW0, h0])
  have hdet : 0 < (fderiv ℝ f 0).det := by
    have heq : a ∘ f =ᶠ[𝓝 0] a' := eventually_of_mem (hW.mem_nhds hW0) haf
    have h1 := heq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp 0 (ha.contDiff.differentiable (by simp) _)
      ((hsmooth.contDiffAt (hW.mem_nhds hW0)).differentiableAt (by simp)), hf0] at h1
    rw [← h1] at hd'
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at hd'
    exact (pos_iff_pos_of_mul_pos hd').1 hd
  obtain ⟨Θ, hΘ, hk, -, hΘf⟩ := exists_halfFamily_germ he hle hW hW0 hsmooth hf0
    (fun y hy => by rw [← ha.mem_iff, haf y hy, ha'.mem_iff]) hdet one_pos
  obtain ⟨G, hG, hGa, -⟩ := ha.exists_isDomainMove hΘ hk
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hΘf.and (hW.eventually_mem hW0))
  obtain ⟨c, hc, hcr⟩ : ∃ c > 0, c * r < ρ :=
    ⟨ρ / (2 * r), by positivity, by field_simp; linarith⟩
  obtain ⟨S, hS, hSk, hSe⟩ := exists_halfFamily_smul he hle hc
    (isCompact_closedBall (0 : E) r) isOpen_univ fun _ _ _ _ => mem_univ _
  obtain ⟨A, hA, hAa, -⟩ := ha.exists_isDomainMove hS hSk
  obtain ⟨B, hB, hBa, -⟩ := ha'.exists_isDomainMove hS hSk
  refine ⟨(A.trans G).trans B.symm, (hA.trans hG).trans hB.symm, fun z hz => ?_⟩
  have hmem : c • z ∈ ball (0 : E) ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) hc.le).trans_lt hcr
  show B.symm (G (A (a z))) = a' z
  rw [hAa, hSe z hz, hGa, (hball _ hmem).1, haf _ (hball _ hmem).2, ← hSe z hz, ← hBa,
    B.symm_apply_apply]

/-- **Two positive half charts agree on a ball after a move**, if the frontier of the domain is
connected and has half charts everywhere. -/
theorem exists_isDomainMove_eqOn (he : ℓ e = 1) (hle : ‖ℓ‖ * ‖e‖ ≤ 1)
    (hchart : ∀ x ∈ frontier D, ∃ b, IsHalfChart ℓ D b ∧ b 0 = x)
    (hconn : IsPreconnected (frontier D)) (ha : IsHalfChart ℓ D a) (ha' : IsHalfChart ℓ D a')
    (hd : 0 < (fderiv ℝ a 0).det) (hd' : 0 < (fderiv ℝ a' 0).det) {r : ℝ} (hr : 0 < r) :
    ∃ F, IsDomainMove D F ∧ EqOn (F ∘ a) a' (closedBall 0 r) := by
  have hmove : ∀ x ∈ frontier D, ∀ y ∈ frontier D, ∃ F, IsDomainMove D F ∧ F x = y := by
    intro x hx y hy
    refine hconn.induction₂' (fun u v => ∃ F, IsDomainMove D F ∧ F u = v) (fun u hu => ?_) ?_
      hx hy
    · obtain ⟨b, hb, rfl⟩ := hchart u hu
      filter_upwards [hb.eventually_exists_move he hle fun z hz =>
        (hb.mem_frontier_iff he z).1 hz] with v hv
      obtain ⟨F, hF, h⟩ := hv
      exact ⟨⟨F, hF, h⟩, F.symm, hF.symm, by rw [← h, F.symm_apply_apply]⟩
    · rintro u v w - - - ⟨F, hF, hu⟩ ⟨G, hG, hv⟩
      exact ⟨F.trans G, hF.trans hG, (congrArg G hu).trans hv⟩
  obtain ⟨F, hF, hF0⟩ := hmove _ ((ha.mem_frontier_iff he 0).2 (map_zero ℓ)) _
    ((ha'.mem_frontier_iff he 0).2 (map_zero ℓ))
  have hdF : 0 < (fderiv ℝ (F ∘ a) 0).det := by
    rw [fderiv_comp 0 (F.contMDiff.contDiff.differentiable (by simp) _)
      (ha.contDiff.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hF.det_pos _) hd
  obtain ⟨G, hG, hGe⟩ :=
    exists_isDomainMove_eqOn_of_eq he hle (ha.comp_move hF) ha' hdF hd' hF0 hr
  exact ⟨F.trans G, hF.trans hG, hGe⟩

end HandleCalculus

end
