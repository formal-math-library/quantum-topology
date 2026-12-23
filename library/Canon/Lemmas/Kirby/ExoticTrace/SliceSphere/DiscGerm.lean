/-
A slice disc fitted to the germ of the handle.
-/
import Canon.Lemmas.Kirby.ZeroTrace.HandleMap
import Canon.Lemmas.Knot.DiscTube
import Canon.Lemmas.Knot.SliceDiscParam

/-!
# A slice disc fitted to the germ of the handle

A slice disc is moved by a diffeomorphism of four-space which keeps the ball, until, read in the
circle inversion, it continues the core of the handle smoothly through the seam.

## Main result

* `Kirby.ExoticTrace.exists_disc_eq_germ`: the disc.
-/

open Set Metric Function Filter
open scoped Topology ContDiff Manifold InnerProductSpace

namespace Kirby.ExoticTrace

/-- The inversion of the plane in the unit circle. -/
noncomputable def circleInv (z : ℂ) : ℂ := (‖z‖ ^ 2)⁻¹ • z

/-- The circle inversion inverts the modulus. -/
theorem norm_circleInv (z : ℂ) : ‖circleInv z‖ = ‖z‖⁻¹ := by
  rw [circleInv, norm_smul, norm_inv, norm_pow, norm_norm]
  rcases eq_or_ne ‖z‖ 0 with h | h
  · simp [h]
  · field_simp

/-- The circle inversion is an involution. -/
theorem circleInv_circleInv (z : ℂ) : circleInv (circleInv z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [circleInv]
  have h : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [circleInv, norm_circleInv, circleInv, smul_smul]
  rw [show ((‖z‖⁻¹) ^ 2)⁻¹ * (‖z‖ ^ 2)⁻¹ = 1 by field_simp, one_smul]

/-- The circle inversion is smooth away from the origin. -/
theorem contDiffAt_circleInv {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ circleInv z :=
  (((contDiff_norm_sq ℝ).contDiffAt).inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hz))).smul
    contDiffAt_id

/-- A point of the circle is fixed. -/
theorem circleInv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : circleInv z = z := by
  simp [circleInv, hz]

/-- The cut-off which is `1` outside the disc of radius `1/2` and `0` near the origin. -/
noncomputable def offOrigin (z : ℂ) : ℝ := Real.smoothTransition (8 * ‖z‖ ^ 2 - 1)

/-- The cut-off is smooth. -/
theorem contDiff_offOrigin : ContDiff ℝ ∞ offOrigin :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

/-- Outside the disc of radius `1/2` the cut-off is one. -/
theorem offOrigin_eq_one {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) : offOrigin z = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

/-- A map smooth away from the origin becomes smooth when cut off. -/
theorem contDiff_offOrigin_smul {f : ℂ → ℂ} (hf : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z) :
    ContDiff ℝ ∞ fun z => offOrigin z • f z := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun y : ℂ => 8 * ‖y‖ ^ 2 - 1) 0 := by fun_prop
    filter_upwards [hc.eventually_lt continuousAt_const
      (show 8 * ‖(0 : ℂ)‖ ^ 2 - 1 < 0 by simp)] with y hy
    simp [offOrigin, Real.smoothTransition.zero_of_nonpos hy.le]
  · exact contDiff_offOrigin.contDiffAt.smul (hf z hz)

/-- The twist which carries the framing of the disc to that of the tube. -/
noncomputable def untwist (n : ℤ) (z : ℂ) : ℂ := (‖z‖⁻¹ • z) ^ (-n)

/-- The twist is smooth away from the origin. -/
theorem contDiffAt_untwist (n : ℤ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (untwist n) z := by
  have h1 : ContDiffAt ℝ ∞ (fun y : ℂ => ‖y‖⁻¹ • y) z :=
    ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id
  have hne : ‖z‖⁻¹ • z ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hz)) hz
  have h2 : ContDiffAt ℝ ∞ (fun y : ℂ => y ^ (-n)) (‖z‖⁻¹ • z) := by
    obtain ⟨k, hk⟩ := Int.eq_nat_or_neg (-n)
    rcases hk with hk | hk <;> simp only [hk, zpow_natCast, zpow_neg]
    · exact (contDiff_id.pow k).contDiffAt
    · exact ((contDiff_id (𝕜 := ℝ) (E := ℂ)).pow k).contDiffAt.inv (pow_ne_zero k hne)
  exact ContDiffAt.comp (g := fun y : ℂ => y ^ (-n)) (f := fun y : ℂ => ‖y‖⁻¹ • y) z h2 h1

/-- The twist does not vanish. -/
theorem untwist_ne_zero (n : ℤ) {z : ℂ} (hz : z ≠ 0) : untwist n z ≠ 0 :=
  zpow_ne_zero _ (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hz)) hz)

/-- The twist depends only on the direction. -/
theorem untwist_smul (n : ℤ) {t : ℝ} (ht : 0 < t) (z : ℂ) : untwist n (t • z) = untwist n z := by
  rw [untwist, untwist, norm_smul, Real.norm_of_nonneg ht.le, smul_smul]
  congr 2
  field_simp

/-- On the circle the twist is a power. -/
theorem untwist_coe (n : ℤ) (a : Circle) : untwist n (a : ℂ) = ((a ^ (-n) : Circle) : ℂ) := by
  rw [untwist, a.norm_coe, inv_one, one_smul, Circle.coe_zpow]

/-- **The disc fitted to a germ.**  Let `Λ` be a germ along the seam of a tube of a slice knot,
transverse to the sphere.  Then the knot bounds a disc in the ball which near the circle is `Λ`
read in the circle inversion. -/
theorem exists_disc_eq_germ {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Knot.Tube K) (hK : Knot.IsSlice K) {Λ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {r : ℝ}
    (hr : 0 < r) (hΛ : ContDiff ℝ ∞ Λ)
    (hΛT : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ r → Λ ((a : ℂ), b) = tubePoint T (a, b))
    (hΛin : ∀ a : Circle, ⟪Λ ((a : ℂ), 0), fderiv ℝ Λ ((a : ℂ), 0) ((a : ℂ), 0)⟫_ℝ < 0) :
    ∃ e : ℂ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ e ∧ InjOn e (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ e z)) ∧ (∀ z, ‖z‖ < 1 → ‖e z‖ < 1) ∧
      ∀ᶠ z in 𝓝ˢ (sphere (0 : ℂ) 1), e z = Λ (circleInv z, 0) := by
  obtain ⟨d, hd, hdi, hdd, hdin, hdK, hdout⟩ := hK.exists_disc
  obtain ⟨n, Δ, ε, hε, hε1, hΔ, hΔi, hΔd, hΔin, hΔT, hΔout, hΔ0⟩ :=
    T.exists_discTube hd hdi hdd hdin hdK hdout
  set M : ℂ × ℂ → ℂ × ℂ := fun q =>
    (offOrigin q.1 • circleInv q.1, (offOrigin q.1 • untwist n q.1) * q.2) with hMdef
  have hM : ContDiff ℝ ∞ M :=
    ((contDiff_offOrigin_smul fun z hz => contDiffAt_circleInv hz).comp contDiff_fst).prodMk
      (((contDiff_offOrigin_smul fun z hz => contDiffAt_untwist n hz).comp contDiff_fst).mul
        contDiff_snd)
  have hMeq : ∀ q : ℂ × ℂ, 1 / 2 ≤ ‖q.1‖ → M q = (circleInv q.1, untwist n q.1 * q.2) :=
    fun q hq => by simp [M, offOrigin_eq_one hq]
  set Φ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := Δ ∘ M with hΦdef
  have hΦ : ContDiff ℝ ∞ Φ := hΔ.comp hM
  have hrε : ∀ {b : ℂ}, ‖b‖ ≤ min r ε → ‖b‖ ≤ r ∧ ‖b‖ ≤ ε := fun h =>
    ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  have hcirc : ∀ (a : Circle) (b : ℂ),
      M ((a : ℂ), b) = ((a : ℂ), ((a ^ (-n) : Circle) : ℂ) * b) := fun a b => by
    rw [hMeq _ (by simp only [Circle.norm_coe]; norm_num), circleInv_of_norm_eq_one a.norm_coe,
      untwist_coe]
  have hΦT : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ ε → Φ ((a : ℂ), b) = tubePoint T (a, b) := by
    intro a b hb
    have hb' : ‖((a ^ (-n) : Circle) : ℂ) * b‖ ≤ ε := by
      rwa [norm_mul, Circle.norm_coe, one_mul]
    have h := hΔT (Complex.arg (a : ℂ)) _ hb'
    rw [Circle.exp_arg, ← zsmul_eq_mul, Circle.exp_zsmul, Circle.exp_arg, ← mul_assoc, ← Circle.coe_mul,
      zpow_neg, mul_inv_cancel, Circle.coe_one, one_mul] at h
    show Δ (M ((a : ℂ), b)) = _
    rw [hcirc, zpow_neg, h]
    rfl
  have hlines : ∀ (a : Circle) (b : ℂ), HasDerivAt (fun t : ℝ => M (t • (a : ℂ), b))
      (-(a : ℂ), 0) 1 := by
    intro a b
    have h1 : HasDerivAt (fun t : ℝ => (t⁻¹ • (a : ℂ), ((a ^ (-n) : Circle) : ℂ) * b))
        (-(a : ℂ), 0) 1 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using (hasDerivAt_inv (one_ne_zero (α := ℝ))).smul_const (a : ℂ)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    have ht0 : 0 < t := by linarith
    have hnorm : ‖t • (a : ℂ)‖ = t := by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg ht0.le]
    rw [hMeq _ (by simp only; rw [hnorm]; exact ht.le), untwist_smul n ht0, untwist_coe, circleInv,
      hnorm, smul_smul]
    congr 2
    field_simp
  have hΦin : ∀ (a : Circle) (b : ℂ), ‖b‖ ≤ min r ε →
      ⟪Φ ((a : ℂ), b), fderiv ℝ Φ ((a : ℂ), b) ((a : ℂ), 0)⟫_ℝ < 0 := by
    intro a b hb
    have hline : HasDerivAt (fun t : ℝ => (t • (a : ℂ), b)) ((a : ℂ), (0 : ℂ)) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (a : ℂ)).prodMk (hasDerivAt_const _ b)
    have h1 := (hΦ.differentiable (by simp) ((a : ℂ), b)).hasFDerivAt.comp_hasDerivAt_of_eq 1 hline
      (by simp)
    have h2 : HasDerivAt (fun t : ℝ => Φ (t • (a : ℂ), b))
        (fderiv ℝ Δ (M ((a : ℂ), b)) (-(a : ℂ), 0)) 1 :=
      (hΔ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 1 (hlines a b)
        (by simp)
    have h3 := hΔout (a : ℂ) (((a ^ (-n) : Circle) : ℂ) * b) a.norm_coe
      (by rw [norm_mul, Circle.norm_coe, one_mul]; exact (hrε hb).2)
    rw [show fderiv ℝ Φ ((a : ℂ), b) ((a : ℂ), 0) = _ from h1.unique h2]
    show ⟪Δ (M ((a : ℂ), b)), _⟫_ℝ < 0
    rw [hcirc, show (-(a : ℂ), (0 : ℂ)) = -((a : ℂ), (0 : ℂ)) by simp, map_neg, inner_neg_right]
    linarith
  have hMi : ∀ a : Circle, Injective (fderiv ℝ M ((a : ℂ), 0)) := by
    intro a
    set q : ℂ × ℂ := ((a : ℂ), 0)
    have hMq : M q = q := by
      show M ((a : ℂ), 0) = _
      rw [hcirc, mul_zero]
    have hN : DifferentiableAt ℝ
        (fun p : ℂ × ℂ => (circleInv p.1, (untwist n (circleInv p.1))⁻¹ * p.2)) q := by
      have hne : (q.1 : ℂ) ≠ 0 := Circle.coe_ne_zero a
      have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => circleInv p.1) q :=
        (contDiffAt_circleInv hne).comp q contDiffAt_fst
      have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => (untwist n (circleInv p.1))⁻¹) q := by
        refine ((contDiffAt_untwist n ?_).comp q h1).inv (untwist_ne_zero n ?_) <;>
        · show circleInv (a : ℂ) ≠ 0
          rw [circleInv_of_norm_eq_one a.norm_coe]; exact Circle.coe_ne_zero a
      exact (h1.prodMk (h2.mul contDiffAt_snd)).differentiableAt (by simp)
    have hev : (fun p : ℂ × ℂ => (circleInv p.1, (untwist n (circleInv p.1))⁻¹ * p.2)) ∘ M
        =ᶠ[𝓝 q] id := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
        (show (1 / 2 : ℝ) < ‖q.1‖ by simp only [q, Circle.norm_coe]; norm_num)] with p hp
      change 1 / 2 < ‖p.1‖ at hp
      have hp0 : p.1 ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      simp only [comp_apply, hMeq p hp.le, circleInv_circleInv, id_eq]
      rw [← mul_assoc, inv_mul_cancel₀ (untwist_ne_zero n hp0), one_mul]
    have hcomp := fderiv_comp q (hMq.symm ▸ hN) (hM.differentiable (by simp) q)
    rw [hev.fderiv_eq, fderiv_id] at hcomp
    exact LeftInverse.injective (g := fderiv ℝ _ (M q)) fun v =>
      (DFunLike.congr_fun hcomp v).symm
  have hbij : ∀ a : Circle, Bijective (fderiv ℝ Φ ((a : ℂ), 0)) := by
    intro a
    rw [hΦdef, fderiv_comp _ (hΔ.differentiable (by simp) _) (hM.differentiable (by simp) _)]
    refine (hΔd _ ?_).comp ⟨hMi a, LinearMap.injective_iff_surjective.1
      (show Injective (fderiv ℝ M ((a : ℂ), 0)).toLinearMap from hMi a)⟩
    rw [hcirc, mul_zero]
    exact ⟨mem_closedBall_zero_iff.2 a.norm_coe.le, mem_closedBall_self hε.le⟩
  have hi : InjOn Φ (sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (min r ε)) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨a', b'⟩ ⟨ha', hb'⟩ h
    have e1 : Φ (a, b) = tubePoint T (⟨a, ha⟩, b) :=
      hΦT ⟨a, ha⟩ b (hrε (mem_closedBall_zero_iff.1 hb)).2
    have e2 : Φ (a', b') = tubePoint T (⟨a', ha'⟩, b') :=
      hΦT ⟨a', ha'⟩ b' (hrε (mem_closedBall_zero_iff.1 hb')).2
    rw [e1, e2] at h
    have h' := Prod.ext_iff.1 (injective_tubePoint T h)
    exact Prod.ext (congrArg Subtype.val h'.1) h'.2
  obtain ⟨Θ, hΘ, hΘi, hΘd, hΘle, hΘev⟩ := HandleMap.exists_diffeomorph_eq (lt_min hr hε) hΦ hΛ
    (fun a b h => by rw [hΦT a b (hrε h).2, hΛT a b (hrε h).1])
    (fun a b h => by rw [hΛT a b (hrε h).1, norm_tubePoint]) hi hbij hΦin hΛin
  refine ⟨Θ ∘ d, hΘ.comp hd, hΘi.comp_injOn hdi, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · rw [fderiv_comp z (hΘ.differentiable (by simp) _) (hd.differentiable (by simp) z)]
    exact (hΘd _).1.comp (hdd z hz)
  · have ho : IsOpen (Θ '' ball 0 1) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      have hs := ((hΘ.contDiffAt (x := x)).hasStrictFDerivAt' (f' :=
        ((LinearEquiv.ofBijective (fderiv ℝ Θ x).toLinearMap (hΘd x)).toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))) ?_ (by simp))
      · exact hs.map_nhds_eq_of_equiv ▸ image_mem_map (isOpen_ball.mem_nhds hx)
      · exact ((hΘ.differentiable (by simp) x).hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
    have hsub : Θ '' ball 0 1 ⊆ ball 0 1 := by
      conv_rhs => rw [← interior_closedBall (0 : EuclideanSpace ℝ (Fin 4)) one_ne_zero]
      refine interior_maximal ?_ ho
      rintro _ ⟨x, hx, rfl⟩
      exact mem_closedBall_zero_iff.2 ((hΘle x).2 (mem_ball_zero_iff.1 hx).le)
    exact mem_ball_zero_iff.1 (hsub ⟨d z, mem_ball_zero_iff.2 (hdin z hz), rfl⟩)
  · rw [eventually_nhdsSet_iff_forall]
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [hz1]; exact one_ne_zero)
    have hc : ContinuousAt (fun y : ℂ => ((circleInv y, 0) : ℂ × ℂ)) z :=
      (contDiffAt_circleInv hz0).continuousAt.prodMk continuousAt_const
    have hev := hc.eventually (eventually_nhdsSet_iff_forall.1 hΘev (circleInv z, 0)
      ⟨by rw [circleInv_of_norm_eq_one hz1]; exact hz, rfl⟩)
    filter_upwards [hev, continuous_norm.continuousAt.eventually_lt continuousAt_const
      (show ‖z‖ < 2 by rw [hz1]; norm_num),
      continuousAt_const.eventually_lt continuous_norm.continuousAt
      (show (0 : ℝ) < ‖z‖ by rw [hz1]; norm_num)] with y hy hy2 hy0
    have hhalf : 1 / 2 ≤ ‖circleInv y‖ := by
      rw [norm_circleInv, le_inv_comm₀ (by norm_num) hy0]
      linarith
    rw [← hy]
    show Θ (d y) = Θ (Δ (M (circleInv y, 0)))
    rw [hMeq _ hhalf, circleInv_circleInv, mul_zero, hΔ0]

end Kirby.ExoticTrace
