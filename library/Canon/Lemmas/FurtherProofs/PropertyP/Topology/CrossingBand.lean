/-
The band on which a map of a surface to the circle is not one.
-/
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.HomeomorphInvariance
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleDegree
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Direction
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.ValueFlow

/-!
# The band of a crossing map

A crossing map of a surface is not `1` on a band, which is an annulus: the circles about the origin
are the fibres, and the map of degree one along them is the coordinate up to a square.

## Main results

* `FurtherProofs.PropertyP.nonempty_diffeomorph_circle`: manifolds homeomorphic to the circle.
* `FurtherProofs.PropertyP.exists_band`: surfaces with a proper function without critical points.
* `FurtherProofs.PropertyP.isSquareTimes_of_odd_degree`: functions on an annulus.
* `FurtherProofs.PropertyP.IsCrossing.exists_annulus`: the band of a crossing map.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- A manifold homeomorphic to the circle is diffeomorphic to it. -/
theorem nonempty_diffeomorph_circle {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) N] [IsManifold (𝓡 1) ∞ N] (e : Circle ≃ₜ N) :
    Nonempty (Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N) := by
  have := e.compactSpace
  have := e.t2Space
  have := e.surjective.connectedSpace e.continuous
  obtain ⟨o⟩ := IsOrientableB.of_homeomorph ⟨Surface.circleOrientation⟩ e
  exact ⟨(exists_diffeomorph_circle_preserves finrank_euclideanSpace_fin o).choose⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- **Bands.**  A surface with a proper function without critical points one fibre of which is a
circle is an annulus. -/
theorem exists_band {F : M → ℝ} (hF : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F)
    (hd : ∀ x, mfderiv (𝓡 2) 𝓘(ℝ) F x ≠ 0) {r : ℝ} (hr : ∀ x, |F x| < r)
    (hK : ∀ a < r, IsCompact {x | |F x| ≤ a}) (e : Circle ≃ₜ zeroSet fun _ : Fin 1 => F) :
    ∃ c : ℂ → M, InjOn c {u | |Real.log ‖u‖| < r ∧ u ≠ 0} ∧
      (∀ u, |Real.log ‖u‖| < r → u ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c u ∧
        F (c u) = Real.log ‖u‖) ∧ SurjOn c {u | |Real.log ‖u‖| < r ∧ u ≠ 0} univ := by
  obtain ⟨Θ, hΘ, hΘ0, hΘF⟩ := exists_valueFlow hF hd hr hK
  have hf : IsRegularZeroSet (𝓡 2) 1 fun _ : Fin 1 => F := {
    contMDiff := fun _ => hF
    isInteriorPoint := fun x _ => BoundarylessManifold.isInteriorPoint
    finrank_eq := by simp
    surjective := fun x _ w => by
      have h1 : Surjective (mfderiv (𝓡 2) 𝓘(ℝ) F x).toLinearMap :=
        LinearMap.surjective (f := (mfderiv (𝓡 2) 𝓘(ℝ) F x).toLinearMap) fun h =>
          hd x (ContinuousLinearMap.coe_injective h)
      obtain ⟨v, hv⟩ := h1 (w 0)
      exact ⟨v, fun l => by rw [Subsingleton.elim l 0]; exact hv⟩ }
  let := hf.chartedSpace
  have := hf.isManifold
  obtain ⟨φ⟩ := nonempty_diffeomorph_circle e
  have hφ : ∀ z, F (φ z) = 0 := fun z => (φ z).2 0
  have hr0 : 0 < r := (abs_nonneg _).trans_lt (hr (φ 1))
  have hz : ∀ x, |F x + -F x| < r := fun x => by rwa [add_neg_cancel, abs_zero]
  let G : M → zeroSet fun _ : Fin 1 => F := fun x => ⟨Θ (-F x, x), fun _ =>
    (hΘF x _ (hz x)).1.trans (add_neg_cancel _)⟩
  have hG : ContMDiff (𝓡 2) (𝓡 1) ∞ G := by
    rw [← contMDiffOn_univ]
    refine hf.contMDiffOn_of_comp_val ?_
    exact hΘ.comp (hF.neg.prodMk contMDiff_id).contMDiffOn fun x _ => hz x
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let A : Set ℂ := {u | |Real.log ‖u‖| < r ∧ u ≠ 0}
  have hA : IsOpen A := by
    have h1 : IsOpen ({u : ℂ | u ≠ 0} ∩ (fun u => |Real.log ‖u‖|) ⁻¹' Iio r) :=
      (continuousOn_id.norm.log fun u hu => norm_ne_zero_iff.2 hu).abs.isOpen_inter_preimage
        isOpen_ne isOpen_Iio
    rwa [inter_comm] at h1
  let c : ℂ → M := fun u => Θ (Real.log ‖u‖, φ (Circle.exp (Complex.arg u)))
  let d : M → ℂ := fun x => Real.exp (F x) • (φ.symm (G x) : ℂ)
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ c A := by
    refine hΘ.comp (ContMDiffOn.prodMk (fun u hu => ?_) fun u hu => ?_) fun u hu => ?_
    · exact ((contDiffAt_norm ℝ hu.2).log (norm_ne_zero_iff.2 hu.2)).contMDiffAt.contMDiffWithinAt
    · exact ((hf.contMDiff_val.comp φ.contMDiff).contMDiffAt.comp u
        (contMDiffAt_exp_arg hu.2)).contMDiffWithinAt
    · show |F (φ _) + Real.log ‖u‖| < r
      rw [hφ, zero_add]
      exact hu.1
  have hd : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ d := (Real.contDiff_exp.contMDiff.comp hF).smul
    (contMDiff_coe_sphere.comp (φ.symm.contMDiff.comp hG))
  have hcF : ∀ u ∈ A, F (c u) = Real.log ‖u‖ := fun u hu => by
    rw [(hΘF _ _ (by rw [hφ, zero_add]; exact hu.1)).1, hφ, zero_add]
  have hdc : ∀ u ∈ A, d (c u) = u := fun u hu => by
    have h1 : G (c u) = φ (Circle.exp (Complex.arg u)) := Subtype.ext (by
      show Θ (-F (c u), c u) = _
      rw [hcF u hu, (hΘF _ _ (by rw [hφ, zero_add]; exact hu.1)).2 _
        (by rwa [hφ, zero_add, add_neg_cancel, abs_zero]), add_neg_cancel, hΘ0])
    show Real.exp (F (c u)) • (φ.symm (G (c u)) : ℂ) = u
    rw [h1, hcF u hu, φ.symm_apply_apply, Real.exp_log (norm_pos_iff.2 hu.2), Circle.coe_exp,
      Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  have hcd : ∀ x, d x ∈ A ∧ c (d x) = x := fun x => by
    have h1 : ∀ z : Circle, ‖Real.exp (F x) • (z : ℂ)‖ = Real.exp (F x) ∧
        Circle.exp (Complex.arg (Real.exp (F x) • (z : ℂ))) = z := fun z => by
      rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, Real.abs_exp, Complex.real_smul,
        Complex.arg_real_mul _ (Real.exp_pos _), Circle.exp_arg]
      exact ⟨rfl, rfl⟩
    obtain ⟨h2, h3⟩ := h1 (φ.symm (G x))
    have h4 : Real.log ‖d x‖ = F x := (congrArg Real.log h2).trans (Real.log_exp _)
    refine ⟨⟨by rw [h4]; exact hr x, smul_ne_zero (Real.exp_pos _).ne' (Circle.coe_ne_zero _)⟩,
      (congrArg₂ (fun t z => Θ (t, (φ z : M))) h4 h3).trans ?_⟩
    rw [φ.apply_symm_apply]
    show Θ (F x, Θ (-F x, x)) = x
    rw [(hΘF x _ (hz x)).2 _ (by rw [add_neg_cancel, zero_add]; exact hr x), neg_add_cancel, hΘ0]
  let Φ : PartialDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ℂ M ∞ := {
    toFun := c
    invFun := d
    source := A
    target := univ
    map_source' := fun u _ => mem_univ _
    map_target' := fun x _ => (hcd x).1
    left_inv' := hdc
    right_inv' := fun x _ => (hcd x).2
    open_source := hA
    open_target := isOpen_univ
    contMDiffOn_toFun := hc
    contMDiffOn_invFun := hd.contMDiffOn }
  exact ⟨c, LeftInvOn.injOn hdc, fun u hu hu0 => ⟨⟨Φ, ⟨hu, hu0⟩, fun _ _ => rfl⟩, hcF u ⟨hu, hu0⟩⟩,
    fun x _ => ⟨d x, hcd x⟩⟩

/-- **Functions of odd degree** on an annulus are squares times the coordinate. -/
theorem isSquareTimes_of_odd_degree {r : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f {u | |Real.log ‖u‖| < r ∧ u ≠ 0})
    (hf0 : ∀ u, |Real.log ‖u‖| < r → u ≠ 0 → f u ≠ 0) {F : C(Circle, Circle)}
    (hF : ∀ z : Circle, (F z : ℂ) = f z) (hd : Odd (Circle.degree F)) :
    IsSquareTimes {u | |Real.log ‖u‖| < r ∧ u ≠ 0} (fun u => u) f := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
    ((Circle.degree_zpow_mul_zpow F (ContinuousMap.id Circle) 1 (-(2 * k + 1))).trans
      (by rw [Circle.degree_id, hk]; ring))
  have h1 : ∀ z : Circle, f z = ((Circle.exp (φ z / 2) * z ^ k : Circle) : ℂ) ^ 2 * z := fun z => by
    have h2 : F z ^ (1 : ℤ) * z ^ (-(2 * k + 1)) = Circle.exp (φ z) := hφ z
    rw [zpow_one, zpow_neg, mul_inv_eq_iff_eq_mul] at h2
    rw [← hF, h2, ← Circle.coe_pow, ← Circle.coe_mul, mul_pow, sq (Circle.exp _), ← Circle.exp_add,
      add_halves, mul_assoc, zpow_add_one, mul_comm 2 k, zpow_mul]
    norm_cast
  set A : Set ℂ := {u | |Real.log ‖u‖| < r ∧ u ≠ 0}
  let P : ℂ → Circle := fun u => Circle.exp (Complex.arg u)
  have hP : ContinuousOn P A := fun u hu =>
    (contMDiffAt_exp_arg hu.2).continuousAt.continuousWithinAt
  have hP' : ContinuousOn (fun u => (P u : ℂ)) A := continuous_subtype_val.comp_continuousOn hP
  have hPu : ∀ u : ℂ, (‖u‖ : ℂ) * (P u : ℂ) = u := fun u => by
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have h2 : IsSquareTimes A (fun u => u) fun u => (P u : ℂ) := by
    refine .of_slitPlane continuousOn_id hP' fun u hu => ?_
    have h3 : (P u : ℂ) / u = (‖u‖⁻¹ : ℝ) := by
      rw [div_eq_iff hu.2, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀, hPu]
      exact_mod_cast norm_ne_zero_iff.2 hu.2
    rw [h3, Complex.ofReal_mem_slitPlane]
    exact inv_pos.2 (norm_pos_iff.2 hu.2)
  have h3 : IsSquareTimes A (fun u => (P u : ℂ)) fun u => f (P u) :=
    ⟨fun u => (Circle.exp (φ (P u) / 2) * P u ^ k : Circle),
      (continuous_subtype_val.comp ((Circle.exp.continuous.comp (φ.continuous.div_const 2)).mul
        (continuous_zpow k))).comp_continuousOn hP, fun u _ => ⟨Circle.coe_ne_zero _, h1 _⟩⟩
  -- the homotopy along the rays
  let K : ℝ × ℂ → ℂ := fun p => (Real.exp (p.1 * Real.log ‖p.2‖) : ℂ) * (P p.2 : ℂ)
  have hK : ContinuousOn K (Icc 0 1 ×ˢ A) :=
    (Complex.continuous_ofReal.comp_continuousOn (continuousOn_fst.mul (continuousOn_snd.norm.log
      fun p hp => norm_ne_zero_iff.2 hp.2.2)).rexp).mul (hP'.comp continuousOn_snd fun p hp => hp.2)
  have hKA : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ A, K p ∈ A := fun p hp => by
    refine ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _)⟩
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
      Real.log_exp, abs_mul, abs_of_nonneg hp.1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hp.1.2).trans_lt hp.2.1
  obtain ⟨s, hs, h4⟩ := IsSquareTimes.of_homotopy (K := fun p => f (K p)) (hf.comp hK hKA)
    fun t ht u hu => hf0 _ (hKA (t, u) ⟨ht, hu⟩).1 (hKA (t, u) ⟨ht, hu⟩).2
  refine (h2.trans h3).trans ⟨s, hs, fun u hu => ⟨(h4 u hu).1, ?_⟩⟩
  have h5 := (h4 u hu).2
  simp only [K, one_mul, zero_mul, Real.exp_zero, Complex.ofReal_one,
    Real.exp_log (norm_pos_iff.2 hu.2), hPu] at h5
  exact h5

open Complex in
/-- **The band of a crossing map** is an annulus, on which the map of degree one is the coordinate
up to a square. -/
theorem IsCrossing.exists_annulus {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    {g b : S → ℂ} (hg : IsCrossing g b) (hb : Continuous b) (hb1 : ∀ s, ‖b s‖ = 1) :
    ∃ (c : ℂ → S) (r : ℂ → ℂ),
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ c {u | |Real.log ‖u‖| < Real.pi ∧ u ≠ 0} ∧
      InjOn c {u | |Real.log ‖u‖| < Real.pi ∧ u ≠ 0} ∧
      (∀ u, |Real.log ‖u‖| < Real.pi → u ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c u ∧
        g (c u) = -Complex.exp (Real.log ‖u‖ * Complex.I) ∧ b (c u) = r u ^ 2 * u) ∧
      ContinuousOn r {u | |Real.log ‖u‖| < Real.pi ∧ u ≠ 0} ∧
      c '' {u | |Real.log ‖u‖| < Real.pi ∧ u ≠ 0} = {s | g s ≠ 1} := by
  let M : TopologicalSpace.Opens S := ⟨{s | g s ≠ 1}, isOpen_ne.preimage hg.contMDiff.continuous⟩
  have : SecondCountableTopology S :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) S
  have : LocallyCompactSpace M := M.isOpen.locallyCompactSpace
  let F : M → ℝ := fun x => arg (-g x)
  have hM : ∀ x : M, -g x ∈ slitPlane := fun x => neg_mem_slitPlane (hg.norm_eq_one x) x.2
  have hgF : ∀ x : M, g x = -exp (F x * I) := fun x => by
    have h1 := norm_mul_exp_arg_mul_I (-g x)
    rw [norm_neg, hg.norm_eq_one, ofReal_one, one_mul] at h1
    rw [h1, neg_neg]
  have hval : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : M → S) := contMDiff_subtype_val
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F := fun x => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun z => (log z).im) (-g x) :=
      (imCLM.contDiff.contDiffAt.comp _ ((contDiffAt_log (hM x)).restrict_scalars ℝ)).contMDiffAt
    exact (h1.comp x (f := fun y : M => -g y) (hg.contMDiff.comp hval).neg.contMDiffAt)
      |>.congr_of_eventuallyEq (.of_forall fun y => (log_im _).symm)
  have hd : ∀ x, mfderiv (𝓡 2) 𝓘(ℝ) F x ≠ 0 := fun x h0 => by
    have h1 := isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := ∞) M x
    have h2 : Surjective (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : M → S) x) :=
      (h1.mfderivToContinuousLinearEquiv (by simp)).surjective
    have h3 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x : M => g x) x
        ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g x).comp (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : M → S) x)) :=
      (hg.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt.comp x
        (hval.mdifferentiable (by simp) x).hasMFDerivAt
    have h4 : HasFDerivAt (fun y : ℝ => -exp (y * I)) (fderiv ℝ (fun y : ℝ => -exp (y * I)) (F x))
        (F x) := DifferentiableAt.hasFDerivAt (by fun_prop)
    have h5 := h4.hasMFDerivAt.comp x (hF.mdifferentiable (by simp) x).hasMFDerivAt
    rw [h0] at h5
    refine hg.mfderiv_ne_zero x x.2 (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := h2 v
    have h6 := hasMFDerivAt_unique h3 (h5.congr_of_eventuallyEq (.of_forall hgF))
    exact (DFunLike.congr_fun h6 w).trans (map_zero (fderiv ℝ (fun y : ℝ => -exp (y * I)) (F x)))
  have hr : ∀ x, |F x| < Real.pi := fun x => by
    have h1 := slitPlane_arg_ne_pi (hM x)
    exact abs_lt.2 ⟨neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne h1⟩
  have hK : ∀ a < Real.pi, IsCompact {x | |F x| ≤ a} := fun a ha => by
    rcases lt_or_ge a 0 with h | h
    · rw [show {x | |F x| ≤ a} = ∅ from eq_empty_of_forall_notMem fun x hx =>
        (h.trans_le (abs_nonneg _)).not_ge hx]
      exact isCompact_empty
    · have h1 : IsClosed {s | Real.cos a ≤ -(g s).re} :=
        isClosed_le continuous_const (continuous_re.comp hg.contMDiff.continuous).neg
      rw [Subtype.isCompact_iff]
      convert! h1.isCompact
      ext s
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (abs_arg_neg_le_iff ⟨h, ha.le⟩ (hg.norm_eq_one _)).1 hx
      · refine fun hs => ⟨⟨s, fun h2 => ?_⟩,
          (abs_arg_neg_le_iff ⟨h, ha.le⟩ (hg.norm_eq_one _)).2 hs, rfl⟩
        have h3 := Real.strictAntiOn_cos ⟨h, ha.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ha
        rw [mem_ofPred_eq, h2, one_re] at hs
        rw [Real.cos_pi] at h3
        linarith
  obtain ⟨c₀, hc₀, hi, hran, hdeg⟩ := hg.exists_curve
  -- the level is a circle
  let C : AddCircle (1 : ℝ) → S := hc₀.periodic.lift
  have hC : Continuous C :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hc₀.continuous
  have hC1 : ∀ t, g (C t) = -1 := fun t => by
    induction t using QuotientAddGroup.induction_on with | _ t => exact hc₀.mem t
  let j : AddCircle (1 : ℝ) → zeroSet fun _ : Fin 1 => F := fun t =>
    ⟨⟨C t, fun h => by norm_num [hC1] at h⟩, fun _ => by
      show arg (-g (C t)) = 0
      rw [hC1, neg_neg, arg_one]⟩
  have hj : Bijective j := by
    constructor
    · have h1 : ∀ t : AddCircle (1 : ℝ), ∃ x ∈ Ico (0 : ℝ) 1, (x : AddCircle (1 : ℝ)) = t :=
        fun t => ⟨_, by simpa using (AddCircle.equivIco 1 0 t).2, AddCircle.coe_equivIco⟩
      intro s t h
      obtain ⟨s, hs, rfl⟩ := h1 s
      obtain ⟨t, ht, rfl⟩ := h1 t
      exact congrArg _ (hi hs ht (congrArg (fun x => (x.1.1 : S)) h))
    · rintro ⟨x, hx⟩
      have h1 : F x = 0 := hx 0
      obtain ⟨t, ht⟩ := hran.ge (show g x = -1 by rw [hgF, h1, ofReal_zero, zero_mul, exp_zero])
      exact ⟨t, Subtype.ext (Subtype.ext ht)⟩
  obtain ⟨c, hci, hc, hcs⟩ := exists_band hF hd hr hK
    ((AddCircle.homeomorphCircle one_ne_zero).symm.trans (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective j hj) ((hC.subtype_mk _).subtype_mk _)))
  let A : Set ℂ := {u | |Real.log ‖u‖| < Real.pi ∧ u ≠ 0}
  have hcc : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun u => (c u : S)) A := fun u hu =>
    (hval.contMDiffAt.comp u (hc u hu.1 hu.2).1.contMDiffAt).contMDiffWithinAt
  have hgc : ∀ u ∈ A, g (c u) = -exp (Real.log ‖u‖ * I) := fun u hu => by
    rw [hgF, (hc u hu.1 hu.2).2]
  have hA1 : ∀ z : Circle, (z : ℂ) ∈ A := fun z =>
    ⟨by rw [Circle.norm_coe, Real.log_one, abs_zero]; exact Real.pi_pos, z.coe_ne_zero⟩
  have himg : ∀ s, g s ≠ 1 → ∃ u ∈ A, (c u : S) = s := fun s hs => by
    obtain ⟨u, hu, hus⟩ := hcs (mem_univ (⟨s, hs⟩ : M))
    exact ⟨u, hu, congrArg Subtype.val hus⟩
  let B : C(S, Circle) := ⟨fun s => ⟨b s, mem_sphere_zero_iff_norm.2 (hb1 s)⟩, hb.subtype_mk _⟩
  let κ : C(Circle, S) :=
    ⟨fun z => c z, hcc.continuousOn.comp_continuous continuous_subtype_val hA1⟩
  have hp : Periodic (fun t : ℝ => κ (Circle.exp (2 * Real.pi * t))) 1 := fun t => by
    show κ (Circle.exp (2 * Real.pi * (t + 1))) = κ (Circle.exp (2 * Real.pi * t))
    rw [mul_add, mul_one, Circle.periodic_exp]
  have hi' : InjOn (fun t : ℝ => κ (Circle.exp (2 * Real.pi * t))) (Ico 0 1) := by
    intro s hs t ht h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext (hci (hA1 _) (hA1 _) (Subtype.ext h)))
    have h1 : s - t = m := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have h2 : m = 0 := by
      have h3 : m < 1 := by exact_mod_cast (by linarith [hs.2, ht.1] : (m : ℝ) < 1)
      have h4 : -1 < m := by exact_mod_cast (by linarith [hs.1, ht.2] : (-1 : ℝ) < m)
      omega
    rwa [h2, Int.cast_zero, sub_eq_zero] at h1
  have hran' : range (fun t : ℝ => κ (Circle.exp (2 * Real.pi * t))) = range c₀ := by
    rw [hran]
    ext s
    constructor
    · rintro ⟨t, rfl⟩
      refine (hgc _ (hA1 _)).trans ?_
      rw [Circle.norm_coe, Real.log_one, ofReal_zero, zero_mul, exp_zero]
    · intro (hs : g s = -1)
      obtain ⟨u, hu, rfl⟩ := himg s (by norm_num [hs])
      have h1 : Real.log ‖u‖ = 0 := by
        rw [← (hc u hu.1 hu.2).2]
        show arg (-g (c u)) = 0
        rw [hs, neg_neg, arg_one]
      refine ⟨arg u / (2 * Real.pi), congrArg (fun z => (c z : S)) ?_⟩
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp]
      have h2 := norm_mul_exp_arg_mul_I u
      rwa [← Real.exp_log (norm_pos_iff.2 hu.2), h1, Real.exp_zero, ofReal_one, one_mul] at h2
  have hodd : Odd (Circle.degree (B.comp κ)) := by
    rw [← Int.natAbs_odd, ← hdeg.natAbs_eq hc₀.continuous hc₀.periodic hi (by fun_prop) hp hi' hran'
      (hasDegree_circle B κ)]
    exact odd_one
  obtain ⟨r, hrc, hrb⟩ := isSquareTimes_of_odd_degree (r := Real.pi) (f := fun u => b (c u))
    (hb.comp_continuousOn hcc.continuousOn)
    (fun u _ _ => norm_pos_iff.1 (by rw [hb1]; exact one_pos)) (F := B.comp κ) (fun z => rfl) hodd
  refine ⟨fun u => c u, r, hcc, fun u hu v hv h => hci hu hv (Subtype.ext h), fun u hu hu0 =>
    ⟨?_, hgc u ⟨hu, hu0⟩, (hrb u ⟨hu, hu0⟩).2⟩, hrc, ?_⟩
  · exact (hc u hu hu0).1.comp _ _ (isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := ∞) M (c u))
  · ext s
    exact ⟨fun ⟨u, hu, hus⟩ => hus ▸ (c u).2, himg s⟩

end FurtherProofs.PropertyP
