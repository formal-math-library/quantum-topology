/-
Integration of a homomorphism of Lie algebras to a simply connected closed group.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.Lie.MatrixGroup.ExpChart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Lie's second theorem for closed groups in normed algebras

A real linear map that respects brackets on the Lie algebra of a closed group `G` in a
finite-dimensional normed algebra respects products of exponentials near `1`; if `G` is simply
connected it is the differential of a continuous homomorphism of `G`, obtained by continuation
(`exists_forall_eventually_eq_smul`).

## Main results

* `Gauge.exp_mul_exp_eq_exp_log`: the local homomorphism.
* `Gauge.locallyPathConnectedSpace`: a closed group is locally path connected.
* `Gauge.exists_monoidHom_forall_exp`: the integration.
-/

open Filter Topology NormedSpace Set

namespace Gauge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] [CompleteSpace 𝔹]

/-- A linear map that respects brackets on the Lie algebra carries conjugation by exponentials to
conjugation by exponentials. -/
theorem exp_conj_intertwine (ψ : 𝔸 →L[ℝ] 𝔹)
    (hψ : ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, ψ (X * Y - Y * X) = ψ X * ψ Y - ψ Y * ψ X)
    {Z W : 𝔸} (hZ : Z ∈ lieAlgebra G) (hW : W ∈ lieAlgebra G) (u : ℝ) :
    exp ((-u) • ψ Z) * ψ W * exp (u • ψ Z) = ψ (exp ((-u) • Z) * W * exp (u • Z)) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔹 := .restrictScalars ℚ ℝ 𝔹
  set c : ℝ → 𝔸 := fun u => exp ((-u) • Z) * W * exp (u • Z) with hc
  have hcmem : ∀ u, c u ∈ lieAlgebra G := fun u => by
    refine JonesRep.lieSet_conj_mem (fun _ ha _ hb => mul_mem ha hb) (hZ (-u)) (hZ u) ?_ ?_ hW
    · rw [neg_smul, exp_neg_mul_exp]
    · rw [neg_smul, exp_mul_exp_neg]
  have hcd : ∀ u, HasDerivAt c (c u * Z - Z * c u) u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => exp ((-u) • Z)) (-Z * exp (u • -Z)) u := by
      simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const' (-Z) u
    refine ((h1.mul_const W).mul (hasDerivAt_exp_smul_const Z u)).congr_deriv ?_
    simp only [hc, smul_neg, neg_smul]
    noncomm_ring
  set f : ℝ → 𝔹 := fun u => exp (u • ψ Z) * ψ (c u) * exp ((-u) • ψ Z) with hf
  have hfd : ∀ u, HasDerivAt f 0 u := fun u => by
    have h1 : HasDerivAt (fun u : ℝ => exp ((-u) • ψ Z)) (-ψ Z * exp (u • -ψ Z)) u := by
      simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const' (-ψ Z) u
    refine (((hasDerivAt_exp_smul_const (ψ Z) u).mul (ψ.hasFDerivAt.comp_hasDerivAt u
      (hcd u))).mul h1).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, hψ _ (hcmem u) _ hZ, smul_neg, neg_smul]
    noncomm_ring
  have h := is_const_of_deriv_eq_zero (fun u => (hfd u).differentiableAt)
    (fun u => (hfd u).deriv) u 0
  simp only [hf, hc, neg_zero, zero_smul, exp_zero, one_mul, mul_one] at h
  rw [← h, ← mul_assoc, ← mul_assoc, neg_smul, exp_neg_mul_exp, one_mul,
    mul_assoc, exp_neg_mul_exp, mul_one]

/-- **The local homomorphism.** -/
theorem exp_mul_exp_eq_exp_log (𝔤 : Submodule ℝ 𝔸)
    (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ lieAlgebra G) {log : 𝔸 → 𝔸} (hmem : ∀ a, log a ∈ 𝔤)
    (hlog : ∀ᶠ X in 𝓝 (0 : 𝔸), X ∈ 𝔤 → log (exp X) = X)
    (hexp : ∀ᶠ g in 𝓝 (1 : 𝔸), g ∈ G → exp (log g) = g)
    (hdiff : ∀ᶠ a in 𝓝 (1 : 𝔸), DifferentiableAt ℝ log a)
    (ψ : 𝔸 →L[ℝ] 𝔹)
    (hψ : ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, ψ (X * Y - Y * X) = ψ X * ψ Y - ψ Y * ψ X) :
    ∀ᶠ q in 𝓝 ((0, 0) : 𝔸 × 𝔸), q.1 ∈ 𝔤 → q.2 ∈ 𝔤 →
      exp (ψ q.1) * exp (ψ q.2) = exp (ψ (log (exp q.1 * exp q.2))) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔹 := .restrictScalars ℚ ℝ 𝔹
  have hm : Tendsto (fun q : 𝔸 × 𝔸 => exp q.1 * exp q.2) (𝓝 (0, 0)) (𝓝 1) := by
    exact ((exp_continuous.comp continuous_fst).mul
      (exp_continuous.comp continuous_snd)).tendsto' ((0, 0) : 𝔸 × 𝔸) 1 (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    (((continuous_fst.tendsto ((0, 0) : 𝔸 × 𝔸)).eventually hlog).and
      ((hm.eventually hexp).and (hm.eventually hdiff)))
  refine Metric.eventually_nhds_iff.2 ⟨r, hr, fun q hq hX hY => ?_⟩
  obtain ⟨X, Y⟩ := q
  simp only [Prod.dist_eq, dist_zero_right, max_lt_iff] at hq hball hX hY ⊢
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, ‖t • Y‖ < r := fun t ht => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg Y) ht.2).trans_lt hq.2
  set Z : ℝ → 𝔸 := fun t => log (exp X * exp (t • Y)) with hZ
  have hZexp : ∀ t, ‖t • Y‖ < r → exp (Z t) = exp X * exp (t • Y) := fun t ht =>
    (hball (y := (X, t • Y)) ⟨hq.1, ht⟩).2.1
      (mul_mem (JonesRep.exp_mem_of_mem_lieSet ((h𝔤 X).1 hX) (H := (G : Set 𝔸)))
        ((h𝔤 Y).1 hY t))
  set h : ℝ → 𝔹 := fun t => exp (ψ (Z t)) * exp ((-t) • ψ Y) with hh
  have hder : ∀ t, ‖t • Y‖ < r → HasDerivAt h 0 t := fun t ht => by
    have hd := (hball (y := (X, t • Y)) ⟨hq.1, ht⟩).2.2
    have hXY : HasDerivAt (fun t : ℝ => exp X * exp (t • Y)) (exp X * exp (t • Y) * Y) t :=
      ((hasDerivAt_exp_smul_const Y t).const_mul (exp X)).congr_deriv (mul_assoc _ _ _).symm
    obtain ⟨Z', hZd⟩ : ∃ Z', HasDerivAt Z Z' t :=
      ⟨_, hd.hasFDerivAt.comp_hasDerivAt t hXY⟩
    have hZ' : Z' ∈ 𝔤 :=
      𝔤.closed_of_finiteDimensional.mem_of_tendsto hZd.tendsto_slope_zero
        (Eventually.of_forall fun ε => 𝔤.smul_mem _ (𝔤.sub_mem (hmem _) (hmem _)))
    have hev : ∀ᶠ s in 𝓝 t, ‖s • Y‖ < r :=
      ((continuous_id.smul continuous_const).norm.tendsto t).eventually (gt_mem_nhds ht)
    have he : HasDerivAt (fun s => exp (Z s)) (exp X * exp (t • Y) * Y) t :=
      hXY.congr_of_eventuallyEq (hev.mono fun s hs => hZexp s hs)
    have hF : (∫ u in (0 : ℝ)..1, exp ((-u) • Z t) * Z' * exp (u • Z t)) = Y := by
      have h1 := (hasDerivAt_exp_comp hZd).unique he
      rw [← hZexp t ht] at h1
      have h2 := congrArg (exp (-Z t) * ·) h1
      simpa only [← mul_assoc, exp_neg_mul_exp, one_mul] using h2
    have hψF : (∫ u in (0 : ℝ)..1, exp ((-u) • ψ (Z t)) * ψ Z' * exp (u • ψ (Z t))) = ψ Y := by
      rw [intervalIntegral.integral_congr fun u _ =>
        exp_conj_intertwine ψ hψ ((h𝔤 (Z t)).1 (hmem _)) ((h𝔤 Z').1 hZ') u]
      rw [ψ.intervalIntegral_comp_comm (Continuous.intervalIntegrable (by fun_prop) 0 1), hF]
    have hψd := hasDerivAt_exp_comp (ψ.hasFDerivAt.comp_hasDerivAt t hZd)
    rw [Function.comp_apply, hψF] at hψd
    have h1 : HasDerivAt (fun u : ℝ => exp ((-u) • ψ Y)) (-ψ Y * exp (t • -ψ Y)) t := by
      simpa [neg_smul, smul_neg] using hasDerivAt_exp_smul_const' (-ψ Y) t
    refine (hψd.mul h1).congr_deriv ?_
    simp only [Function.comp_apply, neg_smul, smul_neg]
    noncomm_ring
  have hcont : ContinuousOn h (Icc 0 1) := fun t ht =>
    (hder t (hIcc t ht)).continuousAt.continuousWithinAt
  have h01 := constant_of_has_deriv_right_zero hcont
    (fun t ht => (hder t (hIcc t (Ico_subset_Icc_self ht))).hasDerivWithinAt) 1
    (right_mem_Icc.2 zero_le_one)
  have hX0 : log (exp X) = X :=
    (hball (y := (X, (0 : 𝔸))) ⟨hq.1, by simpa using hr⟩).1 hX
  simp only [hh, hZ, zero_smul, exp_zero, mul_one, one_smul, neg_zero, hX0] at h01
  rw [← h01, neg_smul, one_smul, mul_assoc, exp_neg_mul_exp, mul_one]

/-- A closed group is locally path connected. -/
theorem locallyPathConnectedSpace (hcl : IsClosed (G : Set 𝔸))
    (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) : LocallyPathConnectedSpace G := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨𝔤, h𝔤⟩ := exists_submodule_lieAlgebra hcl
  refine ⟨fun y => Filter.hasBasis_iff.2 fun V => ⟨fun hV => ?_, fun ⟨s, hs, hsV⟩ =>
    mem_of_superset hs.1 hsV⟩⟩
  let F : 𝔤 → G := fun X => y * ⟨exp (X : 𝔸),
    JonesRep.exp_mem_of_mem_lieSet ((h𝔤 _).1 X.2) (H := (G : Set 𝔸))⟩
  have hF : Continuous F :=
    (continuous_const.mul (exp_continuous.comp continuous_subtype_val)).subtype_mk _
  have hF0 : F 0 = y := Subtype.ext (by simp [F])
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 ((hF.tendsto' 0 y hF0) hV)
  exact ⟨F '' Metric.ball 0 r,
    ⟨image_mul_exp_mem_nhds hcl hinv h𝔤 y (Metric.ball_mem_nhds 0 hr),
      ((convex_ball (0 : 𝔤) r).isPathConnected ⟨0, Metric.mem_ball_self hr⟩).image hF⟩,
    image_subset_iff.2 hrV⟩

/-- **Integration of a Lie algebra homomorphism.**  On a simply connected closed group a linear
map that respects the brackets of its Lie algebra is the differential of a continuous
homomorphism. -/
theorem exists_monoidHom_forall_exp [SimplyConnectedSpace G] (hcl : IsClosed (G : Set 𝔸))
    (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) (ψ : 𝔸 →L[ℝ] 𝔹)
    (hψ : ∀ X ∈ lieAlgebra G, ∀ Y ∈ lieAlgebra G, ψ (X * Y - Y * X) = ψ X * ψ Y - ψ Y * ψ X) :
    ∃ π : G →* 𝔹, Continuous π ∧ ∀ X (hX : X ∈ lieAlgebra G) (t : ℝ),
      π ⟨exp (t • X), hX t⟩ = exp (t • ψ X) := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔹 := .restrictScalars ℚ ℝ 𝔹
  have := locallyPathConnectedSpace hcl hinv
  obtain ⟨𝔤, h𝔤⟩ := exists_submodule_lieAlgebra hcl
  obtain ⟨log, hmem, hlog1, hlog, hexp, hdiff⟩ := exists_log hcl hinv 𝔤 h𝔤
  choose i hi hiy using fun g : G => hinv g g.2
  let inv : G → G := fun g => ⟨i g, hi g⟩
  have hmul_inv : ∀ g, g * inv g = 1 := fun g => Subtype.ext (hiy g)
  have hinv_mul : ∀ g, inv g * g = 1 := fun g => by
    have h := left_inv_eq_right_inv (hmul_inv g) (hmul_inv (inv g))
    conv_lhs => enter [2]; rw [h]
    exact hmul_inv _
  let E : G → 𝔹ˣ := fun g => (isUnit_exp (ψ (log g))).unit
  have hE : ∀ g, (E g : 𝔹) = exp (ψ (log g)) := fun g => IsUnit.unit_spec _
  have hE1 : E 1 = 1 := Units.ext (by simp [hE, hlog1])
  have hl : Tendsto (fun g : G => log g) (𝓝 1) (𝓝 0) := by
    have h : Tendsto log (𝓝 1) (𝓝 0) := hlog1 ▸ hdiff.self_of_nhds.continuousAt
    exact h.comp (continuous_subtype_val.tendsto' 1 1 rfl)
  obtain ⟨r, hr, hloc⟩ := Metric.eventually_nhds_iff.1
    (exp_mul_exp_eq_exp_log 𝔤 h𝔤 hmem hlog hexp hdiff ψ hψ)
  obtain ⟨N, hNsub, hNo, hN1⟩ := _root_.mem_nhds_iff.1
    ((((continuous_subtype_val.tendsto' (1 : G) 1 rfl)).eventually hexp).and
      (hl.eventually (Metric.ball_mem_nhds (0 : 𝔸) hr)))
  let U : G → Set G := fun x => (fun y => inv x * y) ⁻¹' N
  have hnear : ∀ y : G, Tendsto (fun y' => inv y * y') (𝓝 y) (𝓝 1) := fun y =>
    (continuous_const.mul continuous_id).tendsto' y 1 (hinv_mul y)
  have key : ∀ x, ∀ y ∈ U x, ∀ᶠ y' in 𝓝 y,
      E (inv x * y') = E (inv x * y) * E (inv y * y') := fun x y hy => by
    filter_upwards [(hnear y).eventually (hNo.mem_nhds hN1)] with y' hy'
    obtain ⟨ha, ha'⟩ := hNsub hy
    obtain ⟨hb, hb'⟩ := hNsub hy'
    have hprod : inv x * y * (inv y * y') = inv x * y' := by
      rw [mul_assoc, ← mul_assoc y, hmul_inv, one_mul]
    refine Units.ext ?_
    rw [Units.val_mul, hE, hE, hE, hloc (y := (log _, log _)) (by
        simpa [Prod.dist_eq, max_lt_iff] using And.intro ha' hb') (hmem _) (hmem _),
      ha (inv x * y).2, hb (inv y * y').2, ← Submonoid.coe_mul, hprod]
  have hcompat : ∀ a b, ∀ y ∈ U a ∩ U b, ∃ g : 𝔹ˣ, ∀ᶠ y' in 𝓝 y,
      E (inv b * y') = g • E (inv a * y') := fun a b y hy => by
    refine ⟨E (inv b * y) * (E (inv a * y))⁻¹, ?_⟩
    filter_upwards [key a y hy.1, key b y hy.2] with y' h1 h2
    rw [h1, h2, smul_eq_mul]
    group
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul
    (U := U) (f := fun x y => E (inv x * y)) (G := 𝔹ˣ)
    (fun x => hNo.preimage (continuous_const.mul continuous_id))
    (fun x => ⟨x, show inv x * x ∈ N by rwa [hinv_mul]⟩) hcompat
    (fun a x _ g hg => by
      have h := hg.self_of_nhds
      exact mul_eq_right.1 (h : g * E (inv a * x) = E (inv a * x)))
  have hdev' : ∀ y, ∀ᶠ y' in 𝓝 y, dev y' = dev y * E (inv y * y') := fun y => by
    obtain ⟨g, hg⟩ := hdev y y (show inv y * y ∈ N by rwa [hinv_mul])
    have h0 : dev y = g := by
      rw [hg.self_of_nhds, hinv_mul, hE1, smul_eq_mul, mul_one]
    filter_upwards [hg] with y' hy'
    rw [hy', h0, smul_eq_mul]
  set p : G → 𝔹ˣ := fun y => (dev 1)⁻¹ * dev y with hp
  have hp1 : p 1 = 1 := by simp [hp]
  have hp' : ∀ y, ∀ᶠ y' in 𝓝 y, p y' = p y * E (inv y * y') := fun y => by
    filter_upwards [hdev' y] with y' hy'
    simp only [hp]
    rw [hy', mul_assoc]
  have : PreconnectedSpace G := inferInstance
  have hpm : ∀ x y, p (x * y) = p x * p y := fun x y => by
    have hc : IsLocallyConstant fun y => p (x * y) * (p y)⁻¹ := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
      have hx : Tendsto (fun z => x * z) (𝓝 y) (𝓝 (x * y)) :=
        (continuous_const.mul continuous_id).tendsto' y (x * y) rfl
      filter_upwards [hp' y, hx.eventually (hp' (x * y))] with y' h1 h2
      have hi' : inv (x * y) * (x * y') = inv y * y' := by
        have : inv (x * y) = inv y * inv x :=
          left_inv_eq_right_inv (hinv_mul (x * y)) (by
            rw [mul_assoc, ← mul_assoc y, hmul_inv, one_mul, hmul_inv])
        rw [this, mul_assoc, ← mul_assoc (inv x), hinv_mul, one_mul]
      rw [h1, h2, hi']
      group
    have h := hc.apply_eq_of_preconnectedSpace y 1
    simp only [hp1, mul_one, inv_one] at h
    exact mul_inv_eq_iff_eq_mul.1 h
  refine ⟨{ toFun := fun y => (p y : 𝔹)
            map_one' := by simp [hp1]
            map_mul' := fun x y => by rw [hpm, Units.val_mul] }, ?_, fun X hX t => ?_⟩
  · refine continuous_iff_continuousAt.2 fun y => ?_
    have hconst : Tendsto (fun _ : G => (p y : 𝔹)) (𝓝 y) (𝓝 (p y : 𝔹)) := tendsto_const_nhds
    have h0 : Tendsto (fun y' => (p y : 𝔹) * exp (ψ (log ((inv y * y' : G) : 𝔸)))) (𝓝 y)
        (𝓝 (p y : 𝔹)) := by
      have h := hconst.mul (((exp_continuous.comp ψ.continuous).tendsto' 0 1 (by simp)).comp
        (hl.comp (hnear y)))
      simpa using h
    refine h0.congr' ((hp' y).mono fun y' hy' => ?_)
    show _ = ((p y' : 𝔹ˣ) : 𝔹)
    have h2 : ((p y * E (inv y * y') : 𝔹ˣ) : 𝔹) =
        (p y : 𝔹) * exp (ψ (log ((inv y * y' : G) : 𝔸))) := by
      rw [Units.val_mul (p y) (E (inv y * y')), hE]
    exact h2.symm.trans (congrArg Units.val hy').symm
  · let γ : ℝ → G := fun t => ⟨exp (t • X), hX t⟩
    have hγ : Continuous γ := (continuous_exp_smul X).subtype_mk _
    have hc : IsLocallyConstant fun t : ℝ => (p (γ t) : 𝔹) * exp ((-t) • ψ X) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
      have hsmall : ∀ᶠ s in 𝓝 t, (s - t) • X ∈ 𝔤 → log (exp ((s - t) • X)) = (s - t) • X :=
        (((continuous_id.sub continuous_const).smul continuous_const).tendsto' t 0
          (by simp)).eventually hlog
      filter_upwards [(hγ.tendsto t).eventually (hp' (γ t)), hsmall] with s hs hls
      have hγi : inv (γ t) * γ s = γ (s - t) := by
        have h : γ s = γ t * γ (s - t) := Subtype.ext (by
          show exp (s • X) = exp (t • X) * exp ((s - t) • X)
          rw [← exp_add_of_commute ((Commute.refl X).smul_left _ |>.smul_right _), ← add_smul,
            add_sub_cancel])
        rw [h, ← mul_assoc, hinv_mul, one_mul]
      rw [hs, Units.val_mul, hE, hγi, hls (𝔤.smul_mem _ ((h𝔤 X).2 hX)), map_smul, mul_assoc,
        ← exp_add_of_commute ((Commute.refl (ψ X)).smul_left _ |>.smul_right _), ← add_smul]
      congr 2
      ring_nf
    have h := hc.apply_eq_of_preconnectedSpace t 0
    have hγ0 : γ 0 = 1 := Subtype.ext (by simp [γ])
    simp only [hγ0, hp1, Units.val_one, neg_zero, zero_smul, exp_zero, mul_one] at h
    show (p (γ t) : 𝔹) = exp (t • ψ X)
    have h2 := congrArg (· * exp (t • ψ X)) h
    simpa [mul_assoc, neg_smul, exp_neg_mul_exp] using h2

end Gauge
