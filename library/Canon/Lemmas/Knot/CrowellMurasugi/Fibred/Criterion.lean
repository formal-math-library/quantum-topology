/-
A link of the 3-sphere that is the regular zero set of a complex function with regular argument
is fibred.
-/
import Canon.Knot.FibredLink
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.AngleFibre
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.AngleFlow
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.AnglePage
import Canon.Lemmas.Knot.CrowellMurasugi.MeridianGeneration
import Canon.Lemmas.Knot.MilnorFibration
import Canon.Lemmas.Knot.MilnorFibreCharts
import Canon.Lemmas.Knot.OrientedSurfaceOfSphere
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.SpanTypeLink

/-!
# A criterion for a link to be fibred

Let `L` be a link of `ℝ³`, seen in the 3-sphere, and `Φ` a smooth complex function on `ℝ⁴` that
vanishes on the sphere exactly on the link, with differential onto there, inducing on the normal
planes the orientation of the link (or everywhere the opposite one), and whose argument has
non-zero differential on the rest of the sphere.  Then `Φ / |Φ|` is a fibre bundle of the
complement over the circle whose fibre closures are the pages, connected surfaces with oriented
boundary the link.

A flow of the sphere that turns the argument at unit speed trivialises the bundle and identifies
the pages.  A small circle around the link turns once, so the fibres are connected.

## Main definition

* `Knot.Link.IsBindingFunction`: the functions `Φ`, for a link of the 3-sphere.

## Main result

* `Knot.Link.IsBindingFunction.exists_fibration`: the criterion.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set

noncomputable section

namespace Knot

variable {n : ℕ} {Φ : (EuclideanSpace ℝ (Fin 4)) → ℂ}

/-- A flow that turns `Φ` maps the page at `z` into the page at the rotated point. -/
theorem mem_anglePage_flow {Θ : ℝ → (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4))}
    (hfix : ∀ t, ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x = 0 → Θ t x = x)
    (hrot : ∀ t, ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Φ x ≠ 0 →
      ∃ r : ℝ, 0 < r ∧ Φ (Θ t x) = r • (((Circle.exp t : Circle) : ℂ) * Φ x))
    (hmem : ∀ t, ∀ x ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), Θ t x ∈ (sphere (0 :
        EuclideanSpace ℝ (Fin 4)) 1)) (t : ℝ) {z : Circle} {x : (sphere (0 : EuclideanSpace ℝ (Fin
        4)) 1)}
    (hx : x ∈ anglePage Φ z) :
    (⟨Θ t x, hmem t x x.2⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ anglePage Φ (Circle.exp t
        * z) := by
  rw [mem_anglePage_iff] at hx ⊢
  obtain ⟨r, hr, hxr⟩ := hx
  by_cases h0 : Φ x = 0
  · exact ⟨0, le_rfl, by simp [hfix t x x.2 h0, h0]⟩
  · obtain ⟨r', hr', h⟩ := hrot t x x.2 h0
    refine ⟨r' * r, mul_nonneg hr'.le hr, ?_⟩
    rw [h, hxr, mul_smul_comm, smul_smul, Circle.coe_mul]

/-- **A small circle around a simple zero.**  Near a point `x₀` of the sphere where `Φ` vanishes
with differential onto, a loop of the sphere winds once around the zeros. -/
theorem exists_loop_of_surjective (hΦ : ContDiff ℝ ∞ Φ) {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (h0 : Φ x₀ = 0) (hrad : fderiv ℝ Φ x₀ x₀ = 0) (hsub : Function.Surjective (fderiv ℝ Φ x₀)) :
    ∃ (δ : ℝ → (EuclideanSpace ℝ (Fin 4))) (θ : ℝ → ℝ), Continuous δ ∧ Continuous θ ∧ δ 1 = δ 0 ∧
      θ 1 = θ 0 + 2 * Real.pi ∧ ∀ t, δ t ∈ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
        ∃ r : ℝ, 0 < r ∧ Φ (δ t) = r • ((Circle.exp (θ t) : Circle) : ℂ) := by
  obtain ⟨a', ha'⟩ := hsub 1
  obtain ⟨b', hb'⟩ := hsub Complex.I
  obtain ⟨a, ha, hA⟩ := exists_inner_eq_zero_of_radial (v := a') hx₀ hrad
  obtain ⟨b, hb, hB⟩ := exists_inner_eq_zero_of_radial (v := b') hx₀ hrad
  rw [ha'] at hA
  rw [hb'] at hB
  set f : (EuclideanSpace ℝ (Fin 4)) → (EuclideanSpace ℝ (Fin 4)) := fun v => (Real.sqrt (1 + ‖v‖ ^
      2))⁻¹ • (x₀ + v) with hf
  have hsq : ∀ v : (EuclideanSpace ℝ (Fin 4)), (0 : ℝ) < 1 + ‖v‖ ^ 2 := fun v => by positivity
  have hfc : Continuous f := by
    refine (Continuous.inv₀ ?_ fun v => (Real.sqrt_pos.2 (hsq v)).ne').smul
      (continuous_const.add continuous_id)
    fun_prop
  have hd : HasFDerivAt (fun v => Φ (f v)) (fderiv ℝ Φ x₀) 0 := by
    have h1 : HasFDerivAt (fun v : (EuclideanSpace ℝ (Fin 4)) => (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹) (0 :
        (EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ) 0 := by
      have h := ((hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 4))).hasFDerivAt.const_add
          1).sqrt (by simp)
      have hi := (hasDerivAt_inv (x := Real.sqrt (1 + ‖(0 : EuclideanSpace ℝ (Fin 4))‖ ^ 2))
        (by simp)).comp_hasFDerivAt (0 : EuclideanSpace ℝ (Fin 4)) h
      simpa [Function.comp_def] using hi
    have h2 : HasFDerivAt f (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))) 0 := by
      refine (h1.smul ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 4))).const_add x₀)).congr_fderiv
          ?_
      ext
      simp
    have h3 : HasFDerivAt Φ (fderiv ℝ Φ x₀) (f 0) := by
      simpa [hf] using (hΦ.differentiable (by simp) x₀).hasFDerivAt
    exact (h3.comp (0 : EuclideanSpace ℝ (Fin 4)) h2).congr_fderiv (by ext; simp)
  obtain ⟨M, hM⟩ : ∃ M, M = ‖a‖ + ‖b‖ + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨η₀, hη₀, hsmall⟩ := Metric.eventually_nhds_iff.1
    (hd.isLittleO.def (show 0 < 1 / (2 * M) by positivity))
  set ρ : ℝ := η₀ / (2 * M) with hρ
  have hρ0 : 0 < ρ := by positivity
  set v : ℝ → (EuclideanSpace ℝ (Fin 4)) := fun t =>
    (ρ * Real.cos (2 * Real.pi * t)) • a + (ρ * Real.sin (2 * Real.pi * t)) • b with hv
  set e : ℝ → ℂ := fun t => ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ) with he
  set q : ℝ → ℂ := fun t => Φ (f (v t)) * (ρ * e t)⁻¹ with hq
  have hvA : ∀ t, fderiv ℝ Φ x₀ (v t) = ρ * e t := fun t => by
    simp only [hv, he, map_add, map_smul, hA, hB, Circle.coe_exp, Complex.exp_mul_I,
      Complex.real_smul, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hne : ∀ t, (ρ : ℂ) * e t ≠ 0 := fun t =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hρ0.ne') (Circle.coe_ne_zero _)
  have hnorm : ∀ t, ‖v t‖ ≤ ρ * M := fun t => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos hρ0, hM]
    nlinarith [Real.abs_cos_le_one (2 * Real.pi * t), Real.abs_sin_le_one (2 * Real.pi * t),
      norm_nonneg a, norm_nonneg b, mul_nonneg hρ0.le (norm_nonneg a),
      mul_nonneg hρ0.le (norm_nonneg b)]
  have hclose : ∀ t, ‖q t - 1‖ ≤ 1 / 2 := fun t => by
    have hlt : dist (v t) 0 < η₀ := by
      rw [dist_zero_right]
      refine (hnorm t).trans_lt ?_
      rw [hρ]
      field_simp
      linarith
    have h1 := hsmall hlt
    simp only [sub_zero] at h1
    rw [show f 0 = x₀ by simp [hf], h0, sub_zero, hvA] at h1
    have h2 : q t - 1 = (Φ (f (v t)) - ρ * e t) * (ρ * e t)⁻¹ := by
      rw [hq, sub_mul, mul_inv_cancel₀ (hne t)]
    rw [h2, norm_mul, norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, he,
      Circle.norm_coe, mul_one, ← div_eq_mul_inv, div_le_iff₀ hρ0]
    refine h1.trans ?_
    calc 1 / (2 * M) * ‖v t‖ ≤ 1 / (2 * M) * (ρ * M) :=
          mul_le_mul_of_nonneg_left (hnorm t) (by positivity)
      _ = 1 / 2 * ρ := by field_simp
  have hslit : ∀ t, q t ∈ Complex.slitPlane := fun t => by
    refine Or.inl ?_
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (hclose t))).1
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith
  have hvc : Continuous v := by fun_prop
  have hqc : Continuous q := by
    refine ((hΦ.continuous.comp hfc).comp hvc).mul (Continuous.inv₀ ?_ hne)
    fun_prop
  refine ⟨fun t => f (v t), fun t => 2 * Real.pi * t + Complex.arg (q t), hfc.comp hvc,
    (continuous_const.mul continuous_id).add
      (continuous_iff_continuousAt.2 fun t =>
        (Complex.continuousAt_arg (hslit t)).comp hqc.continuousAt), ?_, ?_, fun t => ⟨?_, ?_⟩⟩
  · simp [hv]
  · have : q 1 = q 0 := by simp [hq, hv, he]
    simp [this]
    ring
  · have hvx : inner ℝ x₀ (v t) = 0 := by simp [hv, inner_add_right, inner_smul_right, ha, hb]
    rw [mem_sphere_zero_iff_norm, hf, norm_smul, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : ‖x₀ + v t‖ = Real.sqrt (1 + ‖v t‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (x₀ + v t)), norm_add_sq_real, hvx,
        mem_sphere_zero_iff_norm.1 hx₀]
      ring_nf
    rw [h1, inv_mul_cancel₀ (Real.sqrt_pos.2 (hsq _)).ne']
  · refine ⟨ρ * ‖q t‖, mul_pos hρ0 (norm_pos_iff.2 (Complex.slitPlane_ne_zero (hslit t))), ?_⟩
    have h1 : Φ (f (v t)) = ρ * e t * q t := by
      rw [hq, mul_left_comm, mul_inv_cancel₀ (hne t), mul_one]
    rw [h1, Circle.exp_add, Circle.coe_mul, Circle.coe_exp (Complex.arg (q t)),
      Complex.real_smul]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (q t)]
    simp only [he]
    push_cast
    ring

/-- The smooth complex function `Φ` on `ℝ⁴` is a **binding function** of the link `L` of the
3-sphere: its differential kills the radii of the sphere, on the sphere it vanishes exactly on the
link, its differential is onto along the link, with a sign `ε` of the orientation that is the same
for all components, and its argument has non-zero differential off the link. -/
structure Link.IsBindingFunction (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Φ : EuclideanSpace ℝ (Fin 4) → ℂ) : Prop where
  contDiff : ContDiff ℝ ∞ Φ
  fderiv_self : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, fderiv ℝ Φ x x = 0
  eq_zero_iff : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 ↔ x ∈ L.carrier
  surjective : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x = 0 →
    Function.Surjective (fderiv ℝ Φ x)
  regular : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Φ x ≠ 0 →
    ∃ v, (conj (Φ x) * fderiv ℝ Φ x v).im ≠ 0
  oriented : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ i t, ∃ κ : ℝ, 0 < κ ∧ ∀ a b : EuclideanSpace ℝ (Fin 4),
    ε * (Matrix.of ![(L i t : EuclideanSpace ℝ (Fin 4)).ofLp, a.ofLp, b.ofLp,
      (deriv (fun s => (L i s : EuclideanSpace ℝ (Fin 4))) t).ofLp]).det =
        κ * (conj (fderiv ℝ Φ (L i t) a) * fderiv ℝ Φ (L i t) b).im

/-- **Criterion for a link to be fibred.**  If a link of `ℝ³`, seen in the 3-sphere, has a binding
function, its argument is a fibre bundle of the complement over the circle, and the closures of the
fibres are oriented surfaces with oriented boundary the link. -/
theorem Link.IsBindingFunction.exists_fibration {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.toSphere.IsBindingFunction Φ) (hn : 0 < n) :
    ∃ p : ↥(L.toSphere.carrierᶜ) → Circle, (∀ x, Φ x.1 = ‖Φ x.1‖ • ((p x : Circle) : ℂ)) ∧
      (∀ z : Circle, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) ∧
        ∀ z : Circle, IsFibred.IsOrientedSurface L.toSphere
          (closure (Subtype.val '' (p ⁻¹' {z}))) := by
  obtain ⟨hΦ, hrad, hzero, hsub, hreg, hor⟩ := h
  have hC : {y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) | Φ y = 0} = L.toSphere.carrier :=
      Set.ext hzero
  obtain ⟨Θ, hΘs, hΘ0, hadd, hmem, hfix, hrot⟩ := exists_angleFlow hΦ hrad hsub hreg
  have hΘc := hΘs.continuous
  have hne : ∀ x : ↥(L.toSphere.carrierᶜ), Φ x.1 ≠ 0 := fun x h => x.2 ((hzero _).1 h)
  -- the projection
  set p : ↥(L.toSphere.carrierᶜ) → Circle := fun x =>
    ⟨‖Φ x.1‖⁻¹ • Φ x.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))])⟩ with hp
  have hp_eq : ∀ (x : ↥(L.toSphere.carrierᶜ)) (z : Circle) (r : ℝ), 0 < r →
      Φ x.1 = r • (z : ℂ) → p x = z := fun x z r hr h => by
    refine Circle.ext ?_
    change ‖Φ x.1‖⁻¹ • Φ x.1 = (z : ℂ)
    rw [h, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']
  have hp_val : ∀ x, Φ x.1 = ‖Φ x.1‖ • ((p x : Circle) : ℂ) := fun x =>
    (smul_inv_smul₀ (norm_ne_zero_iff.2 (hne x)) _).symm
  have hcont : Continuous p := by
    have hc : Continuous fun x : ↥(L.toSphere.carrierᶜ) => Φ x.1 :=
      hΦ.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ((hc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul hc).subtype_mk _
  -- the flow of the complement
  have hstay : ∀ (s : ℝ) (x : ↥(L.toSphere.carrierᶜ)),
      (⟨Θ s x.1, hmem s _ x.1.2⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∉ L.toSphere.carrier
          := fun s x h => by
    obtain ⟨r, hr, hr'⟩ := hrot s _ x.1.2 (hne x)
    rw [← hzero, hr'] at h
    simp [hr.ne', hne x] at h
  set Θ' : ℝ → ↥(L.toSphere.carrierᶜ) → ↥(L.toSphere.carrierᶜ) := fun s x =>
    ⟨⟨Θ s x.1, hmem s _ x.1.2⟩, hstay s x⟩ with hΘ'
  have hΘ'c : Continuous fun q : ℝ × ↥(L.toSphere.carrierᶜ) => Θ' q.1 q.2 :=
    ((hΘc.comp (continuous_fst.prodMk (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))).subtype_mk _).subtype_mk _
  have hequi : ∀ s x, p (Θ' s x) = Circle.exp s * p x := fun s x => by
    obtain ⟨r, hr, hr'⟩ := hrot s _ x.1.2 (hne x)
    refine hp_eq _ _ (r * ‖Φ x.1‖) (mul_pos hr (norm_pos_iff.2 (hne x))) ?_
    change Φ (Θ s x.1) = _
    rw [hr', Circle.coe_mul]
    conv_lhs => rw [hp_val x, mul_smul_comm, smul_smul]
  have hΘ'0 : ∀ x, Θ' 0 x = x := fun x => Subtype.ext (Subtype.ext (hΘ0 _))
  have hΘ'a : ∀ s t x, Θ' (s + t) x = Θ' s (Θ' t x) :=
    fun s t x => Subtype.ext (Subtype.ext (hadd s t _))
  -- the fibres are connected
  have : PathConnectedSpace ↥(L.toSphere.carrierᶜ) := by
    rw [← isPathConnected_iff_pathConnectedSpace, L.carrier_toSphere]
    refine isPathConnected_compl_image_stereoInv ?_ L.isPathConnected_carrier_compl
    exact isCompact_iUnion fun i =>
      (L.periodic i).compact_of_continuous Real.two_pi_pos.ne' (L.contMDiff i).continuous
  have hfib : ∀ z, IsPathConnected (p ⁻¹' {z}) := fun z => by
    have hx₀ := (hzero _).2 (L.toSphere.apply_mem_carrier ⟨0, hn⟩ 0)
    obtain ⟨δ, θ, hδ, hθ, hloop, hdeg, hlift⟩ := exists_loop_of_surjective hΦ
      (L.toSphere ⟨0, hn⟩ 0).2 hx₀ (hrad _ (L.toSphere ⟨0, hn⟩ 0).2)
      (hsub _ (L.toSphere ⟨0, hn⟩ 0).2 hx₀)
    have hmem' : ∀ t, (⟨δ t, (hlift t).1⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∉
        L.toSphere.carrier := fun t h => by
      obtain ⟨r, hr, hr'⟩ := (hlift t).2
      rw [← hzero, hr'] at h
      simp [hr.ne'] at h
    refine isPathConnected_fibre_of_equivariant hΘ'c hΘ'0 hΘ'a hcont hequi
      (δ := fun t => ⟨⟨δ t, (hlift t).1⟩, hmem' t⟩) (θ := θ)
      ((hδ.subtype_mk _).subtype_mk _) hθ (Subtype.ext (Subtype.ext hloop)) hdeg (fun t _ => ?_) z
    obtain ⟨r, hr, hr'⟩ := (hlift t).2
    exact hp_eq _ _ r hr hr'
  -- the closures of the fibres are the pages
  have himage : ∀ z, Subtype.val '' (p ⁻¹' {z}) = anglePage Φ z \ L.toSphere.carrier := by
    intro z
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mem_anglePage_iff.2 ⟨‖Φ y.1‖, norm_nonneg _, ?_⟩, y.2⟩
      rw [← show p y = z from hy]
      exact hp_val y
    · rintro ⟨hx, hxC⟩
      obtain ⟨r, hr, hxr⟩ := mem_anglePage_iff.1 hx
      have hr0 : r ≠ 0 := fun h => hxC ((hzero x).1 (by rw [hxr, h, zero_smul]))
      exact ⟨⟨x, hxC⟩, hp_eq ⟨x, hxC⟩ z r (lt_of_le_of_ne hr (Ne.symm hr0)) hxr, rfl⟩
  have hedge : ∀ z, ∀ x ∈ L.toSphere.carrier,
      IsSurfaceWithEdgeAt (anglePage Φ z) L.toSphere.carrier x := fun z x hx =>
    hC ▸ isSurfaceWithEdgeAt_anglePage hΦ hrad hsub z ((hzero x).2 hx)
  have hclos : ∀ z, closure (Subtype.val '' (p ⁻¹' {z})) = anglePage Φ z := fun z => by
    rw [himage z]
    refine Subset.antisymm (closure_minimal Set.sdiff_subset (isClosed_anglePage hΦ.continuous z))
      fun x hx => ?_
    by_cases hxC : x ∈ L.toSphere.carrier
    · exact (hedge z x hxC).mem_closure_diff hxC
    · exact subset_closure ⟨hx, hxC⟩
  have hconn : ∀ z, IsConnected (anglePage Φ z) := fun z =>
    hclos z ▸ ((hfib z).isConnected.image _ continuous_subtype_val.continuousOn).closure
  -- the type of the page that misses the pole
  have hpole : spherePole ∉ L.toSphere.carrier := fun h =>
    L.apply_three_ne_one_of_mem_carrier_toSphere h (by simp [spherePole])
  set z₀ : Circle := Circle.exp Real.pi * p ⟨spherePole, hpole⟩ with hz₀
  have hz₀pole : spherePole ∉ anglePage Φ z₀ := fun h => by
    obtain ⟨r, hr, hr'⟩ := mem_anglePage_iff.1 h
    have h1 := hp_val ⟨spherePole, hpole⟩
    have h2 : (z₀ : ℂ) = -((p ⟨spherePole, hpole⟩ : Circle) : ℂ) := by
      rw [hz₀, Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
    rw [h1, h2, smul_neg, ← neg_smul, ← sub_eq_zero, ← sub_smul] at hr'
    have h3 := (smul_eq_zero.1 hr').resolve_right (Circle.coe_ne_zero _)
    have h4 : 0 < ‖Φ spherePole.1‖ := norm_pos_iff.2 (hne ⟨spherePole, hpole⟩)
    change ‖Φ spherePole.1‖ - -r = 0 at h3
    linarith
  have hsubrange : anglePage Φ z₀ ⊆ range stereoInv := fun y hy => by
    rw [range_stereoInv_eq_compl_pole]
    exact fun h => hz₀pole (h ▸ hy)
  set F : Set (EuclideanSpace ℝ (Fin 3)) := stereoInv ⁻¹' anglePage Φ z₀ with hF
  have hFimg : stereoInv '' F = anglePage Φ z₀ := image_preimage_eq_of_subset hsubrange
  have hFc : IsCompact F :=
    isOpenEmbedding_stereoInv.isEmbedding.isInducing.isCompact_preimage'
      (isClosed_anglePage hΦ.continuous z₀).isCompact hsubrange
  have hFC : stereoInv ⁻¹' L.toSphere.carrier = L.carrier := by
    rw [L.carrier_toSphere, preimage_image_eq _ stereoInv_injective]
  have hΦσ : ContDiff ℝ ∞ fun y => Φ (stereoInv y) := hΦ.comp contDiff_coe_stereoInv
  have hregF : ∀ y ∈ F, fderiv ℝ (fun y => (conj (z₀ : ℂ) * Φ (stereoInv y)).im) y ≠ 0 :=
    fun y hy h => by
      obtain ⟨v, hv, hvne⟩ := exists_im_conj_mul_ne_zero hrad hsub hreg (x := stereoInv y) hy
      obtain ⟨u, hu⟩ := exists_fderiv_stereoInv_eq y (v := v) hv
      refine hvne ?_
      have h1 := ((Complex.imCLM.contDiff.comp
        ((contDiff_const (c := conj (z₀ : ℂ))).mul hΦ)).differentiable (by simp)
          (stereoInv y : EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp y
        (contDiff_coe_stereoInv.differentiable (by simp) y).hasFDerivAt
      rw [← (fderiv_im_re_conj_mul hΦ z₀ (stereoInv y) v).1, ← hu]
      exact ((congrArg (fun A => A u) h1.fderiv).symm).trans (congrArg (fun A => A u) h)
  obtain ⟨ν₀, hν₀, hν₀1, -, hν₀o⟩ := exists_contDiff_normal_of_complex hΦσ (Circle.norm_coe z₀) hFc
    (fun y hy => mem_anglePage_iff.1 hy) hregF
  have hspan : IsOrientedSpan L F ν₀ :=
    { isCompact := hFc
      isConnected := by
        refine ⟨(hconn z₀).nonempty.preimage' hsubrange, ?_⟩
        rw [← isOpenEmbedding_stereoInv.isEmbedding.isInducing.isPreconnected_image, hFimg]
        exact (hconn z₀).isPreconnected
      isSurfaceAt := fun y hy => (isSurfaceAt_anglePage hΦ hrad hsub hreg hy.1
        fun h => hy.2 (by rw [← hFC]; exact (hzero _).1 h)).preimage_stereoInv
      isSurfaceWithEdgeAt := fun y hy => by
        have hy' : stereoInv y ∈ L.toSphere.carrier := by rwa [← mem_preimage, hFC]
        exact hFC ▸ (hedge z₀ _ hy').preimage_stereoInv
      continuousOn := hν₀.continuous.continuousOn
      norm_eq_one := hν₀1
      inner_eq_zero := fun γ w hγ hw => (hν₀o γ w hγ hw).1 }
  obtain ⟨g, hg⟩ := hspan.exists_isOfType_link
  have hg₀ : Surface.IsOfType ↥(anglePage Φ z₀) g n 0 := hFimg ▸ isOfType_stereoInv_image hg
  have htype : ∀ z, Surface.IsOfType ↥(anglePage Φ z) g n 0 := fun z => by
    obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s = z * z₀⁻¹ := ⟨_, Circle.exp_arg _⟩
    have hto : ∀ y : ↥(anglePage Φ z₀), (⟨Θ s y.1, hmem s _ y.1.2⟩ : (sphere (0 : EuclideanSpace ℝ
        (Fin 4)) 1)) ∈ anglePage Φ z :=
      fun y => by
        have h := mem_anglePage_flow hfix hrot hmem s y.2
        rwa [hs, inv_mul_cancel_right] at h
    have hfrom : ∀ y : ↥(anglePage Φ z), (⟨Θ (-s) y.1, hmem (-s) _ y.1.2⟩ : (sphere (0 :
        EuclideanSpace ℝ (Fin 4)) 1)) ∈ anglePage Φ z₀ :=
      fun y => by
        have h := mem_anglePage_flow hfix hrot hmem (-s) y.2
        rwa [Circle.exp_neg, hs, mul_inv_rev, inv_inv, inv_mul_cancel_right] at h
    refine hg₀.of_homeomorph
      { toFun := fun y => ⟨_, hto y⟩
        invFun := fun y => ⟨_, hfrom y⟩
        left_inv := fun y => Subtype.ext (Subtype.ext (by
          change Θ (-s) (Θ s y.1) = y.1
          rw [← hadd, neg_add_cancel, hΘ0]))
        right_inv := fun y => Subtype.ext (Subtype.ext (by
          change Θ s (Θ (-s) y.1) = y.1
          rw [← hadd, add_neg_cancel, hΘ0]))
        continuous_toFun := ((hΘc.comp (continuous_const.prodMk (continuous_subtype_val.comp
          continuous_subtype_val))).subtype_mk _).subtype_mk _
        continuous_invFun := ((hΘc.comp (continuous_const.prodMk (continuous_subtype_val.comp
          continuous_subtype_val))).subtype_mk _).subtype_mk _ }
  refine ⟨p, hp_val, Milnor.exists_trivialization_of_equivariant Θ' hΘ'c hΘ'0 hΘ'a hcont
    (k := 1) one_ne_zero (fun s x => by rw [one_mul]; exact hequi s x), fun z => ?_⟩
  rw [hclos z]
  obtain ⟨ε, hε, hor⟩ := hor
  obtain ⟨σ, hσ, hσε⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ε = σ * |ε| := by
    rcases le_or_gt 0 ε with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h]; ring⟩
  obtain ⟨ν, hν, hν1, hνo⟩ := exists_normal_anglePage hΦ hrad hsub hreg z hσ
  refine ⟨⟨g, htype z⟩, fun x hx => isSurfaceAt_anglePage hΦ hrad hsub hreg hx.1
    fun h => hx.2 ((hzero x).1 h), hedge z, ν, hν, hν1, fun γ w hγ hw =>
    ⟨(hνo γ w hγ hw).1, fun i t hit => ?_⟩⟩
  obtain ⟨κ, hκ, hdet⟩ := hor i t
  have h0 : Φ (γ 0) = 0 := by rw [hit]; exact (hzero _).2 (L.toSphere.apply_mem_carrier i t)
  have h1 := mul_nonneg hκ.le ((hνo γ w hγ hw).2 h0)
  rw [hit] at h1 ⊢
  rw [mul_left_comm, ← hdet, hσε, ← mul_assoc, ← mul_assoc,
    show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul] at h1
  exact nonneg_of_mul_nonneg_right h1 (abs_pos.2 hε)

end Knot
