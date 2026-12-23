/-
The disc of a Whitney circle after surgery.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.PlanarDomain.Polar

/-!
# The disc left by a surgery along a pushed Whitney circle

A surgery along a circle just inside the frontier of a model disc puts a disc into its new
manifold, bounded by the circle: the sphere tube of the exchange is a cap which continues the
radial coordinate of the model.  So the model, scaled radially in its second plane, extends over
the whole disc.

## Main results

* `HandleCalculus.Wall.exists_disc`: the model over the whole disc.
-/

open Set Manifold Function Filter Topology Metric
open Manifold.CircleSurgery (circleVector retraction_smul retraction_coe)
open PlanarDomain (dir)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Polar coordinates about the centre are unique at a positive radius. -/
private theorem radialPoint_inj {θ θ' : Circle} {t t' : ℝ} (ht : 0 < t) (ht' : 0 ≤ t')
    (h : radialPoint θ t = radialPoint θ' t') : θ = θ' ∧ t = t' := by
  have h1 : (t : ℂ) * θ = (t' : ℂ) * θ' := add_left_cancel h
  have h2 : t = t' := by
    simpa [abs_of_pos ht, abs_of_nonneg ht', Circle.norm_coe] using congrArg (‖·‖) h1
  subst h2
  exact ⟨Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne') h1), rfl⟩

/-- The profile of the radial change: zero near the centre, one from `r / 2` on. -/
private def profile (r u : ℝ) : ℝ := Real.smoothTransition ((u - r / 4) / (r / 4))

/-- The factor by which the plane is swollen about the origin. -/
private def swellFactor (ρ : Circle → ℝ) (r : ℝ) (z : ℂ) : ℝ :=
  1 + ρ (dir z) * profile r ‖z‖ / ‖z‖

/-- The plane is carried to itself by a diffeomorphism which sends the circle of radius `u`,
for `r / 2 ≤ u`, to the star-shaped circle at `ρ + u`. -/
private theorem exists_swell {ρ : Circle → ℝ} {r : ℝ} (hρ : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ ρ)
    (hρ0 : ∀ θ, 0 ≤ ρ θ) (hr : 0 < r) :
    ∃ Φ : ℂ ≃ₘ[ℝ] ℂ,
      (∀ z, r / 2 ≤ ‖z‖ → Φ z = radialPoint (dir z) (ρ (dir z) + ‖z‖)) ∧
      ∀ z, ‖z‖ < r → ∃ θ t, 0 ≤ t ∧ t < ρ θ + r ∧ Φ z = radialPoint θ t := by
  set g := swellFactor ρ r
  set f : ℂ → ℂ := fun z => whitneyCentre + g z • z
  have hr4 : (0 : ℝ) < r / 4 := by positivity
  have hp0 : ∀ {u}, u ≤ r / 4 → profile r u = 0 := fun h =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr4.le)
  have hp1 : ∀ {u}, r / 2 ≤ u → profile r u = 1 := fun h =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hr4]; linarith)
  have hpm : Monotone (profile r) := fun a b h =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hr4.le)
  set L : Circle → ℝ → ℝ := fun θ u => u + ρ θ * profile r u
  have hL : ∀ θ, StrictMono (L θ) := fun θ a b h =>
    add_lt_add_of_lt_of_le h (mul_le_mul_of_nonneg_left (hpm h.le) (hρ0 θ))
  have hL0 : ∀ θ, L θ 0 = 0 := fun θ => by simp [L, hp0 hr4.le]
  have hpolar : ∀ z, f z = radialPoint (dir z) (L (dir z) ‖z‖) := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [f, radialPoint, hL0]
    · show whitneyCentre + g z • z = whitneyCentre + _
      congr 1
      conv_lhs => arg 2; rw [← PlanarDomain.norm_mul_dir hz]
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
      congr 2
      simp only [g, swellFactor, L]
      field_simp [norm_ne_zero_iff.2 hz]
  have hLpos : ∀ θ {u}, 0 ≤ u → 0 ≤ L θ u := fun θ u hu => hL0 θ ▸ (hL θ).monotone hu
  have hinj : Injective f := fun z w h => by
    rw [hpolar, hpolar] at h
    rcases eq_or_ne z 0 with rfl | hz
    · rcases eq_or_ne w 0 with rfl | hw
      · rfl
      · have hw' : 0 < L (dir w) ‖w‖ := hL0 (dir w) ▸ hL _ (norm_pos_iff.2 hw)
        have := (radialPoint_inj hw' (hLpos _ (norm_nonneg _)) h.symm).2
        simp [hL0] at this
        linarith
    · have hz' : 0 < L (dir z) ‖z‖ := hL0 (dir z) ▸ hL _ (norm_pos_iff.2 hz)
      obtain ⟨hd, hn⟩ := radialPoint_inj hz' (hLpos _ (norm_nonneg _)) h
      rw [← hd] at hn
      have hw : w ≠ 0 := by
        rintro rfl
        simp [hL0] at hn
        linarith
      rw [← PlanarDomain.norm_mul_dir hz, ← PlanarDomain.norm_mul_dir hw, (hL _).injective hn, hd]
  have hsurj : Surjective f := fun x => by
    rcases eq_or_ne (x - whitneyCentre) 0 with hx | hx
    · exact ⟨0, by simp [f, sub_eq_zero.1 hx]⟩
    set θ := dir (x - whitneyCentre)
    have hc : ContinuousOn (L θ) (Icc 0 ‖x - whitneyCentre‖) :=
      (continuous_id.add (continuous_const.mul (Real.smoothTransition.continuous.comp
        ((continuous_id.sub continuous_const).div_const _)))).continuousOn
    obtain ⟨u, hu, hLu⟩ := intermediate_value_Icc (norm_nonneg _) hc
      (show ‖x - whitneyCentre‖ ∈ Icc (L θ 0) (L θ ‖x - whitneyCentre‖) from
        ⟨(hL0 θ).trans_le (norm_nonneg _), le_add_of_nonneg_right
          (mul_nonneg (hρ0 θ) (Real.smoothTransition.nonneg _))⟩)
    have hu0 : 0 < u := hu.1.lt_of_ne' fun h => hx (norm_eq_zero.1 (hLu.symm.trans (h ▸ hL0 θ)))
    refine ⟨(u : ℂ) * θ, ?_⟩
    rw [hpolar, PlanarDomain.dir_mul_coe hu0, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hu0.le, hLu, radialPoint,
      PlanarDomain.norm_mul_dir hx, add_sub_cancel]
  have hg : ∀ z, ContDiffAt ℝ ∞ g z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds (0 : ℂ) hr4] with w hw
      simp [g, swellFactor, hp0 (mem_closedBall_zero_iff.1 hw)]
    · exact contDiffAt_const.add (((((hρ _).comp z
        (PlanarDomain.contMDiffAt_dir hz)).contDiffAt).mul
        (Real.smoothTransition.contDiffAt.comp z
          (((contDiffAt_norm ℝ hz).sub contDiffAt_const).div_const _))).div
        (contDiffAt_norm ℝ hz) (norm_ne_zero_iff.2 hz))
  have hg1 : ∀ z, 1 ≤ g z := fun z => le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (hρ0 _) (Real.smoothTransition.nonneg _)) (norm_nonneg _))
  have hpos : ∀ z, 0 < g z + fderiv ℝ g z z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simpa using lt_of_lt_of_le one_pos (hg1 0)
    set k : ℝ → ℝ := fun c => ρ (dir z) * profile r (c * ‖z‖) / ‖z‖
    have hk : Monotone k := fun a b h => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hpm (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
        (hρ0 _)) (norm_nonneg _)
    have h1 : HasDerivAt (fun c : ℝ => g (c • z)) (fderiv ℝ g z z) 1 := by
      have h := ((hg ((1 : ℝ) • z)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 1
        ((hasDerivAt_id (1 : ℝ)).smul_const z)
      simpa [Function.comp_def] using h
    have h2 : HasDerivAt (fun c : ℝ => c * g (c • z)) (g z + fderiv ℝ g z z) 1 := by
      have h := (hasDerivAt_id' (1 : ℝ)).mul h1
      simp only [one_mul, one_smul] at h
      exact h
    have hkd : DifferentiableAt ℝ k 1 := (((Real.smoothTransition.contDiff (n := 1)).differentiable
      (by simp) _).comp (1 : ℝ)
      ((((differentiableAt_id).mul_const _).sub_const _).div_const _)).const_mul _ |>.div_const _
    have h3 : HasDerivAt (fun c : ℝ => c + k c) (1 + deriv k 1) 1 :=
      (hasDerivAt_id' (1 : ℝ)).add hkd.hasDerivAt
    have h4 : (fun c : ℝ => c * g (c • z)) =ᶠ[𝓝 1] fun c => c + k c := by
      filter_upwards [lt_mem_nhds one_pos] with c hc
      have hd : dir (c • z) = dir z := by
        conv_lhs => rw [← PlanarDomain.norm_mul_dir hz, Complex.real_smul, ← mul_assoc,
          ← Complex.ofReal_mul]
        exact PlanarDomain.dir_mul_coe (mul_pos hc (norm_pos_iff.2 hz)) _
      simp only [g, swellFactor, k, hd, norm_smul, Real.norm_of_nonneg hc.le]
      field_simp [norm_ne_zero_iff.2 hz, hc.ne']
    rw [h2.unique (h3.congr_of_eventuallyEq h4)]
    linarith [hk.deriv_nonneg (x := 1)]
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := fun z => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun w => (contDiffAt_const.add
        ((hg w).smul contDiffAt_id)).contMDiffAt) ?_
    have hd : HasFDerivAt f (g z • ContinuousLinearMap.id ℝ ℂ +
        (fderiv ℝ g z).smulRight z) z :=
      (((hg z).differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_id z)).const_add _
    rw [mfderiv_eq_fderiv, hd.fderiv]
    set A : ℂ →L[ℝ] ℂ := g z • ContinuousLinearMap.id ℝ ℂ + (fderiv ℝ g z).smulRight z
    have hA : Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
      simp only [A, add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply] at hv
      have h := congrArg (fderiv ℝ g z) hv
      simp only [map_add, map_smul, map_zero, smul_eq_mul] at h
      have hv0 : fderiv ℝ g z v = 0 := (mul_eq_zero.1 (by linarith :
        fderiv ℝ g z v * (g z + fderiv ℝ g z z) = 0)).resolve_right (hpos z).ne'
      rw [hv0, zero_smul, add_zero, smul_eq_zero] at hv
      exact hv.resolve_left (lt_of_lt_of_le one_pos (hg1 z)).ne'
    exact ⟨hA, (LinearMap.injective_iff_surjective (f := (A : ℂ →ₗ[ℝ] ℂ))).1 hA⟩
  refine ⟨hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩, fun z hz => ?_, fun z hz => ?_⟩
  · show f z = _
    rw [hpolar]
    simp [L, hp1 hz, add_comm]
  · refine ⟨dir z, L (dir z) ‖z‖, hLpos _ (norm_nonneg _), ?_, hpolar z⟩
    calc L (dir z) ‖z‖ ≤ ‖z‖ + ρ (dir z) * 1 := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (hρ0 _))
      _ < _ := by linarith

/-- The radial map reaches every point of its ball. -/
private theorem squash_unsquash {r : ℝ} (hr : 0 < r) {b : E3} (hb : ‖b‖ < r) :
    squash r ((√(r ^ 2 - ‖b‖ ^ 2))⁻¹ • b) = b := by
  have hB : 0 < r ^ 2 - ‖b‖ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hb (norm_nonneg b) two_ne_zero)
  have h : 1 + ‖(√(r ^ 2 - ‖b‖ ^ 2))⁻¹ • b‖ ^ 2 = r ^ 2 / (r ^ 2 - ‖b‖ ^ 2) := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt hB.le]
    field_simp
    ring
  rw [squash, h, Real.sqrt_div' _ hB.le, Real.sqrt_sq hr.le, smul_smul]
  field_simp
  rw [one_smul]

/-- The direction in a tube of the points whose second coordinate is `y` times the radial one. -/
private def ray (τ : ℂ ≃ₗᵢ[ℝ] ℂ) (y : ℂ) : E3 :=
  !₂[1, (τ.symm y).re, (τ.symm y).im]

/-- The squared length of a direction. -/
private theorem norm_sq_ray (τ : ℂ ≃ₗᵢ[ℝ] ℂ) (y : ℂ) : ‖ray τ y‖ ^ 2 = 1 + ‖y‖ ^ 2 := by
  rw [CircleSurgery.norm_sq_fin_three, ← τ.symm.norm_map y, Complex.sq_norm,
    Complex.normSq_apply]
  simp [ray]
  ring

/-- A direction is not zero. -/
private theorem ray_ne_zero (τ : ℂ ≃ₗᵢ[ℝ] ℂ) (y : ℂ) : ray τ y ≠ 0 := fun h => by
  have := norm_sq_ray τ y
  rw [h, norm_zero] at this
  nlinarith [sq_nonneg ‖y‖]

/-- The part of the model which the sphere tube covers. -/
private def capSource (r : ℝ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ ^ 2 * (1 + ‖p.2‖ ^ 2) < r ^ 2}

/-- The coordinates in the sphere tube of a point of the model. -/
private def capMap (r : ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ) (p : ℂ × ℂ) : SphereModel :=
  (Schoenflies.sphereRetraction 2 (ray τ p.2),
    (√(1 + ‖p.2‖ ^ 2) / √(r ^ 2 - ‖p.1‖ ^ 2 * (1 + ‖p.2‖ ^ 2))) •
      Complex.orthonormalBasisOneI.repr p.1)

/-- The point of the model with given coordinates in the sphere tube. -/
private def capInv (r : ℝ) (τ : ℂ ≃ₗᵢ[ℝ] ℂ) (q : E3 × E2) : ℂ × ℂ :=
  ((r * q.1 0 / √(1 + ‖q.2‖ ^ 2)) • Complex.orthonormalBasisOneI.repr.symm q.2,
    τ (Complex.equivRealProdCLM.symm (q.1 1 / q.1 0, q.1 2 / q.1 0)))

/-- The sphere tube is a chart of the part of the model which it covers. -/
private theorem exists_capChart {r : ℝ} (hr : 0 < r) (τ : ℂ ≃ₗᵢ[ℝ] ℂ) :
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, ℂ × ℂ) ((𝓡 2).prod (𝓡 2)) (ℂ × ℂ) SphereModel ∞,
      Ψ.source = capSource r ∧ (Ψ : ℂ × ℂ → SphereModel) = capMap r τ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hray : ContDiff ℝ ∞ (ray τ) := by
    unfold ray
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact contDiff_const
    · exact Complex.reCLM.contDiff.comp τ.symm.contDiff
    · exact Complex.imCLM.contDiff.comp τ.symm.contDiff
  have hA : ∀ y : ℂ, (0 : ℝ) < 1 + ‖y‖ ^ 2 := fun y => by positivity
  refine ⟨{
    toFun := capMap r τ
    invFun := fun q => capInv r τ ((q.1 : E3), q.2)
    source := capSource r
    target := {q | 0 < (q.1 : E3) 0}
    map_source' := fun p _ => ?_
    map_target' := fun q hq => ?_
    left_inv' := fun p hp => ?_
    right_inv' := fun q hq => ?_
    open_source := isOpen_lt (by fun_prop) continuous_const
    open_target := isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst))
    contMDiffOn_toFun := fun p hp => ?_
    contMDiffOn_invFun := fun q hq => ?_ }, rfl, rfl⟩
  · show 0 < ((Schoenflies.sphereRetraction 2 (ray τ p.2)) : E3) 0
    rw [Schoenflies.coe_sphereRetraction (ray_ne_zero τ _)]
    simp [ray]
  · obtain ⟨⟨σ, hσ⟩, w⟩ := q
    replace hq : 0 < σ 0 := hq
    have hn : σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 = 1 := by
      rw [← CircleSurgery.norm_sq_fin_three, mem_sphere_zero_iff_norm.1 hσ, one_pow]
    show _ < r ^ 2
    simp only [capInv, norm_smul, LinearIsometryEquiv.norm_map, Complex.sq_norm,
      Complex.normSq_apply, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖w‖ ^ 2 by positivity)]
    simp only [Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
    field_simp
    nlinarith [sq_nonneg ‖w‖, pow_pos hr 2]
  · obtain ⟨z, y⟩ := p
    replace hp : 0 < r ^ 2 - ‖z‖ ^ 2 * (1 + ‖y‖ ^ 2) := sub_pos.2 hp
    have hn : ‖ray τ y‖ = √(1 + ‖y‖ ^ 2) := by
      rw [← norm_sq_ray τ y, Real.sqrt_sq (norm_nonneg _)]
    have hw : 1 + ‖(√(1 + ‖y‖ ^ 2) / √(r ^ 2 - ‖z‖ ^ 2 * (1 + ‖y‖ ^ 2))) •
        Complex.orthonormalBasisOneI.repr z‖ ^ 2 =
          r ^ 2 / (r ^ 2 - ‖z‖ ^ 2 * (1 + ‖y‖ ^ 2)) := by
      rw [norm_smul, LinearIsometryEquiv.norm_map, mul_pow, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (hA y).le, Real.sq_sqrt hp.le, div_mul_eq_mul_div, one_add_div hp.ne']
      congr 1
      ring
    refine Prod.ext ?_ ?_
    · simp only [capMap, capInv, Schoenflies.coe_sphereRetraction (ray_ne_zero τ y), map_smul,
        LinearIsometryEquiv.symm_apply_apply, hw, smul_smul, hn,
        Real.sqrt_div' _ hp.le, Real.sqrt_sq hr.le]
      rw [show ((√(1 + ‖y‖ ^ 2))⁻¹ • ray τ y) 0 = (√(1 + ‖y‖ ^ 2))⁻¹ by simp [ray]]
      conv_rhs => rw [← one_smul ℝ z]
      congr 1
      have := (Real.sqrt_pos.2 (hA y)).ne'
      have := (Real.sqrt_pos.2 hp).ne'
      generalize √(r ^ 2 - ‖z‖ ^ 2 * (1 + ‖y‖ ^ 2)) = s at *
      field_simp
    · simp only [capMap, capInv, Schoenflies.coe_sphereRetraction (ray_ne_zero τ y)]
      rw [← τ.apply_symm_apply y]
      congr 1
      have := norm_ne_zero_iff.2 (ray_ne_zero τ y)
      apply Complex.ext <;> simp [ray] <;> field_simp
  · obtain ⟨⟨σ, hσ⟩, w⟩ := q
    replace hq : 0 < σ 0 := hq
    have hn : σ 0 ^ 2 + σ 1 ^ 2 + σ 2 ^ 2 = 1 := by
      rw [← CircleSurgery.norm_sq_fin_three, mem_sphere_zero_iff_norm.1 hσ, one_pow]
    have hray' : ray τ (capInv r τ (σ, w)).2 = (σ 0)⁻¹ • σ := by
      ext i
      fin_cases i <;> simp [ray, capInv, hq.ne'] <;> ring
    have hy : 1 + ‖(capInv r τ (σ, w)).2‖ ^ 2 = ((σ 0) ^ 2)⁻¹ := by
      rw [← norm_sq_ray τ, hray', norm_smul, mem_sphere_zero_iff_norm.1 hσ, mul_one,
        Real.norm_eq_abs, sq_abs, inv_pow]
    have hz : ‖(capInv r τ (σ, w)).1‖ ^ 2 = r ^ 2 * σ 0 ^ 2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
      rw [capInv, norm_smul, LinearIsometryEquiv.norm_map, mul_pow, Real.norm_eq_abs, sq_abs,
        div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 1 + ‖w‖ ^ 2 by positivity)]
      ring
    have hB : r ^ 2 - ‖(capInv r τ (σ, w)).1‖ ^ 2 * ((σ 0) ^ 2)⁻¹ = r ^ 2 / (1 + ‖w‖ ^ 2) := by
      rw [hz]
      field_simp
      ring
    refine Prod.ext ?_ ?_
    · show Schoenflies.sphereRetraction 2 (ray τ _) = _
      rw [hray', retraction_smul (inv_pos.2 hq) (ne_zero_of_mem_unit_sphere (⟨σ, hσ⟩ :
        sphere (0 : E3) 1))]
      exact retraction_coe ⟨σ, hσ⟩
    · simp only [capMap, hy, hB]
      simp only [capInv, map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]
      conv_rhs => rw [← one_smul ℝ w]
      congr 1
      rw [Real.sqrt_inv, Real.sqrt_sq hq.le, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
      have := (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖w‖ ^ 2 by positivity)).ne'
      field_simp
  · have h1 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 2) ∞
        (fun p : ℂ × ℂ => Schoenflies.sphereRetraction 2 (ray τ p.2)) p :=
      (Manifold.contMDiffAt_sphereRetraction (m := 2) (ray_ne_zero τ p.2)).comp p
        (hray.comp contDiff_snd).contMDiff.contMDiffAt
    refine (h1.prodMk ?_).contMDiffWithinAt
    have h2 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => 1 + ‖p.2‖ ^ 2) p :=
      (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt
    exact (((h2.sqrt (hA _).ne').div ((contDiffAt_const.sub
      ((((contDiff_norm_sq ℝ).comp contDiff_fst).contDiffAt).mul h2)).sqrt
        (sub_pos.2 hp).ne') (Real.sqrt_pos.2 (sub_pos.2 hp)).ne').smul
      (Complex.orthonormalBasisOneI.repr.contDiff.comp contDiff_fst).contDiffAt).contMDiffAt
  · have hc : ∀ i, ContDiff ℝ ∞ fun p : E3 × E2 => p.1 i := fun i =>
      (contDiff_piLp_apply 2).comp contDiff_fst
    have hw : 0 < 1 + ‖q.2‖ ^ 2 := by positivity
    have hσ : ∀ i, ContDiffAt ℝ ∞ (fun p : E3 × E2 => p.1 i) ((q.1 : E3), q.2) :=
      fun i => (hc i).contDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun p : E3 × E2 => √(1 + ‖p.2‖ ^ 2)) ((q.1 : E3), q.2) :=
      ((contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt).sqrt hw.ne'
    have h2 : ContDiffAt ℝ ∞ (fun p : E3 × E2 => (p.1 1 / p.1 0, p.1 2 / p.1 0))
        ((q.1 : E3), q.2) :=
      ((hσ 1).div (hσ 0) hq.ne').prodMk ((hσ 2).div (hσ 0) hq.ne')
    have h3 : ContDiff ℝ ∞ fun x : ℝ × ℝ => τ (Complex.equivRealProdCLM.symm x) :=
      τ.contDiff.comp Complex.equivRealProdCLM.symm.contDiff
    have h4 : ContDiff ℝ ∞ fun p : E3 × E2 => Complex.orthonormalBasisOneI.repr.symm p.2 :=
      Complex.orthonormalBasisOneI.repr.symm.contDiff.comp contDiff_snd
    have h : ContDiffAt ℝ ∞ (capInv r τ) ((q.1 : E3), q.2) :=
      (((contDiffAt_const.mul (hσ 0)).div h1 (Real.sqrt_pos.2 hw).ne').smul
        h4.contDiffAt).prodMk (h3.contDiffAt.comp _ h2)
    have h5 : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, E3) ∞ fun q : SphereModel => (q.1 : E3) :=
      (contMDiff_coe_sphere (n := 2)).comp contMDiff_fst
    exact (h.contMDiffAt.comp q
      (h5.prodMk_space contMDiff_snd).contMDiffAt).contMDiffWithinAt

/-- A point of the model scaled radially, the swollen radius being the factor. -/
private def scaled (Φ : ℂ ≃ₘ[ℝ] ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (Φ p.1, ‖p.1‖ • p.2)

/-- The radial scaling is a local diffeomorphism off the centre. -/
private theorem isLocalDiffeomorphAt_scaled (Φ : ℂ ≃ₘ[ℝ] ℂ) {p : ℂ × ℂ} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (scaled Φ) p := by
  refine ⟨{
    toFun := scaled Φ
    invFun := fun q => (Φ.symm q.1, ‖Φ.symm q.1‖⁻¹ • q.2)
    source := {p | p.1 ≠ 0}
    target := {q | Φ.symm q.1 ≠ 0}
    map_source' := fun p hp => by simpa [scaled] using hp
    map_target' := fun q hq => hq
    left_inv' := fun p hp => by
      have : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.2 hp
      simp [scaled, this]
    right_inv' := fun q hq => by
      have : ‖Φ.symm q.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
      simp [scaled, this]
    open_source := isOpen_ne.preimage continuous_fst
    open_target := isOpen_ne.preimage (Φ.symm.continuous.comp continuous_fst)
    contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.2 fun p hp =>
      ((Φ.contMDiff.contDiff.comp contDiff_fst).contDiffAt.prodMk
        (((contDiffAt_norm ℝ hp).comp p contDiffAt_fst).smul contDiffAt_snd)).contDiffWithinAt
    contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.2 fun q hq =>
      ((Φ.symm.contMDiff.contDiff.comp contDiff_fst).contDiffAt.prodMk
        ((((contDiffAt_norm ℝ hq).comp q
          (Φ.symm.contMDiff.contDiff.comp contDiff_fst).contDiffAt).inv
            (norm_ne_zero_iff.2 hq)).smul contDiffAt_snd)).contDiffWithinAt }, hp, fun _ _ => rfl⟩

/-- The first coordinate changed by a diffeomorphism of the plane. -/
private theorem isLocalDiffeomorph_fst (Φ : ℂ ≃ₘ[ℝ] ℂ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fun p : ℂ × ℂ => (Φ p.1, p.2) := fun _ =>
  ⟨{ toFun := fun p => (Φ p.1, p.2)
     invFun := fun p => (Φ.symm p.1, p.2)
     source := univ
     target := univ
     map_source' := fun _ _ => mem_univ _
     map_target' := fun _ _ => mem_univ _
     left_inv' := fun p _ => by simp
     right_inv' := fun p _ => by simp
     open_source := isOpen_univ
     open_target := isOpen_univ
     contMDiffOn_toFun := (contMDiff_iff_contDiff.2
       ((Φ.contMDiff.contDiff.comp contDiff_fst).prodMk contDiff_snd)).contMDiffOn
     contMDiffOn_invFun := (contMDiff_iff_contDiff.2
       ((Φ.symm.contMDiff.contDiff.comp contDiff_fst).prodMk contDiff_snd)).contMDiffOn },
    mem_univ _, fun _ _ => rfl⟩

/-- The interior of the disc reaches to the outer side of a pushed tube. -/
private theorem IsPushed.interior_outer {ρ : Circle → ℝ} {r : ℝ} {τ : ℂ ≃ₗᵢ[ℝ] ℂ}
    {N : Set (ℂ × ℂ)} (h : IsPushed ρ r τ N) {θ : Circle} {t : ℝ} (ht : 0 ≤ t)
    (htr : t < ρ θ + r) :
    0 < (radialPoint θ t).im ∧ (radialPoint θ t).im < 1 - (radialPoint θ t).re ^ 2 := by
  rcases le_total t (ρ θ) with hle | hle
  · exact h.mem_interior θ t ht hle
  have hoff : ∀ s ∈ Icc (ρ θ) t, (radialPoint θ s).im ≠ 0 ∧
      1 - (radialPoint θ s).re ^ 2 - (radialPoint θ s).im ≠ 0 := fun s hs => by
    set b : E3 := EuclideanSpace.single 0 (s - ρ θ)
    have hb : ‖b‖ < r := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (sub_nonneg.2 hs.1)]
      linarith [hs.2]
    have hp := (h.range_subset ⟨((√(r ^ 2 - ‖b‖ ^ 2))⁻¹ • b, θ), rfl⟩).2
    rw [pushedTube, squash_unsquash h.pos hb] at hp
    simp only [b, PiLp.single_apply, Fin.reduceEq, if_true, if_false,
      add_sub_cancel, mem_union, sheet, sheet', mem_ofPred_eq] at hp
    rw [show (⟨0, 0⟩ : ℂ) = 0 from rfl, map_zero] at hp
    simp only [Complex.zero_im, Complex.zero_re, and_true, not_or] at hp
    exact ⟨hp.1, fun hc => hp.2 (by linarith)⟩
  have hcont : Continuous (radialPoint θ) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have key : ∀ F : ℝ → ℝ, Continuous F → 0 < F (ρ θ) → (∀ s ∈ Icc (ρ θ) t, F s ≠ 0) →
      0 < F t := fun F hF h0 hne => by
    by_contra hneg
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hle hF.continuousOn ⟨not_lt.1 hneg, h0.le⟩
    exact hne s hs hs0
  obtain ⟨h1, h2⟩ := h.mem_interior θ (ρ θ) (h.pos.trans (h.radius_lt θ)).le le_rfl
  exact ⟨key (fun s => (radialPoint θ s).im) (Complex.continuous_im.comp hcont) h1
    fun s hs => (hoff s hs).1, sub_pos.1 (key
    (fun s => 1 - (radialPoint θ s).re ^ 2 - (radialPoint θ s).im)
    ((continuous_const.sub ((Complex.continuous_re.comp hcont).pow 2)).sub
      (Complex.continuous_im.comp hcont)) (sub_pos.2 h2) fun s hs => (hoff s hs).2)⟩

/-- An exchange sends nothing outside the circle tube into the sphere tube. -/
private theorem IsExchange.apply_notMem_range {Z M : ClosedFour} {T : CircleModel → Z.carrier}
    {G : SphereModel → M.carrier} {k : Z.carrier → M.carrier} (e : IsExchange Z M T G k)
    {z : Z.carrier} (hz : z ∉ range T) : k z ∉ range G := by
  have hc : z ∉ circleCore T := fun h => hz (image_subset_range _ _ h)
  rintro ⟨⟨s, v⟩, hq⟩
  have hv : v ≠ 0 := fun h => e.apply_notMem hc (hq ▸ e.sphereTube.mem_core_iff.2 h)
  obtain ⟨θ, hθ⟩ := exists_circleVector_eq (v := ‖v‖⁻¹ • v)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)])
  set a : E3 := ‖v‖ • (s : E3)
  have ha : a ≠ 0 := smul_ne_zero (norm_ne_zero_iff.2 hv) (ne_zero_of_mem_unit_sphere s)
  have hs : Schoenflies.sphereRetraction 2 a = s :=
    (retraction_smul (norm_pos_iff.2 hv) (ne_zero_of_mem_unit_sphere s)).trans (retraction_coe s)
  have hn : ‖a‖ • circleVector θ = v := by
    rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one, hθ, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  refine hz ⟨(a, θ), e.injOn (fun h => ha (e.circleTube.mem_core_iff.1 h)) hc ?_⟩
  rw [e.map_tube a ha θ, hs, hn, hq]

/-- **The disc appears.** A surgery along a tube just inside the frontier of the disc extends
the model of the two spheres over the whole disc. -/
theorem exists_disc {M M1 : ClosedFour} {F F' : SphereModel → M.carrier}
    {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {Θ : ℂ × ℂ → M.carrier}
    {N : Set (ℂ × ℂ)} {ρ : Circle → ℝ} {r : ℝ} {τ : ℂ ≃ₗᵢ[ℝ] ℂ}
    {G : SphereModel → M1.carrier} {k : M.carrier → M1.carrier}
    (hΘ : IsWhitneyModel F F' p q Θ N) (hP : IsPushed ρ r τ N)
    (e : IsExchange M M1 (Θ ∘ pushedTube ρ r τ) G k) :
    ∃ (Θ1 : ℂ × ℂ → M1.carrier) (N1 : Set (ℂ × ℂ)),
      IsWhitneyModel (k ∘ F) (k ∘ F') p q Θ1 N1 ∧ whitneyDisc ×ˢ {0} ⊆ N1 := by
  have hr := hP.pos
  obtain ⟨Φ, hΦ, hΦi⟩ :=
    exists_swell hP.contMDiff (fun θ => (hr.trans (hP.radius_lt θ)).le) hr
  obtain ⟨Ψ, hΨs, hΨ⟩ := exists_capChart hr τ
  set T := Θ ∘ pushedTube ρ r τ
  have hlt : ∀ {w : ℂ × ℂ}, w ∈ capSource r → ‖w.1‖ < r := fun {w} hw => by
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 (lt_of_le_of_lt ?_ hw)
    exact le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  have hagree : ∀ {w : ℂ × ℂ}, r / 2 < ‖w.1‖ → w ∈ capSource r →
      scaled Φ w ∈ N ∧ k (Θ (scaled Φ w)) = G (capMap r τ w) := fun {w} hu hw => by
    obtain ⟨z, y⟩ := w
    replace hu : r / 2 < ‖z‖ := hu
    have hu0 : 0 < ‖z‖ := by linarith
    set b : E3 := ‖z‖ • ray τ y
    have hb2 : ‖b‖ ^ 2 = ‖z‖ ^ 2 * (1 + ‖y‖ ^ 2) := by
      rw [norm_smul, norm_norm, mul_pow, norm_sq_ray]
    have hb : ‖b‖ < r :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero).1 (hb2 ▸ hw)
    set c := (√(r ^ 2 - ‖b‖ ^ 2))⁻¹
    have hc : 0 < c :=
      inv_pos.2 (Real.sqrt_pos.2 (sub_pos.2 (pow_lt_pow_left₀ hb (norm_nonneg _) two_ne_zero)))
    have hP' : pushedTube ρ r τ (c • b, dir z) = scaled Φ (z, y) := by
      rw [pushedTube, squash_unsquash hr hb]
      refine Prod.ext ?_ ?_
      · simp [b, ray, scaled, hΦ z hu.le]
      · show τ _ = ‖z‖ • y
        rw [← τ.apply_symm_apply y, ← map_smul]
        congr 1
        apply Complex.ext <;> simp [b, ray]
    refine ⟨hP' ▸ (hP.range_subset ⟨_, rfl⟩).1, ?_⟩
    rw [← hP']
    refine (e.map_tube _ (smul_ne_zero hc.ne' (smul_ne_zero hu0.ne' (ray_ne_zero τ y))) _).trans
      (congrArg G (Prod.ext ?_ ?_))
    · show Schoenflies.sphereRetraction 2 _ = Schoenflies.sphereRetraction 2 _
      rw [smul_smul, retraction_smul (mul_pos hc hu0) (ray_ne_zero τ y)]
    · have hz : z ≠ 0 := norm_pos_iff.1 hu0
      show ‖c • b‖ • circleVector (dir z) = _ • Complex.orthonormalBasisOneI.repr z
      rw [show Complex.orthonormalBasisOneI.repr z = ‖z‖ • circleVector (dir z) by
        rw [circleVector, ← map_smul, Complex.real_smul, PlanarDomain.norm_mul_dir hz],
        smul_smul _ ‖z‖ (circleVector _)]
      congr 1
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg hc.le, norm_smul, norm_norm]
      rw [← Real.sqrt_sq (norm_nonneg (ray τ y)), norm_sq_ray]
      simp only [c, hb2]
      ring
  have hcap : ∀ {w : ℂ × ℂ}, r / 2 < ‖w.1‖ → scaled Φ w ∈ N →
      Θ (scaled Φ w) ∉ circleCore T ∧ (Θ (scaled Φ w) ∈ range T → w ∈ capSource r) :=
    fun {w} hu hN => by
    obtain ⟨z, y⟩ := w
    replace hu : r / 2 < ‖z‖ := hu
    have key : ∀ {a θ}, T (a, θ) = Θ (scaled Φ (z, y)) →
        squash r a = ‖z‖ • ray τ y := fun {a θ} h => by
      have h' := hΘ.injOn (hP.range_subset ⟨_, rfl⟩).1 hN h
      have h1 : radialPoint θ (ρ θ + squash r a 0) = Φ z := congrArg Prod.fst h'
      rw [hΦ z hu.le] at h1
      have hb0 : |squash r a 0| < r := lt_of_le_of_lt
        (by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 0) (norm_squash_lt hr a)
      obtain ⟨h3, h4⟩ := radialPoint_inj (by linarith [(abs_lt.1 hb0).1, hP.radius_lt θ])
        (by linarith [hP.radius_lt (dir z), norm_nonneg z]) h1
      have h2 : (⟨squash r a 1, squash r a 2⟩ : ℂ) = ‖z‖ • τ.symm y := by
        apply τ.injective
        rw [map_smul, τ.apply_symm_apply]
        exact congrArg Prod.snd h'
      rw [← h3] at h4
      ext i
      fin_cases i
      · simp [ray]
        linarith
      · simpa [ray] using congrArg Complex.re h2
      · simpa [ray] using congrArg Complex.im h2
    refine ⟨?_, fun ⟨⟨a, θ⟩, h⟩ => ?_⟩
    · rintro ⟨⟨a, θ⟩, rfl : a = 0, h⟩
      have := congrArg (fun b : E3 => b 0) (key h)
      simp [squash_zero, ray] at this
      linarith
    · show ‖z‖ ^ 2 * (1 + ‖y‖ ^ 2) < r ^ 2
      rw [← norm_sq_ray τ, ← norm_norm z, ← mul_pow, ← norm_smul, ← key h]
      exact pow_lt_pow_left₀ (norm_squash_lt hr a) (norm_nonneg _) two_ne_zero
  let out : Set (ℂ × ℂ) := {w | r / 2 < ‖w.1‖ ∧ scaled Φ w ∈ N}
  let Θ0 : ℂ × ℂ → M1.carrier := fun w =>
    if r / 2 < ‖w.1‖ then k (Θ (scaled Φ w)) else G (capMap r τ w)
  let Dom := capSource r ∪ out
  have hout : ∀ {w}, w ∈ out → Θ0 w = k (Θ (scaled Φ w)) := fun {w} hw => if_pos hw.1
  have hin : ∀ {w}, w ∈ capSource r → Θ0 w = G (capMap r τ w) := fun {w} hw => by
    by_cases h : r / 2 < ‖w.1‖
    · exact (if_pos h).trans (hagree h hw).2
    · exact if_neg h
  have hcapOpen : IsOpen (capSource r) := hΨs ▸ Ψ.open_source
  have houtOpen : IsOpen out := (isOpen_lt continuous_const
    (continuous_fst.norm)).inter (hΘ.isOpen.preimage
      ((Φ.continuous.comp continuous_fst).prodMk (continuous_fst.norm.smul continuous_snd)))
  have hloc : ∀ w ∈ Dom, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ0 w := by
    rintro w (hw | hw)
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (g := G) (f := capMap r τ) _ _
          ⟨Ψ, hΨs ▸ hw, fun x _ => (congrFun hΨ x).symm⟩ (e.sphereTube.isLocalDiffeomorph _)) ?_
      filter_upwards [hcapOpen.mem_nhds hw] with v hv using (hin hv).symm
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        (IsLocalDiffeomorphAt.comp (g := k) (f := Θ ∘ scaled Φ) _ _
          (IsLocalDiffeomorphAt.comp (g := Θ) (f := scaled Φ) _ _
            (isLocalDiffeomorphAt_scaled Φ (norm_pos_iff.1 (by linarith [hw.1])))
            (hΘ.isLocalDiffeomorphAt _ hw.2))
          (e.isLocalDiffeomorphAt _ (hcap hw.1 hw.2).1)) ?_
      filter_upwards [houtOpen.mem_nhds hw] with v hv using (hout hv).symm
  have hclash : ∀ {v w}, v ∈ capSource r → w ∈ out → Θ0 v = Θ0 w → w ∈ capSource r :=
    fun {v w} hv hw h => by
    refine (hcap hw.1 hw.2).2 (by_contra fun hc => e.apply_notMem_range hc ?_)
    exact ⟨_, (hin hv).symm.trans (h.trans (hout hw))⟩
  have hinj : InjOn Θ0 Dom := fun v hv w hw h => by
    have hboth : (v ∈ capSource r ∧ w ∈ capSource r) ∨ (v ∈ out ∧ w ∈ out) := by
      rcases hv with hv | hv <;> rcases hw with hw | hw
      exacts [.inl ⟨hv, hw⟩, .inl ⟨hv, hclash hv hw h⟩, .inl ⟨hclash hw hv h.symm, hw⟩,
        .inr ⟨hv, hw⟩]
    rcases hboth with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · rw [hin hv, hin hw] at h
      rw [← hΨ] at h
      exact Ψ.injOn (hΨs.symm ▸ hv) (hΨs.symm ▸ hw) (e.sphereTube.injective h)
    · rw [hout hv, hout hw] at h
      have h' := hΘ.injOn hv.2 hw.2 (e.injOn (hcap hv.1 hv.2).1 (hcap hw.1 hw.2).1 h)
      have h1 : v.1 = w.1 := Φ.injective (congrArg Prod.fst h')
      have h2 : ‖v.1‖ • v.2 = ‖w.1‖ • w.2 := congrArg Prod.snd h'
      rw [← h1] at h2
      exact Prod.ext h1 (smul_right_injective ℂ (by linarith [hv.1] : ‖v.1‖ ≠ 0) h2)
  have hcore : ∀ {H : SphereModel → M.carrier} {S : Set (ℂ × ℂ)},
      (∀ z ∈ N, (Θ z ∈ sphereCore H ↔ z ∈ S)) → S ⊆ sheet ∪ sheet' →
      (∀ x y, ∀ c : ℝ, c ≠ 0 → ((x, c • y) ∈ S ↔ (x, y) ∈ S)) →
      ∀ {w}, w ∈ Dom → (Θ0 w ∈ sphereCore (k ∘ H) ↔ (Φ w.1, w.2) ∈ S) :=
    fun {H S} hS hSsub hscale {w} hw => by
    have hoff : ∀ {c}, c ∈ sphereCore H → c ∉ range T := fun {c} hc ⟨x, hx⟩ => by
      have hx' := hP.range_subset (mem_range_self x)
      exact hx'.2 (hSsub ((hS _ hx'.1).1 (show T x ∈ _ by rw [hx]; exact hc)))
    rw [show sphereCore (k ∘ H) = k '' sphereCore H by rw [sphereCore, sphereCore, image_comp]]
    rcases hw with hw | hw
    · refine iff_of_false ?_ fun hS' => ?_
      · rintro ⟨c, hc, h⟩
        exact e.apply_notMem_range (hoff hc) ⟨_, (h.trans (hin hw)).symm⟩
      · obtain ⟨θ, t, h0, htr, hx⟩ := hΦi _ (hlt hw)
        obtain ⟨h1, h2⟩ := hP.interior_outer h0 htr
        rcases hSsub hS' with h | h
        · exact h1.ne' (hx ▸ h.1)
        · exact h2.ne (hx ▸ h.1)
    · rw [hout hw]
      refine Iff.trans ⟨?_, fun h => ⟨_, h, rfl⟩⟩
        ((hS _ hw.2).trans (hscale _ _ _ (by linarith [hw.1] : ‖w.1‖ ≠ 0)))
      rintro ⟨c, hc, h⟩
      have := e.injOn (fun hh => hoff hc (image_subset_range _ _ hh)) (hcap hw.1 hw.2).1 h
      exact this ▸ hc
  let Φ' : ℂ × ℂ → ℂ × ℂ := fun z => (Φ.symm z.1, z.2)
  have hΦ' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ Φ' := isLocalDiffeomorph_fst Φ.symm
  have hdisc : whitneyDisc ×ˢ {0} ⊆ Φ' ⁻¹' Dom := by
    rintro ⟨x, y⟩ ⟨hx, rfl : y = 0⟩
    rcases le_or_gt ‖Φ.symm x‖ (r / 2) with h | h
    · left
      show ‖Φ.symm x‖ ^ 2 * (1 + ‖(0 : ℂ)‖ ^ 2) < r ^ 2
      simpa using pow_lt_pow_left₀ (show ‖Φ.symm x‖ < r by linarith) (norm_nonneg _) two_ne_zero
    · right
      refine ⟨h, ?_⟩
      have hx' : x = radialPoint (dir (Φ.symm x)) (ρ (dir (Φ.symm x)) + ‖Φ.symm x‖) := by
        rw [← hΦ _ h.le, Φ.apply_symm_apply]
      show (Φ (Φ.symm x), ‖Φ.symm x‖ • (0 : ℂ)) ∈ N
      rw [Φ.apply_symm_apply, smul_zero, hx']
      exact hP.between_subset _ _ (by linarith [norm_nonneg (Φ.symm x)]) (hx' ▸ hx)
  have hcorner : ∀ {x : ℂ}, x.im = 0 → (x, (0 : ℂ)) ∈ N →
      (Θ0 ∘ Φ') (x, 0) = k (Θ (x, 0)) := fun {x} hx hxN => by
    have hu : r ≤ ‖Φ.symm x‖ := not_lt.1 fun h => by
      obtain ⟨θ, t, h0, htr, he⟩ := hΦi _ h
      rw [Φ.apply_symm_apply] at he
      exact (hP.interior_outer h0 htr).1.ne' (he ▸ hx)
    show Θ0 (Φ.symm x, 0) = _
    rw [hout ⟨by show r / 2 < ‖Φ.symm x‖; linarith, by simpa [scaled] using hxN⟩]
    simp [scaled]
  refine ⟨Θ0 ∘ Φ', Φ' ⁻¹' Dom, ⟨(hcapOpen.union houtOpen).preimage hΦ'.contMDiff.continuous,
    fun z hz => hdisc ⟨hz.1.1, hz.2⟩, fun z hz => IsLocalDiffeomorphAt.comp (g := Θ0) (f := Φ') _ _
      (hΦ' z) (hloc _ hz), fun z hz z' hz' h => ?_, fun z hz => ?_, fun z hz => ?_, ?_, ?_⟩,
    hdisc⟩
  · have := hinj hz hz' h
    exact Prod.ext (Φ.symm.injective (congrArg Prod.fst this)) (congrArg (·.2) this)
  · have h := hcore hΘ.mem_core_iff subset_union_left (fun x y c hc => by simp [sheet, hc]) hz
    simpa [Φ'] using h
  · have h := hcore hΘ.mem_core_iff' subset_union_right (fun x y c hc => by simp [sheet', hc]) hz
    simpa [Φ'] using h
  · rw [hcorner (by simp) (hΘ.edge_subset ⟨⟨⟨by simp, by norm_num⟩, .inl (by simp)⟩, rfl⟩),
      hΘ.apply_left, Function.comp_apply]
  · rw [hcorner (by simp) (hΘ.edge_subset ⟨⟨⟨by simp, by norm_num⟩, .inl (by simp)⟩, rfl⟩),
      hΘ.apply_right, Function.comp_apply]

end HandleCalculus.Wall
