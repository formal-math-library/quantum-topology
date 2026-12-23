/-
A twist along a knot of the 3-sphere changes the degree by the linking number.
-/
import Canon.Lemmas.FurtherTheory.ChargeChern.DeepDegree
import Canon.Lemmas.Knot.TubeScale

/-!
# Twists and linking numbers in the surgery framed by zero

Let two fields of the manifold obtained by the surgery framed by `0` along the great circle be,
pulled back to the 3-sphere, a field against a knot and its twist along the knot.  The pairing of
their spinors vanishes on the knot alone, turns once around it and as many times along a parallel
of the great circle as the degrees on the meridian sphere differ: so this difference is the
linking number of the knot with the great circle, which is also the number of turns of the second
coordinate along the knot.

## Main results

* `FurtherTheory.ChargeChern.winds_rim_eq_linking`: the turns of a function that vanishes on the
  knot alone.
* `FurtherTheory.ChargeChern.degree_sub_eq_linking`: the difference of the degrees.
* `FurtherTheory.ChargeChern.winds_wCoord_eq_linking`: the turns of the second coordinate.
-/

open scoped Manifold ContDiff ComplexConjugate unitInterval
open Set Metric PoleDegree EulerVect FundamentalGroup SmoothEulerStructure

noncomputable section

namespace FurtherTheory.ChargeChern

open Knot.SphereTube Manifold3.ChargeDetermined Manifold3.UnknotSurgery Manifold3.ZeroSurgery
  Manifold3.IsChargeStructure

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **The change of the logarithm along a parallel.**  It is the combination of the changes along
the meridians with the linking matrix. -/
theorem pathLogChange_parallel {n : ℕ} {P : Knot.Link (𝓡 3) S3 n} (TP : Knot.Tube P)
    (hTP : TP.PreservesOrientation (Manifold.sphereOrientation 3)) {H : P.complement → ℂ}
    (hH : Continuous H) (h0 : ∀ x, H x ≠ 0) (β : Fin n → ℂ)
    (hmer : ∀ i, Complex.pathLogChange H (TP.torusLoop i 1 0) = β i) (j : Fin n) :
    Complex.pathLogChange H (TP.torusLoop j 0 1) = ∑ i, P.linkingMatrix
      (fun i => (TP.corePair i).sphereLinkingNumber 0 1) j i • β i := by
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := (isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube TP) : PathConnectedSpace P.complement)
  let Q : ∀ i, Path (TP.basePoint i) (TP.basePoint j) := fun i => PathConnectedSpace.somePath _ _
  obtain ⟨ξ, hξm, hξp⟩ := TP.exists_monoidHom_linkingMatrix hTP Q β
  let η : FundamentalGroup P.complement (TP.basePoint j) →* Multiplicative ℂ :=
    MonoidHom.mk' (fun g => Complex.windingHom H hH h0 _ (MulOpposite.op g)) fun a b => by
      rw [MulOpposite.op_mul, map_mul, mul_comm]
  have hη : ∀ i (γ : Path (TP.basePoint i) (TP.basePoint i)),
      η (fundamentalGroupMulEquivOfPath (Q i) (fromPath (Path.Homotopic.Quotient.mk γ))) =
        Multiplicative.ofAdd (Complex.pathLogChange H γ) := fun i γ => by
    rw [fundamentalGroupMulEquivOfPath_mk]
    change Multiplicative.ofAdd (Complex.pathLogChange H ((Q i).symm.trans (γ.trans (Q i)))) = _
    rw [Complex.pathLogChange_trans hH h0, Complex.pathLogChange_trans hH h0,
      Complex.pathLogChange_symm hH h0]
    congr 1
    ring
  have hall : ∀ g, (η / ξ) g = 1 := TP.eq_one_of_forall_torusLoop _ Q fun i => by
    rw [MonoidHom.div_apply, hη, hξm, div_eq_one, hmer]
  have key := hall (fundamentalGroupMulEquivOfPath (Q j)
    (fromPath (Path.Homotopic.Quotient.mk (TP.torusLoop j 0 1))))
  rw [MonoidHom.div_apply, hη, hξp, div_eq_one] at key
  exact Multiplicative.ofAdd.injective key

/-- The thinned standard tube keeps the orientation of the sphere. -/
theorem scale_tube_preservesOrientation {c : ℝ} (hc : 0 < c) :
    ((tube 0).scale c hc.ne').PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine (Knot.Tube.preservesOrientation_iff_forall_exists _ _).2 fun i => ⟨0, ?_⟩
  set A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (c • ContinuousLinearMap.id ℝ ℂ)
  have hfun : (fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) = A := by
    funext p
    exact Prod.ext rfl Complex.real_smul.symm
  have hd : HasFDerivAt (fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) A 0 := hfun ▸ A.hasFDerivAt
  refine Manifold.Orientation.PreservesAt.comp (g := tube 0 i)
    (f := fun p : ℝ × ℂ => (p.1, (c : ℂ) * p.2)) (preserves_sphereOrientation 0 i _) ?_
    (((tube 0).contMDiff_self i).mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hd.fderiv]
  change 0 < LinearMap.det
    ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (c • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id,
    mul_one]
  exact pow_pos hc _

variable {l : Knot.Link (𝓡 3) S3 1} {VS : Knot.Tube l} {P : Knot.Link (𝓡 3) S3 2} {δ : ℝ}

/-- The knot and the great circle have a tube with the thin tube of the great circle. -/
theorem exists_linkTube (hVS : VS.PreservesOrientation (Manifold.sphereOrientation 3))
    (hδ : 0 < δ) (hfar : ∀ x ∈ VS.closedTube, δ / Real.sqrt (1 + δ ^ 2) < ‖wCoord x‖)
    (hP0 : ∀ t, P 0 t = l 0 t) (hP1 : ∀ t, P 1 t = greatCircle 0 t) :
    ∃ TP : Knot.Tube P, TP.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ a b (s : I), ((TP.torusLoop 0 a b s : P.complement) : S3) = VS 0
        ((b : ℝ) * (2 * Real.pi * s),
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * rim ((a : ℝ) * (2 * Real.pi * s)))) ∧
      ∀ a b (s : I), ((TP.torusLoop 1 a b s : P.complement) : S3) = tube 0 0
        ((b : ℝ) * (2 * Real.pi * s),
          ((δ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) * rim ((a : ℝ) * (2 * Real.pi * s))) := by
  have hdisj : Disjoint VS.openTube ((tube 0).scale δ hδ.ne').openTube := by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx'
    rw [mem_ball_zero_iff] at hw
    refine absurd (hfar _ (by rw [Knot.Tube.closedTube_eq]; exact Or.inl hx)) (not_lt.2 ?_)
    rw [Knot.Tube.scale_apply]
    show ‖wCoord (tubeFun 0 _)‖ ≤ _
    rw [wCoord_tubeFun, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 (rho_pos _).le)]
    have hn : ‖(δ : ℂ) * w‖ = δ * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    have ht : ‖twist 0 (t, (δ : ℂ) * w)‖ = δ * ‖w‖ := by
      rw [← hn]
      simp [twist]
    rw [ht, rho, hn, ← div_eq_inv_mul,
      div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))]
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    rw [← sq, ← sq, mul_pow, mul_pow δ (Real.sqrt _), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have hw1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hw1)]
  obtain ⟨TP, hTP, hTP0, hTP1⟩ := exists_pairTube (P := P) VS ((tube 0).scale δ hδ.ne') hP0 hP1
    hdisj hVS (scale_tube_preservesOrientation hδ)
  have hshrink : ∀ θ, Knot.radialShrink 1 (rim θ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * rim θ :=
    fun θ => by
      rw [Knot.radialShrink, Complex.normSq_eq_norm_sq, norm_rim, Complex.real_smul]
      norm_num
  have hloop : ∀ i a b (s : I), ((TP.torusLoop i a b s : P.complement) : S3) =
      TP i ((b : ℝ) * (2 * Real.pi * s), rim ((a : ℝ) * (2 * Real.pi * s))) := fun i a b s => by
    rw [Knot.Tube.coe_torusLoop, rim]
    push_cast
    rfl
  refine ⟨TP, hTP, fun a b s => by rw [hloop, hTP0, hshrink], fun a b s => ?_⟩
  rw [hloop, hTP1, Knot.Tube.scale_apply, hshrink]
  push_cast
  ring_nf

/-- The knot and the great circle do not meet where the tube of the knot is. -/
theorem wCoord_ne_zero_of_mem_closedTube (hδ : 0 < δ)
    (hfar : ∀ x ∈ VS.closedTube, δ / Real.sqrt (1 + δ ^ 2) < ‖wCoord x‖) {x : S3}
    (hx : x ∈ VS.closedTube) : wCoord x ≠ 0 := fun h => by
  have := hfar x hx
  rw [h, norm_zero] at this
  exact absurd this (not_lt.2 (by positivity))

/-- **The second coordinate along the knot turns as often as it links the great circle.** -/
theorem winds_wCoord_eq_linking (hVS : VS.PreservesOrientation (Manifold.sphereOrientation 3))
    (hδ : 0 < δ) (hfar : ∀ x ∈ VS.closedTube, δ / Real.sqrt (1 + δ ^ 2) < ‖wCoord x‖)
    (hP0 : ∀ t, P 0 t = l 0 t) (hP1 : ∀ t, P 1 t = greatCircle 0 t) :
    Winds (fun θ => wCoord (VS 0 (θ, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) : S3))
      (P.sphereLinkingNumber 0 1) := by
  obtain ⟨TP, hTP, hl0, hl1⟩ := exists_linkTube hVS hδ hfar hP0 hP1
  have hwc : Continuous fun x : S3 => wCoord x :=
    contDiff_wCoord.continuous.comp continuous_subtype_val
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.2 (Real.sqrt_pos.2 two_pos),
    inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)⟩
  have hmem : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → VS 0 (t, w) ∈ VS.closedTube := fun t w hw =>
    mem_iUnion.2 ⟨0, (t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
  have hrn : ‖(r : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr01.1.le]
    exact hr01.2.le
  have hg0 : ∀ θ, wCoord (VS 0 (θ, (r : ℂ)) : S3) ≠ 0 := fun θ =>
    wCoord_ne_zero_of_mem_closedTube hδ hfar (hmem _ _ hrn)
  obtain ⟨N, hN⟩ := exists_winds (g := fun θ => wCoord (VS 0 (θ, (r : ℂ)) : S3))
    (hwc.comp ((VS.continuous 0).comp (continuous_id.prodMk continuous_const))) hg0
    (by
      have := VS.periodic 0 0 (r : ℂ)
      rw [zero_add] at this
      simp only [this])
  set H : P.complement → ℂ := fun x => wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) with hH
  have hH0 : ∀ x, H x ≠ 0 := fun x => by
    rw [hH, ← mem_complement_greatCircle, Knot.Link.mem_complement]
    intro i t e
    obtain rfl := Subsingleton.elim i 0
    exact (Knot.Link.mem_complement P _).1 x.2 1 t ((hP1 t).trans e)
  have hmer0 : Complex.pathLogChange H (TP.torusLoop 0 1 0) = 0 := by
    have hrm : ∀ ζ ∈ closedBall (0 : ℂ) 1, ‖(r : ℂ) * ζ‖ ≤ 1 := fun ζ hζ => by
      rw [norm_mul]
      exact mul_le_one₀ hrn (norm_nonneg _) (mem_closedBall_zero_iff.1 hζ)
    have := logChange_of_winds (winds_of_ne_zero
      (g := fun ζ => wCoord (VS 0 (0, (r : ℂ) * ζ) : S3))
      (hwc.comp ((VS.continuous 0).comp
        (continuous_const.prodMk (continuous_const.mul continuous_id)))).continuousOn
      fun ζ hζ => wCoord_ne_zero_of_mem_closedTube hδ hfar (hmem _ _ (hrm ζ hζ)))
    rw [Int.cast_zero, zero_mul] at this
    rw [← this]
    unfold Complex.pathLogChange
    congr 1
    funext s
    simp only [hH, hl0, Int.cast_zero, zero_mul, Int.cast_one, one_mul]
  have hmer1 : Complex.pathLogChange H (TP.torusLoop 1 1 0) = 2 * Real.pi * Complex.I := by
    set K : ℝ := δ * r / Real.sqrt (1 + (δ * r) ^ 2)
    have hK : (K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
      (div_ne_zero (mul_pos hδ hr01.1).ne' (Real.sqrt_pos.2 (by positivity)).ne')
    have := logChange_of_winds ((winds_of_ne_zero (g := fun _ => (K : ℂ)) continuousOn_const
      fun _ _ => hK).mul winds_rim)
    rw [zero_add, Int.cast_one, one_mul] at this
    rw [← this]
    unfold Complex.pathLogChange
    congr 1
    funext s
    obtain ⟨-, e⟩ := deepNear_tube (δ := δ) (mul_pos hδ hr01.1)
      (mul_le_of_le_one_right hδ.le hr01.2.le) 0 (2 * Real.pi * s)
    simp only [hH, hl1, Int.cast_zero, zero_mul, Int.cast_one, one_mul, e]
    rfl
  have key := pathLogChange_parallel (H := H) TP hTP (hwc.comp continuous_subtype_val) hH0
    ![0, 2 * Real.pi * Complex.I] (Fin.forall_fin_two.2 ⟨hmer0, hmer1⟩) 0
  have hpar : Complex.pathLogChange H (TP.torusLoop 0 0 1) = N * (2 * Real.pi * Complex.I) := by
    rw [← logChange_of_winds hN]
    unfold Complex.pathLogChange
    congr 1
    funext s
    simp only [hH, hl0, Int.cast_zero, zero_mul, Int.cast_one, one_mul]
    simp [rim]
  rw [hpar, Fin.sum_univ_two] at key
  simp [Knot.Link.linkingMatrix] at key
  obtain rfl : N = P.sphereLinkingNumber 0 1 := key
  exact hN

/-- **A function of the thick exterior which vanishes on the knot alone and turns once around it**
turns along the parallel of the great circle as often as the knot links the circle. -/
theorem winds_rim_eq_linking (hVS : VS.PreservesOrientation (Manifold.sphereOrientation 3))
    (hδ : 0 < δ) (hfar : ∀ x ∈ VS.closedTube, δ / Real.sqrt (1 + δ ^ 2) < ‖wCoord x‖)
    (hP0 : ∀ t, P 0 t = l 0 t) (hP1 : ∀ t, P 1 t = greatCircle 0 t) {h : Circle × ℂ → ℂ}
    (hc : Continuous h) (hne : ∀ p, (∀ t, l 0 t ≠ deepPoint δ p) → h p ≠ 0)
    (hturn : Winds
      (fun θ => h (deepNear δ (VS 0 (0, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * rim θ)))) 1) :
    Winds (fun a => h (1, rim a)) (P.sphereLinkingNumber 0 1) := by
  have hcoreMem : ∀ t, l 0 t ∈ VS.closedTube := fun t =>
    mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, by simp⟩, VS.core 0 t⟩
  have hoffRim : ∀ (c : Circle) (a : ℝ) (t : ℝ), l 0 t ≠ deepPoint δ (c, rim a) := fun c a t e => by
    have := hfar _ (hcoreMem t)
    rw [e, norm_wCoord_deepPoint_rim hδ] at this
    exact lt_irrefl _ this
  obtain ⟨TP, hTP, hl0, hl1⟩ := exists_linkTube hVS hδ hfar hP0 hP1
  have hwne : ∀ x : P.complement, wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := by
    intro x
    rw [← mem_complement_greatCircle, Knot.Link.mem_complement]
    intro i t e
    obtain rfl := Subsingleton.elim i 0
    exact (Knot.Link.mem_complement P _).1 x.2 1 t ((hP1 t).trans e)
  have hoff : ∀ x : P.complement, ∀ t, l 0 t ≠ deepPoint δ (deepNear δ (x : S3)) := by
    intro x t e
    rcases le_total (δ / Real.sqrt (1 + δ ^ 2)) ‖wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))‖
      with hx | hx
    · rw [deepPoint_deepNear hδ hx] at e
      exact (Knot.Link.mem_complement P _).1 x.2 0 t ((hP0 t).trans e)
    · have := hfar _ (hcoreMem t)
      rw [e, norm_wCoord_deepPoint_deepNear hδ hx] at this
      exact lt_irrefl _ this
  -- the turns along the meridian and the parallel of the great circle
  obtain ⟨m, hm⟩ := exists_winds (g := fun θ => h (Circle.exp θ, rim 0))
    (hc.comp (Circle.exp.continuous.prodMk continuous_const))
    (fun θ => hne _ (hoffRim _ 0)) (by simp)
  obtain ⟨N, hN⟩ := exists_winds (g := fun a => h (1, rim a))
    (hc.comp (continuous_const.prodMk continuous_rim)) (fun a => hne _ (hoffRim _ a))
    (by rw [rim_two_pi])
  set H : P.complement → ℂ := fun x => h (deepNear δ (x : S3)) *
      wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) ^ (-m) with hH
  have hwc : Continuous fun x : S3 => wCoord x :=
    contDiff_wCoord.continuous.comp continuous_subtype_val
  have hHc : Continuous H := (hc.comp ((continuousOn_deepNear δ).comp_continuous
    continuous_subtype_val hwne)).mul
      ((hwc.comp continuous_subtype_val).zpow₀ _ fun x => Or.inl (hwne x))
  have hH0 : ∀ x, H x ≠ 0 := fun x => mul_ne_zero (hne _ (hoff x)) (zpow_ne_zero _ (hwne x))
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr
  have hr01 : r ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.2 (Real.sqrt_pos.2 two_pos),
    inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)⟩
  -- around the knot
  have hmer0 : Complex.pathLogChange H (TP.torusLoop 0 1 0) = 2 * Real.pi * Complex.I := by
    have hVc : Continuous fun w : ℂ => VS 0 (0, w) :=
      (VS.continuous 0).comp (continuous_const.prodMk continuous_id)
    have hnz : ∀ ζ ∈ closedBall (0 : ℂ) 1, wCoord (VS 0 (0, (r : ℂ) * ζ) : S3) ≠ 0 := fun ζ hζ =>
      wCoord_ne_zero_of_mem_closedTube hδ hfar (mem_iUnion.2 ⟨0, (0, (r : ℂ) * ζ), ⟨mem_univ _, by
        rw [mem_closedBall_zero_iff] at hζ ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr01.1.le]
        exact mul_le_one₀ hr01.2.le (norm_nonneg _) hζ⟩, rfl⟩)
    have hz := winds_of_ne_zero (g := fun ζ => wCoord (VS 0 (0, (r : ℂ) * ζ) : S3) ^ (-m))
      (((hwc.comp (hVc.comp (continuous_const.mul continuous_id))).continuousOn).zpow₀ _
        fun ζ hζ => Or.inl (hnz _ hζ)) fun ζ hζ => zpow_ne_zero _ (hnz _ hζ)
    have := logChange_of_winds (hturn.mul hz)
    rw [add_zero, Int.cast_one, one_mul] at this
    rw [← this]
    unfold Complex.pathLogChange
    congr 1
    funext s
    simp only [hH, hl0, Int.cast_zero, zero_mul, Int.cast_one, one_mul]
  -- around and along the great circle
  set K₀ : ℝ := δ * r / Real.sqrt (1 + (δ * r) ^ 2)
  have hK : (K₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (div_ne_zero (mul_pos hδ hr01.1).ne' (Real.sqrt_pos.2 (by positivity)).ne')
  have hnearT := fun a b => deepNear_tube (δ := δ) (mul_pos hδ hr01.1)
    (mul_le_of_le_one_right hδ.le hr01.2.le) a b
  have hmer1 : Complex.pathLogChange H (TP.torusLoop 1 1 0) = 0 := by
    have hz : Winds (fun θ => ((K₀ : ℂ) * rim θ) ^ (-m)) (-m) :=
      ⟨fun θ => ((-m : ℤ) : ℂ) * (Complex.log K₀ + θ * Complex.I), by fun_prop, fun θ => by
        rw [Complex.exp_int_mul, Complex.exp_add, Complex.exp_log hK]
        rfl, by push_cast; ring⟩
    have := logChange_of_winds (hm.mul hz)
    rw [add_neg_cancel, Int.cast_zero, zero_mul] at this
    rw [← this]
    unfold Complex.pathLogChange
    congr 1
    funext s
    obtain ⟨e1, e2⟩ := hnearT 0 (2 * Real.pi * s)
    simp only [hH, hl1, Int.cast_zero, zero_mul, Int.cast_one, one_mul, e1, e2]
    rfl
  have hpar : Complex.pathLogChange H (TP.torusLoop 1 0 1) = N * (2 * Real.pi * Complex.I) := by
    have := logChange_of_winds (hN.mul (winds_of_ne_zero (g := fun _ => (K₀ : ℂ) ^ (-m))
      continuousOn_const fun _ _ => zpow_ne_zero _ hK))
    rw [add_zero] at this
    rw [← this]
    unfold Complex.pathLogChange
    congr 1
    funext s
    obtain ⟨e1, e2⟩ := hnearT (2 * Real.pi * s) 0
    simp only [hH, hl1, Int.cast_zero, zero_mul, Int.cast_one, one_mul, e1, e2]
    simp [rim, K₀]
  have key := pathLogChange_parallel TP hTP hHc hH0 ![2 * Real.pi * Complex.I, 0]
    (Fin.forall_fin_two.2 ⟨hmer0, hmer1⟩) 1
  rw [hpar, Fin.sum_univ_two] at key
  simp [Knot.Link.linkingMatrix] at key
  rw [Knot.Link.sphereLinkingNumber_symm P 1 0] at key
  obtain rfl : N = P.sphereLinkingNumber 0 1 := key
  exact hN

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : S3 → M}
  {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K} {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- **A twist changes the degree by the linking number.** -/
theorem degree_sub_eq_linking
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (hT' : IsNewTube φ T') (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v)
    (hVS : VS.PreservesOrientation (Manifold.sphereOrientation 3)) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hfar : ∀ x ∈ VS.closedTube, δ / Real.sqrt (1 + δ ^ 2) < ‖wCoord x‖)
    (htw : IsTwistOn (greatCircle.complement : Set S3) VS (pullBack φ u) (pullBack φ v))
    (hcore : ∀ w : ℂ, ‖w‖ ≤ δ → v (T' 0 (0, w)) = u (T' 0 (0, w)))
    (hP0 : ∀ t, P 0 t = l 0 t) (hP1 : ∀ t, P 1 t = greatCircle 0 t) {d d' : ℤ}
    (hd : HasSphereDegree φ T' 1 u d) (hd' : HasSphereDegree φ T' 1 v d') :
    d' - d = P.sphereLinkingNumber 0 1 := by
  -- the spinors on the thick exterior
  set fu : Circle × ℂ → ℝ × ℂ := fun p => fieldCoord (deepPoint δ p) (pullBack φ u (deepPoint δ p))
  set fv : Circle × ℂ → ℝ × ℂ := fun p => fieldCoord (deepPoint δ p) (pullBack φ v (deepPoint δ p))
  have hγ : Continuous (deepPoint δ) :=
    (continuous_deepPoint.comp (continuous_const.prodMk continuous_id)).congr fun p => rfl
  have hγm : ∀ p, deepPoint δ p ∈ greatCircle.complement := deepPoint_mem_complement hδ.1.ne'
  have hcf : ∀ {G : ∀ x : M, TangentSpace (𝓡 3) x}, IsRelativeVectorField (𝓡 3) G →
      Continuous (fun p => fieldCoord (deepPoint δ p) (pullBack φ G (deepPoint δ p))) ∧
      ∀ p, fieldCoord (deepPoint δ p) (pullBack φ G (deepPoint δ p)) ≠ 0 := fun {G} hG => by
    refine ⟨continuousOn_univ.1 ?_, fun p h => hG.2.1 _
      ((pullBack_eq_zero_iff (bijective_mfderiv hφ (hγm p))).1 (fieldCoord_eq_zero_iff.1 h))⟩
    have h1 : ContinuousOn (fun p => φ (deepPoint δ p)) univ :=
      hφ.continuousOn.comp hγ.continuousOn fun p _ => hγm p
    exact continuousOn_fieldCoord_pullBack hφ (F := fun _ => G) hγ.continuousOn
      (fun p _ => hγm p) (hG.1.comp_continuousOn h1)
  obtain ⟨So, hSo, hSox⟩ := exists_exterior_spinor fu (hcf hu).1 (hcf hu).2
    fun c ζ => by simp only [fu]; rw [deepPoint_retract]
  obtain ⟨St, hSt, hStx⟩ := exists_exterior_spinor fv (hcf hv).1 (hcf hv).2
    fun c ζ => by simp only [fv]; rw [deepPoint_retract]
  set hS : Circle × ℂ → ℂ := fun p => pairing (So p) (St p) with hhS
  have hhSc : Continuous hS := ((Complex.continuous_conj.comp hSo.fst).mul hSt.fst).add
    ((Complex.continuous_conj.comp hSo.snd).mul hSt.snd)
  -- the pairing vanishes on the knot alone
  have hne : ∀ p : Circle × ℂ, (∀ t, l 0 t ≠ deepPoint δ p) → hS p ≠ 0 := by
    intro p hp
    obtain ⟨hso, hso0⟩ := hSox p
    obtain ⟨hst, hst0⟩ := hStx p
    simp only [fu] at hso
    simp only [fv] at hst
    by_cases hmem : deepPoint δ p ∈ VS.closedTube
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hx⟩ := mem_iUnion.1 hmem
      obtain rfl := Subsingleton.elim i 0
      rw [mem_closedBall_zero_iff] at hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hp t ((VS.core 0 t).symm.trans hx)
      obtain ⟨e1, e2⟩ := htw.2.1 t w hw
      rw [← hx, e1, tubeCoord_eq] at hso
      rw [← hx, e2, tubeCoord_eq] at hst
      exact pairing_twist_ne_zero VS hw hw0 hso hso0 hst hst0
    · rw [htw.2.2 _ (hγm p) hmem] at hst
      have hfac := exists_factor ((hcf hu).2 p) hso hso0 hst
      set c := (conj (So p).1 * (St p).1 + conj (So p).2 * (St p).2) /
        ((So p).1 * conj (So p).1 + (So p).2 * conj (So p).2)
      have hc : c ≠ 0 := fun e => hst0 (by rw [hfac, e]; simp)
      have hval : hS p = c * pairing (So p) (So p) := by
        simp only [hhS]
        rw [hfac]
        unfold pairing
        ring
      rw [hval]
      exact mul_ne_zero hc (pairing_self_ne_zero hso0)
  -- and turns once around it
  have hturn : Winds
      (fun θ => hS (deepNear δ (VS 0 (0, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * rim θ)))) 1 := by
    have hmem : ∀ w ∈ closedBall (0 : ℂ) 1, VS 0 (0, w) ∈ VS.closedTube := fun w hw =>
      mem_iUnion.2 ⟨0, (0, w), ⟨mem_univ _, hw⟩, rfl⟩
    have hnz : ∀ w ∈ closedBall (0 : ℂ) 1, wCoord (VS 0 (0, w) : S3) ≠ 0 := fun w hw =>
      wCoord_ne_zero_of_mem_closedTube hδ.1 hfar (hmem w hw)
    have hnear : ∀ w ∈ closedBall (0 : ℂ) 1,
        deepPoint δ (deepNear δ (VS 0 (0, w))) = VS 0 (0, w) := fun w hw =>
      deepPoint_deepNear hδ.1 (hfar _ (hmem w hw)).le
    have hVc : Continuous fun w : ℂ => VS 0 (0, w) :=
      (VS.continuous 0).comp (continuous_const.prodMk continuous_id)
    have hco : ContinuousOn (fun w => deepNear δ (VS 0 (0, w))) (closedBall 0 1) :=
      (continuousOn_deepNear δ).comp hVc.continuousOn hnz
    have hU : MapsTo (fun w => VS 0 (0, w)) (closedBall (0 : ℂ) 1)
        (greatCircle.complement : Set S3) := fun w hw =>
      (mem_complement_greatCircle _).2 (hnz w hw)
    exact winds_pairing_twist VS hVS (hSo.comp_continuousOn hco) (hSt.comp_continuousOn hco)
      (continuousOn_fieldCoord_pullBack hφ (F := fun _ => v) hVc.continuousOn hU
        (hv.1.comp_continuousOn (hφ.continuousOn.comp hVc.continuousOn hU)))
      (fun w hw => by rw [(htw.2.1 0 w (mem_closedBall_zero_iff.1 hw)).2, tubeCoord_eq]; rfl)
      (fun w hw => by
        have h := hSox (deepNear δ (VS 0 (0, w)))
        simp only [fu] at h
        rw [hnear w hw, (htw.2.1 0 w (mem_closedBall_zero_iff.1 hw)).1, tubeCoord_eq] at h
        exact h)
      (fun w hw => by
        have h := hStx (deepNear δ (VS 0 (0, w)))
        simp only [fv] at h
        rw [hnear w hw] at h
        exact h)
      ⟨inv_pos.2 (Real.sqrt_pos.2 two_pos),
        inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)⟩
  -- lifts on the two halves of the sphere split at the radius `δ`
  have hcb : ContinuousOn (fun ζ : ℂ => ((1 : Circle), conj ζ)) (closedBall 0 1) :=
    (continuous_const.prodMk Complex.continuous_conj).continuousOn
  have hout : ∀ {S : Circle × ℂ → ℂ × ℂ} {G : ∀ x : M, TangentSpace (𝓡 3) x},
      (∀ p, IsSpinor (fieldCoord (deepPoint δ p) (pullBack φ G (deepPoint δ p))) (S p) ∧
        S p ≠ 0) →
      ∀ ζ ∈ closedBall (0 : ℂ) 1,
        IsSpinor (deepOuter φ G δ ζ) (S (1, conj ζ)) ∧ S (1, conj ζ) ≠ 0 :=
    fun h ζ _ => ⟨(h _).1.smul (by positivity), (h _).2⟩
  obtain ⟨a₂, ha₂, ha₂x⟩ := exists_spinor (fun p : ℝ × ℂ => deepInner T' u δ p.2)
    (continuousOn_deepInner (r := fun _ => δ) hu continuousOn_const fun _ _ => hδ.1)
    fun p hp => deepFrame_ne_zero hδ (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.1.le]
      exact mul_le_of_le_one_right hδ.1.le (mem_closedBall_zero_iff.1 hp.2))
      fun h => hu.2.1 _ ((T'.coords_eq_zero_iff 0).1 h)
  have hmemD : ∀ ζ ∈ closedBall (0 : ℂ) 1, ((0 : ℝ), ζ) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
    fun ζ hζ => ⟨⟨le_rfl, zero_le_one⟩, hζ⟩
  set a' : ℂ → ℂ × ℂ := fun ζ => a₂ (0, ζ) with ha'
  have ha'c : ContinuousOn a' (closedBall 0 1) :=
    ha₂.comp (Continuous.continuousOn (by fun_prop)) hmemD
  have ha'u : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (deepInner T' u δ ζ) (a' ζ) ∧ a' ζ ≠ 0 :=
    fun ζ hζ => ha₂x (0, ζ) (hmemD ζ hζ)
  have ha'v : ∀ ζ ∈ closedBall (0 : ℂ) 1, IsSpinor (deepInner T' v δ ζ) (a' ζ) ∧ a' ζ ≠ 0 :=
    fun ζ hζ => by
      have hn : ‖(δ : ℂ) * ζ‖ ≤ δ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.1.le]
        exact mul_le_of_le_one_right hδ.1.le (mem_closedBall_zero_iff.1 hζ)
      have e : deepInner T' v δ ζ = deepInner T' u δ ζ := by
        simp only [deepInner, Knot.Tube.coords, hcore _ hn]
      rw [e]
      exact ha'u ζ hζ
  obtain ⟨ℓu, hℓu, heu, hnu⟩ := winds_deep hφ hT' hu hd hδ (hSo.comp_continuousOn hcb) ha'c
    (hout (G := u) hSox) ha'u
  obtain ⟨ℓv, hℓv, hev, hnv⟩ := winds_deep hφ hT' hv hd' hδ (hSt.comp_continuousOn hcb) ha'c
    (hout (G := v) hStx) ha'v
  have ha'r : Continuous fun θ => a' (rim θ) := ha'c.comp_continuous continuous_rim rim_mem
  have hsum : ∀ θ, 0 < Complex.normSq (a' (rim θ)).1 + Complex.normSq (a' (rim θ)).2 :=
    fun θ => lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      fun e => sum_conj_ne_zero (ha'u _ (rim_mem θ)).2 (by
        rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ← e, Complex.ofReal_zero])
  obtain ⟨ℓN, hℓN, heN, hnN⟩ := winds_of_pos
    (g := fun θ => Complex.normSq (a' (rim θ)).1 + Complex.normSq (a' (rim θ)).2)
    ((Complex.continuous_normSq.comp ha'r.fst).add (Complex.continuous_normSq.comp ha'r.snd))
    hsum (by rw [rim_two_pi])
  have hw : Winds (fun θ => hS (1, conj (rim θ))) (d - d') := by
    refine ⟨fun θ => ℓN θ - conj (ℓu θ) - ℓv θ,
      (hℓN.sub (Complex.continuous_conj.comp hℓu)).sub hℓv, fun θ => ?_, ?_⟩
    · have hm := rim_mem θ
      have hrimu : deepInner T' u δ (rim θ) = deepOuter φ u δ (rim θ) :=
        (deepReading_rim hφ hT' hδ.1 θ).symm
      have hrimv : deepInner T' v δ (rim θ) = deepOuter φ v δ (rim θ) :=
        (deepReading_rim hφ hT' hδ.1 θ).symm
      have hou : deepOuter φ u δ (rim θ) ≠ 0 :=
        smul_ne_zero (by positivity) ((hcf hu).2 _)
      have hov : deepOuter φ v δ (rim θ) ≠ 0 :=
        smul_ne_zero (by positivity) ((hcf hv).2 _)
      have e1 := eq_spinorFactor hou (hout (G := u) hSox _ hm).1 (hout (G := u) hSox _ hm).2
        (hrimu ▸ (ha'u _ hm).1)
      have e2 := eq_spinorFactor hov (hout (G := v) hStx _ hm).1 (hout (G := v) hStx _ hm).2
        (hrimv ▸ (ha'v _ hm).1)
      have hμu := heu θ
      have hμv := hev θ
      simp only [Function.comp_apply] at hμu hμv
      set μu := spinorFactor (So (1, conj (rim θ))) (a' (rim θ))
      set μv := spinorFactor (St (1, conj (rim θ))) (a' (rim θ))
      rw [Complex.exp_sub, Complex.exp_sub, heN, Complex.exp_conj, hμu, hμv, div_div,
        div_eq_iff (mul_ne_zero (by rw [← hμu]; simp)
          (by rw [← hμv]; exact Complex.exp_ne_zero _))]
      dsimp only
      rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
      conv_lhs => arg 1; arg 1; rw [e2]
      conv_lhs => arg 1; arg 2; rw [e1]
      conv_lhs => arg 2; arg 1; rw [e2]
      conv_lhs => arg 2; arg 2; rw [e1]
      simp only [hhS, pairing, map_mul]
      ring
    · simp only
      rw [show ℓN (2 * Real.pi) - conj (ℓu (2 * Real.pi)) - ℓv (2 * Real.pi) -
          (ℓN 0 - conj (ℓu 0) - ℓv 0) = (ℓN (2 * Real.pi) - ℓN 0) -
            conj (ℓu (2 * Real.pi) - ℓu 0) - (ℓv (2 * Real.pi) - ℓv 0) by rw [map_sub]; ring,
        hnN, hnu, hnv]
      simp only [map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, map_intCast]
      push_cast
      ring
  have hper : ∀ θ, hS (1, conj (rim (θ + 2 * Real.pi))) = hS (1, conj (rim θ)) := fun θ => by
    rw [show rim (θ + 2 * Real.pi) = rim θ by simp [rim, add_mul, Complex.exp_add]]
  have hw' : Winds (fun a => hS (1, rim a)) (d' - d) := by
    have h := winds_comp_neg hw hper
    have e : ∀ a, conj (rim (-a)) = rim a := fun a => by
      rw [rim, rim, ← Complex.exp_conj]
      simp
    simpa only [e, neg_sub] using h
  exact hw'.unique (winds_rim_eq_linking hVS hδ.1 hfar hP0 hP1 hhSc hne hturn)

end FurtherTheory.ChargeChern
