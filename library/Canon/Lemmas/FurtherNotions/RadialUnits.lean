/-
Radial cylinders as units for cobordisms of the ball that are radial near an end.
-/
import Canon.FoamCategories.Ball.Standard
import Canon.Lemmas.FloerLinks.BallCoordinates.NestedBalls
import Canon.Lemmas.FoamCategories.Ball.RadialCobordism
import Canon.Lemmas.KhovanovStudies.Ball.MovedBall
import Canon.Lemmas.FurtherNotions.CollaredSurfaceGerm

/-!
# Radial cylinders as units

If the surface of a cobordism of linked balls is radial near the outer sphere, then the cobordism
followed by the radial cylinder has an equivalent one as composite: a radial isotopy of the ball,
fixed near the sphere, squeezes the cobordism into the half ball and stretches its radial end to
the cylinder.  The same holds at the inner sphere.  So the cylinders are units, up to equivalence,
for all link cobordisms of `ℝ³` placed in the shell, which are products near both ends.

## Main results

* `FurtherNotions.RadialUnits.exists_radialIsotopy`: radial isotopies of the ball.
* `FurtherNotions.RadialUnits.exists_isComposite_radial`: the cylinder as a right unit.
* `FurtherNotions.RadialUnits.exists_isComposite_of_radial`: the cylinder as a left unit.
* `FurtherNotions.RadialUnits.exists_isComposite_of_isStandard`: units for link cobordisms of `ℝ³`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open CategoryTheory Set Function Metric Module Manifold FoamCat FoamCat.UnitBall
open AdditionalLemmas.LinkedBalls

noncomputable section

namespace FurtherNotions.RadialUnits

/-- The space `ℝ⁴`. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

variable {κ : ℝ → ℝ}

/-- The differential of a radial scaling. -/
theorem hasFDerivAt_radialScale (hκ : ContDiff ℝ ∞ κ) (x : E₄) :
    ∃ A : E₄ →L[ℝ] E₄, HasFDerivAt (radialScale κ) A x ∧
      ∀ v, A v = κ (‖x‖ ^ 2) • v + (2 * deriv κ (‖x‖ ^ 2) * ⟪x, v⟫) • x := by
  have h := ((((hκ.differentiable (by simp)) (‖x‖ ^ 2)).hasDerivAt.comp_hasFDerivAt x
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt)).smul (hasFDerivAt_id x)
  refine ⟨_, h, fun v => ?_⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, Function.comp_apply, id, nsmul_eq_mul,
    smul_eq_mul, Nat.cast_ofNat]
  congr 2
  ring

/-- The radius after a radial scaling. -/
theorem norm_radialScale (hpos : ∀ u, 0 < κ u) (x : E₄) :
    ‖radialScale κ x‖ = κ (‖x‖ ^ 2) * ‖x‖ := by
  rw [radialScale, norm_smul, Real.norm_of_nonneg (hpos _).le]

/-- It grows with the radius. -/
theorem strictMonoOn_radius (hpos : ∀ u, 0 < κ u) (hm : Monotone κ) :
    StrictMonoOn (fun r => κ (r ^ 2) * r) (Ici 0) := fun _ hr _ _ h =>
  mul_lt_mul' (hm (pow_le_pow_left₀ hr h.le 2)) h hr (hpos _)

/-- A radial scaling is a diffeomorphism of the space. -/
theorem exists_diffeomorph_radialScale (hκ : ContDiff ℝ ∞ κ) (hpos : ∀ u, 0 < κ u)
    (hm : Monotone κ) {b : ℝ} (hb : ∀ u, b ≤ u → κ u = 1) :
    ∃ T : E₄ ≃ₘ⟮𝓡 4, 𝓡 4⟯ E₄, ∀ x, T x = radialScale κ x := by
  have hs : ContDiff ℝ ∞ (radialScale κ) := (hκ.comp (contDiff_norm_sq ℝ)).smul contDiff_id
  have hd : ∀ x, Bijective (fderiv ℝ (radialScale κ) x) := fun x => by
    obtain ⟨A, hA, hAv⟩ := hasFDerivAt_radialScale hκ x
    rw [hA.fderiv]
    have hi : Function.Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
      have h := congrArg (fun w => ⟪w, v⟫) ((hAv v).symm.trans hv)
      simp only [inner_add_left, real_inner_smul_left, inner_zero_left,
        real_inner_self_eq_norm_sq] at h
      have h1 : 0 ≤ 2 * deriv κ (‖x‖ ^ 2) * ⟪x, v⟫ * ⟪x, v⟫ := by
        have := hm.deriv_nonneg (x := ‖x‖ ^ 2)
        rw [mul_assoc]
        exact mul_nonneg (by linarith) (mul_self_nonneg _)
      have h2 : κ (‖x‖ ^ 2) * ‖v‖ ^ 2 = 0 :=
        le_antisymm (by linarith) (mul_nonneg (hpos _).le (sq_nonneg _))
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        ((mul_eq_zero.1 h2).resolve_left (hpos _).ne'))
    exact ⟨hi, LinearMap.surjective_of_injective (f := A.toLinearMap) hi⟩
  have hmono := strictMonoOn_radius hpos hm
  have hinj : Function.Injective (radialScale κ) := fun x y h => by
    have hn : ‖x‖ = ‖y‖ := hmono.injOn (norm_nonneg x) (norm_nonneg y) (by
      simpa only [norm_radialScale hpos] using congrArg norm h)
    simp only [radialScale, hn] at h
    exact smul_right_injective _ (hpos _).ne' h
  have hsurj : Surjective (radialScale κ) := fun y => by
    have hc : Continuous fun r : ℝ => κ (r ^ 2) * r :=
      (hκ.continuous.comp (continuous_pow 2)).mul continuous_id
    obtain ⟨r, hr, hre⟩ := intermediate_value_Icc
      (show (0 : ℝ) ≤ ‖y‖ + |b| + 1 by positivity) hc.continuousOn
      (show ‖y‖ ∈ Icc (κ (0 ^ 2) * 0) _ from ⟨by simp, by
        rw [hb _ (by nlinarith [norm_nonneg y, abs_nonneg b, le_abs_self b])]
        linarith [abs_nonneg b]⟩)
    have hκr := hpos (r ^ 2)
    refine ⟨(κ (r ^ 2))⁻¹ • y, ?_⟩
    have hn : ‖(κ (r ^ 2))⁻¹ • y‖ = r := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hκr.le, ← hre]
      field_simp
    rw [radialScale, hn, smul_smul, mul_inv_cancel₀ hκr.ne', one_smul]
  exact ⟨(FloerLinks.Ball.isLocalDiffeomorph_of_bijective_fderiv hs hd).diffeomorphOfBijective
    ⟨hinj, hsurj⟩, fun x => rfl⟩

/-- **A radial isotopy.**  The scalings between the identity and the scaling by `κ` are an isotopy
of the ball, fixed near the sphere. -/
theorem exists_radialIsotopy (hκ : ContDiff ℝ ∞ κ) (hpos : ∀ u, 0 < κ u) (hm : Monotone κ)
    {b : ℝ} (hb1 : b < 1) (hb : ∀ u, b ≤ u → κ u = 1) :
    ∃ ψ : ℝ → Pt ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Pt, IsIsotopyFixing {x : Pt | b < ‖val x‖ ^ 2} ψ ∧
      ∀ x, val (ψ 1 x) = radialScale κ (val x) := by
  let k : ℝ → ℝ → ℝ := fun τ u => 1 + Real.smoothTransition τ * (κ u - 1)
  have hks : ContDiff ℝ ∞ (uncurry k) := contDiff_const.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hκ.comp contDiff_snd).sub contDiff_const))
  have hk : ∀ τ, ContDiff ℝ ∞ (k τ) := fun τ => hks.comp (contDiff_const.prodMk contDiff_id)
  have hkb : ∀ τ u, b ≤ u → k τ u = 1 := fun τ u hu => by simp [k, hb u hu]
  have hkp : ∀ τ u, 0 < k τ u := fun τ u => by
    have h0 := Real.smoothTransition.nonneg τ
    have h1 := Real.smoothTransition.le_one τ
    have h2 := hpos u
    rcases h1.lt_or_eq with h | h
    · show 0 < 1 + Real.smoothTransition τ * (κ u - 1)
      nlinarith [mul_nonneg h0 h2.le]
    · show 0 < 1 + Real.smoothTransition τ * (κ u - 1)
      rw [h]
      linarith
  have hkm : ∀ τ, Monotone (k τ) := fun τ u v h => by
    show 1 + Real.smoothTransition τ * (κ u - 1) ≤ 1 + Real.smoothTransition τ * (κ v - 1)
    nlinarith [mul_le_mul_of_nonneg_left (hm h) (Real.smoothTransition.nonneg τ)]
  have hball : ∀ τ (x : E₄), ‖radialScale (k τ) x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun τ x => by
    have h := (strictMonoOn_radius (hkp τ) (hkm τ)).le_iff_le (norm_nonneg x)
      (mem_Ici.2 zero_le_one)
    simp only [one_pow, mul_one, hkb τ 1 hb1.le] at h
    rw [norm_radialScale (hkp τ)]
    exact h
  choose T hT using fun τ => exists_diffeomorph_radialScale (hk τ) (hkp τ) (hkm τ) (hkb τ)
  choose ψ hψ using fun τ => FloerLinks.Ball.exists_diffeomorph_pt (T τ)
    fun x => by rw [hT]; exact hball τ x
  have hval : ∀ τ (x : Pt), val (ψ τ x) = radialScale (k τ) (val x) := fun τ x =>
    (hψ τ x).trans (hT τ _)
  refine ⟨ψ, ⟨?_, fun x => val_injective ?_, fun τ x hx => val_injective ?_⟩, fun x => ?_⟩
  · have e : (fun q : ℝ × Pt => ψ q.1 q.2) = fun q : ℝ × Pt =>
        retract ((fun p : ℝ × E₄ => k p.1 (‖p.2‖ ^ 2) • p.2) (q.1, val q.2)) := funext fun q =>
      val_injective ((hval q.1 q.2).trans
        (coe_retract ((hball q.1 (val q.2)).2 (norm_val_le q.2))).symm)
    rw [e]
    refine BareShell.contMDiff_retract_param (F := fun p : ℝ × E₄ => k p.1 (‖p.2‖ ^ 2) • p.2)
      ((hks.comp (contDiff_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd))).smul
        contDiff_snd) fun q => (hball q.1 (val q.2)).2 (norm_val_le q.2)
  · rw [hval]
    simp [radialScale, k]
  · rw [hval, radialScale, hkb τ _ (le_of_lt hx), one_smul]
  · rw [hval]
    simp [radialScale, k]

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W]

/-- The points of an oriented surface are those at which it has a positive basis. -/
theorem carrier_eq_image_frames (S : OrientedSurface I W) :
    S.carrier = (fun p => p.1.proj) '' S.frames := by
  obtain ⟨T, _, _, _, _, _, oT, ι, -, -, -, hc, -, hF⟩ := S.exists_parametrization'
  rw [hc, hF]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    let e : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    exact ⟨_, ⟨s, e.adjustToOrientation _, Basis.orientation_adjustToOrientation _ _, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨s, b, -, rfl⟩, rfl⟩
    exact mem_range_self s

end Surface

/-- An isotopy fixed near the outer sphere carries a cobordism to one with the moved inner ball, the
moved oriented surface and the moved framing. -/
theorem exists_moved {X Y : BallLink} {framed : Bool} (f : BallCobordism X Y framed)
    {U : Set Y.space} {ψ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space} (hU : IsOpen U)
    (hbU : (𝓡∂ 4).boundary Y.space ⊆ U) (hψ : IsIsotopyFixing U ψ) :
    ∃ g : BallCobordism X Y framed, (∀ x, g.embedding x = ψ 1 (f.embedding x)) ∧
      g.surface.frames = Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) '' f.surface.frames ∧ IsCarriedTo f g :=
  ⟨_, fun _ => rfl, rfl, KhovanovStudies.Ball.isCarriedTo_moved f hU hbU hψ⟩

section Frames

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- A radial scaling carries the positive bases over the link at some radii to those at the scaled
radii. -/
theorem image_radialFrames_scale (hκ : ContDiff ℝ ∞ κ) (hpos : ∀ u, 0 < κ u) (hm : Monotone κ)
    {T : Pt → Pt} (hTs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ T)
    (hT : ∀ x, val (T x) = radialScale κ (val x)) {I J : Set ℝ} (hI : I ⊆ Icc 0 1)
    (hJ : (fun ρ => κ (ρ ^ 2) * ρ) '' I = J) :
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) '' radialFrames K I =
      radialFrames K J := by
  have hn : ∀ {i t} {y : Pt} {ρ : ℝ}, val y = ρ • sphereCurve K i t → ‖val y‖ ^ 2 = ρ ^ 2 :=
    fun hy => by rw [hy, norm_smul, norm_sphereCurve, mul_one, Real.norm_eq_abs, sq_abs]
  refine image_radialFrames K (α := fun ρ => κ (ρ ^ 2) + 2 * deriv κ (ρ ^ 2) * ρ ^ 2)
    (β := fun ρ => κ (ρ ^ 2)) (fun i t y ρ _ hy => ?_)
    (fun ρ hρ => abs_le.2 ⟨by linarith [(hI hρ).1], (hI hρ).2⟩) hJ
    (fun ρ _ => ⟨?_, hpos _⟩) fun i t y ρ hρ hy u a b hu => ?_
  · rw [hT, radialScale, hn hy, hy, smul_smul]
  · have h := hm.deriv_nonneg (x := ρ ^ 2)
    have h' := mul_nonneg (mul_nonneg zero_le_two h) (sq_nonneg ρ)
    linarith [hpos (ρ ^ 2)]
  · obtain ⟨A, hA, hAv⟩ := hasFDerivAt_radialScale hκ (val y)
    have e1 : ⟪val y, a • sphereCurve K i t + b • deriv (sphereCurve K i) t⟫ = ρ * a := by
      rw [hy, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, inner_sphereCurve_deriv, real_inner_self_eq_norm_sq,
        norm_sphereCurve]
      ring
    rw [dVal_mfderiv_of_eq hTs hT hA u, hu, hAv, e1, hn hy, hy]
    module

/-- The positive bases over the link at given radii, at base points of given norms. -/
theorem radialFrames_inter {I J : Set ℝ} (hI : I ⊆ Icc 0 1) :
    radialFrames K I ∩ {p | ‖val p.1.proj‖ ∈ J} = radialFrames K (I ∩ J) := by
  have hn : ∀ {i t} {y : Pt} {ρ : ℝ}, ρ ∈ I → val y = ρ • sphereCurve K i t → ‖val y‖ = ρ :=
    fun hρ hy => by
      rw [hy, norm_smul, norm_sphereCurve, mul_one, Real.norm_of_nonneg (hI hρ).1]
  ext p
  constructor
  · rintro ⟨⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, hρ, hy, hu, hv, hd, rfl⟩, hJ⟩
    refine ⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, ⟨hρ, ?_⟩, hy, hu, hv, hd, rfl⟩
    rw [← hn hρ hy]
    exact hJ
  · rintro ⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, ⟨hρ, hJ⟩, hy, hu, hv, hd, rfl⟩
    refine ⟨⟨i, t, ρ, y, u, v, a₀, a₁, b₀, b₁, hρ, hy, hu, hv, hd, rfl⟩, ?_⟩
    rw [← hn hρ hy] at hJ
    exact hJ

end Frames

/-- A profile that halves the radius up to one radius and keeps it from a larger one on. -/
theorem exists_halvingProfile {A B : ℝ} (h : A < B) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ u, 0 < κ u) ∧ Monotone κ ∧ (∀ u ≤ A, κ u = 1 / 2) ∧
      ∀ u, B ≤ u → κ u = 1 := by
  have hAB : 0 < B - A := sub_pos.2 h
  refine ⟨fun u => 1 / 2 + 1 / 2 * Real.smoothTransition ((u - A) / (B - A)),
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))), fun u => ?_, fun u v huv => ?_,
    fun u hu => ?_, fun u hu => ?_⟩
  · have := Real.smoothTransition.nonneg ((u - A) / (B - A))
    positivity
  · have := Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right huv A) hAB.le)
    show 1 / 2 + 1 / 2 * _ ≤ 1 / 2 + 1 / 2 * _
    linarith
  · show 1 / 2 + 1 / 2 * _ = _
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hAB.le)]
    norm_num
  · show 1 / 2 + 1 / 2 * _ = _
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hAB).2 (by linarith))]
    norm_num

/-- The radii in an interval after a radial scaling. -/
theorem image_radius (hκ : Continuous κ) (hpos : ∀ u, 0 < κ u) (hm : Monotone κ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    (fun ρ => κ (ρ ^ 2) * ρ) '' Ioc a b = Ioc (κ (a ^ 2) * a) (κ (b ^ 2) * b) ∧
      (fun ρ => κ (ρ ^ 2) * ρ) '' Ico a b = Ico (κ (a ^ 2) * a) (κ (b ^ 2) * b) := by
  have hmono := strictMonoOn_radius hpos hm
  have hc : Continuous fun ρ : ℝ => κ (ρ ^ 2) * ρ :=
    (hκ.comp (continuous_pow 2)).mul continuous_id
  have hb : 0 ≤ b := ha.trans hab
  constructor
  · refine Subset.antisymm ?_ (intermediate_value_Ioc hab hc.continuousOn)
    rintro _ ⟨ρ, hρ, rfl⟩
    have h0 : 0 ≤ ρ := ha.trans hρ.1.le
    exact ⟨hmono ha h0 hρ.1, hmono.monotoneOn h0 hb hρ.2⟩
  · refine Subset.antisymm ?_ (intermediate_value_Ico hab hc.continuousOn)
    rintro _ ⟨ρ, hρ, rfl⟩
    have h0 : 0 ≤ ρ := ha.trans hρ.1
    exact ⟨hmono.monotoneOn ha h0 hρ.1, hmono h0 hb hρ.2⟩

/-- Maps that agree near the base points of a set of pairs carry them to the same pairs. -/
theorem image_tangentMap_congr {T T' : Pt → Pt}
    {F : Set (TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt)} {O : Set Pt} (hO : IsOpen O)
    (hF : ∀ p ∈ F, p.1.proj ∈ O ∧ p.2.proj ∈ O) (h : EqOn T T' O) :
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) (tangentMap (𝓡∂ 4) (𝓡∂ 4) T) '' F =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) T') (tangentMap (𝓡∂ 4) (𝓡∂ 4) T') '' F := by
  have key : ∀ v : TangentBundle (𝓡∂ 4) Pt, v.proj ∈ O →
      tangentMap (𝓡∂ 4) (𝓡∂ 4) T v = tangentMap (𝓡∂ 4) (𝓡∂ 4) T' v := fun v hv => by
    have e : T =ᶠ[𝓝 v.proj] T' := Filter.eventually_of_mem (hO.mem_nhds hv) h
    refine Bundle.TotalSpace.ext e.self_of_nhds (heq_of_eq ?_)
    exact DFunLike.congr_fun e.mfderiv_eq v.2
  exact image_congr fun p hp => Prod.ext (key _ (hF p hp).1) (key _ (hF p hp).2)

section Units

open FloerLinks.LinkedBall

variable {n : ℕ} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- Halving carries the positive bases over the link at some radii to those at half the radii. -/
theorem image_half_radialFrames {I : Set ℝ} (hI : I ⊆ Icc 0 1) :
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) ''
      radialFrames K I = radialFrames K ((fun ρ => 1 / 2 * ρ) '' I) :=
  image_radialFrames_scale K (κ := fun _ => 1 / 2) contDiff_const (fun _ => by norm_num)
    monotone_const contMDiff_half (fun x => coe_half x) hI rfl

/-- A composite has the right points as soon as it has the right positive bases. -/
theorem isComposite_of_frames_eq {X Y Z : BallLink} {framed : Bool} {h : BallCobordism X Z framed}
    {f : BallCobordism X Y framed} {g : BallCobordism Y Z framed}
    (he : ∀ x, h.embedding x = g.embedding (f.embedding x))
    (hF : h.surface.frames = g.surface.frames ∪
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding)
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding) '' f.surface.frames)
    (hN : h.framing = g.framing ∪ tangentMap (𝓡∂ 4) (𝓡∂ 4) g.embedding '' f.framing := by simp) :
    h.IsComposite f g := by
  refine ⟨univ, univ, fun _ => Diffeomorph.refl _ _ _, fun _ => Diffeomorph.refl _ _ _,
    isOpen_univ, subset_univ _, ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩,
    isOpen_univ, subset_univ _, ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩, he, ?_, ?_, ?_⟩
  · rw [carrier_eq_image_frames h.surface, carrier_eq_image_frames g.surface,
      carrier_eq_image_frames f.surface, hF, image_union, image_image, image_image, image_image]
    rfl
  · rw [hF]
    simp only [Diffeomorph.coe_refl, tangentMap_id, Prod.map_id, image_id]
    rfl
  · rw [hN]
    simp only [Diffeomorph.coe_refl, tangentMap_id, image_id]
    rfl

/-- **The cylinder as a right unit.**  If the surface of a cobordism is radial near the outer
sphere, then the cobordism followed by the radial cylinder has an equivalent one as composite. -/
theorem exists_isComposite_radial {X : BallLink} (f : BallCobordism X (BallLink.unitBall K))
    {O : Set Pt} (hO : IsOpen O) (hb : (𝓡∂ 4).boundary Pt ⊆ O)
    (h : f.surface.carrier ∩ O = (BallCobordism.radial K).surface.carrier ∩ O) :
    ∃ g : BallCobordism X (BallLink.unitBall K),
      g.IsComposite f (BallCobordism.radial K) ∧ f.Equivalent g := by
  have hlink : ∀ i t, link K i t ∈ (link K).carrier := fun i t => mem_iUnion.2 ⟨i, t, rfl⟩
  obtain ⟨O, hO, hb, h⟩ := CollaredSurfaceGerm.exists_frames_inter_eq f.collar_outer'
    (BallCobordism.radial K).collar_outer' (fun i => (link K).contMDiff i)
    (fun i t => f.boundary_eq'.ge (Or.inl (hlink i t)))
    (fun i t => (BallCobordism.radial K).boundary_eq'.ge (Or.inl (hlink i t)))
    (fun i t => link_subset_boundary K (hlink i t)) hO hb h
  obtain ⟨cX⟩ := nonempty_unitCoordinates X
  obtain ⟨cY⟩ := nonempty_unitCoordinates (BallLink.unitBall K)
  have : CompactSpace X.space := cX.compactSpace
  have : CompactSpace Pt := cY.compactSpace
  -- a radius beyond which the surface is radial and outside the inner ball
  obtain ⟨a, ha, ha1, haO, haf⟩ : ∃ a : ℝ, 1 / 2 ≤ a ∧ a < 1 ∧ (∀ y : Pt, a < ‖val y‖ → y ∈ O) ∧
      ∀ x, ‖val (f.embedding x : Pt)‖ ≤ a := by
    have hC : IsCompact (Oᶜ ∪ range f.embedding : Set Pt) :=
      hO.isClosed_compl.isCompact.union (isCompact_range f.contMDiff_embedding'.continuous)
    obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn ⟨_, Or.inr ⟨cX.inv 0, rfl⟩⟩
      (contMDiff_val.continuous.norm.continuousOn)
    have hz1 : ‖val z‖ < 1 := by
      rcases hz with hz | ⟨x, rfl⟩
      · exact (norm_val_le z).lt_of_ne fun e => hz (hb ((isBoundaryPoint_iff z).2 e))
      · exact FloerLinks.Ball.mem_interior_pt_iff.1 (f.range_subset_interior' ⟨x, rfl⟩)
    refine ⟨max (1 / 2) ‖val z‖, le_max_left _ _, max_lt (by norm_num) hz1, fun y hy => ?_,
      fun x => (hmax (Or.inr ⟨x, rfl⟩)).trans (le_max_right _ _)⟩
    by_contra hyO
    exact absurd (hmax (Or.inl hyO)) (not_le.2 ((le_max_right _ _).trans_lt hy))
  have haa : a ^ 2 < 1 := by nlinarith
  obtain ⟨κ, hκ, hpos, hm, hA, hB⟩ := exists_halvingProfile
    (show (2 * a ^ 2 + 1) / 3 < (a ^ 2 + 2) / 3 by linarith)
  obtain ⟨ψ, hψ, hψv⟩ := exists_radialIsotopy hκ hpos hm (by linarith) hB
  have hU : IsOpen {x : Pt | (a ^ 2 + 2) / 3 < ‖val x‖ ^ 2} :=
    isOpen_lt continuous_const (contMDiff_val.continuous.norm.pow 2)
  have hbU : (𝓡∂ 4).boundary Pt ⊆ {x : Pt | (a ^ 2 + 2) / 3 < ‖val x‖ ^ 2} := fun x hx => by
    show (a ^ 2 + 2) / 3 < ‖val x‖ ^ 2
    rw [(isBoundaryPoint_iff x).1 hx]
    linarith
  obtain ⟨g, hge, hgf, hfg⟩ := exists_moved f hU hbU hψ
  have hhalf : EqOn (ψ 1) half {x : Pt | ‖val x‖ ^ 2 < (2 * a ^ 2 + 1) / 3} := fun x hx =>
    val_injective ((hψv x).trans (by
      rw [radialScale, hA _ (le_of_lt hx)]
      exact (coe_half x).symm))
  refine ⟨g, isComposite_of_frames_eq (fun x => (hge x).trans (hhalf ?_)) ?_, hfg.equivalent⟩
  · show ‖val (f.embedding x : Pt)‖ ^ 2 < _
    nlinarith [haf x, norm_nonneg (val (f.embedding x : Pt))]
  -- the part of the surface near the sphere, and the rest
  set F := f.surface.frames
  set G := F ∩ {p | ‖val (p.1.proj : Pt)‖ ≤ a}
  have hR : F ∩ {p | ‖val (p.1.proj : Pt)‖ ∈ Ioi a} = radialFrames K (Ioc a 1) := by
    have e : ∀ S : Set (TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt),
        S ∩ {p | ‖val p.1.proj‖ ∈ Ioi a} =
          S ∩ {p | p.1.proj ∈ O} ∩ {p | ‖val p.1.proj‖ ∈ Ioi a} := fun S =>
      Set.ext fun p => ⟨fun hp => ⟨⟨hp.1, haO _ hp.2⟩, hp.2⟩, fun hp => ⟨hp.1.1, hp.2⟩⟩
    rw [e F, h, ← e]
    show annuliFrames K ∩ _ = _
    rw [annuliFrames_eq, radialFrames_inter K (Icc_subset_Icc_left (by norm_num))]
    congr 1
    ext ρ
    exact ⟨fun hρ => ⟨hρ.2, hρ.1.2⟩, fun hρ => ⟨⟨ha.trans hρ.1.le, hρ.2⟩, hρ.1⟩⟩
  have hFG : F = G ∪ radialFrames K (Ioc a 1) := by
    rw [← hR]
    refine Set.ext fun p => ⟨fun hp => ?_, fun hp => hp.elim And.left And.left⟩
    exact (le_or_gt ‖val (p.1.proj : Pt)‖ a).imp (And.intro hp) (And.intro hp)
  have hI : Ioc a 1 ⊆ Icc 0 1 := fun ρ hρ => ⟨by linarith [hρ.1], hρ.2⟩
  have hG : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) '' G =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) '' G := by
    refine image_tangentMap_congr (isOpen_lt (contMDiff_val.continuous.norm.pow 2)
      continuous_const) (fun p hp => ?_) hhalf
    have e : p.1.proj = p.2.proj := (UnitCoordinates.proj_eq_of_mem_frames hp.1).2
    have hp1 : p.1.proj ∈ {x : Pt | ‖val x‖ ^ 2 < (2 * a ^ 2 + 1) / 3} := by
      show ‖val (p.1.proj : Pt)‖ ^ 2 < _
      nlinarith [show ‖val (p.1.proj : Pt)‖ ≤ a from hp.2, norm_nonneg (val (p.1.proj : Pt))]
    exact ⟨hp1, e ▸ hp1⟩
  rw [hgf]
  show _ '' F = annuliFrames K ∪ Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half)
    (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) '' F
  have h1 : κ (1 ^ 2) * 1 = 1 := by rw [hB _ (by linarith), one_mul]
  have h2 : κ (a ^ 2) * a = 1 / 2 * a := by rw [hA _ (by linarith)]
  rw [hFG, image_union, image_union, hG, image_half_radialFrames K hI,
    image_radialFrames_scale K hκ hpos hm (ψ 1).contMDiff hψv hI
      (image_radius hκ.continuous hpos hm (by linarith) ha1.le).1, h1, h2, annuliFrames_eq,
    ← union_assoc, union_comm (radialFrames K _), union_assoc, ← radialFrames_union]
  congr 2
  refine Set.ext fun ρ => ⟨fun hρ => ?_, ?_⟩
  · rcases le_or_gt (1 / 2) ρ with h3 | h3
    · exact Or.inl ⟨h3, hρ.2⟩
    · exact Or.inr ⟨2 * ρ, ⟨by linarith [hρ.1], by linarith⟩, by ring⟩
  · rintro (hρ | ⟨σ, hσ, rfl⟩)
    · exact ⟨by linarith [hρ.1], hρ.2⟩
    · exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- **The cylinder as a left unit.**  If the surface of a cobordism from the half ball is radial
near the inner sphere, then the radial cylinder followed by the cobordism has an equivalent one as
composite. -/
theorem exists_isComposite_of_radial {n' : ℕ}
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
    (f : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K')) (hf : f.embedding = half)
    {O : Set Pt} (hO : IsOpen O) (hb : half '' (𝓡∂ 4).boundary Pt ⊆ O)
    (h : f.surface.carrier ∩ O = (BallCobordism.radial K).surface.carrier ∩ O) :
    ∃ g : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K'),
      g.IsComposite (BallCobordism.radial K) f ∧ f.Equivalent g := by
  have hlink : ∀ i t, link K i t ∈ (link K).carrier := fun i t => mem_iUnion.2 ⟨i, t, rfl⟩
  have hcol := f.collar_inner'
  have hbdy := f.boundary_eq'
  rw [hf] at hcol hbdy
  obtain ⟨O, hO, hb, h⟩ := CollaredSurfaceGerm.exists_frames_inter_eq hcol
    (BallCobordism.radial K).collar_inner' (fun i => contMDiff_half.comp ((link K).contMDiff i))
    (fun i t => hbdy.ge (Or.inr (mem_image_of_mem half (hlink i t))))
    (fun i t => (BallCobordism.radial K).boundary_eq'.ge
      (Or.inr (mem_image_of_mem half (hlink i t))))
    (fun i t => mem_image_of_mem half (link_subset_boundary K (hlink i t))) hO hb h
  obtain ⟨cY⟩ := nonempty_unitCoordinates (BallLink.unitBall K)
  have : CompactSpace Pt := cY.compactSpace
  have hc : Continuous fun y : Pt => ‖val y‖ := contMDiff_val.continuous.norm
  -- a radius up to which the surface is radial
  obtain ⟨b, hb1, hb2, hbO⟩ : ∃ b : ℝ, 1 / 2 < b ∧ b < 1 ∧
      ∀ y : Pt, 1 / 2 ≤ ‖val y‖ → ‖val y‖ < b → y ∈ O := by
    have hC : IsCompact (Oᶜ ∩ {y : Pt | 1 / 2 ≤ ‖val y‖}) :=
      (hO.isClosed_compl.inter (isClosed_le continuous_const hc)).isCompact
    rcases (Oᶜ ∩ {y : Pt | 1 / 2 ≤ ‖val y‖}).eq_empty_or_nonempty with he | hne
    · refine ⟨3 / 4, by norm_num, by norm_num, fun y hy _ => by_contra fun hyO => ?_⟩
      exact he.le ⟨hyO, hy⟩
    · obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne hc.continuousOn
      have hz1 : 1 / 2 < ‖val z‖ := lt_of_le_of_ne hz.2 fun e =>
        hz.1 (hb (image_half_boundary.ge e.symm))
      refine ⟨min (3 / 4) ‖val z‖, lt_min (by norm_num) hz1,
        (min_le_left _ _).trans_lt (by norm_num), fun y hy hyb => by_contra fun hyO => ?_⟩
      exact absurd (hmin ⟨hyO, hy⟩) (not_le.2 (hyb.trans_le (min_le_right _ _)))
  have hbb : 1 / 4 < b ^ 2 := by nlinarith
  have hbb' : b ^ 2 < 1 := by nlinarith
  obtain ⟨κ, hκ, hpos, hm, hA, hB⟩ := exists_halvingProfile
    (show (1 / 4 : ℝ) < (1 / 4 + b ^ 2) / 2 by linarith)
  obtain ⟨ψ, hψ, hψv⟩ := exists_radialIsotopy hκ hpos hm (by linarith) hB
  have hU : IsOpen {x : Pt | (1 / 4 + b ^ 2) / 2 < ‖val x‖ ^ 2} :=
    isOpen_lt continuous_const (hc.pow 2)
  have hbU : (𝓡∂ 4).boundary Pt ⊆ {x : Pt | (1 / 4 + b ^ 2) / 2 < ‖val x‖ ^ 2} := fun x hx => by
    show (1 / 4 + b ^ 2) / 2 < ‖val x‖ ^ 2
    rw [(isBoundaryPoint_iff x).1 hx]
    linarith
  obtain ⟨g, hge, hgf, hfg⟩ := exists_moved f hU hbU hψ
  refine ⟨g, isComposite_of_frames_eq (fun x => (hge x).trans ?_) ?_, hfg.equivalent⟩
  · have hx : ‖val (half x)‖ ^ 2 ≤ 1 / 4 := by
      rw [show val (half x) = _ from coe_half x, norm_half_smul]
      nlinarith [norm_val_le x, norm_nonneg (val x)]
    rw [hf]
    exact val_injective ((hψv _).trans (by
      rw [radialScale, hA _ hx]
      exact (coe_half (half x)).symm))
  -- the part of the surface near the inner sphere, and the rest
  set F := f.surface.frames
  set G := F ∩ {p | b ≤ ‖val (p.1.proj : Pt)‖}
  have hout : ∀ p ∈ F, 1 / 2 ≤ ‖val (p.1.proj : Pt)‖ := fun p hp => by
    have h1 := f.surface_subset' (UnitCoordinates.proj_eq_of_mem_frames hp).1
    rw [hf] at h1
    exact compl_image_half_interior.le h1
  have hann : ∀ p ∈ annuliFrames K, 1 / 2 ≤ ‖val p.1.proj‖ := fun p hp =>
    compl_image_half_interior.le ((BallCobordism.radial K).surface_subset'
      (UnitCoordinates.proj_eq_of_mem_frames (A := (BallCobordism.radial K).surface) hp).1)
  have hR : F ∩ {p | ‖val (p.1.proj : Pt)‖ ∈ Iio b} = radialFrames K (Ico (1 / 2) b) := by
    have e : ∀ S : Set (TangentBundle (𝓡∂ 4) Pt × TangentBundle (𝓡∂ 4) Pt),
        (∀ p ∈ S, 1 / 2 ≤ ‖val p.1.proj‖) → S ∩ {p | ‖val p.1.proj‖ ∈ Iio b} =
          S ∩ {p | p.1.proj ∈ O} ∩ {p | ‖val p.1.proj‖ ∈ Iio b} := fun S hS =>
      Set.ext fun p => ⟨fun hp => ⟨⟨hp.1, hbO _ (hS p hp.1) hp.2⟩, hp.2⟩,
        fun hp => ⟨hp.1.1, hp.2⟩⟩
    rw [e F hout, h]
    show annuliFrames K ∩ _ ∩ _ = _
    rw [← e _ hann, annuliFrames_eq, radialFrames_inter K (Icc_subset_Icc_left (by norm_num))]
    congr 1
    exact Set.ext fun ρ => ⟨fun hρ => ⟨hρ.1.1, hρ.2⟩,
      fun hρ => ⟨⟨hρ.1, hρ.2.le.trans hb2.le⟩, hρ.2⟩⟩
  have hFG : F = G ∪ radialFrames K (Ico (1 / 2) b) := by
    rw [← hR]
    refine Set.ext fun p => ⟨fun hp => ?_, fun hp => hp.elim And.left And.left⟩
    exact (le_or_gt b ‖val (p.1.proj : Pt)‖).imp (And.intro hp) (And.intro hp)
  have hI : Ico (1 / 2) b ⊆ Icc 0 1 := fun ρ hρ => ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have hG : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1)) '' G =
      G := by
    refine (image_tangentMap_congr (T' := id) hU (fun p hp => ?_) fun x hx => ?_).trans ?_
    · have e : p.1.proj = p.2.proj := (UnitCoordinates.proj_eq_of_mem_frames hp.1).2
      have hp1 : p.1.proj ∈ {x : Pt | (1 / 4 + b ^ 2) / 2 < ‖val x‖ ^ 2} := by
        show _ < ‖val (p.1.proj : Pt)‖ ^ 2
        nlinarith [show b ≤ ‖val (p.1.proj : Pt)‖ from hp.2]
      exact ⟨hp1, e ▸ hp1⟩
    · exact hψ.2.2 1 x hx
    · simp [tangentMap_id]
  rw [hgf, hf]
  show _ '' F = F ∪ Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half)
    (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) '' annuliFrames K
  have h1 : κ (b ^ 2) * b = b := by rw [hB _ (by linarith), one_mul]
  have h2 : κ ((1 / 2) ^ 2) * (1 / 2) = 1 / 4 := by rw [hA _ (by norm_num)]; norm_num
  rw [hFG, image_union, hG, image_radialFrames_scale K hκ hpos hm (ψ 1).contMDiff hψv hI
      (image_radius hκ.continuous hpos hm (by norm_num) hb1.le).2, h1, h2, annuliFrames_eq,
    image_half_radialFrames K (Icc_subset_Icc_left (by norm_num)), union_assoc,
    ← radialFrames_union]
  congr 2
  refine Set.ext fun ρ => ⟨fun hρ => ?_, ?_⟩
  · rcases le_or_gt (1 / 2) ρ with h3 | h3
    · exact Or.inl ⟨h3, hρ.2⟩
    · exact Or.inr ⟨2 * ρ, ⟨by linarith [hρ.1], by linarith⟩, by ring⟩
  · rintro (hρ | ⟨σ, hσ, rfl⟩)
    · exact ⟨by linarith [hρ.1], hρ.2⟩
    · exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩

/-- The class of a composite is the composite of the classes. -/
theorem homMk_comp_eq_of_isComposite {X Y Z : BallLink} {f : BallCobordism X Y}
    {g : BallCobordism Y Z} {h : BallCobordism X Z} (hc : h.IsComposite f g) :
    BallCat.homMk f ≫ BallCat.homMk g = BallCat.homMk h :=
  ((CategoryTheory.Quotient.functor (BallRel (ball := id) fun f => f)).map_comp _ _).symm.trans
    (CategoryTheory.Quotient.sound _ (BallRel.composite hc))

/-- **Cylinders are units for link cobordisms of space.**  A link cobordism of `ℝ³` placed in the
shell between the half ball and the ball is a product over its links near both ends, so composing
with the radial cylinder over either link gives an equivalent cobordism. -/
theorem exists_isComposite_of_isStandard {n' : ℕ}
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n'}
    {f : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K')} {S : Knot.LinkCobordism K K'}
    (hf : f.IsStandard retract retract S) :
    (∃ g : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K'),
      g.IsComposite (BallCobordism.radial K) f ∧ f.Equivalent g) ∧
    ∃ g : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K'),
      g.IsComposite f (BallCobordism.radial K') ∧ f.Equivalent g := by
  obtain ⟨-, -, he, ⟨-, -, -, -, -, -, ε, hε, hends⟩, -⟩ := hf
  have hhalf : f.embedding = half := funext fun x => by
    have hx : retract (val x) = x := val_injective (coe_retract (norm_val_le x))
    have h := he (val x) (mem_closedBall_zero_iff.2 (norm_val_le x))
    rw [hx] at h
    exact h
  have hc : Continuous fun y : Pt => ‖val y‖ := contMDiff_val.continuous.norm
  -- every point of the shell in radial coordinates
  have hpolar : ∀ y : Pt, 1 / 2 ≤ ‖val y‖ → ∃ p : sphere (0 : E₄) 1,
      y = radialCollar (1 / 2) (1 / 2) (p, 2 * ‖val y‖ - 1) := fun y hy => by
    have h0 : ‖val y‖ ≠ 0 := by linarith
    refine ⟨⟨‖val y‖⁻¹ • val y, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0])⟩, val_injective ?_⟩
    rw [coe_radialCollar (by linarith) (by linarith [norm_val_le y]), smul_smul,
      show (1 / 2 + 1 / 2 * (2 * ‖val y‖ - 1)) * ‖val y‖⁻¹ = 1 by field_simp; ring, one_smul]
  -- neither surface meets the half ball
  have hin : ∀ y : Pt, ‖val y‖ < 1 / 2 → y ∉ f.surface.carrier ∧
      ∀ {m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
        y ∉ (BallCobordism.radial L).surface.carrier := fun y hy => by
    refine ⟨fun h => ?_, fun L h => ?_⟩
    · have h1 := f.surface_subset' h
      rw [hhalf] at h1
      exact absurd (compl_image_half_interior.le h1) (not_le.2 hy)
    · exact absurd (compl_image_half_interior.le ((BallCobordism.radial L).surface_subset' h))
        (not_le.2 hy)
  constructor
  · refine exists_isComposite_of_radial K f hhalf (O := {y : Pt | ‖val y‖ < (1 + ε) / 2})
      (isOpen_lt hc continuous_const) (fun y hy => ?_)
      (Set.ext fun y => and_congr_left fun hy => ?_)
    · show ‖val y‖ < (1 + ε) / 2
      rw [show ‖val y‖ = 1 / 2 from image_half_boundary.le hy]
      linarith
    · rcases lt_or_ge ‖val y‖ (1 / 2) with h2 | h2
      · exact iff_of_false (hin y h2).1 ((hin y h2).2 K)
      obtain ⟨p, hp⟩ := hpolar y h2
      have ht : 2 * ‖val y‖ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [norm_val_le y]⟩
      have h3 := (hends p _ ht).1 (by linarith [show ‖val y‖ < (1 + ε) / 2 from hy])
      have h4 := (BallCobordism.radial_mem_iff K p ht).1
      rw [BallCobordism.radialCollar_half, BallCobordism.radialCollar_half] at h4
      rw [hp, BallCobordism.radialCollar_half, h4, ← hhalf]
      exact h3
  · refine exists_isComposite_radial K' f (O := {y : Pt | 1 - ε / 2 < ‖val y‖})
      (isOpen_lt continuous_const hc) (fun y hy => ?_)
      (Set.ext fun y => and_congr_left fun hy => ?_)
    · show 1 - ε / 2 < ‖val y‖
      rw [(isBoundaryPoint_iff y).1 hy]
      linarith
    · rcases lt_or_ge ‖val y‖ (1 / 2) with h2 | h2
      · exact iff_of_false (hin y h2).1 ((hin y h2).2 K')
      obtain ⟨p, hp⟩ := hpolar y h2
      have ht : 2 * ‖val y‖ - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [norm_val_le y]⟩
      have h3 := (hends p _ ht).2 (by linarith [show 1 - ε / 2 < ‖val y‖ from hy])
      have h4 := (BallCobordism.radial_mem_iff K' p ht).2
      rw [BallCobordism.radialCollar_half, BallCobordism.radialCollar_half] at h4
      rw [hp, BallCobordism.radialCollar_half, h4]
      exact h3

end Units

end FurtherNotions.RadialUnits

end
