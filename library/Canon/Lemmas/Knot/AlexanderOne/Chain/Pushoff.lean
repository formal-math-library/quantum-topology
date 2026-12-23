/-
The common points of the spheres of chains and their small push-offs in the ball.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Jacobian
import Canon.Lemmas.Knot.AlexanderOne.Chain.LocalInjective
import Canon.Lemmas.Knot.AlexanderOne.FramedDisc

/-!
# Intersection points of chains with push-offs

Read in the ball by `(x, r) ↦ r • stereoInv x`, the core of a chain meets a small push-off of a
chain once near each crossing of their branches and nowhere else, with one fixed sign times minus
the two branch signs times the sign of the crossing.

## Main definitions

* `Knot.AlexanderOne.Chain.ChainSystem.depthMap`, `Knot.AlexanderOne.Chain.depthSign`,
  `Knot.AlexanderOne.Chain.ChainSystem.crossingIndex` and `corePair`.

## Main results

* `Knot.AlexanderOne.Chain.ChainSystem.eventually_pushoff_pairs`
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Real Function Filter Metric Module

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  [FiniteDimensional ℝ EA] [FiniteDimensional ℝ EB]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {f f' : A → N} {g g' : B → N} {a : A} {b : B}

/-- The sign of a pair depends on the maps only near the pair. -/
theorem intersectionSign_congr_of_eventuallyEq₂ (hf : f =ᶠ[𝓝 a] f') (hg : g =ᶠ[𝓝 b] g') :
    intersectionSign oA oB oN f g a b = intersectionSign oA oB oN f' g' a b := by
  have e1 : f a = f' a := hf.eq_of_nhds
  have e2 : g b = g' b := hg.eq_of_nhds
  have hs : sumDeriv IA IB IN f g a b = sumDeriv IA IB IN f' g' a b :=
    LinearMap.ext fun p => by
      change (show EN from mfderiv IA IN f a p.1) + (show EN from mfderiv IB IN g b p.2) =
        (show EN from mfderiv IA IN f' a p.1) + (show EN from mfderiv IB IN g' b p.2)
      rw [hf.mfderiv_eq, hg.mfderiv_eq]
      rfl
  by_cases h : f a = g b ∧ Function.Bijective (sumDeriv IA IB IN f g a b)
  · have h' : f' a = g' b ∧ Function.Bijective (sumDeriv IA IB IN f' g' a b) :=
      ⟨e1 ▸ e2 ▸ h.1, hs ▸ h.2⟩
    have hL : LinearEquiv.ofBijective _ h.2 = LinearEquiv.ofBijective _ h'.2 :=
      LinearEquiv.toLinearMap_injective hs
    unfold intersectionSign
    have e3 : (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f a)) =
        (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f' a)) := by rw [e1]
    rw [dif_pos h, dif_pos h', hL]
    erw [e3]
  · have h' : ¬(f' a = g' b ∧ Function.Bijective (sumDeriv IA IB IN f' g' a b)) := fun h' =>
      h ⟨e1.trans (h'.1.trans e2.symm), hs.symm ▸ h'.2⟩
    unfold intersectionSign
    rw [dif_neg h, dif_neg h']

end Manifold

namespace Knot.AlexanderOne.Chain

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The point of the sphere of given height and angle, the height cut to `[-1, 1]`. -/
def spherePoint (y : ℝ × ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨sphereAngle (max (-1) (min 1 y.1)) y.2, mem_sphere_zero_iff_norm.2 (norm_sphereAngle
    (abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩) _)⟩

/-- It depends continuously on height and angle. -/
theorem continuous_spherePoint : Continuous spherePoint := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- Within the range it is given by height and angle. -/
theorem coe_spherePoint {y : ℝ × ℝ} (hy : |y.1| ≤ 1) :
    (spherePoint y : EuclideanSpace ℝ (Fin 3)) = sphereAngle y.1 y.2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  simp [spherePoint, min_eq_right h2, max_eq_right h1]

/-- The map of four-space that reads a flattened point in the ball. -/
def depthChange (w : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  depthPoint (flatten.symm w)

/-- The orientation behaviour of reading in the ball. -/
def depthSign : ℤ :=
  (SignType.sign (LinearMap.det (fderiv ℝ depthChange (flatten (0, 1)) :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) : SignType)

/-- The change of coordinates is smooth. -/
theorem contDiff_depthChange : ContDiff ℝ ∞ depthChange :=
  contDiff_depthPoint.comp flatten.symm.contDiff

/-- Its Jacobian at positive height is not zero. -/
theorem det_fderiv_depthChange_ne_zero {w : EuclideanSpace ℝ (Fin 4)}
    (hw : 0 < (flatten.symm w).2) :
    LinearMap.det (fderiv ℝ depthChange w :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h => by
  refine (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h) (LinearMap.ker_eq_bot.2 ?_)
  have e := ((contDiff_depthPoint.differentiable (by simp) (flatten.symm w)).hasFDerivAt.comp w
    flatten.symm.hasFDerivAt).fderiv
  rw [ContinuousLinearMap.coe_coe, show depthChange = depthPoint ∘ flatten.symm from rfl, e]
  exact (injective_fderiv_depthPoint hw).comp flatten.symm.injective

/-- The sign of the Jacobian is the same at all positive heights. -/
theorem sign_det_fderiv_depthChange {w : EuclideanSpace ℝ (Fin 4)}
    (hw : 0 < (flatten.symm w).2) :
    ((SignType.sign (LinearMap.det (fderiv ℝ depthChange w :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) : SignType) : ℤ) = depthSign := by
  set e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  set d : EuclideanSpace ℝ (Fin 4) → ℝ := fun w => LinearMap.det (fderiv ℝ depthChange w :
    EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) with hd
  set H := {w : EuclideanSpace ℝ (Fin 4) | 0 < (flatten.symm w).2}
  have hdc : Continuous d := by
    have hD := contDiff_depthChange.continuous_fderiv (by simp)
    have he : d = fun w => e.det fun i => fderiv ℝ depthChange w (e i) := funext fun w => by
      have := e.det_comp (fderiv ℝ depthChange w :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) e
      rw [e.det_self, mul_one] at this
      exact this.symm
    rw [he]
    simp only [Module.Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Module.Basis.toMatrix_apply, e, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hD.clm_apply continuous_const)
  have hconv : IsPreconnected H :=
    (convex_halfSpace_gt ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
      (flatten.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ]
        EuclideanSpace ℝ (Fin 3) × ℝ)).toLinearMap.isLinear 0).isPreconnected
  have hmem : flatten (0, 1) ∈ H := by simp [H]
  have hne : ∀ x ∈ H, d x ≠ 0 := fun x hx => det_fderiv_depthChange_ne_zero hx
  rw [depthSign]
  rcases lt_or_gt_of_ne (hne w hw) with h | h <;>
    rcases lt_or_gt_of_ne (hne _ hmem) with h' | h'
  · rw [sign_neg h, sign_neg h']
  · obtain ⟨x, hx, h0⟩ := hconv.intermediate_value hw hmem hdc.continuousOn ⟨h.le, h'.le⟩
    exact absurd h0 (hne x hx)
  · obtain ⟨x, hx, h0⟩ := hconv.intermediate_value hmem hw hdc.continuousOn ⟨h'.le, h.le⟩
    exact absurd h0 (hne x hx)
  · rw [sign_pos h, sign_pos h']

/-- It is a sign. -/
theorem depthSign_ne_zero : depthSign ≠ 0 := by
  have h : 0 < (flatten.symm (flatten ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)))).2 := by simp
  rw [depthSign]
  rcases lt_or_gt_of_ne (det_fderiv_depthChange_ne_zero h) with h | h
  · rw [sign_neg h]; decide
  · rw [sign_pos h]; decide

/-- Reading in the ball separates points at positive height. -/
theorem eq_of_depthPoint_eq {q q' : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : 0 < q.2) (hq' : 0 < q'.2)
    (h : depthPoint q = depthPoint q') : q = q' := by
  have h2 : q.2 = q'.2 := by
    have := congrArg norm h
    rwa [depthPoint, depthPoint, norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
      mul_one, mul_one, Real.norm_of_nonneg hq.le, Real.norm_of_nonneg hq'.le] at this
  refine Prod.ext (stereoInv_injective (Subtype.ext (smul_right_injective _ hq.ne' ?_))) h2
  simpa [depthPoint, h2] using h

namespace MovieChain

variable (Q : MovieChain)

/-- The sphere of a chain read in the ball. -/
def depthMap (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 4) :=
  depthPoint (Q.point x)

/-- The height of the core is positive when the slope is less than the base. -/
theorem point_zero_snd_pos (h : Q.slope < Q.base)
    (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : 0 < (Q.point (u, 0)).2 := by
  rcases le_or_gt (levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2))) (1 / 2) with hc | hc
  · rw [Q.point_zero_snd_of_le hc]
    have := mul_le_mul_of_nonneg_left
      (neg_one_le_cos (π * Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2))) Q.slope_pos.le
    simp only [levelTime]
    linarith
  · have := Q.lt_point_zero_snd hc
    have := Q.slope_pos
    linarith

end MovieChain

/-- The angle of a point near a given angle. -/
def localAngle (s : ℝ) (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  s + (toComplex (planePart (u : EuclideanSpace ℝ (Fin 3))) *
    Complex.exp (-(s : ℂ) * Complex.I)).arg

/-- At a point of that angle it is that angle. -/
theorem localAngle_spherePoint {z s : ℝ} (hz : |z| < 1) :
    localAngle s (spherePoint (z, s)) = s ∧
      ContinuousAt (localAngle s) (spherePoint (z, s)) := by
  have hρ : 0 < √(1 - z ^ 2) := sqrt_pos.2 (by nlinarith [abs_lt.1 hz])
  have e : toComplex (planePart (spherePoint (z, s) : EuclideanSpace ℝ (Fin 3))) *
      Complex.exp (-(s : ℂ) * Complex.I) = (√(1 - z ^ 2) : ℂ) := by
    rw [coe_spherePoint (y := (z, s)) hz.le, planePart_sphereAngle, toComplex_polarPoint,
      ← Complex.exp_mul_I, mul_assoc, ← Complex.exp_add]
    simp
  refine ⟨by rw [localAngle, e, Complex.arg_ofReal_of_nonneg hρ.le, add_zero], ?_⟩
  have hc : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      toComplex (planePart (u : EuclideanSpace ℝ (Fin 3))) *
        Complex.exp (-(s : ℂ) * Complex.I) := by
    fun_prop
  exact continuousAt_const.add ((Complex.continuousAt_arg
    (e ▸ Complex.ofReal_mem_slitPlane.2 hρ)).comp hc.continuousAt)

/-- Off the poles a point is given by its third coordinate and any local angle. -/
theorem spherePoint_localAngle (s : ℝ) {u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hu : planePart (u : EuclideanSpace ℝ (Fin 3)) ≠ 0) :
    spherePoint ((u : EuclideanSpace ℝ (Fin 3)) 2, localAngle s u) = u := by
  refine Subtype.ext ?_
  rw [coe_spherePoint (y := ((u : EuclideanSpace ℝ (Fin 3)) 2, localAngle s u))
    (MovieChain.abs_coord_le u)]
  conv_rhs => rw [← sphereAngle_arg hu]
  have hne : toComplex (planePart (u : EuclideanSpace ℝ (Fin 3))) ≠ 0 := fun h => hu (by
    rw [← exists_polarPoint_eq hu, toComplex_polarPoint] at h
    simpa [← Complex.exp_mul_I] using h)
  have hang : (localAngle s u : Real.Angle) =
      ((toComplex (planePart (u : EuclideanSpace ℝ (Fin 3)))).arg : Real.Angle) := by
    have hexp : ((Complex.exp (-(s : ℂ) * Complex.I)).arg : Real.Angle) =
        ((-s : ℝ) : Real.Angle) := by
      rw [← Complex.ofReal_neg, Complex.exp_mul_I]
      exact_mod_cast Complex.arg_cos_add_sin_mul_I_coe_angle ((-s : ℝ) : Real.Angle)
    rw [localAngle, Real.Angle.coe_add, Complex.arg_mul_coe_angle hne (Complex.exp_ne_zero _),
      hexp, Real.Angle.coe_neg]
    abel
  simp only [sphereAngle]
  rw [← Real.Angle.cos_coe (localAngle s u), ← Real.Angle.sin_coe (localAngle s u), hang,
    Real.Angle.cos_coe, Real.Angle.sin_coe]

/-- The two velocities of the second map may both be reversed. -/
theorem det_neg_neg (a b c d : EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![a, b, -c, -d] =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![a, b, c, d] := by
  rw [Module.Basis.det_apply, Module.Basis.det_apply, Matrix.det_succ_row_zero,
    Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_four]
  simp [Module.Basis.toMatrix_apply, Matrix.det_fin_three, Fin.succAbove]
  ring

namespace ChainSystem

variable (S : ChainSystem)

/-- The sphere pair of a crossing. -/
def corePair (z : S.Branch × S.Branch × ℝ × ℝ × ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  (S.branchPoint z.1 z.2.2.1 z.2.2.2.1, S.branchPoint z.2.1 z.2.2.1 z.2.2.2.2)

/-- The crossings of the branches of two chains are finitely many. -/
theorem IsGeneric.finite_crossingIndex {S : ChainSystem} (hg : S.IsGeneric) (i j : Fin S.count) :
    {z : S.Branch × S.Branch × ℝ × ℝ × ℝ | z.1.1.1 = i ∧ z.2.1.1.1 = j ∧
      z.2.2 ∈ S.branchCrossings z.1 z.2.1}.Finite := by
  refine (Set.finite_iUnion fun B : S.Branch => Set.finite_iUnion fun B' : S.Branch =>
    (hg.finite_branchCrossings B B').image fun x => (B, B', x)).subset ?_
  rintro ⟨B, B', x⟩ ⟨-, -, hx⟩
  exact mem_iUnion.2 ⟨B, mem_iUnion.2 ⟨B', mem_image_of_mem _ hx⟩⟩

/-- The crossings of the branches of two chains. -/
def crossingIndex (hg : S.IsGeneric) (i j : Fin S.count) :
    Finset (S.Branch × S.Branch × ℝ × ℝ × ℝ) :=
  (hg.finite_crossingIndex i j).toFinset

/-- The membership in it. -/
theorem mem_crossingIndex (hg : S.IsGeneric) {i j : Fin S.count}
    {z : S.Branch × S.Branch × ℝ × ℝ × ℝ} : z ∈ S.crossingIndex hg i j ↔
      z.1.1.1 = i ∧ z.2.1.1.1 = j ∧ z.2.2 ∈ S.branchCrossings z.1 z.2.1 := by
  simp [crossingIndex]

/-- The crossing is determined by its pair of sphere points. -/
theorem injOn_corePair (hg : S.IsGeneric) (i j : Fin S.count) :
    InjOn S.corePair (S.crossingIndex hg i j) := by
  rintro ⟨B, B', c, s, t⟩ hz ⟨C, C', c', s', t'⟩ hz' h
  obtain ⟨h1, h2, ⟨hc, hs, ht, -⟩, -⟩ := (S.mem_crossingIndex hg).1 hz
  obtain ⟨h1', h2', ⟨hc', hs', ht', -⟩, -⟩ := (S.mem_crossingIndex hg).1 hz'
  have habs : ∀ {x : ℝ}, x ∈ Icc (-1 / 2 : ℝ) 0 → |x| ≤ 3 / 4 := fun hx =>
    abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨e1, ec, es⟩ := S.branchPoint_inj (h1.trans h1'.symm) (habs hc) (habs hc')
    (congrArg Prod.fst h)
  obtain ⟨e2, -, et⟩ := S.branchPoint_inj (h2.trans h2'.symm) (habs hc) (habs hc')
    (congrArg Prod.snd h)
  simp only at e1 e2 ec es et hs ht hs' ht' ⊢
  rw [e1, e2, ec, eq_of_angle_eq_of_mem_Ico hs hs' es, eq_of_angle_eq_of_mem_Ico ht ht' et]

/-- Near the height of a branch point a strip is the sphere. -/
theorem flatten_point_spherePoint (B : S.Branch) (v : EuclideanSpace ℝ (Fin 2)) {y : ℝ × ℝ}
    (hy : |y.1| ≤ 1) (hl : |(S.owner B).level y.1 - 2 * (B.1.2 : ℝ)| < 1) :
    flatten ((S.owner B).point (spherePoint y, v)) = S.branchStrip B v y := by
  have hz : (spherePoint y : EuclideanSpace ℝ (Fin 3)) 2 = y.1 := by
    rw [coe_spherePoint hy]
    simp [sphereAngle]
  rw [(S.owner B).point_eq_stripMap (x := (spherePoint y, v)) (by rw [hz]; exact hl),
    coe_spherePoint hy]
  rfl

/-- A branch point in height and angle. -/
theorem spherePoint_branchCoord (B : S.Branch) (c t : ℝ) :
    spherePoint (S.branchCoord B c, t) = S.branchPoint B c t :=
  Subtype.ext (coe_spherePoint (y := (S.branchCoord B c, t)) (S.abs_branchCoord_lt_one B c).le)

/-- The conditions under which coordinates near a branch point give the sphere. -/
theorem eventually_valid (B : S.Branch) {c : ℝ} (hc : |c| ≤ 3 / 4) (t : ℝ) :
    ∀ᶠ y : ℝ × ℝ in 𝓝 (S.branchCoord B c, t),
      |y.1| < 1 ∧ |(S.owner B).level y.1 - 2 * (B.1.2 : ℝ)| < 1 := by
  refine ((continuous_fst.abs).continuousAt.eventually_lt continuousAt_const
    (S.abs_branchCoord_lt_one B c)).and ?_
  have hcont : Continuous fun y : ℝ × ℝ => |(S.owner B).level y.1 - 2 * (B.1.2 : ℝ)| :=
    (((continuous_const.mul continuous_fst).add continuous_const).sub continuous_const).abs
  refine hcont.continuousAt.eventually_lt continuousAt_const ?_
  show |(S.owner B).level (S.branchCoord B c) - 2 * (B.1.2 : ℝ)| < 1
  rw [S.level_branchCoord, add_sub_cancel_left]
  cases B.2 <;> simp [branchOffset, abs_of_pos (timeOffset_pos hc), timeOffset_lt_one hc]

/-- Coordinates of a point near a branch point. -/
theorem continuousAt_coords (B : S.Branch) {c : ℝ} (t : ℝ) :
    ContinuousAt (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        ((u : EuclideanSpace ℝ (Fin 3)) 2, localAngle t u)) (S.branchPoint B c t) ∧
      ((S.branchPoint B c t : EuclideanSpace ℝ (Fin 3)) 2, localAngle t (S.branchPoint B c t)) =
        (S.branchCoord B c, t) := by
  obtain ⟨h, hc⟩ := localAngle_spherePoint (s := t) (S.abs_branchCoord_lt_one B c)
  rw [← S.spherePoint_branchCoord]
  refine ⟨((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
    continuous_subtype_val).continuousAt.prodMk hc, ?_⟩
  rw [h, coe_spherePoint (y := (S.branchCoord B c, t)) (S.abs_branchCoord_lt_one B c).le]
  simp [sphereAngle]

/-- The sign of a pair of points of a core and a push-off, read in the ball, at coordinates where
the separation vanishes. -/
theorem intersectionSign_depthMap {B B' : S.Branch} (hb : (S.owner B).slope < (S.owner B).base)
    {v : EuclideanSpace ℝ (Fin 2)} {y : (ℝ × ℝ) × (ℝ × ℝ)} (hy : |y.1.1| < 1)
    (hl : |(S.owner B).level y.1.1 - 2 * (B.1.2 : ℝ)| < 1) (hy' : |y.2.1| < 1)
    (hl' : |(S.owner B').level y.2.1 - 2 * (B'.1.2 : ℝ)| < 1) (h : S.separation4 B B' v y = 0) :
    Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
        (Manifold.Orientation.euclidean 4) (fun u => (S.owner B).depthMap (u, 0))
        (fun u => (S.owner B').depthMap (u, v)) (spherePoint y.1) (spherePoint y.2) =
      depthSign * (SignType.sign (jacobian (S.separation4 B B' v) y) : SignType) := by
  set F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun p => flatten ((S.owner B).stripMap B.1.2 (p, 0)) with hF
  set F' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun p => flatten ((S.owner B').stripMap B'.1.2 (p, v)) with hF'
  have hnear : ∀ (C : S.Branch) (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ), |z.1| < 1 →
      |(S.owner C).level z.1 - 2 * (C.1.2 : ℝ)| < 1 →
      DifferentiableAt ℝ (fun p => flatten ((S.owner C).stripMap C.1.2 (p, w)))
        (sphereAngle z.1 z.2) ∧
      (fun u => (S.owner C).depthMap (u, w)) =ᶠ[𝓝 (spherePoint z)]
        fun u => depthChange (flatten ((S.owner C).stripMap C.1.2
          ((u : EuclideanSpace ℝ (Fin 3)), w))) := by
    intro C w z hz hzl
    have hz2 : (spherePoint z : EuclideanSpace ℝ (Fin 3)) 2 = z.1 := by
      rw [coe_spherePoint hz.le]; simp [sphereAngle]
    constructor
    · have hne := (S.owner C).planePart_ne_zero (p := C.1.2) (norm_eq_of_mem_sphere (spherePoint z))
        (by rw [hz2]; exact hzl)
      rw [coe_spherePoint hz.le] at hne
      exact flatten.differentiableAt.comp _ ((((S.owner C).contDiffAt_stripMap C.1.2 hne w).comp
        (f := fun p : EuclideanSpace ℝ (Fin 3) => (p, w)) _
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp))
    · filter_upwards [(((continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ)
        (2 : Fin 3)).continuous.comp continuous_subtype_val)).add continuous_const).sub
          continuous_const).abs.continuousAt.eventually_lt continuousAt_const
        (show |(S.owner C).level ((spherePoint z : EuclideanSpace ℝ (Fin 3)) 2) -
          2 * (C.1.2 : ℝ)| < 1 by rw [hz2]; exact hzl)] with u hu
      simp only [MovieChain.depthMap, depthChange, ContinuousLinearEquiv.symm_apply_apply]
      rw [(S.owner C).point_eq_stripMap (x := (u, w)) hu]
  obtain ⟨hd, heq⟩ := hnear B 0 y.1 hy hl
  obtain ⟨hd', heq'⟩ := hnear B' v y.2 hy' hl'
  have hFeq : F (sphereAngle y.1.1 y.1.2) = F' (sphereAngle y.2.1 y.2.2) := sub_eq_zero.1 h
  have hsph : ∀ (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)) (z : ℝ × ℝ),
      |z.1| < 1 → DifferentiableAt ℝ G (sphereAngle z.1 z.2) →
      MDifferentiableAt (𝓡 2) (𝓡 4) (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => G u)
        (spherePoint z) := fun G z hz hG => by
    rw [← coe_spherePoint hz.le] at hG
    exact hG.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp _
      ((contMDiff_coe_sphere (m := 1) (spherePoint z)).mdifferentiableAt one_ne_zero)
  have hpos : 0 < (flatten.symm (F (sphereAngle y.1.1 y.1.2))).2 := by
    simp only [hF, ContinuousLinearEquiv.symm_apply_apply]
    have hz2 : (spherePoint y.1 : EuclideanSpace ℝ (Fin 3)) 2 = y.1.1 := by
      rw [coe_spherePoint hy.le]; simp [sphereAngle]
    rw [← coe_spherePoint hy.le,
      ← (S.owner B).point_eq_stripMap (x := (spherePoint y.1, 0)) (by rw [hz2]; exact hl)]
    exact (S.owner B).point_zero_snd_pos hb _
  refine (Manifold.intersectionSign_congr_of_eventuallyEq₂ heq heq').trans ?_
  refine (Manifold.intersectionSign_comp_euclidean (by simp)
    (h := depthChange) (f := fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => F u)
    (g := fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => F' u)
    (contDiff_depthChange.differentiable (by simp) _)
    (fun _ => by rw [coe_spherePoint hy.le, coe_spherePoint hy'.le]; exact hFeq)
    (hsph F y.1 hy hd) (hsph F' y.2 hy' hd')).trans ?_
  rw [sign_det_fderiv_depthChange (by rw [coe_spherePoint hy.le]; exact hpos),
    intersectionSign_sphereAngle hy hy' (spherePoint y.1) (spherePoint y.2)
      (coe_spherePoint hy.le) (coe_spherePoint hy'.le) hd hd' hFeq]
  congr 3
  have hda : ∀ (C : S.Branch) (w : EuclideanSpace ℝ (Fin 2)) (z : ℝ × ℝ), |z.1| < 1 →
      deriv (fun s => flatten ((S.owner C).stripMap C.1.2 (sphereAngle z.1 s, w))) z.2 =
          fderiv ℝ (S.branchStrip C w) z (0, 1) ∧
      deriv (fun u => flatten ((S.owner C).stripMap C.1.2 (sphereAngle u z.2, w))) z.1 =
          fderiv ℝ (S.branchStrip C w) z (1, 0) := by
    intro C w z hz
    have hD := ((((S.owner C).contDiffAt_stripAngle C.1.2 w hz).comp
      (f := fun y : ℝ × ℝ => (w, y)) z
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
    exact ⟨(hD.comp_hasDerivAt (f := fun s : ℝ => (z.1, s)) z.2
        ((hasDerivAt_const z.2 _).prodMk (hasDerivAt_id z.2))).deriv,
      (hD.comp_hasDerivAt (f := fun u : ℝ => (u, z.2)) z.1
        ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 _))).deriv⟩
  simp only [(hda B 0 y.1 hy).1, (hda B 0 y.1 hy).2, (hda B' v y.2 hy').1,
    (hda B' v y.2 hy').2, jacobian, S.fderiv_separation4 B B' v hy hy', map_zero, zero_sub,
    sub_zero, det_neg_neg]

/-- Near a crossing the common points of the two strips follow a continuous section, with the
sign of the crossing. -/
theorem exists_section (hg : S.IsGeneric) {B B' : S.Branch} {x : ℝ × ℝ × ℝ}
    (hx : x ∈ S.branchCrossings B B') :
    ∃ ψ : EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × (ℝ × ℝ),
      ψ 0 = S.crossingCoord B B' x ∧ ContinuousAt ψ 0 ∧
      (∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), S.separation4 B B' v (ψ v) = 0 ∧
        ((SignType.sign (jacobian (S.separation4 B B' v) (ψ v)) : SignType) : ℤ) =
          -(S.branchSign B * S.branchSign B' * crossingSign (S.movie B) (S.movie B') x)) ∧
      ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), S.crossingCoord B B' x),
        S.separation4 B B' w.1 w.2 = 0 → ψ w.1 = w.2 := by
  obtain ⟨⟨hc, hs, ht, he⟩, hne⟩ := hx
  have habs : |x.1| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hdet := hg.crossingDet_ne_zero hc (hne.imp id fun h h' =>
    h (eq_of_angle_eq_of_mem_Ico hs ht h')) he
  obtain ⟨hj, hjs⟩ := S.sign_jacobian_crossing hc hdet
  set y₀ := S.crossingCoord B B' x with hy₀
  have hcd : ContDiffAt ℝ ∞ (uncurry (S.separation4 B B')) (0, y₀) :=
    S.contDiffAt_separation4 B B' 0 (S.abs_branchCoord_lt_one B x.1)
      (S.abs_branchCoord_lt_one B' x.1)
  have h0 : S.separation4 B B' 0 y₀ = 0 := by
    have hp : ∀ (C : S.Branch) (t : ℝ), S.branchStrip C 0 (S.branchCoord C x.1, t) =
        flatten (S.movie C x.1 t, (S.owner C).base + (S.owner C).slope * x.1) := fun C t => by
      have := (S.eventually_valid C habs t).self_of_nhds
      rw [← S.flatten_point_spherePoint C 0 this.1.le this.2, S.spherePoint_branchCoord,
        S.point_branchPoint C habs (by linarith [hc.2])]
    simp only [separation4, hy₀, crossingCoord, hp, he, S.base_eq B.1.1 B'.1.1,
      S.slope_eq B.1.1 B'.1.1, sub_self]
  obtain ⟨ψ, hψ0, hψc, hψz, hψu⟩ := exists_local_zero_section (f := S.separation4 B B')
    (hcd.of_le (WithTop.coe_le_coe.2 le_top)) h0 (injective_of_jacobian_ne_zero hj) (by simp)
  refine ⟨ψ, hψ0, hψc, hψz.and ?_, hψu⟩
  -- the sign persists
  set G : EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 4) :=
    S.separation4 B B'
  have hD : ContinuousAt (fun v => fderiv ℝ (uncurry G) (v, ψ v)) 0 :=
    ((hcd.fderiv_right (m := 0) (by simp)).continuousAt).comp_of_eq
      (continuousAt_id.prodMk hψc) (by rw [hψ0])
  have hJc : ContinuousAt (fun v => jacobian (G v) (ψ v)) 0 := by
    have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), fderiv ℝ (G v) (ψ v) =
        (fderiv ℝ (uncurry G) (v, ψ v)).comp
          (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ((ℝ × ℝ) × (ℝ × ℝ))) := by
      have hopen : ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), y₀),
          |w.2.1.1| < 1 ∧ |w.2.2.1| < 1 :=
        ((continuous_fst.comp (continuous_fst.comp continuous_snd)).abs.continuousAt.eventually_lt
          continuousAt_const (S.abs_branchCoord_lt_one B x.1)).and
        ((continuous_fst.comp (continuous_snd.comp continuous_snd)).abs.continuousAt.eventually_lt
          continuousAt_const (S.abs_branchCoord_lt_one B' x.1))
      have ht : Tendsto (fun v => (v, ψ v)) (𝓝 0) (𝓝 (0, y₀)) := hψ0 ▸ (continuousAt_id.prodMk hψc)
      filter_upwards [ht.eventually hopen] with v hv
      exact ImmersionOpen.fderiv_eq_comp_inr
        ((S.contDiffAt_separation4 B B' v hv.1 hv.2).differentiableAt (by simp))
    refine ContinuousAt.congr ?_ (hev.mono fun v hv => (congrArg (fun L :
      (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
          ![L ((0, 1), 0), L ((1, 0), 0), L (0, (0, 1)), L (0, (1, 0))]) hv).symm)
    simp only [Module.Basis.det_apply]
    refine (Continuous.matrix_det continuous_id).continuousAt.comp
      (continuousAt_pi.2 fun a => continuousAt_pi.2 fun b => ?_)
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      ContinuousLinearMap.comp_apply]
    fin_cases b <;> exact (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.continuousAt.comp
      (hD.clm_apply continuousAt_const)
  rcases lt_or_gt_of_ne hj with h | h
  · filter_upwards [hJc.eventually (eventually_lt_nhds
      (show jacobian (G 0) (ψ 0) < 0 by rw [hψ0]; exact h))] with v hv
    rw [← hjs, sign_neg hv, sign_neg h]
  · filter_upwards [hJc.eventually (eventually_gt_nhds
      (show 0 < jacobian (G 0) (ψ 0) by rw [hψ0]; exact h))] with v hv
    rw [← hjs, sign_pos hv, sign_pos h]

/-- Away from the crossings a core and a small push-off do not meet. -/
theorem eventually_depthMap_ne (hb : ∀ i, (S.chain i).slope < (S.chain i).base)
    (i j : Fin S.count)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (hq : (S.chain i).point (q.1, 0) ≠ (S.chain j).point (q.2, 0) ∨ i = j ∧ q.1 = q.2) :
    ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), q), w.1 ≠ 0 →
      (S.chain i).depthMap (w.2.1, 0) ≠ (S.chain j).depthMap (w.2.2, w.1) := by
  have hpc : Continuous fun w : EuclideanSpace ℝ (Fin 2) ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((S.chain i).point (w.2.1, 0), (S.chain j).point (w.2.2, w.1)) :=
    ((S.chain i).contMDiff_point.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk continuous_const)).prodMk
    ((S.chain j).contMDiff_point.continuous.comp
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst))
  have hpos := ((continuous_snd.comp (continuous_snd.comp hpc)).continuousAt
    (x := ((0 : EuclideanSpace ℝ (Fin 2)), q))).eventually
    (eventually_gt_nhds (show (0 : ℝ) < ((S.chain j).point (q.2, 0)).2 from
      (S.chain j).point_zero_snd_pos (hb j) q.2))
  rcases hq with hq | ⟨rfl, hqq⟩
  · filter_upwards [hpos, (hpc.continuousAt (x := ((0 : EuclideanSpace ℝ (Fin 2)), q))).eventually
      ((isClosed_diagonal.isOpen_compl).mem_nhds
        (show _ ∈ (diagonal (EuclideanSpace ℝ (Fin 3) × ℝ))ᶜ from hq))] with w hw hne _ h
    exact hne (eq_of_depthPoint_eq ((S.chain i).point_zero_snd_pos (hb i) _) hw h)
  · have hinj := eventually_eq_of_injective_mfderiv (f := (S.chain i).point) (x := (q.1, 0))
      (((S.chain i).contMDiff_point (q.1, 0)).of_le (WithTop.coe_le_coe.2 le_top))
      ((S.chain i).bijective_mfderiv_point q.1).1
    have hm : Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ×
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        ((w.2.1, (0 : EuclideanSpace ℝ (Fin 2))), (w.2.2, w.1))) (𝓝 (0, q))
        (𝓝 ((q.1, 0), (q.1, 0))) := by
      refine Continuous.tendsto' (by fun_prop) _ _ ?_
      simp [hqq]
    filter_upwards [hpos, hm.eventually hinj] with w hw hinj hne h
    exact hne (congrArg Prod.snd
      (hinj (eq_of_depthPoint_eq ((S.chain i).point_zero_snd_pos (hb i) _) hw h))).symm

/-- The coordinates of the pairs near the pair of a crossing. -/
theorem tendsto_coords (B B' : S.Branch) (x : ℝ × ℝ × ℝ) :
    Tendsto (fun w : EuclideanSpace ℝ (Fin 2) ×
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (w.1, (((w.2.1 : EuclideanSpace ℝ (Fin 3)) 2, localAngle x.2.1 w.2.1),
          ((w.2.2 : EuclideanSpace ℝ (Fin 3)) 2, localAngle x.2.2 w.2.2))))
      (𝓝 (0, S.corePair (B, B', x))) (𝓝 (0, S.crossingCoord B B' x)) := by
  obtain ⟨hc1, hv1⟩ := S.continuousAt_coords B x.2.1 (c := x.1)
  obtain ⟨hc2, hv2⟩ := S.continuousAt_coords B' x.2.2 (c := x.1)
  have h1 : Tendsto _ (𝓝 (S.branchPoint B x.1 x.2.1)) (𝓝 _) := hc1.tendsto
  have h2 : Tendsto _ (𝓝 (S.branchPoint B' x.1 x.2.2)) (𝓝 _) := hc2.tendsto
  rw [hv1] at h1
  rw [hv2] at h2
  rw [corePair, nhds_prod_eq, nhds_prod_eq, crossingCoord, nhds_prod_eq (x := (0 : EuclideanSpace
    ℝ (Fin 2))), nhds_prod_eq (x := (S.branchCoord B x.1, x.2.1))]
  exact tendsto_fst.prodMk ((h1.comp (tendsto_fst.comp tendsto_snd)).prodMk
    (h2.comp (tendsto_snd.comp tendsto_snd)))

/-- Near a crossing all common points lie on its section. -/
theorem eventually_eq_section (hb : ∀ i, (S.chain i).slope < (S.chain i).base) {B B' : S.Branch}
    {x : ℝ × ℝ × ℝ} (habs : |x.1| ≤ 3 / 4) {ψ : EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × (ℝ × ℝ)}
    (hu : ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), S.crossingCoord B B' x),
      S.separation4 B B' w.1 w.2 = 0 → ψ w.1 = w.2) :
    ∀ᶠ w in 𝓝 ((0 : EuclideanSpace ℝ (Fin 2)), S.corePair (B, B', x)),
      (S.owner B).depthMap (w.2.1, 0) = (S.owner B').depthMap (w.2.2, w.1) →
        (spherePoint (ψ w.1).1, spherePoint (ψ w.1).2) = w.2 := by
  have hm := S.tendsto_coords B B' x
  have hval := ((continuous_snd.tendsto' ((0 : EuclideanSpace ℝ (Fin 2)), S.crossingCoord B B' x)
    (S.crossingCoord B B' x) rfl).eventually
      (((continuous_fst.tendsto' (S.crossingCoord B B' x) _ rfl).eventually
        (S.eventually_valid B habs x.2.1)).and
      ((continuous_snd.tendsto' (S.crossingCoord B B' x) _ rfl).eventually
        (S.eventually_valid B' habs x.2.2))))
  have hpos : ∀ᶠ w : EuclideanSpace ℝ (Fin 2) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 in 𝓝 (0, S.corePair (B, B', x)),
      0 < ((S.owner B').point (w.2.2, w.1)).2 :=
    ((continuous_snd.comp ((S.owner B').contMDiff_point.continuous.comp
      ((continuous_snd.comp continuous_snd).prodMk continuous_fst))).continuousAt
        (x := ((0 : EuclideanSpace ℝ (Fin 2)), S.corePair (B, B', x)))).eventually
      (eventually_gt_nhds (show (0 : ℝ) <
        ((S.owner B').point (S.branchPoint B' x.1 x.2.2, 0)).2 from
          (S.owner B').point_zero_snd_pos (hb _) _))
  filter_upwards [hpos, hm.eventually hu, hm.eventually hval] with w hw huniq ⟨⟨hy, hl⟩, hy', hl'⟩ h
  have hpe := eq_of_depthPoint_eq ((S.owner B).point_zero_snd_pos (hb _) _) hw h
  have e1 := spherePoint_localAngle x.2.1
    ((S.owner B).planePart_ne_zero (p := B.1.2) (norm_eq_of_mem_sphere w.2.1) hl)
  have e2 := spherePoint_localAngle x.2.2
    ((S.owner B').planePart_ne_zero (p := B'.1.2) (norm_eq_of_mem_sphere w.2.2) hl')
  rw [huniq ?_, e1, e2]
  simp only [separation4]
  rw [← S.flatten_point_spherePoint B 0 hy.le hl, ← S.flatten_point_spherePoint B' w.1 hy'.le hl',
    e1, e2, hpe, sub_self]

/-- A section gives common points with the sign of its crossing. -/
theorem eventually_section_sign {B B' : S.Branch} (hb : (S.owner B).slope < (S.owner B).base)
    {x : ℝ × ℝ × ℝ} (habs : |x.1| ≤ 3 / 4) {ψ : EuclideanSpace ℝ (Fin 2) → (ℝ × ℝ) × (ℝ × ℝ)}
    (hψ0 : ψ 0 = S.crossingCoord B B' x) (hψc : ContinuousAt ψ 0) {k : ℤ}
    (hψz : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), S.separation4 B B' v (ψ v) = 0 ∧
      ((SignType.sign (jacobian (S.separation4 B B' v) (ψ v)) : SignType) : ℤ) = k) :
    ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (S.owner B).depthMap (spherePoint (ψ v).1, 0) =
        (S.owner B').depthMap (spherePoint (ψ v).2, v) ∧
      Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
        (Manifold.Orientation.euclidean 4) (fun u => (S.owner B).depthMap (u, 0))
        (fun u => (S.owner B').depthMap (u, v)) (spherePoint (ψ v).1) (spherePoint (ψ v).2) =
          depthSign * k := by
  have hval := (hψ0 ▸ hψc.tendsto).eventually
    (((continuous_fst.tendsto' (S.crossingCoord B B' x) _ rfl).eventually
      (S.eventually_valid B habs x.2.1)).and
    ((continuous_snd.tendsto' (S.crossingCoord B B' x) _ rfl).eventually
      (S.eventually_valid B' habs x.2.2)))
  filter_upwards [hψz, hval] with v ⟨hz0, hzs⟩ ⟨⟨hy, hl⟩, hy', hl'⟩
  refine ⟨congrArg depthPoint (flatten.injective ?_), ?_⟩
  · rw [S.flatten_point_spherePoint B 0 hy.le hl, S.flatten_point_spherePoint B' v hy'.le hl']
    exact sub_eq_zero.1 hz0
  · rw [← hzs]
    exact S.intersectionSign_depthMap hb hy hl hy' hl' hz0

/-- **Common points of a core and a small push-off.** Near each crossing of branches there is
exactly one, with the fixed sign times minus the two branch signs times the sign of the crossing,
and there are no others. -/
theorem eventually_pushoff_pairs (hg : S.IsGeneric) (hb : ∀ i, (S.chain i).slope < (S.chain i).base)
    (i j : Fin S.count) {U : S.Branch × S.Branch × ℝ × ℝ × ℝ →
      Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hU : ∀ z ∈ S.crossingIndex hg i j, U z ∈ 𝓝 (S.corePair z)) :
    ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
      ∃ e : S.Branch × S.Branch × ℝ × ℝ × ℝ →
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        InjOn e (S.crossingIndex hg i j) ∧
        (∀ q, (S.chain i).depthMap (q.1, 0) = (S.chain j).depthMap (q.2, v) ↔
          ∃ z ∈ S.crossingIndex hg i j, e z = q) ∧
        ∀ z ∈ S.crossingIndex hg i j, e z ∈ U z ∧
          Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
            (Manifold.Orientation.euclidean 4) (fun u => (S.chain i).depthMap (u, 0))
            (fun u => (S.chain j).depthMap (u, v)) (e z).1 (e z).2 =
          depthSign * -(S.branchSign z.1 * S.branchSign z.2.1 *
            crossingSign (S.movie z.1) (S.movie z.2.1) z.2.2) := by
  classical
  set Z := S.crossingIndex hg i j with hZ
  have hsec : ∀ z ∈ Z, _ := fun z hz => S.exists_section hg ((S.mem_crossingIndex hg).1 hz).2.2
  choose! ψ hψ0 hψc hψz hψu using hsec
  set e : EuclideanSpace ℝ (Fin 2) → S.Branch × S.Branch × ℝ × ℝ × ℝ → _ :=
    fun v z => (spherePoint (ψ z v).1, spherePoint (ψ z v).2) with he
  have he0 : ∀ z ∈ Z, e 0 z = S.corePair z := fun z hz => by
    simp only [he, hψ0 z hz, crossingCoord, S.spherePoint_branchCoord]
    rfl
  have hec : ∀ z ∈ Z, ContinuousAt (fun v => e v z) 0 := fun z hz =>
    (continuous_spherePoint.continuousAt.comp (continuous_fst.continuousAt.comp (hψc z hz))).prodMk
      (continuous_spherePoint.continuousAt.comp (continuous_snd.continuousAt.comp (hψc z hz)))
  have habs : ∀ z ∈ Z, |z.2.2.1| ≤ 3 / 4 := fun z hz => by
    obtain ⟨-, -, ⟨hc, -⟩, -⟩ := (S.mem_crossingIndex hg).1 hz
    exact abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  -- near zero the only common points are those of the sections
  have hcover : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ q ∈ (univ : Set
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (S.chain i).depthMap (q.1, 0) = (S.chain j).depthMap (q.2, v) → v ≠ 0 →
        ∃ z ∈ Z, e v z = q := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun q _ => ?_
    by_cases hq : (S.chain i).point (q.1, 0) ≠ (S.chain j).point (q.2, 0) ∨ i = j ∧ q.1 = q.2
    · filter_upwards [S.eventually_depthMap_ne hb i j q hq] with w hw h hne
      exact absurd h (hw hne)
    obtain ⟨hq, hd⟩ := not_or.1 hq
    obtain ⟨B, B', x, hx, hBi, hBj, hu, hu'⟩ :=
      S.exists_crossing_of_point_eq (not_not.1 hq) (not_and_or.1 hd)
    subst hBi hBj
    have hz : (B, B', x) ∈ Z := (S.mem_crossingIndex hg).2 ⟨rfl, rfl, hx⟩
    have hqz : q = S.corePair (B, B', x) := Prod.ext hu.symm hu'.symm
    rw [hqz]
    have hev := S.eventually_eq_section (B := B) (B' := B') (x := x) hb (habs (B, B', x) hz)
      (hψu (B, B', x) hz)
    filter_upwards [hev] with w hw h _
    exact ⟨(B, B', x), hz, hw h⟩
  -- and these are distinct and have the asserted signs
  have hgood : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ z ∈ Z,
      e v z ∈ U z ∧ (∀ z' ∈ Z, z' ≠ z → e v z ≠ e v z') ∧
      (S.chain i).depthMap ((e v z).1, 0) = (S.chain j).depthMap ((e v z).2, v) ∧
      Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
        (Manifold.Orientation.euclidean 4) (fun u => (S.chain i).depthMap (u, 0))
        (fun u => (S.chain j).depthMap (u, v)) (e v z).1 (e v z).2 =
      depthSign * -(S.branchSign z.1 * S.branchSign z.2.1 *
        crossingSign (S.movie z.1) (S.movie z.2.1) z.2.2) := by
    rw [eventually_all_finset]
    intro z hz
    have h1 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), e v z ∈ U z :=
      (hec z hz).eventually_mem (show U z ∈ 𝓝 (e 0 z) by rw [he0 z hz]; exact hU z hz)
    have h2 : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ z' ∈ Z, z' ≠ z → e v z ≠ e v z' := by
      rw [eventually_all_finset]
      intro z' hz'
      by_cases hzz : z' = z
      · exact Eventually.of_forall fun _ h => absurd hzz h
      · have hne : e 0 z ≠ e 0 z' := fun h => by
          rw [he0 z hz, he0 z' hz'] at h
          exact hzz (S.injOn_corePair hg i j hz' hz h.symm)
        filter_upwards [((hec z hz).prodMk (hec z' hz')).eventually
          ((isClosed_diagonal.isOpen_compl).mem_nhds hne)] with v hv _ using hv
    obtain ⟨hi, hj, -⟩ := (S.mem_crossingIndex hg).1 hz
    have h3 := S.eventually_section_sign (B := z.1) (B' := z.2.1) (x := z.2.2) (hb _) (habs z hz)
      (hψ0 z hz) (hψc z hz) (hψz z hz)
    obtain ⟨B, B', x⟩ := z
    simp only at hi hj
    subst hi hj
    filter_upwards [h1, h2, h3] with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [nhdsWithin_le_nhds hcover, nhdsWithin_le_nhds hgood, self_mem_nhdsWithin]
    with v hcov hg' hv
  refine ⟨e v, fun z hz z' hz' h => ?_, fun q => ⟨fun h => hcov q trivial h hv, ?_⟩,
    fun z hz => ⟨(hg' z hz).1, (hg' z hz).2.2.2⟩⟩
  · by_contra hne
    exact (hg' z hz).2.1 z' hz' (Ne.symm hne) h
  · rintro ⟨z, hz, rfl⟩
    exact (hg' z hz).2.2.1

end ChainSystem

end Knot.AlexanderOne.Chain
