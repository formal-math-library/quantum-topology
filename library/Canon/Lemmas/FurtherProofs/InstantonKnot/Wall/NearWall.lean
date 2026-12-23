/-
Anti-self-dual connections over the product of a sphere and a torus of almost equal areas.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Classification
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ProductCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SphereBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Splitting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Stretch

/-!
# Solutions near the wall

The product of a round sphere and a flat torus of the same area carries a bundle which is odd on
both factors.  Over it every anti-self-dual connection is reducible.  If the area of the torus is
smaller, the curvature of the anti-self-dual connections is almost constant; if it is larger, there
are none.

## Main definition

* `FurtherProofs.InstantonKnot.wallStretch`: the metrics with other areas of the torus.

## Main results

* `FurtherProofs.InstantonKnot.equation_wallStretch_eq_zero_iff`: the equation.
* `FurtherProofs.InstantonKnot.integral_sq_le_of_equation`: the curvature is almost constant.
* `FurtherProofs.InstantonKnot.nonneg_of_equation`: the case without solutions.
* `FurtherProofs.InstantonKnot.exists_isGaugeEquivalent_of_isSolution`: the case of equal areas.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- **The curvature of the connection of a line bundle** on the bundle of quaternion algebras. -/
theorem LineBundle.curvature_localForm_zero (L : LineBundle T) {k : T.Index} (x : T.piece k)
    (i j : Fin n) : PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k)
      (L.toQuaternionBundle.localForm k 0) i j x =
        (L.gaugeCurvature k i j x / 2) • ((Complex.I : ℂ) : ℍ[ℝ]) := by
  let J : ℝ →L[ℝ] ℍ[ℝ] :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight ((2⁻¹ : ℝ) • ((Complex.I : ℂ) : ℍ[ℝ]))
  have hJ (r : ℝ) : J r = (r / 2) • ((Complex.I : ℂ) : ℍ[ℝ]) := by
    rw [div_eq_mul_inv, mul_smul]
    rfl
  have h1 (i : Fin n) : L.toQuaternionBundle.localForm k 0 i =
      fun y : T.piece k => J (L.gaugeRate k i y) := by
    funext y
    simp only [QuaternionBundle.localForm, L.potential_toQuaternionBundle, hJ, gaugeRate,
      Pi.zero_apply, PiLp.zero_apply, map_zero, add_zero, Finset.sum_smul, Finset.sum_div,
      smul_smul, mul_div_assoc, smul_eq_mul]
  have h2 (i : Fin n) : MDifferentiableAt I 𝓘(ℝ) (L.gaugeRate k i) x :=
    ((L.contMDiffOn_rate k i).contMDiffAt
      ((T.isOpen_source k).mem_nhds x.2)).mdifferentiableAt (by simp)
  have h3 (i j : Fin n) : frameDeriv (T.gaugeFrame k) i (L.toQuaternionBundle.localForm k 0 j) x =
      J (frameDeriv (T.gauge k) i (L.gaugeRate k j) x) := by
    rw [h1]
    exact (MetricFrame.frameDeriv_gaugeFrame_eq (f := fun y => J (L.gaugeRate k j y))
      (J.mdifferentiableAt.comp (x : M) (h2 j)) i).trans (frameDeriv_clm_apply _ i J (h2 j))
  have h4 : ⁅L.toQuaternionBundle.localForm k 0 i x, L.toQuaternionBundle.localForm k 0 j x⁆ =
      0 := by
    simp only [h1, hJ, Ring.lie_def, smul_mul_smul_comm, mul_comm (L.gaugeRate k j x / 2), sub_self]
  rw [PropertyP.curvature, PropertyP.extDeriv, h3, h3, h4, ← hJ, LineBundle.gaugeCurvature, map_sub,
    map_sub, map_sum, add_zero]
  refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
  rw [T.structureFunction_gaugeFrame, h1, ← smul_eq_mul, map_smul]

end LineBundle

/-- The product of the sphere and the torus is a product of a surface and a flat plane. -/
theorem isSurfaceTimesPlane_wallFrame : wallFrame.IsSurfaceTimesPlane 4 :=
  MetricFrame.isSurfaceTimesPlane_prod (fun _ _ hk => riemann_roundSphere hk)
    (fun _ _ hl => turn_squareTorus hl) fun _ _ hl i j m => connection_squareTorus hl i j m

/-- The metrics for which lengths along the torus are divided by `exp r`. -/
def wallStretch (r : ℝ) : wallFrame.Stretch :=
  isSurfaceTimesPlane_wallFrame.planeStretch (exp_pos r)

theorem isSmoothFamily_wallStretch : MetricFrame.IsSmoothFamily wallStretch := fun k i j => by
  have h1 : ContDiff ℝ ∞ fun r : ℝ => Matrix.diagonal ![1, 1, exp r, exp r] i j := by
    fin_cases i <;> fin_cases j <;> simp [contDiff_const, contDiff_exp]
  refine (h1.contMDiff.comp contMDiff_fst).contMDiffOn.congr fun z hz => ?_
  obtain ⟨a, b, hab, h⟩ := isSurfaceTimesPlane_wallFrame.exists_turn_eq hz.2
  have h2 : (wallStretch z.1).toFun z.2 = Matrix.diagonal ![1, 1, exp z.1, exp z.1] := rfl
  rw [MetricFrame.Stretch.turned, h, h2, Matrix.mul_apply, Function.comp_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_four]
  generalize exp z.1 = s
  clear h h2 h1 hz
  fin_cases i <;> fin_cases j <;> simp <;> grind

variable {A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace} {r : ℝ}

/-- The curvature in the orthonormal frames of the other metrics. -/
theorem curvature_wallStretch (hA : wallBundle.IsConnection A) (i j : Fin 4)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    (wallBundle.stretch (wallStretch r)).curvature ((wallStretch r).components A) i j x =
      ((![1, 1, exp r, exp r] : Fin 4 → ℝ) i * (![1, 1, exp r, exp r] : Fin 4 → ℝ) j) •
        wallBundle.curvature A i j x := by
  rw [wallBundle.curvature_stretch (wallStretch r) (hA.1.isSmoothAt x)]
  simp [PropertyP.rotated, wallStretch, MetricFrame.IsSurfaceTimesPlane.planeStretch,
    Matrix.diagonal_apply, ite_smul]

/-- The equation of anti-self-duality in the components of the first metric. -/
theorem equation_wallStretch_eq_zero_iff (hA : wallBundle.IsConnection A) :
    wallBundle.theory.equation (wallStretch r) A = 0 ↔ ∀ x,
      wallBundle.curvature A 0 1 x + exp r ^ 2 • wallBundle.curvature A 2 3 x = 0 ∧
      wallBundle.curvature A 0 2 x + wallBundle.curvature A 3 1 x = 0 ∧
      wallBundle.curvature A 0 3 x + wallBundle.curvature A 1 2 x = 0 := by
  have h1 (a b : ℍ[ℝ]) : exp r • a + exp r • b = 0 ↔ a + b = 0 := by
    rw [← smul_add, smul_eq_zero_iff_right (exp_ne_zero r)]
  refine funext_iff.trans (forall_congr' fun x => ?_)
  have h2 : wallBundle.theory.equation (wallStretch r) A x = 0 ↔
      ∀ i, (wallBundle.stretch (wallStretch r)).selfDualCurvature
        ((wallStretch r).components A) i x = 0 :=
    ⟨fun h i => congrArg (fun v : FormSpace => v i.succ) h, fun h => PiLp.ext (Fin.cases rfl h)⟩
  refine h2.trans (Fin.forall_fin_succ.trans (and_congr ?_ (Fin.forall_fin_two.trans
    (and_congr ?_ ?_)))) <;>
    simp [QuaternionBundle.selfDualCurvature, PropertyP.selfDual, curvature_wallStretch hA, h1, sq]

/-- The curvature of the bundle in a gauge. -/
private theorem gaugeCurvature_eq {k : wallFrame.Index}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2} (hk : x ∈ wallFrame.source k)
    (i j : Fin 4) : LineBundle.gaugeCurvature (T := wallFrame) (hopfLine.prod squareLine) k i j x =
      2 * (planeForm 0 1 i j - planeForm 2 3 i j) := by
  have h := (LineBundle.hasConstantCurvature_prod (c₁ := 2) (c₂ := 2)
    (fun _ _ hk => (gaugeCurvature_hopfLine hk).trans (by simp))
    fun _ _ hl => (gaugeCurvature_squareLine hl).trans (by simp)).gaugeCurvature hk i j 1
  have h1 := LineBundle.gaugeCurvature_toMetricBundle (T := wallFrame)
    (L := hopfLine.prod squareLine) hk i j 1
  have h2 := congrArg Complex.im (h1.symm.trans h)
  simp at h2
  linarith

/-- The volume of the product. -/
theorem volume_wallFrame : wallFrame.volume.real univ = π ^ 2 := by
  have h : wallFrame.volume = roundSphere.volume.prod squareTorus.volume :=
    MetricFrame.volume_prod roundSphere squareTorus
  rw [h, ← univ_prod_univ, measureReal_prod_prod, volume_roundSphere, volume_squareTorus, sq]

private theorem integrable_chargeDensity (hA : wallBundle.IsConnection A) :
    Integrable (wallBundle.chargeDensity A) wallFrame.volume :=
  (QuaternionBundle.continuous_chargeDensity hA).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **The charge** of all connections is the volume. -/
private theorem integral_chargeDensity (hA : wallBundle.IsConnection A) :
    ∫ x, wallBundle.chargeDensity A x ∂wallFrame.volume = π ^ 2 := by
  have h0 := wallBundle.isConnection_zero
  have h1 (x) : wallBundle.chargeDensity 0 x = 1 := by
    set k := wallFrame.index x
    have h2 (i j : Fin 4) : PropertyP.curvature (wallFrame.isLocalFrameOn_gaugeFrame k)
        (wallBundle.localForm k 0) i j ⟨x, wallFrame.mem_source_index x⟩ =
          (planeForm 0 1 i j - planeForm 2 3 i j) • ((Complex.I : ℂ) : ℍ[ℝ]) := by
      refine (LineBundle.curvature_localForm_zero (T := wallFrame) (hopfLine.prod squareLine) _ i
        j).trans ?_
      rw [gaugeCurvature_eq (wallFrame.mem_source_index x), mul_div_cancel_left₀ _ two_ne_zero]
    rw [← QuaternionBundle.chargeDensity_localForm h0 (k := k) ⟨x, wallFrame.mem_source_index x⟩,
      PropertyP.chargeDensity]
    simp only [h2, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_coeComplex,
      Fin.sum_univ_three]
    simp [planeForm]
  have h2 := QuaternionBundle.integral_chargeDensity_sub_eq_zero h0 hA
    (HasCompactSupport.of_compactSpace _)
  simp only [h1] at h2
  rw [integral_sub (integrable_chargeDensity hA) (integrable_const _), integral_const,
    volume_wallFrame, smul_eq_mul, mul_one, sub_eq_zero] at h2
  exact h2.2

/-- The mean of the curvature along the spheres. -/
private theorem le_integral_norm_curvature (hA : wallBundle.IsConnection A) :
    π ^ 2 ≤ ∫ x, ‖wallBundle.curvature A 0 1 x‖ ∂wallFrame.volume := by
  have h := pi_mul_volume_le_integral_norm_curvature squareLine hA
  rwa [volume_squareTorus, ← sq] at h

/-- The distance from constant curvature. -/
private theorem sq_eq_of_equation (hA : wallBundle.IsConnection A)
    (h : wallBundle.theory.equation (wallStretch r) A = 0)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    (‖wallBundle.curvature A 0 1 x‖ - 1) ^ 2 + exp r ^ 2 *
      (‖wallBundle.curvature A 0 2 x‖ ^ 2 + ‖wallBundle.curvature A 0 3 x‖ ^ 2) =
        exp r ^ 2 * wallBundle.chargeDensity A x - 2 * ‖wallBundle.curvature A 0 1 x‖ + 1 := by
  obtain ⟨ha, hb, hc⟩ := (equation_wallStretch_eq_zero_iff hA).1 h x
  have h1 : exp r ^ 2 * ⟪wallBundle.curvature A 0 1 x, wallBundle.curvature A 2 3 x⟫ =
      -‖wallBundle.curvature A 0 1 x‖ ^ 2 := by
    rw [← real_inner_smul_right, eq_neg_of_add_eq_zero_right ha, inner_neg_right,
      real_inner_self_eq_norm_sq]
  have h2 : wallBundle.chargeDensity A x =
      -(⟪wallBundle.curvature A 0 1 x, wallBundle.curvature A 2 3 x⟫ +
        ⟪wallBundle.curvature A 0 2 x, wallBundle.curvature A 3 1 x⟫ +
        ⟪wallBundle.curvature A 0 3 x, wallBundle.curvature A 1 2 x⟫) :=
    congrArg Neg.neg (Fin.sum_univ_three _)
  rw [h2, eq_neg_of_add_eq_zero_right hb, eq_neg_of_add_eq_zero_right hc, inner_neg_right,
    inner_neg_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linear_combination h1

private theorem integrable_norm_curvature (hA : wallBundle.IsConnection A) :
    Integrable (fun x => ‖wallBundle.curvature A 0 1 x‖) wallFrame.volume :=
  .of_integral_ne_zero ((pow_pos pi_pos 2).trans_le (le_integral_norm_curvature hA)).ne'

theorem integrable_sq_of_equation (hA : wallBundle.IsConnection A)
    (h : wallBundle.theory.equation (wallStretch r) A = 0) :
    Integrable (fun x => (‖wallBundle.curvature A 0 1 x‖ - 1) ^ 2 + exp r ^ 2 *
      (‖wallBundle.curvature A 0 2 x‖ ^ 2 + ‖wallBundle.curvature A 0 3 x‖ ^ 2))
        wallFrame.volume := by
  simp only [sq_eq_of_equation hA h]
  exact (((integrable_chargeDensity hA).const_mul _).sub
    ((integrable_norm_curvature hA).const_mul _)).add (integrable_const _)

/-- **Anti-self-dual connections over almost equal areas** almost have constant curvature. -/
theorem integral_sq_le_of_equation (hA : wallBundle.IsConnection A)
    (h : wallBundle.theory.equation (wallStretch r) A = 0) :
    ∫ x, ((‖wallBundle.curvature A 0 1 x‖ - 1) ^ 2 + exp r ^ 2 *
      (‖wallBundle.curvature A 0 2 x‖ ^ 2 + ‖wallBundle.curvature A 0 3 x‖ ^ 2)) ∂wallFrame.volume ≤
        (exp r ^ 2 - 1) * π ^ 2 := by
  have h1 := le_integral_norm_curvature hA
  have h2 := (integrable_norm_curvature hA).const_mul 2
  have h3 := (integrable_chargeDensity hA).const_mul (exp r ^ 2)
  have h4 : Integrable (fun x => exp r ^ 2 * wallBundle.chargeDensity A x -
    2 * ‖wallBundle.curvature A 0 1 x‖) wallFrame.volume := h3.sub h2
  simp only [sq_eq_of_equation hA h]
  rw [integral_add h4 (integrable_const _), integral_sub h3 h2, integral_const_mul,
    integral_const_mul, integral_chargeDensity hA, integral_const, volume_wallFrame, smul_eq_mul]
  linarith

/-- **There is no anti-self-dual connection** if the torus is larger than the sphere. -/
theorem nonneg_of_equation (hA : wallBundle.IsConnection A)
    (h : wallBundle.theory.equation (wallStretch r) A = 0) : 0 ≤ r := by
  have h1 := (integral_nonneg fun x => by positivity).trans (integral_sq_le_of_equation hA h)
  have h2 : 1 ≤ exp r ^ 2 := by nlinarith [sq_pos_of_pos pi_pos]
  exact one_le_exp_iff.1 ((one_le_sq_iff₀ (exp_pos r).le).1 h2)

/-- **All anti-self-dual connections over equal areas are reducible.** -/
theorem exists_isGaugeEquivalent_of_isSolution (hA : wallBundle.IsSolution 0 A) :
    ∃ θ, wallBundle.IsGaugeEquivalent A (wallForm θ) := by
  obtain ⟨σ, hσ, h1, h2, h3⟩ := isSurfaceTimesPlane_wallFrame.exists_parallel hA one_pos
    (by rw [volume_wallFrame, one_mul]; exact le_integral_norm_curvature hA.isConnection)
    (by rw [volume_wallFrame, one_pow, one_mul, integral_chargeDensity hA.isConnection])
  exact exists_isGaugeEquivalent_wallForm hA.isConnection hσ h1 h2 fun i j x => by
    rw [h3, one_mul]

end FurtherProofs.InstantonKnot
