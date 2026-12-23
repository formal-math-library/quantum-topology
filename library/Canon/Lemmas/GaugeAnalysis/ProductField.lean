/-
A product structure on the standard cobordism of the excision of two three-tori.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.GaugeAnalysis.ProductFieldAtlas
import Canon.Lemmas.GaugeAnalysis.BifoldSigns

/-!
# A product structure on the standard cobordism of two three-tori

In the coordinates `(t, c, a, b)` of the first piece let `J ∂t = f(c) ∂c` and `J ∂a = ∂b`, for the
speed `f` of the collars, and in the coordinates `(x, y, a, b)` of the band of the neck let
`J ∂x = ∂y` and `J ∂a = ∂b`.  The passage between the two pieces carries one to the other, and
the metric `4 √(1 + s²) (dx² + dy²) + da² + db²`, `s = 2 x y`, to `ρ (dt² + dc² / f²) + da² + db²`.
So an actual standard cobordism carries a structure that continues the vertical field of the two
three-tori along the lines and is a product near the core of the neck.

## Main results

* `GaugeAnalysis.ProductField.isCarriedAlong_complexField`: it continues the vertical field.
* `GaugeAnalysis.ProductField.isNearCore_complexField`: it is a product near the core.
* `GaugeAnalysis.ProductField.exists_productField`: such a standard cobordism exists.
-/

noncomputable section

namespace GaugeAnalysis.ProductField

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision FarTopology.Excision.TorusModel FarTopology.Excision.TorusFields
open FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair

/-! ### Matrices -/

/-- The structure with `J e₀ = f e₁` and `J e₂ = e₃`. -/
def structureMatrix (f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -f⁻¹, 0, 0; f, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The metric `ρ (dx₀² + dx₁² / f²) + dx₂² + dx₃²`. -/
def gramMatrix (ρ f : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![ρ, ρ * f⁻¹ ^ 2, 1, 1]

/-- The squared factor by which the first piece is shrunk at the time `t` and the height angle
`c`: it is `(t² + s²) / (1 + s²)` for `c = 2 arctan s`. -/
def shrink (t c : ℝ) : ℝ := t ^ 2 * (1 + Real.cos c) / 2 + (1 - Real.cos c) / 2

/-- The factor of the metric along the plane in a chart. -/
def weight : ChartIndex → Coord 4 → ℝ
  | .inl _, x => (Real.sqrt (shrink (x 0) (x 1)))⁻¹
  | .inr _, x => 4 * Real.sqrt (1 + (2 * x 0 * x 1) ^ 2)

/-- The speed of the second coordinate against the first in a chart. -/
def speed : ChartIndex → Coord 4 → ℝ
  | .inl _, x => collarSpeed.toFun (x 1)
  | .inr _, _ => 1

/-- Off the tori the first piece is shrunk by a positive factor. -/
theorem shrink_pos {t c : ℝ} (hc : Circle.exp c ≠ 1) : 0 < shrink t c := by
  have h : Real.cos c ≠ 1 := fun h => by
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff c).1 h
    exact hc (Circle.exp_eq_one.2 ⟨m, hm.symm⟩)
  have h1 := lt_of_le_of_ne (Real.cos_le_one c) h
  have h2 := Real.neg_one_le_cos c
  have : 0 ≤ t ^ 2 * (1 + Real.cos c) := mul_nonneg (sq_nonneg t) (by linarith)
  unfold shrink
  linarith

/-- The factor of the metric is positive. -/
theorem weight_pos : ∀ i, ∀ x ∈ chartDomain i, 0 < weight i x
  | .inl _, _, hx => inv_pos.2 (Real.sqrt_pos.2 (shrink_pos hx.2))
  | .inr _, _, _ => mul_pos four_pos (Real.sqrt_pos.2 (by positivity))

/-- The speed is positive. -/
theorem speed_pos : ∀ i x, 0 < speed i x
  | .inl _, _ => collarSpeed.pos _
  | .inr _, _ => one_pos

/-- The factor of the metric is smooth. -/
theorem contDiffOn_weight : ∀ i, ContDiffOn ℝ ∞ (weight i) (chartDomain i)
  | .inl i => by
    have h : ContDiff ℝ ∞ fun x : Coord 4 => shrink (x 0) (x 1) := by
      have hc : ContDiff ℝ ∞ fun x : Coord 4 => Real.cos (x 1) :=
        Real.contDiff_cos.comp (by fun_prop)
      unfold shrink
      fun_prop
    exact (h.contDiffOn.sqrt fun x hx => (shrink_pos hx.2).ne').inv fun x hx =>
      (Real.sqrt_pos.2 (shrink_pos hx.2)).ne'
  | .inr _ => (contDiff_const.mul (ContDiff.sqrt (by fun_prop) fun x => by positivity)).contDiffOn

/-- The speed is smooth. -/
theorem contDiff_speed : ∀ i, ContDiff ℝ ∞ (speed i)
  | .inl _ => collarSpeed.contDiff.comp (by fun_prop)
  | .inr _ => contDiff_const

/-- The square of the structure is `-1`. -/
theorem structureMatrix_sq {f : ℝ} (hf : f ≠ 0) : structureMatrix f * structureMatrix f = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [structureMatrix, Matrix.mul_apply, Fin.sum_univ_four, hf]

/-- The structure is orthogonal for the metric. -/
theorem structureMatrix_orthogonal {ρ f : ℝ} (hf : f ≠ 0) :
    (structureMatrix f)ᵀ * gramMatrix ρ f * structureMatrix f = gramMatrix ρ f := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [structureMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp

/-- The structure induces the orientation of the coordinates. -/
theorem structureMatrix_positive {f : ℝ} (hf : 0 < f) (v u : Fin 4 → ℝ) :
    0 ≤ (Matrix.of ![v, structureMatrix f *ᵥ v, u, structureMatrix f *ᵥ u]).det := by
  have key : (Matrix.of ![v, structureMatrix f *ᵥ v, u, structureMatrix f *ᵥ u]).det =
      f * ((v 0 * u 2 - f⁻¹ * v 1 * u 3 - v 2 * u 0 + f⁻¹ * v 3 * u 1) ^ 2 +
        (v 0 * u 3 + f⁻¹ * v 1 * u 2 - f⁻¹ * v 2 * u 1 - v 3 * u 0) ^ 2) := by
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, structureMatrix, dotProduct,
      Fin.succAbove]
    field_simp
    ring
  rw [key]
  positivity

/-! ### Jacobians and changes of coordinates -/

/-- The differential is the Jacobian matrix applied to the components. -/
theorem fderiv_apply_eq_jacobian {n : ℕ} (ψ : Coord n → Coord n) (x v : Coord n) :
    fderiv ℝ ψ x v = WithLp.toLp 2 (jacobian ψ x *ᵥ fun μ => v μ) := by
  ext ν
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp [map_sum, jacobian, Matrix.mulVec, dotProduct, mul_comm]

/-- A change of coordinates that changes them by whole turns has the identity as Jacobian. -/
theorem jacobian_eq_one {n : ℕ} {U : Set (Coord n)} {r : Coord n} {ψ : Coord n → Coord n}
    (hU : IsOpen U) (hr : r ∈ U) (hψ : ContinuousOn ψ U)
    (h : ∀ q ∈ U, ∀ m, Circle.exp (ψ q m) = Circle.exp (q m)) : jacobian ψ r = 1 := by
  ext a b
  simp [jacobian, fderiv_eq_of_exp_eq (φ := fun q => q) hU hr hψ continuousOn_id h,
    Matrix.one_apply]

/-- The Jacobian matrix of the passage from the neck to the first piece. -/
theorem jacobian_overlap (z : Coord 4) :
    jacobian overlap z = !![2 * z 0, -(2 * z 1), 0, 0;
      4 * z 1 / (1 + (2 * z 0 * z 1) ^ 2), 4 * z 0 / (1 + (2 * z 0 * z 1) ^ 2), 0, 0;
      0, 0, 1, 0; 0, 0, 0, 1] := by
  have hp : ∀ m : Fin 4, HasFDerivAt (fun y : Coord 4 => y m)
      (EuclideanSpace.proj m : Coord 4 →L[ℝ] ℝ) z := fun m =>
    (EuclideanSpace.proj m : Coord 4 →L[ℝ] ℝ).hasFDerivAt
  ext a b
  have e : jacobian overlap z a b =
      fderiv ℝ (fun y => overlap y a) z (EuclideanSpace.single b 1) := by
    rw [show (fun y => overlap y a) = (EuclideanSpace.proj a : Coord 4 →L[ℝ] ℝ) ∘ overlap from rfl,
      ((EuclideanSpace.proj a : Coord 4 →L[ℝ] ℝ).hasFDerivAt.comp z
        (contDiff_overlap.differentiable (by simp) z).hasFDerivAt).fderiv]
    rfl
  rw [e]
  fin_cases a
  · have h : HasFDerivAt (fun y => overlap y 0) _ z := ((hp 0).pow 2).sub ((hp 1).pow 2)
    simp only [Fin.zero_eta, h.fderiv]
    fin_cases b <;> simp
  · have h : HasFDerivAt (fun y => overlap y 1) _ z :=
      ((((hp 0).const_mul 2).mul (hp 1)).arctan).const_mul 2
    simp only [Fin.mk_one, h.fderiv]
    fin_cases b <;> simp <;> field_simp <;> ring
  · have h : HasFDerivAt (fun y => overlap y 2) _ z := hp 2
    simp only [Fin.reduceFinMk, h.fderiv]
    fin_cases b <;> simp
  · have h : HasFDerivAt (fun y => overlap y 3) _ z := hp 3
    simp only [Fin.reduceFinMk, h.fderiv]
    fin_cases b <;> simp

/-- At points of the band off the rays the passage carries the metric and the structure of the
neck to those of the first piece. -/
theorem overlap_matrices (k : Fin 2 × Coord 4) (c : Coord 4) {z : Coord 4}
    (hz : |2 * z 0 * z 1| < 1) (h0 : 2 * z 0 * z 1 ≠ 0) :
    (jacobian overlap z)ᵀ *
        gramMatrix (weight (.inl k) (overlap z)) (speed (.inl k) (overlap z)) *
        jacobian overlap z = gramMatrix (weight (.inr c) z) (speed (.inr c) z) ∧
      jacobian overlap z * structureMatrix (speed (.inr c) z) =
        structureMatrix (speed (.inl k) (overlap z)) * jacobian overlap z := by
  have e1 : overlap z 1 = 2 * Real.arctan (2 * z 0 * z 1) := rfl
  have e0 : overlap z 0 = z 0 ^ 2 - z 1 ^ 2 := rfl
  simp only [weight, speed, e0, e1]
  have hd : (0 : ℝ) < 1 + (2 * z 0 * z 1) ^ 2 := by positivity
  have hcos : Real.cos (2 * Real.arctan (2 * z 0 * z 1)) =
      2 / (1 + (2 * z 0 * z 1) ^ 2) - 1 := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    ring
  have hf : collarSpeed.toFun (2 * Real.arctan (2 * z 0 * z 1)) =
      2 / (1 + (2 * z 0 * z 1) ^ 2) := by
    rw [collarSpeed_near, hcos]
    · ring
    · rw [hcos, sub_nonneg, one_le_div₀ hd]
      linarith [(sq_lt_one_iff_abs_lt_one _).2 hz]
  have hn : 0 < z 0 ^ 2 + z 1 ^ 2 := by
    have hx : z 0 ≠ 0 := fun h => h0 (by simp [h])
    positivity
  have hs : Real.sqrt (shrink (z 0 ^ 2 - z 1 ^ 2) (2 * Real.arctan (2 * z 0 * z 1))) =
      (z 0 ^ 2 + z 1 ^ 2) / Real.sqrt (1 + (2 * z 0 * z 1) ^ 2) := by
    have e : shrink (z 0 ^ 2 - z 1 ^ 2) (2 * Real.arctan (2 * z 0 * z 1)) =
        (z 0 ^ 2 + z 1 ^ 2) ^ 2 / (1 + (2 * z 0 * z 1) ^ 2) := by
      rw [shrink, hcos]
      field_simp
      ring
    rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hn.le]
  rw [hf, hs, jacobian_overlap]
  have hr : Real.sqrt (1 + (2 * z 0 * z 1) ^ 2) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [gramMatrix, structureMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;> ring

/-- The matrices of the first piece depend on the height angle only up to whole turns. -/
theorem body_congr (k l : Fin 2 × Coord 4) {x y : Coord 4} (h0 : x 0 = y 0)
    (h1 : Circle.exp (x 1) = Circle.exp (y 1)) :
    weight (.inl k) x = weight (.inl l) y ∧ speed (.inl k) x = speed (.inl l) y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  refine ⟨?_, ?_⟩
  · simp only [weight, shrink, h0, hm, Real.cos_add_int_mul_two_pi]
  · simp only [speed, hm, collarSpeed.periodic.int_mul m (y 1)]

variable (S : torusExample.StandardCobordism)

/-- Changes of charts carry the metrics and the structures into each other. -/
theorem lift_matrices (i j : ChartIndex) (U : Set (Coord 4)) (ψ : Coord 4 → Coord 4)
    (hl : (atlas S).IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    (jacobian ψ r)ᵀ * gramMatrix (weight j (ψ r)) (speed j (ψ r)) * jacobian ψ r =
        gramMatrix (weight i r) (speed i r) ∧
      jacobian ψ r * structureMatrix (speed i r) =
        structureMatrix (speed j (ψ r)) * jacobian ψ r := by
  obtain ⟨hU, hsub, hmaps, hψ, hc⟩ := hl
  rcases i with ⟨k, c⟩ | c <;> rcases j with ⟨l, d⟩ | d
  · have e : ∀ q ∈ U, bodyParam l (ψ q) = bodyParam k q := fun q hq =>
      S.injOn_body ((bodyParam_mem_iff l _).2 (hmaps hq).2)
        ((bodyParam_mem_iff k q).2 (hsub hq).2) (hc q hq)
    obtain ⟨hw, hs⟩ := body_congr (l, d) (k, c) (congrArg Prod.fst (e r hr))
      ((exp_eq_of_bodyParam_eq (e r hr)).2 1)
    simp [jacobian_eq_one hU hr hψ.continuousOn fun q hq =>
      (exp_eq_of_bodyParam_eq (e q hq)).2, hw, hs]
  · have e : ∀ q ∈ U, q 0 = ψ q 0 ^ 2 - ψ q 1 ^ 2 ∧
        ∀ m, Circle.exp (q m) = Circle.exp (overlap (ψ q) m) := fun q hq =>
      exp_eq_of_body_eq_neck S (hsub hq).2 (hc q hq).symm
    have hM : jacobian overlap (ψ r) * jacobian ψ r = 1 := by
      rw [← jacobian_comp (contDiff_overlap.differentiable (by simp) _)
        ((hψ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hr))]
      exact jacobian_eq_one hU hr (contDiff_overlap.continuous.comp_continuousOn hψ.continuousOn)
        fun q hq m => ((e q hq).2 m).symm
    obtain ⟨hw, hs⟩ := body_congr (k, c) (k, c) ((e r hr).1 : r 0 = overlap (ψ r) 0)
      ((e r hr).2 1)
    obtain ⟨hg, hJ⟩ := overlap_matrices (k, c) d (hmaps hr).2
      (two_mul_ne_zero_of_eq S (hsub hr).2 (hc r hr).symm)
    rw [hw, hs, ← hg]
    set M := jacobian overlap (ψ r)
    set N := jacobian ψ r
    set G := gramMatrix (weight (.inl (k, c)) (overlap (ψ r)))
      (speed (.inl (k, c)) (overlap (ψ r)))
    refine ⟨?_, ?_⟩
    · calc Nᵀ * (Mᵀ * G * M) * N = (M * N)ᵀ * G * (M * N) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = G := by simp [hM]
    · calc N * structureMatrix (speed (.inl (k, c)) (overlap (ψ r)))
          = N * (structureMatrix (speed (.inl (k, c)) (overlap (ψ r))) * M) * N := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hM, Matrix.mul_one]
        _ = (N * M) * structureMatrix (speed (.inr d) (ψ r)) * N := by
            rw [← hJ, ← Matrix.mul_assoc]
        _ = structureMatrix (speed (.inr d) (ψ r)) * N := by
            rw [mul_eq_one_comm.1 hM, Matrix.one_mul]
  · have e : ∀ q ∈ U, ψ q 0 = q 0 ^ 2 - q 1 ^ 2 ∧
        ∀ m, Circle.exp (ψ q m) = Circle.exp (overlap q m) := fun q hq =>
      exp_eq_of_body_eq_neck S (hmaps hq).2 (hc q hq)
    have hj : jacobian ψ r = jacobian overlap r := by
      ext a b
      simp [jacobian, fderiv_eq_of_exp_eq hU hr hψ.continuousOn
        contDiff_overlap.continuous.continuousOn fun q hq => (e q hq).2]
    obtain ⟨hw, hs⟩ := body_congr (l, d) (l, d) ((e r hr).1 : ψ r 0 = overlap r 0) ((e r hr).2 1)
    rw [hj, hw, hs]
    exact overlap_matrices (l, d) c (hsub hr).2
      (two_mul_ne_zero_of_eq S (hmaps hr).2 (hc r hr))
  · have e : ∀ q ∈ U, neckParam (ψ q) = neckParam q := fun q hq => S.injective_neck (hc q hq)
    have h0 : ψ r 0 = r 0 := by simpa [neckParam] using congrArg (fun p => p.2.re) (e r hr)
    have h1 : ψ r 1 = r 1 := by simpa [neckParam] using congrArg (fun p => p.2.im) (e r hr)
    simp [jacobian_eq_one hU hr hψ.continuousOn fun q hq =>
      exp_eq_of_neckParam_eq (e q hq), weight, speed, h0, h1]

/-! ### The metric and the structure -/

/-- The metric of the standard cobordism. -/
def metric : BifoldMetric (atlas S) where
  gram i x := gramMatrix (weight i x) (speed i x)
  contDiffOn_gram i μ ν := by
    have hw := contDiffOn_weight i
    have hs : ContDiffOn ℝ ∞ (fun x => weight i x * (speed i x)⁻¹ ^ 2) (chartDomain i) :=
      hw.mul (((contDiff_speed i).inv fun x => (speed_pos i x).ne').pow 2).contDiffOn
    show ContDiffOn ℝ ∞ _ (chartDomain i)
    fin_cases μ <;> fin_cases ν <;> simp [gramMatrix, Matrix.diagonal] <;>
      first
        | exact contDiffOn_const
        | exact hw
        | simpa [inv_pow] using hs
  posDef_gram i x hx := Matrix.PosDef.diagonal fun m => by
    have := weight_pos i x hx
    have := speed_pos i x
    fin_cases m <;> simp <;> positivity
  gram_lift i j U ψ hl _ hr := (lift_matrices S i j U ψ hl hr).1

/-- The product structure of the standard cobordism. -/
def complexField : ComplexField (metric S) where
  toFun i x := structureMatrix (speed i x)
  contDiffOn_toFun i μ ν := by
    have hs := (contDiff_speed i).contDiffOn (s := chartDomain i)
    have hi : ContDiffOn ℝ ∞ (fun x => -(speed i x)⁻¹) (chartDomain i) :=
      (hs.inv fun x _ => (speed_pos i x).ne').neg
    show ContDiffOn ℝ ∞ _ (chartDomain i)
    fin_cases μ <;> fin_cases ν <;> simp [structureMatrix] <;>
      first
        | exact contDiffOn_const
        | exact hs
        | exact hi
  square i x _ := structureMatrix_sq (speed_pos i x).ne'
  orthogonal i x _ := structureMatrix_orthogonal (speed_pos i x).ne'
  positive i x _ := structureMatrix_positive (speed_pos i x)
  comm_lift i j U ψ hl _ hr := (lift_matrices S i j U ψ hl hr).2

/-- A change of charts carries the differential of one chart to that of the other. -/
theorem mfderiv_chart_lift (i j : ChartIndex) {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (hl : (atlas S).IsLift i j U ψ) {z : Coord 4} (hz : z ∈ U) (v : Coord 4) :
    mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (chartMap S i) z v =
      mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (chartMap S j) (ψ z) (fderiv ℝ ψ z v) := by
  obtain ⟨hU, -, hmaps, hψ, hc⟩ := hl
  have e : chartMap S j ∘ ψ =ᶠ[𝓝 z] chartMap S i := by
    filter_upwards [hU.mem_nhds hz] with q hq using hc q hq
  have h := ((isLocalDiffeomorphAt_chartMap S j (ψ z) (hmaps hz)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp z
      ((hψ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)).hasFDerivAt.hasMFDerivAt
  exact DFunLike.congr_fun (h.congr_of_eventuallyEq e.symm).mfderiv v

/-- A change of charts carries the structure along. -/
theorem fderiv_lift_complexField (i j : ChartIndex) {U : Set (Coord 4)}
    {ψ : Coord 4 → Coord 4} (hl : (atlas S).IsLift i j U ψ) {z : Coord 4} (hz : z ∈ U)
    (v : Coord 4) :
    fderiv ℝ ψ z (WithLp.toLp 2 ((complexField S).toFun i z *ᵥ fun μ => v μ)) =
      WithLp.toLp 2 (structureMatrix (speed j (ψ z)) *ᵥ fun μ => fderiv ℝ ψ z v μ) := by
  rw [fderiv_apply_eq_jacobian, fderiv_apply_eq_jacobian ψ z v]
  show WithLp.toLp 2 (jacobian ψ z *ᵥ (structureMatrix (speed i z) *ᵥ _)) =
    WithLp.toLp 2 (structureMatrix (speed j (ψ z)) *ᵥ (jacobian ψ z *ᵥ _))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, (lift_matrices S i j U ψ hl hz).2]

/-- On an actual standard cobordism the structure takes the direction of time of the first piece
to the vertical field of the two three-tori. -/
theorem isCarriedAlong_complexField :
    IsCarriedAlong S.body torusExample.tori (complexField S)
      (heightField hasTurnLifts_pairAtlas collarSpeed) := by
  rintro i z hz ⟨k, d⟩ x - t hT - he v hv
  set y : Coord 4 := WithLp.toLp 2 ![t, x 2, x 0, x 1] with hy
  have hyx : slicePart y = x := by
    ext m
    fin_cases m <;> simp [hy]
  have e : bodyParam k y = (t, copy k (cover x)) :=
    Prod.ext (by simp [bodyParam, hy]) (congrArg (fun w => copy k (cover w)) hyx)
  have hm : bodyParam k y ∈ (univ : Set ℝ) ×ˢ torusExample.toriᶜ := e ▸ mk_mem_prod trivial hT
  obtain ⟨U, ψ, hU, hzU, hsub, hψz, hmaps, hψ, hc⟩ := (atlas S).exists_lift i (.inl (k, y)) z hz y
    ⟨Metric.mem_ball_self one_pos, (bodyParam_mem_iff k y).1 hm⟩
    (he.trans (congrArg S.body e).symm)
  have hl : (atlas S).IsLift i (.inl (k, y)) U ψ := ⟨hU, hsub, hmaps, hψ, hc⟩
  have hb := S.isLocalDiffeomorphOn_body ⟨_, hm⟩
  have hd : ∀ u : Coord 4, mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (chartMap S (.inl (k, y))) y u =
      mfderiv (ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)) (𝓡 4) S.body (t, copy k (cover x))
        (u 0, mfderiv (𝓡 3) (𝓡 3) (copy k ∘ cover) x (slicePart u)) := fun u => by
    show mfderiv (𝓡 4) (𝓡 4) (S.body ∘ bodyParam k) y u = _
    rw [mfderiv_comp y (hb.mdifferentiableAt (by simp))
      ((contMDiff_bodyParam k y).mdifferentiableAt (by simp))]
    show mfderiv _ _ S.body (bodyParam k y) (mfderiv (𝓡 4) _ (bodyParam k) y u) = _
    rw [mfderiv_bodyParam, hyx, e]
    rfl
  have hinj := (mfderiv_chart_lift S i _ hl hzU v).symm.trans hv
  rw [hψz] at hinj
  have ht : fderiv ℝ ψ z v = EuclideanSpace.single 0 1 := by
    refine (((isLocalDiffeomorphAt_chartMap S (.inl (k, y)) y
      ⟨Metric.mem_ball_self one_pos, (bodyParam_mem_iff k y).1 hm⟩).mfderivToContinuousLinearEquiv
      (by simp)).injective (hinj.trans ((hd _).trans ?_).symm))
    refine congrArg _ (Prod.ext (by simp) ?_)
    rw [show slicePart (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 by
      ext m
      fin_cases m <;> simp]
    exact map_zero _
  refine ⟨1, one_pos, (mfderiv_chart_lift S i _ hl hzU _).trans ?_⟩
  rw [fderiv_lift_complexField S i _ hl hzU, ht, hψz, one_smul]
  refine (hd _).trans (congrArg _ (Prod.ext ?_ ?_))
  · simp [structureMatrix, Matrix.mulVec, dotProduct]
  · refine congrArg (mfderiv (𝓡 3) (𝓡 3) (copy k ∘ cover) x) (coord_ext fun m => ?_)
    fin_cases m <;> simp [structureMatrix, speed, heightField, hy, dotProduct]

/-- On an actual standard cobordism the structure is a product near the core of the neck. -/
theorem isNearCore_complexField : IsNearCore S.neck (complexField S) := by
  choose lift hlift using Circle.exp_surjective
  let D : ℝ → ℝ → EuclideanSpace ℝ (Fin 1) := fun t r => mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t r
  refine ⟨1, one_pos, fun θ w => (D (lift θ.1) (-Function.invFun (D (lift θ.2)) w.2),
    D (lift θ.2) (Function.invFun (D (lift θ.1)) w.1)), fun _ c => Complex.I * c,
    fun _ _ hc => by simp [hc], fun i z hz θ u hu he v => ?_⟩
  have hi : ∀ t : ℝ, Function.Injective (D t) := fun t =>
    ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) t).mfderivToContinuousLinearEquiv
      (by simp)).injective
  obtain ⟨a, b⟩ := θ
  set α := lift a with hα
  set β := lift b with hβ
  set y : Coord 4 := WithLp.toLp 2 ![u.re, u.im, α, β] with hy
  have hp : planePart y = u := Complex.ext (by simp [hy]) (by simp [hy])
  have e : neckParam y = ((a, b), u) :=
    Prod.ext (by simp [neckParam, hy, hα, hβ, hlift]) hp
  have hband : y ∈ chartDomain (.inr y) :=
    ⟨Metric.mem_ball_self one_pos,
      show |2 * y 0 * y 1| < 1 by rwa [← im_sq_planePart, hp]⟩
  obtain ⟨U, ψ, hU, hzU, hsub, hψz, hmaps, hψ, hc⟩ := (atlas S).exists_lift i (.inr y) z hz y
    hband (he.trans (congrArg S.neck e).symm)
  have hl : (atlas S).IsLift i (.inr y) U ψ := ⟨hU, hsub, hmaps, hψ, hc⟩
  have hn := S.isLocalDiffeomorph_neck ((a, b), u)
  have hd : ∀ w : Coord 4, mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) ((atlas S).chart i) z w =
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) S.neck
        ((a, b), u)
        (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) neckParam y (fderiv ℝ ψ z w)) :=
    fun w => by
    refine (mfderiv_chart_lift S i _ hl hzU w).trans ?_
    rw [hψz]
    show mfderiv (𝓡 4) (𝓡 4) (S.neck ∘ neckParam) y _ = _
    rw [mfderiv_comp y ((S.isLocalDiffeomorph_neck _).mdifferentiableAt (by simp))
      ((contMDiff_neckParam y).mdifferentiableAt (by simp))]
    show mfderiv _ _ S.neck (neckParam y) (mfderiv (𝓡 4) _ neckParam y _) = _
    rw [e]
  have hinj := (hn.mfderivToContinuousLinearEquiv (by simp)).injective
  have hJ := fderiv_lift_complexField S i _ hl hzU v
  refine ⟨fun w hw => ?_, fun c hw => ?_⟩
  · have h2 := hinj ((hd v).symm.trans hw)
    rw [mfderiv_neckParam] at h2
    obtain ⟨hθ, hu'⟩ := Prod.ext_iff.1 h2
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hθ
    have h0 : fderiv ℝ ψ z v 0 = 0 := by simpa using congrArg Complex.re hu'
    have h1 : fderiv ℝ ψ z v 1 = 0 := by simpa using congrArg Complex.im hu'
    have ea : Function.invFun (D α) w.1 = fderiv ℝ ψ z v 2 := by
      rw [← ha]; exact Function.leftInverse_invFun (hi _) _
    have eb : Function.invFun (D β) w.2 = fderiv ℝ ψ z v 3 := by
      rw [← hb]; exact Function.leftInverse_invFun (hi _) _
    refine (hd _).trans (congrArg _ ?_)
    rw [mfderiv_neckParam, hJ]
    show _ = ((D α (-Function.invFun (D β) w.2), D β (Function.invFun (D α) w.1)), (0 : ℂ))
    rw [ea, eb]
    refine Prod.ext (Prod.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [structureMatrix, speed, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h1, D] <;>
      rfl
  · have h2 := hinj ((hd v).symm.trans hw)
    rw [mfderiv_neckParam] at h2
    obtain ⟨hθ, hu'⟩ := Prod.ext_iff.1 h2
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hθ
    have h2' : fderiv ℝ ψ z v 2 = 0 := hi _ (ha.trans (map_zero _).symm)
    have h3 : fderiv ℝ ψ z v 3 = 0 := hi _ (hb.trans (map_zero _).symm)
    have h0 : fderiv ℝ ψ z v 0 = c.re := by simpa using congrArg Complex.re hu'
    have h1 : fderiv ℝ ψ z v 1 = c.im := by simpa using congrArg Complex.im hu'
    refine (hd _).trans (congrArg _ ?_)
    rw [mfderiv_neckParam, hJ]
    refine Prod.ext (Prod.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [structureMatrix, speed, Matrix.mulVec, dotProduct, Fin.sum_univ_four, h0, h1, h2',
        h3] <;>
      exact map_zero _

/-- A standard cobordism of the excision of two three-tori exists with a structure that continues
the vertical field along the lines and is a product near the core of the neck: the two conditions
of a product structure hold together. -/
theorem exists_productField :
    ∃ (S : torusExample.StandardCobordism) (A : BifoldAtlas 4 (𝓡 4) S.W S.surface)
      (g : BifoldMetric A) (J : ComplexField g),
      IsCarriedAlong S.body torusExample.tori J
          (heightField hasTurnLifts_pairAtlas collarSpeed) ∧
        IsNearCore S.neck J := by
  obtain ⟨W, _, _, _, _, body, neck, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    exists_standardPieces torusExample
  exact ⟨⟨W, body, neck, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, _, _, complexField _,
    isCarriedAlong_complexField _, isNearCore_complexField _⟩

end GaugeAnalysis.ProductField

end
