/-
The atlas of the empty web in four charts has the orientation of the sphere.
-/
import Canon.Lemmas.GaugeAnalysis.EmptyWebFlat.Atlas
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames

/-!
# The four charts are positive

A point of the sphere is the centre of the rays plus a positive multiple of a linear image of the
pair of squares.  So the determinant of a point and the coordinate vectors of a chart is a positive
multiple of that of the pair and its derivatives, which is positive off the axis.

## Main results

* `GaugeAnalysis.EmptyWebFlat.isPositiveAtlas_flatAtlas`: the atlas is positive.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.SphereModel
open GaugeAnalysis.WebAtlas

noncomputable section

namespace GaugeAnalysis.EmptyWebFlat

variable {r : ℝ}

/-- The direction of a ray, as a linear map. -/
def rayDirMap (r : ℝ) : ℂ × ℂ →L[ℝ] Four :=
  LinearMap.toContinuousLinearMap
    { toFun := rayDir r
      map_add' := fun v w => four_ext fun k => by
        fin_cases k <;> simp [rayDir] <;> ring
      map_smul' := fun c v => four_ext fun k => by
        fin_cases k <;> simp [rayDir] <;> ring }

theorem rayDirMap_apply (r : ℝ) (v : ℂ × ℂ) : rayDirMap r v = rayDir r v := rfl

/-- The determinant of the pair of squares and its three derivatives. -/
theorem det_rayDir_rows (hr : 0 < r) (s : Bool) (q u : ℂ) :
    (Matrix.of fun (a c : Fin 4) => (![rayDir r (twist s (q, u ^ 2)),
      rayDir r (twist s (2 * Complex.I * q, 0)), rayDir r (twist s (0, 2 * u)),
      rayDir r (twist s (0, 2 * u * Complex.I))] : Fin 4 → Four) a c).det =
      4 / slant r * Complex.normSq q * Complex.normSq u := by
  have hs := (slant_pos hr).ne'
  cases s <;>
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, rayDir, twist, pow_two,
      Complex.normSq_apply] <;>
    field_simp <;> ring

/-- A vector replaces the unit vector of a frame orthogonal to the others at the price of its
component along it. -/
theorem det_replace_unit {p d : Four} {a : Fin 3 → Four} (hp : inner ℝ p p = (1 : ℝ))
    (ha : ∀ μ, inner ℝ (a μ) p = (0 : ℝ)) :
    (Matrix.of fun (i c : Fin 4) => (Fin.cons d a : Fin 4 → Four) i c).det =
      inner ℝ d p * (Matrix.of fun (i c : Fin 4) => (Fin.cons p a : Fin 4 → Four) i c).det := by
  set R : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun (i c : Fin 4) => (Fin.cons p a : Fin 4 → Four) i c with hR
  have hinner : ∀ v w : Four, inner ℝ v w = ∑ k, v k * w k := fun v w => by
    simp [PiLp.inner_apply, mul_comm]
  have hRp : R.mulVec (fun k => p k) = Pi.single 0 1 := funext fun i => by
    cases i using Fin.cases with
    | zero =>
      rw [hinner] at hp
      simpa [hR, Matrix.mulVec, dotProduct] using hp
    | succ μ =>
      have h := ha μ
      rw [hinner] at h
      simpa [hR, Matrix.mulVec, dotProduct, Fin.succ_ne_zero] using h
  have hN : ∀ k, R.det * p k = R.adjugate k 0 := by
    intro k
    have h := congrArg (fun v => R.adjugate.mulVec v k) hRp
    simpa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec] using h
  have hup : (Matrix.of fun (i c : Fin 4) => (Fin.cons d a : Fin 4 → Four) i c) =
      R.updateRow 0 (fun k => d k) := by
    ext i c
    cases i using Fin.cases with
    | zero => simp [hR]
    | succ μ => simp [hR, Matrix.updateRow_ne, Fin.succ_ne_zero]
  rw [hup, hinner, Finset.sum_mul, Matrix.det_eq_sum_mul_adjugate_row _ 0]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.updateRow_self, mul_assoc, mul_comm (p k), hN, Matrix.adjugate_apply,
    Matrix.adjugate_apply, Matrix.updateRow_idem]

/-- Scaling a moving vector multiplies the determinant by the fourth power of the factor. -/
theorem det_scaled (t : ℝ) (δ : Fin 3 → ℝ) (w : Fin 4 → Four) :
    (Matrix.of fun (i c : Fin 4) => (Fin.cons (t • w 0)
      (fun μ => δ μ • w 0 + t • w μ.succ) : Fin 4 → Four) i c).det =
      t ^ 4 * (Matrix.of fun (i c : Fin 4) => w i c).det := by
  let T : Matrix (Fin 4) (Fin 4) ℝ :=
    !![t, 0, 0, 0; δ 0, t, 0, 0; δ 1, 0, t, 0; δ 2, 0, 0, t]
  have hT : T.det = t ^ 4 := by
    simp [T, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [← hT, ← Matrix.det_mul]
  congr 1
  ext i c
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  cases i using Fin.cases with
  | zero => simp [T]
  | succ μ =>
    simp only [Matrix.of_apply, Fin.cons_succ]
    fin_cases μ <;> simp [T]

theorem hasFDerivAt_squares_rootPair (i : Bool × Bool) (x : E3) :
    ∃ L : E3 →L[ℝ] ℂ × ℂ, HasFDerivAt (fun y => squares (rootPair i y)) L x ∧
      L (EuclideanSpace.single 0 1) = twist i.1 (2 * Complex.I * phase (x 0) ^ 2, 0) ∧
      L (EuclideanSpace.single 1 1) = twist i.1 (0, 2 * (split x).2) ∧
      L (EuclideanSpace.single 2 1) = twist i.1 (0, 2 * (split x).2 * Complex.I) := by
  let A : E3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let T : E3 →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (split : E3 →L[ℝ] ℝ × ℂ)
  have hd : HasDerivAt phase (phase (x 0) * Complex.I) (x 0) := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := x 0)).mul_const Complex.I).cexp
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] at h
    exact h
  have hp : HasFDerivAt (fun y : E3 => phase (y 0)) _ x :=
    HasFDerivAt.comp (g := phase) (f := A) x hd.hasFDerivAt A.hasFDerivAt
  have hu : HasFDerivAt (fun y : E3 => (split y).2) T x := T.hasFDerivAt
  have h := (hp.pow 2).prodMk (hu.pow 2)
  obtain ⟨s, e⟩ := i
  cases s
  · refine ⟨_, h, ?_, ?_, ?_⟩ <;> simp [T, A, split_apply, twist, Complex.ext_iff, pow_two]
    all_goals
      try refine ⟨?_, ?_⟩
    all_goals ring
  · refine ⟨_, (hu.pow 2).prodMk (hp.pow 2), ?_, ?_, ?_⟩ <;>
      simp [T, A, split_apply, twist, Complex.ext_iff, pow_two]
    all_goals
      try refine ⟨?_, ?_⟩
    all_goals ring

/-- At the free points of a band the chart is positive. -/
theorem det_frame_coverPoint_pos (hr : 0 < r) (i : Bool × Bool) {x : E3}
    (hf : IsFree ({1, 2} : Finset (Fin 3)) x) :
    0 < (frame (fun y => (coverPoint r i y : Four)) x).det := by
  set v : E3 → ℂ × ℂ := fun y => squares (rootPair i y) with hv
  obtain ⟨L, hL, hL0, hL1, hL2⟩ := hasFDerivAt_squares_rootPair i x
  have hne : ∀ y, v y ≠ 0 := squares_rootPair_ne_zero i
  have hτd : DifferentiableAt ℝ (fun y => rayTime r (v y)) x := by
    have h2 : DifferentiableAt ℝ (fun y => rayDir r (v y)) x :=
      ((rayDirMap r).hasFDerivAt.comp x hL).differentiableAt
    have hk : ∀ k : Fin 4, DifferentiableAt ℝ (fun y => rayDir r (v y) k) x := fun k =>
      ((EuclideanSpace.proj k : Four →L[ℝ] ℝ)).differentiableAt.comp x h2
    have hnd : DifferentiableAt ℝ (fun y => ‖rayDir r (v y)‖ ^ 2) x := h2.norm_sq ℝ
    have hdisc : DifferentiableAt ℝ (fun y => rayDisc r (v y)) x :=
      (((hk 3).pow 2).const_mul _).add (hnd.const_mul _)
    simp only [rayTime, div_eq_mul_inv]
    exact ((hdisc.sqrt (rayDisc_pos hr (hne x)).ne').sub ((hk 3).const_mul _)).mul
      (hnd.inv (rayDir_norm_sq_pos hr (hne x)).ne')
  set τ : E3 → ℝ := fun y => rayTime r (v y) with hτ
  let c₀ : Four := EuclideanSpace.single 3 (centre r)
  have heq : (fun y => (coverPoint r i y : Four)) = fun y => c₀ + τ y • rayDirMap r (v y) :=
    funext fun y => four_ext fun k => by
      rw [coverPoint, coe_rayPoint hr (hne y)]
      fin_cases k <;> simp [rayValue, c₀, τ, v, rayDirMap_apply]
  have hD : HasFDerivAt (fun y => (coverPoint r i y : Four)) _ x := heq ▸
    ((hτd.hasFDerivAt.smul ((rayDirMap r).hasFDerivAt.comp x hL)).const_add c₀)
  set p : Four := (coverPoint r i x : Four) with hp
  set a : Fin 3 → Four :=
    fun μ => fderiv ℝ (fun y => (coverPoint r i y : Four)) x (EuclideanSpace.single μ 1) with ha
  have hunit : ∀ y, inner ℝ (coverPoint r i y : Four) (coverPoint r i y : Four) = (1 : ℝ) :=
    fun y => by rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 (coverPoint r i y).2,
      one_pow]
  have horth : ∀ μ, inner ℝ (a μ) p = (0 : ℝ) := fun μ => by
    have hdiff := hD.differentiableAt
    have h := fderiv_inner_apply ℝ hdiff hdiff (EuclideanSpace.single μ 1)
    rw [show (fun y => inner ℝ (coverPoint r i y : Four) (coverPoint r i y : Four)) =
      fun _ => (1 : ℝ) from funext hunit] at h
    rw [fderiv_fun_const, Pi.zero_apply, zero_apply, ← hp] at h
    show inner ℝ (fderiv ℝ (fun y => (coverPoint r i y : Four)) x (EuclideanSpace.single μ 1)) p =
      (0 : ℝ)
    linarith [real_inner_comm p
      (fderiv ℝ (fun y => (coverPoint r i y : Four)) x (EuclideanSpace.single μ 1))]
  set w : Fin 4 → Four := ![rayDir r (v x), rayDir r (L (EuclideanSpace.single 0 1)),
    rayDir r (L (EuclideanSpace.single 1 1)), rayDir r (L (EuclideanSpace.single 2 1))] with hw
  have hrows : ∀ μ : Fin 3, a μ =
      (fderiv ℝ τ x (EuclideanSpace.single μ 1)) • w 0 + τ x • w μ.succ := fun μ => by
    rw [ha]
    simp only [hD.fderiv]
    fin_cases μ <;> simp [hw, hv, rayDirMap_apply, add_comm]
  have hd : (Matrix.of fun (k c : Fin 4) => (Fin.cons (τ x • w 0) a : Fin 4 → Four) k c).det =
      τ x ^ 4 * (4 / slant r * Complex.normSq (phase (x 0) ^ 2) *
        Complex.normSq (split x).2) := by
    rw [show a = fun μ => fderiv ℝ τ x (EuclideanSpace.single μ 1) • w 0 + τ x • w μ.succ from
      funext hrows, det_scaled, ← det_rayDir_rows hr i.1]
    congr 3
    funext k c
    have hv0 : v x = twist i.1 (phase (x 0) ^ 2, (split x).2 ^ 2) :=
      (twist_squares i.1 _).symm
    rw [hw, hv0, hL0, hL1, hL2]
  have hpos : 0 < τ x ^ 4 * (4 / slant r * Complex.normSq (phase (x 0) ^ 2) *
      Complex.normSq (split x).2) :=
    mul_pos (pow_pos (rayTime_pos hr (hne x)) 4) (mul_pos (mul_pos
      (div_pos (by norm_num) (slant_pos hr))
      (Complex.normSq_pos.2 (pow_ne_zero 2 (phase_ne_zero _))))
      (Complex.normSq_pos.2 (isFree_pair.1 hf)))
  rw [← hd, det_replace_unit (hunit x) horth] at hpos
  have hdp : (0 : ℝ) < inner ℝ (τ x • w 0) p := by
    have e : τ x • w 0 = p - c₀ := by
      rw [hp, congrFun heq x, add_sub_cancel_left]
      simp [hw, rayDirMap_apply]
    rw [e, inner_sub_left, hunit x, sub_pos, EuclideanSpace.inner_single_left]
    have hs := sum_sq (coverPoint r i x)
    have hc := centre_sq_lt_one hr
    simp
    nlinarith [sq_nonneg ((p : Four) 0), sq_nonneg ((p : Four) 1), sq_nonneg ((p : Four) 2),
      sq_nonneg (centre r - p 3)]
  exact (pos_iff_pos_of_mul_pos hpos).1 hdp

/-- The charts carry the orientation of space to that of the sphere. -/
theorem isPositiveAtlas_flatAtlas (hr : 0 < r) : IsPositiveAtlas (flatAtlas hr) :=
  fun i _ _ hf => det_frame_coverPoint_pos hr i hf

end GaugeAnalysis.EmptyWebFlat

end
