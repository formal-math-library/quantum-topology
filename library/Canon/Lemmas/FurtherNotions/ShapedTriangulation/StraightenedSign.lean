/-
The orientation of straightened ideal tetrahedra in an oriented hyperbolic manifold.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PositiveOriented
import Canon.Lemmas.KnotResurgence.IdealDeveloping.Develop
import Canon.Lemmas.Manifold.Orientation.LocalSignPush

/-!
# The local sign of a straightened tetrahedron

A tetrahedron decorated with null vectors at its four vertices is straightened in hyperbolic space.
In the coordinates `(x, y, log t)` the Jacobian of this map at the barycentre is a positive multiple
of the determinant of the vectors.  For the vertices `∞, 0, 1, z` with `Im z > 0` it is negative:
the vertices `1`, `2`, `3` follow each other anticlockwise seen from `0`, and the edges from `0` to
them are a negative frame.

## Main results

* `FurtherNotions.StraightenedSign.hasLocalSign_straighten`: the local sign of a placed tetrahedron.
* `FurtherNotions.StraightenedSign.exists_hasLocalSign`: the tetrahedra of a developed triangulation.
* `FurtherNotions.StraightenedSign.localSign_eq`: a tetrahedron has one local sign.
-/

noncomputable section

open Filter Topology TuraevViro TuraevViro.IdealDeveloping Hyperbolic Hyperbolic.CoordinateModels
open scoped Manifold

namespace FurtherNotions.StraightenedSign

/-- The standard 3-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The barycentre. -/
def centre : E3 := WithLp.toLp 2 fun _ => 1 / 4

/-- The barycentric coordinates of which the last three are given. -/
def bary (a : Fin 4) (y : E3) : ℝ :=
  (![1 - (y 0 + y 1 + y 2), y 0, y 1, y 2] : Fin 4 → ℝ) a

/-- The derivatives of the barycentric coordinates. -/
def baryDeriv (a : Fin 4) : E3 →L[ℝ] ℝ :=
  (![-(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) + EuclideanSpace.proj (1 : Fin 3) +
      EuclideanSpace.proj (2 : Fin 3)), EuclideanSpace.proj (0 : Fin 3),
    EuclideanSpace.proj (1 : Fin 3), EuclideanSpace.proj (2 : Fin 3)] : Fin 4 → E3 →L[ℝ] ℝ) a

theorem hasFDerivAt_bary (a : Fin 4) (y : E3) : HasFDerivAt (bary a) (baryDeriv a) y := by
  have h : ∀ i : Fin 3, HasFDerivAt (fun y : E3 => y i) (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  fin_cases a
  · have := (((h 0).add (h 1)).add (h 2)).const_sub 1
    exact this
  · exact h 0
  · exact h 1
  · exact h 2

theorem bary_centre (a : Fin 4) : bary a centre = 1 / 4 := by
  fin_cases a <;> simp [bary, centre]
  norm_num

/-- The coordinates of the combination of four vectors by the weights of a point. -/
def comb (E : Fin 4 → Fin 4 → ℝ) (i : Fin 4) (y : E3) : ℝ :=
  ∑ a, bary a y / (2 / 3 - bary a y) * E a i

theorem comb_centre (E : Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    comb E i centre = 3 / 5 * ∑ a, E a i := by
  simp only [comb, bary_centre, Finset.mul_sum]
  norm_num

theorem hasFDerivAt_comb (E : Fin 4 → Fin 4 → ℝ) (i : Fin 4) :
    HasFDerivAt (comb E i) (∑ a, (96 / 25 * E a i) • baryDeriv a) centre := by
  refine HasFDerivAt.fun_sum fun a _ => ?_
  have hw : HasDerivAt (fun s : ℝ => s / (2 / 3 - s)) (96 / 25) (bary a centre) := by
    rw [bary_centre]
    have h := (hasDerivAt_id (1 / 4 : ℝ)).div ((hasDerivAt_id (1 / 4 : ℝ)).const_sub (2 / 3))
      (by norm_num)
    refine h.congr_deriv ?_
    norm_num
  have h := (hw.comp_hasFDerivAt centre (hasFDerivAt_bary a centre)).mul_const (E a i)
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

/-- The point of hyperbolic space over a combination, in the coordinates `(x, y, log t)`. -/
def place (E : Fin 4 → Fin 4 → ℝ) (y : E3) : E3 :=
  WithLp.toLp 2 ![comb E 1 y * (comb E 0 y - comb E 3 y)⁻¹,
    comb E 2 y * (comb E 0 y - comb E 3 y)⁻¹,
    Real.log (comb E 0 y * comb E 0 y - comb E 1 y * comb E 1 y - comb E 2 y * comb E 2 y -
      comb E 3 y * comb E 3 y) / 2 - Real.log (comb E 0 y - comb E 3 y)]

theorem sum_baryDeriv_single (c : Fin 4 → ℝ) (j : Fin 3) :
    (∑ a, c a • baryDeriv a) (EuclideanSpace.single j 1) = c j.succ - c 0 := by
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp [baryDeriv] <;> ring

/-- The Jacobian of the quotients of the coordinates of a vector `v` of the future by `D = v₀ - v₃`
and of the logarithm of its length over `D`, along three vectors `a`, `b`, `c`, from the determinant
of the four vectors; `u` and `s` are the inverses of `D` and of the square of the length. -/
theorem det_jacobian (v0 v1 v2 v3 a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 u s : ℝ)
    (hu : (v0 - v3) * u = 1) (hs : (v0 * v0 - v1 * v1 - v2 * v2 - v3 * v3) * s = 1) :
    (!![v1 * (-u ^ 2 * (a0 - a3)) + u * a1, v1 * (-u ^ 2 * (b0 - b3)) + u * b1,
          v1 * (-u ^ 2 * (c0 - c3)) + u * c1;
        v2 * (-u ^ 2 * (a0 - a3)) + u * a2, v2 * (-u ^ 2 * (b0 - b3)) + u * b2,
          v2 * (-u ^ 2 * (c0 - c3)) + u * c2;
        s * (v0 * a0 - v1 * a1 - v2 * a2 - v3 * a3) - u * (a0 - a3),
          s * (v0 * b0 - v1 * b1 - v2 * b2 - v3 * b3) - u * (b0 - b3),
          s * (v0 * c0 - v1 * c1 - v2 * c2 - v3 * c3) - u * (c0 - c3)] :
      Matrix (Fin 3) (Fin 3) ℝ).det =
    u ^ 2 * s * (!![v0, v1, v2, v3; a0, a1, a2, a3; b0, b1, b2, b3; c0, c1, c2, c3] :
      Matrix (Fin 4) (Fin 4) ℝ).det := by
  rw [Matrix.det_fin_three, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  linear_combination u ^ 2 * s *
      (v2 * ((a0 - a3) * (b1 * c3 - c1 * b3) - a1 * ((b0 - b3) * c3 - (c0 - c3) * b3) +
          a3 * ((b0 - b3) * c1 - (c0 - c3) * b1)) -
        v1 * ((a0 - a3) * (b2 * c3 - c2 * b3) - a2 * ((b0 - b3) * c3 - (c0 - c3) * b3) +
          a3 * ((b0 - b3) * c2 - (c0 - c3) * b2)) -
        (v0 + v3) * ((a0 - a3) * (b1 * c2 - c1 * b2) - a1 * ((b0 - b3) * c2 - (c0 - c3) * b2) +
          a2 * ((b0 - b3) * c1 - (c0 - c3) * b1))) * hu +
    u ^ 3 * ((a0 - a3) * (b1 * c2 - c1 * b2) - a1 * ((b0 - b3) * c2 - (c0 - c3) * b2) +
      a2 * ((b0 - b3) * c1 - (c0 - c3) * b1)) * hs

/-- **The sign of the derivative**: where the combination is a vector of the future, it is that of
the determinant of the four vectors. -/
theorem exists_hasFDerivAt_place {E : Fin 4 → Fin 4 → ℝ}
    (hD : 0 < comb E 0 centre - comb E 3 centre)
    (hq : 0 < comb E 0 centre * comb E 0 centre - comb E 1 centre * comb E 1 centre -
      comb E 2 centre * comb E 2 centre - comb E 3 centre * comb E 3 centre) :
    ∃ (L : E3 →L[ℝ] E3) (r : ℝ), 0 < r ∧ HasFDerivAt (place E) L centre ∧
      LinearMap.det L.toLinearMap = r * (Matrix.of E).det := by
  have h := hasFDerivAt_comb E
  have hd := (h 0).sub (h 3)
  have hi := (hasDerivAt_inv hD.ne').comp_hasFDerivAt centre hd
  have h1 := (h 1).mul hi
  have h2 := (h 2).mul hi
  have h3 := (((((h 0).mul (h 0)).sub ((h 1).mul (h 1))).sub ((h 2).mul (h 2))).sub
    ((h 3).mul (h 3))).log hq.ne'
  have h4 := (h3.mul_const (1 / 2)).sub (hd.log hD.ne')
  have hf : HasFDerivAt (place E) (fderiv ℝ (place E) centre) centre := by
    refine (differentiableAt_euclidean.2 fun i => ?_).hasFDerivAt
    fin_cases i
    · exact h1.differentiableAt
    · exact h2.differentiableAt
    · refine h4.differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [place, div_eq_mul_inv]
  set L := fderiv ℝ (place E) centre
  have hL : ∀ i, HasFDerivAt (fun y => place E y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) centre :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp centre hf
  have l1 : ∀ j : Fin 3, (L (EuclideanSpace.single j 1)) 0 = _ := fun j =>
    congrArg (fun A : E3 →L[ℝ] ℝ => A (EuclideanSpace.single j 1)) ((hL 0).unique h1)
  have l2 : ∀ j : Fin 3, (L (EuclideanSpace.single j 1)) 1 = _ := fun j =>
    congrArg (fun A : E3 →L[ℝ] ℝ => A (EuclideanSpace.single j 1)) ((hL 1).unique h2)
  have l3 : ∀ j : Fin 3, (L (EuclideanSpace.single j 1)) 2 = _ := fun j =>
    congrArg (fun A : E3 →L[ℝ] ℝ => A (EuclideanSpace.single j 1)) ((hL 2).unique
      (h4.congr_of_eventuallyEq (Eventually.of_forall fun y => by simp [place, div_eq_mul_inv])))
  have hdet : LinearMap.det L.toLinearMap = (Matrix.of fun i j : Fin 3 =>
      (L (EuclideanSpace.single j 1)) i).det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    exact congrArg Matrix.det (by ext i j; simp [LinearMap.toMatrix_apply])
  simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, sum_baryDeriv_single,
    smul_eq_mul, Function.comp_apply, Pi.sub_apply, Pi.mul_apply] at l1 l2 l3
  set D := comb E 0 centre - comb E 3 centre with hDdef
  set q := comb E 0 centre * comb E 0 centre - comb E 1 centre * comb E 1 centre -
    comb E 2 centre * comb E 2 centre - comb E 3 centre * comb E 3 centre with hqdef
  refine ⟨L, D⁻¹ ^ 2 * q⁻¹ * (4 * (3 / 5) * (96 / 25) ^ 3), by positivity, hf, ?_⟩
  have hj := det_jacobian (comb E 0 centre) (comb E 1 centre) (comb E 2 centre) (comb E 3 centre)
    (96 / 25 * E 1 0 - 96 / 25 * E 0 0) (96 / 25 * E 1 1 - 96 / 25 * E 0 1)
    (96 / 25 * E 1 2 - 96 / 25 * E 0 2) (96 / 25 * E 1 3 - 96 / 25 * E 0 3)
    (96 / 25 * E 2 0 - 96 / 25 * E 0 0) (96 / 25 * E 2 1 - 96 / 25 * E 0 1)
    (96 / 25 * E 2 2 - 96 / 25 * E 0 2) (96 / 25 * E 2 3 - 96 / 25 * E 0 3)
    (96 / 25 * E 3 0 - 96 / 25 * E 0 0) (96 / 25 * E 3 1 - 96 / 25 * E 0 1)
    (96 / 25 * E 3 2 - 96 / 25 * E 0 2) (96 / 25 * E 3 3 - 96 / 25 * E 0 3)
    D⁻¹ q⁻¹ (mul_inv_cancel₀ hD.ne') (mul_inv_cancel₀ hq.ne')
  rw [hdet]
  refine Eq.trans (congrArg Matrix.det ?_) (hj.trans ?_)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [l1, l2, l3] <;> ring
  · rw [mul_assoc (D⁻¹ ^ 2 * q⁻¹)]
    refine congrArg (D⁻¹ ^ 2 * q⁻¹ * ·) ?_
    simp only [comb_centre, Fin.sum_univ_four]
    rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
    ring

/-- The straightened point in the coordinates `(x, y, log t)`. -/
theorem logChart_place {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) {x : OpenTruncated} {y : E3}
    (h : ∀ a, x.1 a = bary a y) :
    0 < comb E 0 y - comb E 3 y ∧
      0 < comb E 0 y * comb E 0 y - comb E 1 y * comb E 1 y - comb E 2 y * comb E 2 y -
        comb E 3 y * comb E 3 y ∧ logChart (place E y) = straighten hE x := by
  have hc : ∀ i, combination E x i = comb E i y := fun i => by
    simp [combination, comb, weight, h]
  have hq := combination_sq_pos hE x
  have hv := sheetVector_straighten hE x
  set X := straighten hE x
  have ht := X.t_pos
  have hs : Hyperbolic.UpperHalfSpace.sheetVector X =
    ![(X.z.re ^ 2 + X.z.im ^ 2 + X.t ^ 2 + 1) / (2 * X.t), X.z.re / X.t, X.z.im / X.t,
      (X.z.re ^ 2 + X.z.im ^ 2 + X.t ^ 2 - 1) / (2 * X.t)] := rfl
  have e : UpperHalfSpace.minkowskiPairing (combination E x) (combination E x) =
      comb E 0 y * comb E 0 y - comb E 1 y * comb E 1 y - comb E 2 y * comb E 2 y -
        comb E 3 y * comb E 3 y := by
    simp only [UpperHalfSpace.minkowskiPairing, hc]
  rw [e] at hq hv
  rw [hs] at hv
  set r := √(comb E 0 y * comb E 0 y - comb E 1 y * comb E 1 y - comb E 2 y * comb E 2 y -
    comb E 3 y * comb E 3 y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hq
  have v0 := congrFun hv 0
  have v1 := congrFun hv 1
  have v2 := congrFun hv 2
  have v3 := congrFun hv 3
  simp only [Matrix.cons_val, Pi.smul_apply, smul_eq_mul, hc] at v0 v1 v2 v3
  have hD : X.t * (comb E 0 y - comb E 3 y) = r := by
    have h03 : r⁻¹ * (comb E 0 y - comb E 3 y) = 1 / X.t := by
      rw [mul_sub, ← v0, ← v3]
      field_simp
      ring
    field_simp at h03
    linarith
  have hD0 : 0 < comb E 0 y - comb E 3 y := (mul_pos_iff_of_pos_left ht).1 (hD ▸ hr0)
  refine ⟨hD0, hq, Hyperbolic.UpperHalfSpace.ext (Complex.ext ?_ ?_) ?_⟩
  · show (((comb E 1 y * (comb E 0 y - comb E 3 y)⁻¹ : ℝ) : ℂ) +
      ((comb E 2 y * (comb E 0 y - comb E 3 y)⁻¹ : ℝ) : ℂ) * Complex.I).re = _
    rw [← hD] at v1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    field_simp at v1 ⊢
    linarith
  · show (((comb E 1 y * (comb E 0 y - comb E 3 y)⁻¹ : ℝ) : ℂ) +
      ((comb E 2 y * (comb E 0 y - comb E 3 y)⁻¹ : ℝ) : ℂ) * Complex.I).im = _
    rw [← hD] at v2
    simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    field_simp at v2 ⊢
    linarith
  · show Real.exp (Real.log _ / 2 - Real.log _) = X.t
    rw [Real.exp_sub, ← Real.log_sqrt hq.le, Real.exp_log hr0, Real.exp_log hD0, ← hD]
    field_simp

/-- A map with derivative of negative determinant has the local sign `-1`. -/
theorem hasLocalSign_neg_one {f : E3 → E3} {y : E3} {L : E3 →L[ℝ] E3} (hf : HasFDerivAt f L y)
    (hc : ∀ᶠ z in 𝓝 y, ContinuousAt f z) (hL : LinearMap.det L.toLinearMap < 0) :
    (Manifold.Orientation.euclidean 3).HasLocalSign f y (-1) := by
  let A : E3 ≃ₗ[ℝ] E3 := LinearEquiv.ofIsUnitDet (f := L.toLinearMap)
    (v := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
    (v' := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
    (by rw [LinearMap.det_toMatrix]; exact (ne_of_lt hL).isUnit)
  have hA : A.toLinearMap = L.toLinearMap := LinearMap.ext fun v => rfl
  refine ⟨A, Or.inr ⟨rfl, (_root_.Orientation.map_eq_neg_iff_det_neg _ A (Fintype.card_fin _)).2
    (by rw [hA]; exact hL)⟩, ?_⟩
  let B : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap A.symm.toLinearMap
  refine isOrientationPreservingAt_of_hasFDerivAt_id (g := B ∘ f)
    ((B.hasFDerivAt.comp y hf).congr_fderiv (ContinuousLinearMap.ext fun v => ?_))
    (hc.mono fun z hz => B.continuous.continuousAt.comp hz)
  exact A.symm_apply_apply v

/-- Near the barycentre the coordinates are those of points of the open tetrahedron. -/
theorem eventually_bary_mem : ∀ᶠ y in 𝓝 centre, ∀ a, 0 < bary a y ∧ bary a y < 2 / 3 := by
  refine eventually_all.2 fun a => ?_
  have h := (hasFDerivAt_bary a centre).continuousAt
  rw [ContinuousAt, bary_centre] at h
  exact (h.eventually (lt_mem_nhds (by norm_num))).and (h.eventually (gt_mem_nhds (by norm_num)))

/-- The point of the open tetrahedron with given coordinates. -/
def point (y : E3) (h : ∀ a, 0 < bary a y ∧ bary a y < 2 / 3) : OpenTruncated :=
  ⟨fun a => bary a y, ⟨fun a => (h a).1.le, by simp [Fin.sum_univ_four, bary]; ring⟩,
    fun a => (h a).2⟩

theorem continuousAt_place {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) {y : E3}
    (h : ∀ a, 0 < bary a y ∧ bary a y < 2 / 3) : ContinuousAt (place E) y := by
  obtain ⟨hD, hq, -⟩ := logChart_place hE (x := point y h) (y := y) fun _ => rfl
  have hc : ∀ i, ContinuousAt (comb E i) y := fun i => by
    refine tendsto_finsetSum _ fun a _ => ?_
    have hb := (hasFDerivAt_bary a y).continuousAt
    exact (hb.div (continuousAt_const.sub hb) (sub_ne_zero.2 (h a).2.ne')).mul continuousAt_const
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
  have hd := ((hc 0).sub (hc 3)).inv₀ hD.ne'
  fin_cases i
  · exact (hc 1).mul hd
  · exact (hc 2).mul hd
  · exact ((((((hc 0).mul (hc 0)).sub ((hc 1).mul (hc 1))).sub ((hc 2).mul (hc 2))).sub
      ((hc 3).mul (hc 3))).log hq.ne').div_const 2 |>.sub (((hc 0).sub (hc 3)).log hD.ne')

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) 1 X]
  {o : Manifold.Orientation (𝓡 3) X} {S : CompleteStructure X}

/-- **Straightened tetrahedra are numbered against the orientation.**  A tetrahedron decorated with
four vectors of negative determinant, as one with the vertices `∞, 0, 1, z` for `Im z > 0`, and
placed by a Möbius transformation in an oriented hyperbolic manifold has the local sign `-1`. -/
theorem hasLocalSign_straighten (hS : S.IsPositive o) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {E : Fin 4 → Fin 4 → ℝ} (hE : IsDecoration E) (hdet : (Matrix.of E).det < 0) {g : E3 → X}
    (hg : ∀ y h, g y = S.proj (moebius A (straighten hE (point y h)))) :
    o.HasLocalSign g centre (-1) := by
  have hc : ∀ a, 0 < bary a centre ∧ bary a centre < 2 / 3 := fun a => by
    rw [bary_centre]; norm_num
  obtain ⟨hD, hq, -⟩ := logChart_place hE (x := point centre hc) (y := centre) fun _ => rfl
  obtain ⟨L, r, hr, hL, hdL⟩ := exists_hasFDerivAt_place hD hq
  have h1 := hasLocalSign_neg_one hL
    (eventually_bary_mem.mono fun y hy => continuousAt_place hE hy)
    (by rw [hdL]; exact mul_neg_of_pos_of_neg hr hdet)
  let ψ : E3 → E3 := fun p => logChartHomeomorph.symm (moebius A (logChart p))
  have hp : (Manifold.Orientation.euclidean 3).PreservesAt o
      ((fun p => S.proj (logChart p)) ∘ ψ) (place E centre) :=
    Manifold.Orientation.PreservesAt.comp (hS _) (preservesAt_moebius_logChart A _)
      (mdifferentiableAt_of_euclidean_preservesAt (hS _))
      (mdifferentiableAt_of_euclidean_preservesAt (preservesAt_moebius_logChart A _))
  have h2 := h1.comp_differentiable (φ := (fun p => S.proj (logChart p)) ∘ ψ)
    (continuousAt_place hE hc) BoundarylessManifold.isInteriorPoint
    (mdifferentiableAt_of_euclidean_preservesAt hp) ?_ hp
  · refine h2.congr (eventually_bary_mem.mono fun y hy => ?_)
    rw [hg y hy, ← (logChart_place hE (x := point y hy) (y := y) fun _ => rfl).2.2]
    exact congrArg S.proj (logChartHomeomorph.apply_symm_apply _)
  · have hφ : Continuous ((fun p => S.proj (logChart p)) ∘ ψ) :=
      (S.proj_isQuotientCoveringMap.continuous.comp logChartHomeomorph.continuous).comp
        (logChartHomeomorph.symm.continuous.comp
          ((moebius A).continuous.comp logChartHomeomorph.continuous))
    have hs := hφ.continuousAt.preimage_mem_nhds (x := place E centre)
      (extChartAt_source_mem_nhds (I := 𝓡 3) _)
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id]
    filter_upwards [hs] with w hw
    exact (continuousAt_extChartAt' hw).comp hφ.continuousAt

/-- **The numbering of a developed triangulation.**  When the tetrahedra of an oriented ideal
triangulation, placed with shapes of positive imaginary part, project onto its interior by a
positive hyperbolic structure, each has the local sign `-1`. -/
theorem exists_hasLocalSign {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
    {z : T.Tet → ℂ} {hI : ∀ t a, T.ideal t a} {F : FittedDecoration T z}
    [ChartedSpace E3 (InteriorSpace T)] [IsManifold (𝓡 3) 1 (InteriorSpace T)]
    {o : Manifold.Orientation (𝓡 3) (InteriorSpace T)} {S : CompleteStructure (InteriorSpace T)}
    {G : T.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hD : IsDevelopment hI F S G) (hS : S.IsPositive o) (t : T.Tet) :
    ∃ g : E3 → InteriorSpace T,
      (∀ (y : E3) (x : truncatedTetrahedron (T.ideal t))
        (hx : T.homeo (Quot.mk _ ⟨t, x⟩) ∈ (⋃ h, T.cuspTorus h)ᶜ),
        (∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) → g y = ⟨_, hx⟩) ∧
      o.HasLocalSign g centre (-1) := by
  classical
  obtain ⟨A, hA⟩ := hD.mem t
  refine ⟨fun y => if h : (fun a => bary a y) ∈ openTruncated then interiorPoint hI t ⟨_, h⟩ else
    interiorPoint hI t middle, fun y x hx h => ?_,
    hasLocalSign_straighten hS A (F.isDecoration t) (F.det_vec_neg t) fun y h => ?_⟩
  · have hb : (fun a => bary a y) = x.1 := funext fun a => by
      have h0 := x.2.1.2
      rw [Fin.sum_univ_succ, Fin.sum_univ_three, h 0, h 1, h 2] at h0
      refine Fin.cases ?_ (fun i => ?_) a
      · show 1 - (y 0 + y 1 + y 2) = _
        linarith
      · rw [h i]
        fin_cases i <;> rfl
    have hm : (fun a => bary a y) ∈ openTruncated := by
      rw [hb]
      exact ⟨x.2.1, fun a => (x.2.2 a (hI t a)).lt_of_ne fun ha =>
        hx ((mk_mem_iUnion_cuspTorus_iff hI t x).2 ⟨a, ha⟩)⟩
    refine (dif_pos hm).trans (Subtype.ext (congrArg T.homeo (congrArg (Quot.mk _) ?_)))
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hb))
  · refine (dif_pos (point y h).2).trans ?_
    rw [hA]
    exact (hD.isPlacement t (point y h)).symm

/-- The negative orientation sees the opposite sign. -/
theorem hasLocalSign_neg {g : E3 → X} {y : E3} {s : ℤ} (h : (-o).HasLocalSign g y s) :
    o.HasLocalSign g y (-s) := by
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A, ?_, h⟩
  rcases hA with ⟨rfl, hA⟩ | ⟨rfl, hA⟩
  · exact Or.inr ⟨rfl, hA⟩
  · exact Or.inl ⟨by norm_num, hA.trans (neg_neg (o.toFun (g y)))⟩

/-- **A tetrahedron has one local sign.** -/
theorem localSign_eq {N : Type*} [TopologicalSpace N] {T : GluedTetrahedra N}
    (hI : ∀ t a, T.ideal t a) {φ : InteriorSpace T ≃ₜ X} {t : T.Tet} {g g' : E3 → X}
    (hg : ∀ (y : E3) (x : truncatedTetrahedron (T.ideal t))
      (hx : T.homeo (Quot.mk _ ⟨t, x⟩) ∈ (⋃ h, T.cuspTorus h)ᶜ),
      (∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) → g y = φ ⟨_, hx⟩)
    (hg' : ∀ (y : E3) (x : truncatedTetrahedron (T.ideal t))
      (hx : T.homeo (Quot.mk _ ⟨t, x⟩) ∈ (⋃ h, T.cuspTorus h)ᶜ),
      (∀ i : Fin 3, (x : Fin 4 → ℝ) i.succ = y i) → g' y = φ ⟨_, hx⟩) {s s' : ℤ}
    (h : o.HasLocalSign g centre s) (h' : o.HasLocalSign g' centre s') : s = s' := by
  let U : Set E3 := interior {y | ∀ a, 0 < bary a y ∧ bary a y < 2 / 3}
  have hU : ∀ y ∈ U, ∀ a, 0 < bary a y ∧ bary a y < 2 / 3 := fun y hy => interior_subset hy
  have hc : centre ∈ U := mem_interior_iff_mem_nhds.2 eventually_bary_mem
  have e : ∀ y (hy : y ∈ U), g y = φ (interiorPoint hI t (point y (hU y hy))) := fun y hy =>
    hg y _ (interiorPoint hI t (point y (hU y hy))).2 fun i => by fin_cases i <;> rfl
  have e' : ∀ y (hy : y ∈ U), g' y = φ (interiorPoint hI t (point y (hU y hy))) := fun y hy =>
    hg' y _ (interiorPoint hI t (point y (hU y hy))).2 fun i => by fin_cases i <;> rfl
  refine h.unique isOpen_interior (f := g) ?_ (fun y hy y' hy' hyy => ?_) hc
    (h'.congr (Filter.eventually_of_mem (isOpen_interior.mem_nhds hc)
      fun y hy => (e' y hy).trans (e y hy).symm))
  · rw [continuousOn_iff_continuous_domRestrict,
      show U.domRestrict g = fun y : U => φ (interiorPoint hI t (point y (hU y y.2))) from
        funext fun y => e y y.2]
    refine φ.continuous.comp ((continuous_interiorPoint hI t).comp (Continuous.subtype_mk
      (continuous_pi fun a => ?_) _))
    exact (continuous_iff_continuousAt.2 fun y =>
      (hasFDerivAt_bary a y).continuousAt).comp continuous_subtype_val
  · rw [e y hy, e y' hy'] at hyy
    have h4 := (eq_of_interiorPoint_eq hI (fun a => (hU y hy a).1) (φ.injective hyy)).2
    ext i
    have h5 := congrFun (congrArg Subtype.val h4) i.succ
    fin_cases i <;> exact h5

end FurtherNotions.StraightenedSign
end
