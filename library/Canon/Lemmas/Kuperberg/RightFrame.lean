/-
The frame of the 3-sphere by right-invariant vector fields: a framed Heegaard diagram which does
not present it.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.Kuperberg.FramedSphere

/-!
# The right-invariant frame of the 3-sphere

The vector fields `p ↦ i p, j p, k p` on the 3-sphere of unit quaternions are invariant under
right translations and form a positive frame. On the equator `x₀ = 0` this frame gives the
hemispheres `x₀ ≥ 0` and `x₀ ≤ 0` a framed Heegaard diagram of genus zero, as the frame
`p i, p j, p k` does: the combing changes its sign, the index `2` stays. But `i p` is not the
extension of the combing by which this diagram presents a framing: no chart which straightens
the equator and preserves the orientation takes the model field to a positive multiple of it.

* `Kuperberg.rightQuatFrame`: the frame `(i p, j p, k p)`.
* `Kuperberg.isFramedHeegaardCode_rightQuatFrame`: the framed diagram of genus zero.
* `Kuperberg.not_isPresented_rightQuatFrame`: the diagram does not present the frame.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

/-! ### The frame -/

/-- The product `(a₀ i + a₁ j + a₂ k) x` of an imaginary quaternion with the quaternion
`x = x₀ + x₁ i + x₂ j + x₃ k`, in coordinates. -/
noncomputable def quatMulLeft (x : EuclideanSpace ℝ (Fin 4)) (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[-x 1 * a 0 - x 2 * a 1 - x 3 * a 2, x 0 * a 0 + x 3 * a 1 - x 2 * a 2,
    -x 3 * a 0 + x 0 * a 1 + x 1 * a 2, x 2 * a 0 - x 1 * a 1 + x 0 * a 2]

/-- The matrix of `a ↦ x̄ a x` on imaginary quaternions. -/
noncomputable def rightTurnMatrix (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2, 2 * (x 1 * x 2 + x 0 * x 3),
      2 * (x 1 * x 3 - x 0 * x 2);
    2 * (x 1 * x 2 - x 0 * x 3), x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2,
      2 * (x 2 * x 3 + x 0 * x 1);
    2 * (x 1 * x 3 + x 0 * x 2), 2 * (x 2 * x 3 - x 0 * x 1),
      x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2]

/-- At a unit quaternion the matrix of `a ↦ x̄ a x` is orthogonal. -/
theorem rightTurnMatrix_mul_transpose (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    rightTurnMatrix p * (rightTurnMatrix p).transpose = 1 ∧
      (rightTurnMatrix p).transpose * rightTurnMatrix p = 1 := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four p
  set x : EuclideanSpace ℝ (Fin 4) := (p : EuclideanSpace ℝ (Fin 4))
  have h2 : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 2 = 1 := by rw [h, one_pow]
  constructor <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rightTurnMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
        first
        | linear_combination h2
        | ring

/-- At a unit quaternion `a ↦ x̄ a x` has determinant `1`. -/
theorem det_rightTurnMatrix (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (rightTurnMatrix p).det = 1 := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four p
  set x : EuclideanSpace ℝ (Fin 4) := (p : EuclideanSpace ℝ (Fin 4))
  have h3 : (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ^ 3 = 1 := by rw [h, one_pow]
  simp [rightTurnMatrix, Matrix.det_fin_three]
  linear_combination h3

/-- The rotation `a ↦ p̄ a p` of the imaginary quaternions. -/
noncomputable def rightTurn (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.ofLinearMap (Matrix.toLpLin 2 2 (rightTurnMatrix p))
    (Matrix.toLpLin 2 2 (rightTurnMatrix p).transpose)
    (by
      rw [Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul, (rightTurnMatrix_mul_transpose p).1,
        Matrix.toLin_one])
    (by
      rw [Matrix.toLpLin_eq_toLin, ← Matrix.toLin_mul, (rightTurnMatrix_mul_transpose p).2,
        Matrix.toLin_one])

/-- The frame of the tangent space of the 3-sphere at `p` formed by `i p`, `j p`, `k p`. -/
noncomputable def rightQuatFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p :=
  (rightTurn p).trans (Manifold.quatFrame p)

/-- The coordinates of the image of a vector under the rotation. -/
theorem rightTurn_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (a : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    rightTurn p a i = ∑ k, rightTurnMatrix p i k * a k := by
  simp [rightTurn, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Seen in `ℝ⁴`, the vectors of the frame at `p` are `i p`, `j p` and `k p`. -/
theorem mvfderiv_coe_rightQuatFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (a : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
        (rightQuatFrame p a) =
      quatMulLeft p a := by
  have h := Manifold.sum_sq_of_mem_sphere_fin_four p
  unfold rightQuatFrame
  rw [LinearEquiv.trans_apply, Manifold.mvfderiv_coe_quatFrame]
  set x : EuclideanSpace ℝ (Fin 4) := (p : EuclideanSpace ℝ (Fin 4)) with hx
  ext i
  fin_cases i <;>
    simp [quatMulLeft, Manifold.quatMul, rightTurn_apply, rightTurnMatrix, Fin.sum_univ_three,
      ← hx]
  · linear_combination (-x 1 * a 0 - x 2 * a 1 - x 3 * a 2) * h
  · linear_combination (x 0 * a 0 + x 3 * a 1 - x 2 * a 2) * h
  · linear_combination (-x 3 * a 0 + x 0 * a 1 + x 1 * a 2) * h
  · linear_combination (x 2 * a 0 - x 1 * a 1 + x 0 * a 2) * h

/-- The coordinates of a tangent vector in the frame are its scalar products in `ℝ⁴` with
`i p`, `j p` and `k p`. -/
theorem rightQuatFrame_symm_apply (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (w : TangentSpace (𝓡 3) p) (i : Fin 3) :
    (rightQuatFrame p).symm w i =
      inner ℝ (mvfderiv (𝓡 3)
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p w)
        (quatMulLeft p (EuclideanSpace.single i 1)) := by
  obtain ⟨a, rfl⟩ := (rightQuatFrame p).surjective w
  rw [mvfderiv_coe_rightQuatFrame, LinearEquiv.symm_apply_apply]
  have h := Manifold.sum_sq_of_mem_sphere_fin_four p
  fin_cases i <;> simp [quatMulLeft, PiLp.inner_apply, Fin.sum_univ_four]
  · linear_combination (-a 0) * h
  · linear_combination (-a 1) * h
  · linear_combination (-a 2) * h

/-- The rotation at the point `p` applied to the vector `a` is continuous in `p` and `a`. -/
private theorem continuous_rightTurn :
    Continuous fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × EuclideanSpace ℝ (Fin 3) =>
      rightTurn q.1 q.2 := by
  refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
  have hM : ∀ k : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 4) => rightTurnMatrix x i k := by
    intro k
    fin_cases i <;> fin_cases k <;> simp [rightTurnMatrix] <;> fun_prop
  refine (continuous_finsetSum Finset.univ fun k _ =>
    ((hM k).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd)).congr fun q => ?_
  exact (rightTurn_apply q.1 q.2 i).symm

/-- The frame `(i p, j p, k p)` is a framing of the 3-sphere for its standard orientation. -/
theorem isFraming_rightQuatFrame :
    Manifold.IsFraming (Manifold.sphereOrientation 3) rightQuatFrame := by
  refine ⟨Manifold.continuous_quatFrame.comp (continuous_fst.prodMk continuous_rightTurn),
    fun p => ?_⟩
  refine (Manifold.Orientation.map_trans_apply _ (Manifold.quatFrame p) _).trans ?_
  have hdet : LinearMap.det
      (rightTurn p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 := by
    rw [show (rightTurn p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 (rightTurnMatrix p) from rfl, Matrix.toLpLin_eq_toLin,
      LinearMap.det_toLin, det_rightTurnMatrix]
  have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      _root_.Orientation.map _ (rightTurn p) x = x := fun x =>
    (_root_.Orientation.map_eq_iff_det_pos x _ (Fintype.card_fin _)).2
      (by rw [hdet]; exact one_pos)
  exact (congrArg _ (key _)).trans (Manifold.quatFrame_orientation p)

/-! ### The framed diagram of genus zero -/

/-- The derivatives of `-x₀` along `i p`, `j p`, `k p` are `x₁`, `x₂`, `x₃`. -/
theorem frameGradient_rightQuatFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 3) :
    frameGradient (I := 𝓡 3) rightQuatFrame (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
          (q : EuclideanSpace ℝ (Fin 4))) p i =
      (p : EuclideanSpace ℝ (Fin 4)) i.succ := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  set l : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := -(EuclideanSpace.proj (0 : Fin 4))
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p :=
    (contMDiff_coe_sphere p).mdifferentiableAt one_ne_zero
  have hl : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) l
      (p : EuclideanSpace ℝ (Fin 4)) := l.differentiableAt.mdifferentiableAt
  have hcomp : (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => l
      (q : EuclideanSpace ℝ (Fin 4))) =
      l ∘ (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := rfl
  unfold frameGradient
  rw [hcomp, mfderiv_comp p hl hι, mfderiv_eq_fderiv, l.fderiv]
  refine (congrArg l (mvfderiv_coe_rightQuatFrame p _)).trans ?_
  fin_cases i <;> simp [quatMulLeft, l]

/-- The two frames have the same zeros of the combing on the equator. -/
theorem isCombingZero_rightQuatFrame_iff (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsCombingZero (I := 𝓡 3) rightQuatFrame (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
          (q : EuclideanSpace ℝ (Fin 4))) p ↔
      IsCombingZero (I := 𝓡 3) Manifold.quatFrame
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
            (q : EuclideanSpace ℝ (Fin 4))) p := by
  unfold IsCombingZero
  rw [frameGradient_rightQuatFrame, frameGradient_rightQuatFrame,
    frameGradient_quatFrame_neg_proj_zero, frameGradient_quatFrame_neg_proj_zero]

/-- In the plane of the chart the first coordinates of the coordinate directions are the
negatives of those in the frame `(p i, p j, p k)`. -/
theorem rightQuatFrame_symm_mfderiv_equatorChart {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    (rightQuatFrame (equatorChart v)).symm
        (mfderiv (𝓡 3) (𝓡 3) equatorChart v (EuclideanSpace.single 0 (1 : ℝ))) 0 =
      4 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2 * (4 * v 0 ^ 2 - 4 * v 1 ^ 2 + 1) ∧
    (rightQuatFrame (equatorChart v)).symm
        (mfderiv (𝓡 3) (𝓡 3) equatorChart v (EuclideanSpace.single 1 (1 : ℝ))) 0 =
      4 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2 * (8 * v 0 * v 1) := by
  have hD := (equatorChartDen_pos v).ne'
  rw [rightQuatFrame_symm_apply, rightQuatFrame_symm_apply, mvfderiv_coe_mfderiv_equatorChart,
    mvfderiv_coe_mfderiv_equatorChart, coe_equatorChart, fderiv_equatorChartMap_single_zero,
    fderiv_equatorChartMap_single_one]
  constructor <;>
    · simp [quatMulLeft, PiLp.inner_apply, Fin.sum_univ_four, equatorChartMap_apply_zero,
        equatorChartMap_apply_one, equatorChartMap_apply_two, equatorChartMap_apply_three, hv]
      simp only [hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hD
      field_simp
      ring

/-- The same coordinates along the unit circle of the chart. -/
theorem rightQuatFrame_symm_mfderiv_equatorChart_circle (s : ℝ) :
    (rightQuatFrame (equatorChart !₂[Real.cos s, Real.sin s, 0])).symm
        (mfderiv (𝓡 3) (𝓡 3) equatorChart !₂[Real.cos s, Real.sin s, 0]
          (EuclideanSpace.single 0 (1 : ℝ))) 0 = 4 / 25 * (1 + 4 * Real.cos (2 * s)) ∧
      (rightQuatFrame (equatorChart !₂[Real.cos s, Real.sin s, 0])).symm
        (mfderiv (𝓡 3) (𝓡 3) equatorChart !₂[Real.cos s, Real.sin s, 0]
          (EuclideanSpace.single 1 (1 : ℝ))) 0 = 16 / 25 * Real.sin (2 * s) := by
  obtain ⟨h0, h1⟩ := rightQuatFrame_symm_mfderiv_equatorChart
    (v := !₂[Real.cos s, Real.sin s, 0]) rfl
  have hcs := Real.cos_sq_add_sin_sq s
  rw [h0, h1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show 4 * (Real.cos s ^ 2 + Real.sin s ^ 2 + (0 : ℝ) ^ 2) + 1 = 5 by rw [hcs]; norm_num,
    Real.cos_two_mul, Real.sin_two_mul]
  constructor
  · linear_combination (-(16 / 25) : ℝ) * hcs
  · ring

/-- At the point `(0, e, 0)` of the chart, `e = ± 1/2`, the combing has a zero of index `1`. -/
theorem exists_isZeroChart_rightQuatFrame {e : ℝ} (he : e ^ 2 = 1 / 4) :
    ∃ χ, IsZeroChart (Manifold.sphereOrientation 3) rightQuatFrame
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
            (q : EuclideanSpace ℝ (Fin 4))) χ 1 ∧
      χ 0 = equatorChart !₂[0, e, 0] := by
  have hx : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have hy : HasFDerivAt (fun p : ℝ × ℝ => e + p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
    hasFDerivAt_snd.const_add e
  have hX := (((hx.pow 2).const_mul 4).fun_sub ((hy.pow 2).const_mul 4)).add_const 1
  have hY := (hx.const_mul 8).fun_mul hy
  refine exists_isZeroChart_one isSurfaceChart_equatorChart (c := !₂[0, e, 0]) rfl
    (G := fun p => (4 * p.1 ^ 2 - 4 * (e + p.2) ^ 2 + 1, 8 * p.1 * (e + p.2)))
    (by fun_prop) (by simp [he]) (hX.prodMk hY) ?_ (fun x y => ?_) ?_
  · simp
    nlinarith
  · set v : EuclideanSpace ℝ (Fin 3) := !₂[0, e, 0] + !₂[x, y, 0] with hv
    obtain ⟨h1, h2⟩ := rightQuatFrame_symm_mfderiv_equatorChart (v := v) (by simp [hv])
    refine ⟨4 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2, ?_, h1.trans ?_, h2.trans ?_⟩
    · have := equatorChartDen_pos v
      positivity
    · simp [hv]
    · simp [hv]
  · rw [Metric.eventually_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun v hv hv2 hz => ?_⟩
    have hcoord := (PiLp.norm_apply_le (v - !₂[0, e, 0]) 1).trans_lt (by rwa [← dist_eq_norm])
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at hcoord
    have h2 : (e - 1 / 2) * (e + 1 / 2) = 0 := by linear_combination he
    rcases (isCombingZero_equatorChart_iff hv2).1
      ((isCombingZero_rightQuatFrame_iff _).1 hz) with rfl | rfl <;>
      rcases mul_eq_zero.1 h2 with h | h
    · rw [show e = 1 / 2 by linarith]
    · rw [show e = -(1 / 2) by linarith] at hcoord
      norm_num at hcoord
    · rw [show e = 1 / 2 by linarith] at hcoord
      norm_num at hcoord
    · rw [show e = -(1 / 2) by linarith]

/-- In the disc of the chart the projection of `i p` vanishes at `i` and `-i` only, two zeros of
index `1` of opposite types. -/
theorem isOppositePair_rightQuatFrame :
    IsOppositePair (Manifold.sphereOrientation 3) rightQuatFrame
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
            (q : EuclideanSpace ℝ (Fin 4))) equatorChart := by
  obtain ⟨χu, hu, hu0⟩ := exists_isZeroChart_rightQuatFrame (e := 1 / 2) (by norm_num)
  obtain ⟨χl, hl, hl0⟩ := exists_isZeroChart_rightQuatFrame (e := -(1 / 2)) (by norm_num)
  have hzeros : {p | IsCombingZero (I := 𝓡 3) rightQuatFrame
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
          (q : EuclideanSpace ℝ (Fin 4))) p} =
      {p | IsCombingZero (I := 𝓡 3) Manifold.quatFrame
          (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
            (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
              (q : EuclideanSpace ℝ (Fin 4))) p} :=
    Set.ext fun p => isCombingZero_rightQuatFrame_iff p
  refine ⟨χu, χl, hu, hl, ?_, ?_, ?_⟩
  · rw [hu0, frameGradient_rightQuatFrame]
    change 0 < equatorChartMap _ 1
    rw [equatorChartMap_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [hl0, frameGradient_rightQuatFrame]
    change equatorChartMap _ 1 < 0
    rw [equatorChartMap_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [hu0, hl0, hzeros]
    have hpt : ∀ e : ℝ, e ^ 2 = 1 / 4 →
        (!₂[0, e, 0] : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc := fun e he => by
      refine ⟨rfl, ?_⟩
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
      simp [he]
      norm_num
    ext p
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact (isCombingZero_equatorChart_iff hv.1).1 hz |>.imp (congrArg equatorChart)
        (congrArg equatorChart)
    · rintro (rfl | rfl)
      · exact ⟨⟨_, hpt _ (by norm_num), rfl⟩, (isCombingZero_equatorChart_iff rfl).2 (Or.inl rfl)⟩
      · exact ⟨⟨_, hpt _ (by norm_num), rfl⟩, (isCombingZero_equatorChart_iff rfl).2 (Or.inr rfl)⟩

/-- The chart shows the zero of index `2` of the combing by `i p`. -/
theorem isIndexTwoChart_rightQuatFrame :
    IsIndexTwoChart (Manifold.sphereOrientation 3) rightQuatFrame
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
            (q : EuclideanSpace ℝ (Fin 4))) equatorChart := by
  obtain ⟨-, ⟨b, hb, hb0, hbs⟩, ⟨a, ha, haper, hang⟩, -⟩ := isIndexTwoChart_equatorChart
  refine ⟨isSurfaceChart_equatorChart, ⟨fun v => -b v, hb.neg, fun v hv => ?_, fun s => ?_⟩,
    ⟨fun s => a s + 1 / 2, ha.add continuous_const, fun s => ?_, fun s => ?_⟩,
    isOppositePair_rightQuatFrame⟩
  · rw [neg_eq_zero]
    exact hb0 v hv
  · obtain ⟨hX, hY⟩ := quatFrame_symm_mfderiv_equatorChart_circle s
    obtain ⟨hX', hY'⟩ := rightQuatFrame_symm_mfderiv_equatorChart_circle s
    have hb' := hbs s
    rw [hX, hY] at hb'
    rw [hX', hY']
    simp [hb']
  · simp only [haper]
    ring
  · obtain ⟨hX, hY⟩ := quatFrame_symm_mfderiv_equatorChart_circle s
    obtain ⟨hX', hY'⟩ := rightQuatFrame_symm_mfderiv_equatorChart_circle s
    have h := hang s
    rw [hX, hY] at h
    rw [hX', hY']
    obtain ⟨h1, h2⟩ := h
    have e : 2 * π * (a s + 1 / 2) = 2 * π * a s + π := by ring
    unfold IsAngle
    rw [e, Real.sin_add_pi, Real.cos_add_pi]
    constructor
    · linear_combination h1
    · linarith

/-- The hemispheres `x₀ ≥ 0` and `x₀ ≤ 0`, framed by `(i p, j p, k p)`, form a framed Heegaard
diagram of genus zero of the 3-sphere. -/
theorem isFramedHeegaardCode_rightQuatFrame
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {X : Type*} [IsEmpty X]
    (lower upper : Fin 0 → ℝ × List X) (n t : X → ℤ) :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) rightQuatFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1)}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1) ≤ 0}
      α β lower upper n t := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine ⟨isFraming_rightQuatFrame,
    (Manifold3.isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
      (EuclideanSpace.single 0 1) (by simp)).isHeegaardDiagram_zero α β,
    (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
        (q : EuclideanSpace ℝ (Fin 4))), ?_, ?_, ?_, fun p hp => ?_, ?_⟩
  · exact (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)).contMDiff.comp
      contMDiff_coe_sphere
  · ext p
    simp [EuclideanSpace.inner_single_right]
  · ext p
    simp [EuclideanSpace.inner_single_right]
  · by_contra hcon
    simp only [not_exists, not_not, frameGradient_rightQuatFrame] at hcon
    have hsq := Manifold.sum_sq_of_mem_sphere_fin_four p
    have h0 : (p : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by simpa using hp
    have h1 : (p : EuclideanSpace ℝ (Fin 4)) 1 = 0 := hcon 0
    have h2 : (p : EuclideanSpace ℝ (Fin 4)) 2 = 0 := hcon 1
    have h3 : (p : EuclideanSpace ℝ (Fin 4)) 3 = 0 := hcon 2
    rw [h0, h1, h2, h3] at hsq
    norm_num at hsq
  · refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun i => i.elim0, fun j => j.elim0,
      ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
        isEmptyElim, fun i₀ => i₀.elim0, fun i₀ => i₀.elim0, fun j₀ => j₀.elim0⟩,
      equatorChart, isIndexTwoChart_rightQuatFrame, fun v _ i => i.elim0, fun p hp hz => ?_⟩
    refine Or.inr (Or.inr ?_)
    obtain ⟨h1, h2⟩ := hz
    rw [frameGradient_rightQuatFrame] at h1 h2
    have h0 : (p : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by simpa using hp
    obtain ⟨v, hv2, hv, hvp⟩ := exists_equatorChart_eq p h0 h1 h2
    exact ⟨v, ⟨hv2, hv.le⟩, hvp⟩

/-! ### The diagram does not present the frame -/

/-- A function which vanishes at `0` and near `0` nowhere has the sign opposite to that of its
argument has a nonnegative derivative at `0`. -/
private theorem hasDerivAt_nonneg_of_mul_nonneg {f : ℝ → ℝ} {f' : ℝ} (h : HasDerivAt f f' 0)
    (h0 : f 0 = 0) (hf : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * f t) : 0 ≤ f' := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h) ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hf, self_mem_nhdsWithin] with t ht ht0
  have ht0' : t ≠ 0 := ht0
  rw [slope_def_field, h0, sub_zero, sub_zero]
  rcases ht0'.lt_or_gt with h' | h'
  · exact div_nonneg_of_nonpos (nonpos_of_mul_nonneg_right ht h') h'.le
  · exact div_nonneg (nonneg_of_mul_nonneg_right ht h') h'.le

/-- No data present the frame `(i p, j p, k p)` by the diagram of genus zero on the hemispheres
`x₀ ≥ 0` (lower) and `x₀ ≤ 0` (upper). Let `g` be a chart which straightens the equator, read in
`ℝ⁴`, and suppose that `i g` is a positive multiple of the derivative of `g` along the model
field near the origin. Then the first row of the derivative at `0` is `(0, 0, d)` with `d ≤ 0`,
`g₁ 0 = 0`, and the derivative of `g₁` along the second direction is `λ ≥ 0`; so the determinant
of `g` and its three derivatives at `0` is a nonnegative multiple of `d λ`, and not positive. -/
theorem not_isPresented_rightQuatFrame
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ¬ Integrals.IsFramedValue.IsPresented (Manifold.sphereOrientation 3) rightQuatFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1)}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1) ≤ 0}
      α β := by
  rintro ⟨χ, hχ, -, hor, hside, -, hmodel, -, -⟩
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun v => (χ v : _)
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hg : Differentiable ℝ g :=
    ((contMDiff_coe_sphere (n := 3) (m := ∞)).comp hχ).contDiff.differentiable (by simp)
  have hsign : ∀ v, (0 ≤ g v 0 ↔ v 2 ≤ 0) ∧ (g v 0 ≤ 0 ↔ 0 ≤ v 2) := fun v => by
    simpa [g, EuclideanSpace.inner_single_right] using hside v
  have hplane : ∀ v, v 2 = 0 → g v 0 = 0 := fun v hv =>
    le_antisymm ((hsign v).2.2 hv.ge) ((hsign v).1.2 hv.le)
  have hline : ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) (i : Fin 4),
      HasDerivAt (fun t : ℝ => g (v + EuclideanSpace.single j t) i)
        (fderiv ℝ g v (EuclideanSpace.single j 1) i) 0 := fun v j i => by
    have h : HasDerivAt (fun t : ℝ => v + t • EuclideanSpace.single j (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single j (1 : ℝ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add v
    have e : ∀ t : ℝ, t • EuclideanSpace.single j (1 : ℝ) = EuclideanSpace.single j t := fun t => by
      ext k
      simp
    simp only [e] at h
    have hv : HasFDerivAt g (fderiv ℝ g v) (v + EuclideanSpace.single j (0 : ℝ)) := by
      rw [show v + EuclideanSpace.single j (0 : ℝ) = v by simp]
      exact (hg v).hasFDerivAt
    have h' : HasDerivAt (fun t : ℝ => g (v + EuclideanSpace.single j t))
        (fderiv ℝ g v (EuclideanSpace.single j 1)) 0 := by
      have hv' : HasFDerivAt g (fderiv ℝ g v)
          ((fun t : ℝ => v + EuclideanSpace.single j t) 0) := hv
      exact hv'.comp_hasDerivAt (0 : ℝ) h
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h'
  -- the first row of the derivative in the plane
  have hrow : ∀ (v : EuclideanSpace ℝ (Fin 3)), v 2 = 0 → ∀ j : Fin 3, j ≠ 2 →
      fderiv ℝ g v (EuclideanSpace.single j 1) 0 = 0 := fun v hv j hj => by
    refine (hline v j 0).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun t => hplane _ (by simp [hv, hj.symm])
  have hdown : ∀ (v : EuclideanSpace ℝ (Fin 3)), v 2 = 0 →
      fderiv ℝ g v (EuclideanSpace.single 2 1) 0 ≤ 0 := fun v hv => by
    refine neg_nonneg.1 (hasDerivAt_nonneg_of_mul_nonneg (hline v 2 0).fun_neg
      (by simpa using hplane _ (by simp [hv] :
        (v + EuclideanSpace.single 2 (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) 2 = 0))
      (Eventually.of_forall fun t => ?_))
    rcases le_total 0 t with h | h
    · have := (hsign (v + EuclideanSpace.single 2 t)).2.2 (by simpa [hv] using h)
      exact mul_nonneg h (neg_nonneg.2 this)
    · have := (hsign (v + EuclideanSpace.single 2 t)).1.2 (by simpa [hv] using h)
      exact mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.2 this)
  -- the model field
  have hfield : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ 1 → ∃ c : ℝ, 0 < c ∧
      quatMulLeft (g v) (EuclideanSpace.single 0 1) =
        c • fderiv ℝ g v (IsPresentedFraming.modelCombing v) := fun v hv => by
    obtain ⟨c, hc, h⟩ := hmodel v hv
    refine ⟨c, hc, ?_⟩
    rw [Manifold.fderiv_coe_sphere_comp_apply 3 (hχ.mdifferentiableAt (by simp)), ← map_smul,
      ← h, mvfderiv_coe_rightQuatFrame]
  have hsecond : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ≤ 1 → v 2 = 0 → 0 ≤ v 1 * g v 1 := by
    intro v hv hv2
    obtain ⟨c, hc, h⟩ := hfield v hv
    have hm : IsPresentedFraming.modelCombing v =
        (v 1 ^ 2 - v 0 ^ 2 - 1 / 4) • EuclideanSpace.single 0 (1 : ℝ) +
          (-2 * v 0 * v 1) • EuclideanSpace.single 1 (1 : ℝ) +
          v 1 • EuclideanSpace.single 2 (1 : ℝ) := by
      ext i
      fin_cases i <;> simp [IsPresentedFraming.modelCombing, hv2]
    rw [hm, map_add, map_add, map_smul, map_smul, map_smul] at h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) h
    simp [quatMulLeft, hrow v hv2 0 (by decide), hrow v hv2 1 (by decide)] at h0
    have e : v 1 * g v 1 =
        c * v 1 ^ 2 * -(fderiv ℝ g v (EuclideanSpace.single 2 1) 0) := by
      linear_combination (-v 1) * h0
    rw [e]
    exact mul_nonneg (by positivity) (neg_nonneg.2 (hdown v hv2))
  obtain ⟨c, hc, h⟩ := hfield 0 (by simp)
  have hm : IsPresentedFraming.modelCombing 0 =
      (-(1 / 4) : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [IsPresentedFraming.modelCombing]
  rw [hm, map_smul, smul_smul] at h
  have hg0 : g 0 0 = 0 := hplane 0 rfl
  have ha : ∀ i, fderiv ℝ g 0 (EuclideanSpace.single 0 1) i =
      -(4 / c) * quatMulLeft (g 0) (EuclideanSpace.single 0 1) i := fun i => by
    rw [h, PiLp.smul_apply, smul_eq_mul]
    field_simp
  have hg1 : g 0 1 = 0 := by
    have := ha 0
    rw [hrow 0 rfl 0 (by decide)] at this
    simpa [quatMulLeft, hc.ne'] using this.symm
  have hlam : 0 ≤ fderiv ℝ g 0 (EuclideanSpace.single 1 1) 1 := by
    refine hasDerivAt_nonneg_of_mul_nonneg (hline 0 1 1) ?_ ?_
    · rw [show (0 : EuclideanSpace ℝ (Fin 3)) + EuclideanSpace.single 1 (0 : ℝ) = 0 by simp]
      exact hg1
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    have := hsecond (EuclideanSpace.single 1 t) (by simpa using ht) (by simp)
    simpa using this
  have hd := hdown 0 rfl
  have hdet := (Manifold.preservesAt_euclidean_sphereOrientation_iff 3
    (hχ.mdifferentiableAt (by simp))).1 (hor 0)
  have hcons : (Fin.cons (g 0) (fun j : Fin 3 => fderiv ℝ g 0
        (EuclideanSpace.single j (1 : ℝ))) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![g 0, fderiv ℝ g 0 (EuclideanSpace.single 0 1), fderiv ℝ g 0 (EuclideanSpace.single 1 1),
        fderiv ℝ g 0 (EuclideanSpace.single 2 1)] := by
    ext j : 1
    fin_cases j <;> rfl
  change 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det (Fin.cons (g 0) fun j : Fin 3 =>
    fderiv ℝ g 0 (EuclideanSpace.single j (1 : ℝ))) at hdet
  rw [hcons, Manifold3.det_basisFun_fin_four, hg0, hg1, hrow 0 rfl 0 (by decide),
    hrow 0 rfl 1 (by decide), ha 1, ha 2, ha 3] at hdet
  simp [quatMulLeft, hg0, hg1] at hdet
  have hA : 0 ≤ 4 / c * (g 0 2 ^ 2 + g 0 3 ^ 2) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hA hlam) (neg_nonneg.2 hd)]

end Kuperberg
