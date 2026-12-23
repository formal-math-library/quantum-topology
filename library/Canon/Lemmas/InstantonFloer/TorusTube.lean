/-
A tubular neighbourhood of a coordinate circle of the flat three-torus.
-/
import Canon.Lemmas.InstantonFloer.TorusAxis
import Canon.Lemmas.Manifold.CircleVelocity
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# A tube around a coordinate circle of the torus

The circle in the first coordinate direction through the origin of `ℝ³ / ℤ³` has the tubular
neighbourhood of the points whose last two coordinates form a vector of length less than `1/4`,
parametrised by `S¹ × ℂ` through `z ↦ z / (4 √(1 + |z|²))`.

## Main results

* `InstantonFloer.TorusTube.contMDiff_tube`, `InstantonFloer.TorusTube.isOpenEmbedding_tube`.
* `InstantonFloer.TorusTube.mfderiv_tube`: the differential on the frame of `S¹ × ℂ`.
-/

open Set Function Topology
open scoped Manifold ContDiff Real
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer.TorusTube

/-- The normal coordinate: the open disc of radius `1/4` parametrised by `ℂ`. -/
def squash (z : ℂ) : ℂ := ((√(1 + ‖z‖ ^ 2))⁻¹ / 4) • z

/-- The point of `ℝ³` with angle `t` along the axis and normal coordinate `squash z`. -/
def axisPoint (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1 / (2 * π), (squash q.2).re, (squash q.2).im]

/-- The tube, a map of `S¹ × ℂ` into the torus. -/
def tube (p : Circle × ℂ) : FlatTorus 3 :=
  Manifold.FlatTorus.proj (axisPoint (Complex.arg p.1, p.2))

/-- The normal coordinate is smooth. -/
theorem contDiff_squash : ContDiff ℝ ∞ squash :=
  (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity).inv
    (fun z => (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2)).ne')).div_const 4
    |>.smul contDiff_id

/-- The parametrisation in `ℝ³` is smooth. -/
theorem contDiff_axisPoint : ContDiff ℝ ∞ axisPoint := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_fst.div_const _
  · exact Complex.reCLM.contDiff.comp (contDiff_squash.comp contDiff_snd)
  · exact Complex.imCLM.contDiff.comp (contDiff_squash.comp contDiff_snd)

/-- The tube does not depend on the choice of the angle. -/
theorem tube_exp (t : ℝ) (z : ℂ) :
    tube (Circle.exp t, z) = Manifold.FlatTorus.proj (axisPoint (t, z)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Complex.arg (Circle.exp t) = t + k * (2 * π) :=
    Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  refine Manifold.FlatTorus.proj_eq_proj_iff.2 fun i => ?_
  fin_cases i
  · refine ⟨-k, ?_⟩
    simp [axisPoint, -Circle.coe_exp, hk]
    field_simp
    ring
  · exact ⟨0, by simp [axisPoint]⟩
  · exact ⟨0, by simp [axisPoint]⟩

/-- The tube is smooth. -/
theorem contMDiff_tube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ tube := fun p => by
  have h : tube = fun q : Circle × ℂ =>
      Manifold.FlatTorus.proj (axisPoint (Manifold.circleSection p.1 q.1, q.2)) := by
    funext q
    conv_lhs => rw [show q = (Circle.exp (Manifold.circleSection p.1 q.1), q.2) by
      rw [Manifold.circleExp_circleSection]]
    exact tube_exp _ _
  rw [h]
  refine (Manifold.FlatTorus.contMDiff_proj ∞ _).comp p (contDiff_axisPoint.contMDiff.contMDiffAt.comp p ?_)
  rw [contMDiffAt_prod_module_iff]
  exact ⟨(Manifold.contMDiffAt_circleSection p.1).comp p contMDiffAt_fst, contMDiffAt_snd⟩

/-- The squashing as a homeomorphism of the plane onto the open unit disc, divided by four. -/
theorem squash_eq (z : ℂ) : squash z = (4 : ℝ)⁻¹ • ((Homeomorph.unitBall z : Metric.ball (0 : ℂ) 1) : ℂ) := by
  rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, squash, smul_smul,
    div_eq_inv_mul]

/-- The values of the squashing are shorter than `1/4`. -/
theorem norm_squash_lt (z : ℂ) : ‖squash z‖ < 1 / 4 := by
  have := mem_ball_zero_iff.1 (Homeomorph.unitBall z).2
  rw [squash_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- The squashing is injective. -/
theorem squash_injective : Injective squash := fun z w h => by
  rw [squash_eq, squash_eq] at h
  exact Homeomorph.unitBall.injective (Subtype.ext (smul_right_injective ℂ (by norm_num) h))

/-- The squashing is open. -/
theorem isOpenMap_squash : IsOpenMap squash := by
  rw [show squash = (fun w : ℂ => (4 : ℝ)⁻¹ • w) ∘ (Subtype.val : Metric.ball (0 : ℂ) 1 → ℂ) ∘
    Homeomorph.unitBall from funext squash_eq]
  exact (isOpenMap_smul₀ (by norm_num)).comp
    (Metric.isOpen_ball.isOpenMap_subtype_val.comp Homeomorph.unitBall.isOpenMap)

/-- The parametrisation in `ℝ³` is open. -/
theorem isOpenMap_axisPoint : IsOpenMap axisPoint := by
  let L : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.toContinuousLinearEquiv (show (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
      { toFun := fun q : ℝ × ℂ => (!₂[q.1, q.2.re, q.2.im] : EuclideanSpace ℝ (Fin 3))
        invFun := fun v : EuclideanSpace ℝ (Fin 3) => (v 0, (⟨v 1, v 2⟩ : ℂ))
        map_add' := fun q r => by ext i; fin_cases i <;> simp
        map_smul' := fun s q => by ext i; fin_cases i <;> simp
        left_inv := fun q => by ext <;> simp
        right_inv := fun v => by ext i; fin_cases i <;> simp })
  have : axisPoint = L ∘ Prod.map (fun t => (2 * π)⁻¹ * t) squash := by
    funext q
    ext i
    fin_cases i <;> simp [axisPoint, L, div_eq_inv_mul]
  rw [this]
  exact L.isOpenMap.comp ((show IsOpenMap fun t : ℝ => (2 * π)⁻¹ * t from
    (Homeomorph.mulLeft₀ (2 * π)⁻¹ (inv_ne_zero (by positivity))).isOpenMap).prodMap isOpenMap_squash)

/-- The tube is injective. -/
theorem tube_injective : Injective tube := by
  rintro ⟨s, z⟩ ⟨s', z'⟩ h
  have hi := Manifold.FlatTorus.proj_eq_proj_iff.1 (h : Manifold.FlatTorus.proj _ = Manifold.FlatTorus.proj _)
  have hsmall : ∀ {u v : ℝ} {m : ℤ}, |u| < 1 / 4 → |v| < 1 / 4 → u - v = m → u = v := by
    intro u v m hu hv hm
    have : |((m : ℤ) : ℝ)| < 1 := by
      rw [← hm]
      calc |u - v| ≤ |u| + |v| := abs_sub u v
        _ < 1 := by linarith
    have : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [this, Int.cast_zero, sub_eq_zero] at hm
    exact hm
  have hre : (squash z).re = (squash z').re := by
    obtain ⟨m, hm⟩ := hi 1
    refine (hsmall (m := m) ((Complex.abs_re_le_norm _).trans_lt (norm_squash_lt z'))
      ((Complex.abs_re_le_norm _).trans_lt (norm_squash_lt z)) ?_).symm
    simpa [axisPoint] using hm
  have him : (squash z).im = (squash z').im := by
    obtain ⟨m, hm⟩ := hi 2
    refine (hsmall (m := m) ((Complex.abs_im_le_norm _).trans_lt (norm_squash_lt z'))
      ((Complex.abs_im_le_norm _).trans_lt (norm_squash_lt z)) ?_).symm
    simpa [axisPoint] using hm
  have hz : z = z' := squash_injective (Complex.ext hre him)
  obtain ⟨m, hm⟩ := hi 0
  simp [axisPoint] at hm
  have hs : s = s' := by
    rw [← Circle.exp_arg s, ← Circle.exp_arg s']
    refine Circle.exp_eq_exp.2 ⟨-m, ?_⟩
    push_cast
    field_simp at hm
    linarith
  rw [hs, hz]

/-- The tube is an open embedding. -/
theorem isOpenEmbedding_tube : IsOpenEmbedding tube := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap contMDiff_tube.continuous
    tube_injective fun O hO => ?_
  have hO' : IsOpen ((fun q : ℝ × ℂ => (Circle.exp q.1, q.2)) ⁻¹' O) :=
    hO.preimage ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd)
  rw [show tube '' O = Manifold.FlatTorus.proj '' (axisPoint ''
    ((fun q : ℝ × ℂ => (Circle.exp q.1, q.2)) ⁻¹' O)) from ?_]
  · exact Manifold.FlatTorus.isOpenMap_proj _ (isOpenMap_axisPoint _ hO')
  ext x
  constructor
  · rintro ⟨⟨s, z⟩, hp, rfl⟩
    exact ⟨_, ⟨(Complex.arg s, z), by simpa [Circle.exp_arg] using hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨t, z⟩, hp, rfl⟩, rfl⟩
    exact ⟨_, hp, tube_exp t z⟩

/-- The core of the tube is the coordinate circle. -/
theorem tube_zero (s : Circle) : tube (s, 0) = TorusAxis.circle 0 0 s := by
  simp only [tube, TorusAxis.circle, Manifold.circleDescent, TorusAxis.curve, TorusAxis.line]
  congr 1
  ext i
  fin_cases i <;> simp [axisPoint, squash]

/-- The differential of the squashing. -/
def squashDeriv (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((√(1 + ‖z‖ ^ 2))⁻¹ / 4) • ContinuousLinearMap.id ℝ ℂ -
    (((√(1 + ‖z‖ ^ 2))⁻¹ ^ 3 / 4) • innerSL ℝ z).smulRight z

/-- The squashing has that differential. -/
theorem hasFDerivAt_squash (z : ℂ) : HasFDerivAt squash (squashDeriv z) z := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have h1 : HasFDerivAt (fun w : ℂ => √(1 + ‖w‖ ^ 2))
      ((√(1 + ‖z‖ ^ 2))⁻¹ • innerSL ℝ z) z := by
    refine (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1).sqrt hpos.ne').congr_fderiv ?_
    ext w
    simp
    ring
  have h2 := (((hasDerivAt_inv (Real.sqrt_pos.2 hpos).ne').comp_hasFDerivAt z h1).mul_const
    (1 / 4 : ℝ)).smul (hasFDerivAt_id z)
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  · ext w
    simp [squashDeriv, div_eq_mul_inv]
    ring
  · simp [squash, div_eq_mul_inv]

/-- The differential of the tube at `(exp (i t), z)` on `c` times the velocity and a normal
vector `w`. -/
theorem mfderiv_tube (t : ℝ) (z : ℂ) (c : ℝ) (w : ℂ) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) tube
        (Circle.exp t, z) (c • Manifold.circleExpVelocity t, w)) =
      !₂[c / (2 * π), (squashDeriv z w).re, (squashDeriv z w).im] := by
  have hexp : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (Prod.map Circle.exp (id : ℂ → ℂ)) (t, z)
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t).prodMap (ContinuousLinearMap.id ℝ ℂ)) :=
    by
      have h := HasMFDerivAt.prodMap (p := (t, z))
        (Manifold.mdifferentiableAt_circleExp t).hasMFDerivAt
        (hasMFDerivAt_id (I := 𝓘(ℝ, ℂ)) z)
      simp only [mfderiv_id] at h ⊢
      exact h
  have htube : HasMFDerivAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) tube (Circle.exp t, z)
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) tube (Circle.exp t, z)) :=
    ((contMDiff_tube _).mdifferentiableAt (by simp)).hasMFDerivAt
  have hcomp := htube.comp (t, z) hexp
  have hA : HasFDerivAt axisPoint (fderiv ℝ axisPoint (t, z)) (t, z) :=
    (contDiff_axisPoint.differentiable (by simp) _).hasFDerivAt
  have hP : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Manifold.FlatTorus.proj ∘ axisPoint) (t, z)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).comp (fderiv ℝ axisPoint (t, z))) := by
    have hp : HasMFDerivAt (𝓡 3) (𝓡 3)
        (Manifold.FlatTorus.proj : EuclideanSpace ℝ (Fin 3) → FlatTorus 3) (axisPoint (t, z))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
      rw [← Manifold.FlatTorus.mfderiv_proj (axisPoint (t, z))]
      exact ((Manifold.FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero).hasMFDerivAt
    exact hp.comp (t, z) hA.hasMFDerivAt
  have hfun : tube ∘ Prod.map Circle.exp (id : ℂ → ℂ) = Manifold.FlatTorus.proj ∘ axisPoint :=
    funext fun q => tube_exp q.1 q.2
  rw [hfun] at hcomp
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hP
  have key := DFunLike.congr_fun (hasMFDerivAt_unique hcomp hP) (c, w)
  have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t c : EuclideanSpace ℝ (Fin 1)) =
      c • Manifold.circleExpVelocity t := Manifold.mfderiv_circleExp_apply t c
  have key' : (show EuclideanSpace ℝ (Fin 3) from mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) tube
      (Circle.exp t, z) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t c, w)) =
        fderiv ℝ axisPoint (t, z) (c, w) := key
  rw [hv] at key'
  refine key'.trans ?_
  have h0 := (EuclideanSpace.proj (0 : Fin 3) : _ →L[ℝ] ℝ).hasFDerivAt.comp (t, z) hA
  have h1 := (EuclideanSpace.proj (1 : Fin 3) : _ →L[ℝ] ℝ).hasFDerivAt.comp (t, z) hA
  have h2 := (EuclideanSpace.proj (2 : Fin 3) : _ →L[ℝ] ℝ).hasFDerivAt.comp (t, z) hA
  have g0 : HasFDerivAt (fun q : ℝ × ℂ => axisPoint q 0)
      ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ) (t, z) := by
    simpa [axisPoint, div_eq_mul_inv, mul_comm] using
      (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.const_mul (2 * π)⁻¹
  have hs : HasFDerivAt (fun q : ℝ × ℂ => squash q.2)
      ((squashDeriv z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) (t, z) :=
    HasFDerivAt.comp (g := squash) (f := Prod.snd) (t, z) (hasFDerivAt_squash z)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := (t, z)))
  have g1 : HasFDerivAt (fun q : ℝ × ℂ => axisPoint q 1)
      (Complex.reCLM.comp ((squashDeriv z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, z) := by
    simpa [axisPoint, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp (t, z) hs
  have g2 : HasFDerivAt (fun q : ℝ × ℂ => axisPoint q 2)
      (Complex.imCLM.comp ((squashDeriv z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (t, z) := by
    simpa [axisPoint, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp (t, z) hs
  have e0 := DFunLike.congr_fun (h0.unique g0) (c, w)
  have e1 := DFunLike.congr_fun (h1.unique g1) (c, w)
  have e2 := DFunLike.congr_fun (h2.unique g2) (c, w)
  simp at e0 e1 e2
  ext i
  fin_cases i <;> simp [e0, e1, e2, div_eq_mul_inv, mul_comm]

/-- The determinant of the differential of the squashing, on the frame `1, i`, is positive. -/
theorem squashDeriv_det_pos (z : ℂ) :
    0 < (squashDeriv z 1).re * (squashDeriv z Complex.I).im -
      (squashDeriv z Complex.I).re * (squashDeriv z 1).im := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  have hk : 0 < (√(1 + ‖z‖ ^ 2))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hpos)
  set k : ℝ := (√(1 + ‖z‖ ^ 2))⁻¹ with hk'
  have hk2 : k ^ 2 * (1 + z.re ^ 2 + z.im ^ 2) = 1 := by
    rw [hk', inv_pow, Real.sq_sqrt hpos.le, show ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring, ← add_assoc]
    exact inv_mul_cancel₀ (by positivity)
  have : (squashDeriv z 1).re * (squashDeriv z Complex.I).im -
      (squashDeriv z Complex.I).re * (squashDeriv z 1).im = k ^ 4 / 16 := by
    simp [squashDeriv, ← hk', -inv_pow]
    rw [show ((k : ℂ) ^ 3).re = k ^ 3 by rw [← Complex.ofReal_pow, Complex.ofReal_re],
      show ((k : ℂ) ^ 3).im = 0 by rw [← Complex.ofReal_pow, Complex.ofReal_im]]
    linear_combination (-(k ^ 2) / 16) * hk2
  rw [this]
  positivity

/-- The differential of the tube has positive determinant on the frame made of the counterclockwise
vector of the circle, `1` and `i`. -/
theorem det_tube_pos (p : Circle × ℂ) : 0 < Matrix.det (Matrix.of fun j k : Fin 3 =>
    (show EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) tube p)
      (![(Manifold.circleExpVelocity (Complex.arg p.1), (0 : ℂ)), (0, 1), (0, Complex.I)] k) j) := by
  obtain ⟨s, z⟩ := p
  have hs : Circle.exp (Complex.arg s) = s := Circle.exp_arg s
  let A : EuclideanSpace ℝ (Fin 1) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) tube (s, z)
  have h0 := mfderiv_tube (Complex.arg s) z 1 0
  have h1 := mfderiv_tube (Complex.arg s) z 0 1
  have h2 := mfderiv_tube (Complex.arg s) z 0 Complex.I
  rw [one_smul, hs] at h0
  rw [zero_smul, hs] at h1 h2
  have g0 : A (Manifold.circleExpVelocity (Complex.arg s), 0) = _ := h0
  have g1 : A (0, 1) = _ := h1
  have g2 : A (0, Complex.I) = _ := h2
  have hd := squashDeriv_det_pos z
  change 0 < Matrix.det (Matrix.of fun j k : Fin 3 =>
    A (![(Manifold.circleExpVelocity (Complex.arg s), (0 : ℂ)), (0, 1), (0, Complex.I)] k) j)
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [g0, g1, g2]
  simp
  have : 0 < (2 * π)⁻¹ * ((squashDeriv z 1).re * (squashDeriv z Complex.I).im -
      (squashDeriv z Complex.I).re * (squashDeriv z 1).im) :=
    mul_pos (by positivity) hd
  ring_nf at this ⊢
  linarith

end InstantonFloer.TorusTube
