/-
A chart of Euclidean three-space that flattens a surface and a transverse plane together.
-/
import Canon.Lemmas.Jordan.CurveTheorem
import Canon.Lemmas.Knot.SpanningStep
import Canon.Lemmas.Knot.SumPrinciple.BoxClamp

/-!
# The corner chart of a surface at a transverse level

Let `S` be a smooth surface of `ℝ³` near a point `c₀` of the plane `x = a`, and let the plane be
transverse to `S` at `c₀`.  Near `c₀` there are coordinates of `ℝ³` in which `S` is the first
coordinate plane and the plane `x = a` is the second one: the first coordinate is the one of a
chart that flattens `S`, the second is `x - a`, and a third linear coordinate completes them.

## Main statements

* `Knot.exists_localInverse_det_pos`: a smooth map with positive Jacobian determinant at a point
  has a smooth local inverse with positive Jacobian determinant on a ball around the image of
  the point.
* `Knot.exists_cornerChart_ball`: the corner chart on a ball: a smooth injective map `g` of a
  ball around the origin into a given neighbourhood of `c₀`, with positive Jacobian determinant,
  such that `g y` lies on `S` exactly when `y 0 = 0`, and with `g y 0 = a + y 1`.
* `Knot.exists_cornerChart`: the corner chart on the whole space: a smooth injective map `κ` of
  `ℝ³` into a given neighbourhood of `c₀`, with positive Jacobian determinant, such that `κ x`
  lies on `S` exactly when `x 0 = 0` and `κ x 0 - a` has the sign of `x 1`.
* `Knot.exists_cornerChart_of_circle`: if `c₀` lies on a Jordan curve of the cut of `S` by the
  plane and the rest of the cut is closed, the corner chart can be taken such that the third
  coordinate axis goes into the curve, the half plane `x 1 = 0`, `0 < x 0` into the inside of
  the curve and the half plane `x 1 = 0`, `x 0 < 0` into its outside.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot

section LocalInverse

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **A local inverse with positive Jacobian determinant.**  Let `T` be a smooth map on an open
set `U` of a finite-dimensional real normed space, and let its Jacobian determinant be positive
at the point `c` of `U`.  Then on some ball around `T c` there is a map `g` into `U`, inverse to
`T`, injective, smooth with positive Jacobian determinant, which takes `T c` to `c`. -/
theorem exists_localInverse_det_pos {T : F → F} {U : Set F} (hU : IsOpen U)
    (hT : ContDiffOn ℝ ∞ T U) {c : F} (hc : c ∈ U) (hdet : 0 < (fderiv ℝ T c).det) :
    ∃ ρ > 0, ∃ g : F → F, g (T c) = c ∧ InjOn g (ball (T c) ρ) ∧
      ∀ y ∈ ball (T c) ρ, g y ∈ U ∧ T (g y) = y ∧ ContDiffAt ℝ ∞ g y ∧
        0 < (fderiv ℝ g y).det := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hTat : ∀ p ∈ U, ContDiffAt ℝ ∞ T p := fun p hp => hT.contDiffAt (hU.mem_nhds hp)
  have hTd : ∀ p ∈ U, HasFDerivAt T (fderiv ℝ T p) p := fun p hp =>
    ((hTat p hp).differentiableAt (by simp)).hasFDerivAt
  -- the open set on which the Jacobian determinant is positive
  have hcont : ContinuousOn (fun p => (fderiv ℝ T p).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hT.continuousOn_fderiv_of_isOpen hU (by simp))
  have hU₁ : IsOpen (U ∩ (fun p => (fderiv ℝ T p).det) ⁻¹' Ioi 0) :=
    hcont.isOpen_inter_preimage hU isOpen_Ioi
  set U₁ : Set F := U ∩ (fun p => (fderiv ℝ T p).det) ⁻¹' Ioi 0 with hU₁def
  have hcU₁ : c ∈ U₁ := ⟨hc, hdet⟩
  -- the derivative at a point of `U₁` as an equivalence
  have hequiv : ∀ p ∈ U₁, ∃ f' : F ≃L[ℝ] F, HasFDerivAt T (f' : F →L[ℝ] F) p ∧
      0 < (f' : F →L[ℝ] F).det := by
    intro p hp
    have hne : (fderiv ℝ T p).det ≠ 0 := (ne_of_gt hp.2)
    refine ⟨(fderiv ℝ T p).toContinuousLinearEquivOfDetNeZero hne, ?_, ?_⟩
    · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hTd p hp.1
    · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hp.2
  obtain ⟨f', hf', -⟩ := hequiv c hcU₁
  set e : OpenPartialHomeomorph F F :=
    ((hTat c hc).toOpenPartialHomeomorph T hf' (by simp)).restrOpen U₁ hU₁ with he
  have hecoe : ∀ p, e p = T p := fun p => rfl
  have hsrc : e.source ⊆ U₁ := by
    rw [he, OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_right
  have hcs : c ∈ e.source := by
    rw [he, OpenPartialHomeomorph.restrOpen_source]
    exact ⟨(hTat c hc).mem_toOpenPartialHomeomorph_source hf' (by simp), hcU₁⟩
  have hct : T c ∈ e.target := e.map_source hcs
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e.open_target (T c) hct
  refine ⟨ρ, hρ, e.symm, ?_, ?_, fun y hy => ?_⟩
  · rw [← hecoe c]
    exact e.left_inv hcs
  · exact e.symm.injOn.mono hball
  · have hyt : y ∈ e.target := hball hy
    have hys : e.symm y ∈ U₁ := hsrc (e.map_target hyt)
    obtain ⟨f₀', hf₀', hf₀'det⟩ := hequiv (e.symm y) hys
    have hTy : T (e.symm y) = y := e.right_inv hyt
    refine ⟨hys.1, hTy, e.contDiffAt_symm hyt hf₀' (hTat _ hys.1), ?_⟩
    rw [(e.hasFDerivAt_symm hyt hf₀').fderiv, ContinuousLinearEquiv.det_coe_symm]
    exact inv_pos.2 hf₀'det

end LocalInverse

/-- The determinant of an endomorphism of `ℝ³` in terms of its values on the coordinate
vectors. -/
theorem det_eq_of_single (M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    M.det =
      M (EuclideanSpace.single 0 1) 0 * M (EuclideanSpace.single 1 1) 1 *
          M (EuclideanSpace.single 2 1) 2 -
        M (EuclideanSpace.single 0 1) 0 * M (EuclideanSpace.single 2 1) 1 *
          M (EuclideanSpace.single 1 1) 2 -
        M (EuclideanSpace.single 1 1) 0 * M (EuclideanSpace.single 0 1) 1 *
          M (EuclideanSpace.single 2 1) 2 +
        M (EuclideanSpace.single 1 1) 0 * M (EuclideanSpace.single 2 1) 1 *
          M (EuclideanSpace.single 0 1) 2 +
        M (EuclideanSpace.single 2 1) 0 * M (EuclideanSpace.single 0 1) 1 *
          M (EuclideanSpace.single 1 1) 2 -
        M (EuclideanSpace.single 2 1) 0 * M (EuclideanSpace.single 1 1) 1 *
          M (EuclideanSpace.single 0 1) 2 := by
  have hdet := LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (M : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
  rw [ContinuousLinearMap.det, ← hdet, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]

/-- **The corner chart on a ball.**  Let `S` be a smooth surface of `ℝ³` near its point `c₀` of
the plane `x = a`, let some velocity of `S` at `c₀` have non-zero first coordinate, so that the
plane is not tangent to `S` there, and let `O` be an open set that contains `c₀`.  Then there
are a ball around the origin and a map `g` of it into `O`, injective, smooth with positive
Jacobian determinant, with `g 0 = c₀`, such that `g y` lies on `S` exactly when `y 0 = 0` and
the first coordinate of `g y` is `a + y 1`: in the coordinates `y` the surface is the plane
`y 0 = 0` and the plane `x = a` is the plane `y 1 = 0`. -/
theorem exists_cornerChart_ball {S : Set (EuclideanSpace ℝ (Fin 3))}
    {c₀ : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (hs : IsSurfaceAt S c₀) (hc₀ : c₀ ∈ S)
    (hc₀a : c₀ 0 = a) {w : EuclideanSpace ℝ (Fin 3)} (hw : IsVelocityIn S c₀ w) (hw0 : w 0 ≠ 0)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hcO : c₀ ∈ O) :
    ∃ ρ > 0, ∃ g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), g 0 = c₀ ∧
      InjOn g (ball 0 ρ) ∧
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ, g y ∈ O ∧ (g y ∈ S ↔ y 0 = 0) ∧
        g y 0 = a + y 1 ∧ ContDiffAt ℝ ∞ g y ∧ 0 < (fderiv ℝ g y).det := by
  obtain ⟨φ, hφ, hp, hF⟩ := hs
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ) with he0
  set e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with he1
  set e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ) with he2
  set pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i with hpr
  -- the differential of the first coordinate of the chart
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (pr 0).comp (fderiv ℝ φ c₀) with hL
  have hLw : L w = 0 := (isVelocityIn_iff_of_isSurfaceChart hφ hF hp hc₀).1 hw
  have hLone : L (fderiv ℝ φ.symm (φ c₀) e0) = 1 := by
    show fderiv ℝ φ c₀ (fderiv ℝ φ.symm (φ c₀) e0) 0 = 1
    rw [fderiv_chart_comp_symm hφ hp]
    simp [he0]
  have hLexp : ∀ v : EuclideanSpace ℝ (Fin 3), L v = v 0 * L e0 + v 1 * L e1 + v 2 * L e2 := by
    intro v
    conv_lhs => rw [eq_sum_single_three v]
    simp only [map_add, map_smul, smul_eq_mul]
    rfl
  have hpos : 0 < L e1 ^ 2 + L e2 ^ 2 := by
    by_contra hcon
    have h1 : L e1 = 0 := by nlinarith [sq_nonneg (L e1), sq_nonneg (L e2)]
    have h2 : L e2 = 0 := by nlinarith [sq_nonneg (L e1), sq_nonneg (L e2)]
    have h0 : L e0 = 0 := by
      have := hLexp w
      rw [hLw, h1, h2] at this
      have h3 : w 0 * L e0 = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left hw0
    have := hLexp (fderiv ℝ φ.symm (φ c₀) e0)
    rw [hLone, h0, h1, h2] at this
    simp at this
  -- the third coordinate
  set ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := L e2 • pr 1 - L e1 • pr 2 with hℓ
  set T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => (φ p 0) • e0 + (p 0 - a) • e1 + (ℓ p - ℓ c₀) • e2 with hT
  have hT0 : ∀ p, T p 0 = φ p 0 := fun p => by simp [hT, he0, he1, he2]
  have hT1 : ∀ p, T p 1 = p 0 - a := fun p => by simp [hT, he0, he1, he2]
  have hφc : φ c₀ 0 = 0 := chart_mem_of_mem hF hp hc₀
  have hTc : T c₀ = 0 := by
    simp [hT, hφc, hc₀a]
  have hU : IsOpen (φ.source ∩ O) := φ.open_source.inter hO
  have hφs : ContDiffOn ℝ ∞ φ φ.source := by
    have h := contMDiffOn_of_mem_maximalAtlas hφ
    rwa [contMDiffOn_iff_contDiffOn] at h
  have hTs : ContDiffOn ℝ ∞ T (φ.source ∩ O) := by
    have h1 : ContDiffOn ℝ ∞ (fun p => φ p 0) (φ.source ∩ O) :=
      ((pr 0).contDiff.comp_contDiffOn hφs).mono inter_subset_left
    have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 - a :=
      (pr 0).contDiff.sub contDiff_const
    have h3 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => ℓ p - ℓ c₀ :=
      ℓ.contDiff.sub contDiff_const
    exact ((h1.smul contDiffOn_const).add (h2.smul contDiff_const).contDiffOn).add
      (h3.smul contDiff_const).contDiffOn
  -- the derivative at the corner
  set B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    L.smulRight e0 + (pr 0).smulRight e1 + ℓ.smulRight e2 with hB
  have hTd : HasFDerivAt T B c₀ := by
    have h1 : HasFDerivAt (fun p => φ p 0 • e0) (L.smulRight e0) c₀ :=
      (hasFDerivAt_chart_zero hφ hp).smul_const e0
    have h2 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => (p 0 - a) • e1)
        ((pr 0).smulRight e1) c₀ :=
      ((pr 0).hasFDerivAt.sub_const a).smul_const e1
    have h3 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => (ℓ p - ℓ c₀) • e2)
        (ℓ.smulRight e2) c₀ :=
      (ℓ.hasFDerivAt.sub_const (ℓ c₀)).smul_const e2
    exact (h1.add h2).add h3
  have hBdet : 0 < (fderiv ℝ T c₀).det := by
    rw [hTd.fderiv, det_eq_of_single]
    have hB0 : ∀ v, B v 0 = L v := fun v => by simp [hB, he0, he1, he2]
    have hB1 : ∀ v, B v 1 = v 0 := fun v => by simp [hB, he0, he1, he2, hpr]
    have hB2 : ∀ v, B v 2 = ℓ v := fun v => by simp [hB, he0, he1, he2]
    have hℓ0 : ℓ (EuclideanSpace.single 0 1) = 0 := by simp [hℓ, hpr]
    have hℓ1 : ℓ (EuclideanSpace.single 1 1) = L e2 := by simp [hℓ, hpr]
    have hℓ2 : ℓ (EuclideanSpace.single 2 1) = -L e1 := by simp [hℓ, hpr]
    have h00 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by simp
    have h10 : (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by simp
    have h20 : (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by simp
    simp only [hB0, hB1, hB2, hℓ0, hℓ1, hℓ2, h00, h10, h20]
    have e1' : L (EuclideanSpace.single 1 1) = L e1 := rfl
    have e2' : L (EuclideanSpace.single 2 1) = L e2 := rfl
    rw [e1', e2']
    nlinarith [hpos]
  obtain ⟨ρ, hρ, g, hgc, hginj, hg⟩ :=
    exists_localInverse_det_pos hU hTs (c := c₀) ⟨hp, hcO⟩ hBdet
  rw [hTc] at hgc hginj hg
  refine ⟨ρ, hρ, g, hgc, hginj, fun y hy => ?_⟩
  obtain ⟨hgU, hTg, hgs, hgdet⟩ := hg y hy
  refine ⟨hgU.2, ?_, ?_, hgs, hgdet⟩
  · have hy0 : y 0 = φ (g y) 0 := by rw [← hT0, hTg]
    rw [hy0]
    constructor
    · intro hgS
      exact chart_mem_of_mem hF hgU.1 hgS
    · intro h0
      have h1 : φ (g y) ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} :=
        ⟨φ.map_source hgU.1, h0⟩
      rw [← hF] at h1
      obtain ⟨q, ⟨hq, hqS⟩, hqe⟩ := h1
      have hqg : q = g y := φ.injOn hq hgU.1 hqe
      exact hqg ▸ hqS
  · have hy1 : y 1 = g y 0 - a := by rw [← hT1, hTg]
    rw [hy1]
    ring

/-- **The corner chart.**  Let `S` be a smooth surface of `ℝ³` near its point `c₀` of the plane
`x = a`, let some velocity of `S` at `c₀` have non-zero first coordinate, so that the plane is
not tangent to `S` there, and let `O` be an open set that contains `c₀`.  Then there is a smooth
injective map `κ` of `ℝ³` into `O` with positive Jacobian determinant and `κ 0 = c₀` such that
`κ x` lies on `S` exactly when `x 0 = 0`, lies on the plane `x = a` exactly when `x 1 = 0`, and
lies above the plane exactly when `0 < x 1`. -/
theorem exists_cornerChart {S : Set (EuclideanSpace ℝ (Fin 3))}
    {c₀ : EuclideanSpace ℝ (Fin 3)} {a : ℝ} (hs : IsSurfaceAt S c₀) (hc₀ : c₀ ∈ S)
    (hc₀a : c₀ 0 = a) {w : EuclideanSpace ℝ (Fin 3)} (hw : IsVelocityIn S c₀ w) (hw0 : w 0 ≠ 0)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hcO : c₀ ∈ O) :
    ∃ κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ κ ∧
      Function.Injective κ ∧ (∀ x, 0 < (fderiv ℝ κ x).det) ∧ κ 0 = c₀ ∧ range κ ⊆ O ∧
      (∀ x, κ x ∈ S ↔ x 0 = 0) ∧ (∀ x, κ x 0 = a ↔ x 1 = 0) ∧ ∀ x, a < κ x 0 ↔ 0 < x 1 := by
  obtain ⟨ρ, hρ, g, hg0, hginj, hg⟩ := exists_cornerChart_ball hs hc₀ hc₀a hw hw0 hO hcO
  obtain ⟨Φ, hΦs, hΦi, hΦd, hΦb, -, hΦ0, hΦpos⟩ :=
    exists_boxClamp (a := fun _ => ρ / 4) (b := fun _ => ρ / 2) (fun _ => by positivity)
      (fun _ => by linarith)
  have hball : ∀ x, Φ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ := by
    intro x
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
    have h : ∀ i, ‖Φ x i‖ ^ 2 < (ρ / 2) ^ 2 := fun i => by
      rw [Real.norm_eq_abs]
      exact pow_lt_pow_left₀ (hΦb x i) (abs_nonneg _) two_ne_zero
    have hsum : ∑ i, ‖Φ x i‖ ^ 2 < ρ ^ 2 := by
      rw [Fin.sum_univ_three]
      nlinarith [h 0, h 1, h 2]
    calc √(∑ i, ‖Φ x i‖ ^ 2) < √(ρ ^ 2) :=
          Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => by positivity) hsum
      _ = ρ := Real.sqrt_sq hρ.le
  have hΦzero : Φ 0 = 0 := by
    ext i
    exact (hΦ0 0 i).2 rfl
  have hgat : ∀ x, ContDiffAt ℝ ∞ g (Φ x) := fun x => (hg _ (hball x)).2.2.2.1
  refine ⟨g ∘ Φ, ?_, fun x y hxy => hΦi (hginj (hball x) (hball y) hxy), fun x => ?_, ?_, ?_,
    fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    exact fun x => (hgat x).comp x hΦs.contDiffAt
  · have h1 : fderiv ℝ (g ∘ Φ) x = (fderiv ℝ g (Φ x)).comp (fderiv ℝ Φ x) :=
      fderiv_comp x ((hgat x).differentiableAt (by simp)) ((hΦs.differentiable (by simp)) x)
    rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hg _ (hball x)).2.2.2.2 (hΦd x)
  · show g (Φ 0) = c₀
    rw [hΦzero, hg0]
  · rintro _ ⟨x, rfl⟩
    exact (hg _ (hball x)).1
  · exact (hg _ (hball x)).2.1.trans (hΦ0 x 0)
  · show g (Φ x) 0 = a ↔ x 1 = 0
    rw [(hg _ (hball x)).2.2.1, ← hΦ0 x 1]
    constructor
    · intro h
      linarith
    · intro h
      rw [h, add_zero]
  · show a < g (Φ x) 0 ↔ 0 < x 1
    rw [(hg _ (hball x)).2.2.1, ← hΦpos x 1]
    constructor
    · intro h
      linarith
    · intro h
      linarith

/-- The half turn of `ℝ³` about the second coordinate axis: a linear map of determinant one that
changes the signs of the first and the third coordinate. -/
theorem exists_halfTurn :
    ∃ R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), (∀ x, R x 0 = -x 0) ∧
      (∀ x, R x 1 = x 1) ∧ (∀ x, R x 2 = -x 2) ∧ R.det = 1 := by
  set pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i with hpr
  refine ⟨-(pr 0).smulRight (EuclideanSpace.single 0 1) +
    (pr 1).smulRight (EuclideanSpace.single 1 1) - (pr 2).smulRight (EuclideanSpace.single 2 1),
    fun x => by simp [hpr], fun x => by simp [hpr], fun x => by simp [hpr], ?_⟩
  rw [det_eq_of_single]
  simp [hpr]

/-- **The corner chart at a point of a level circle.**  Let a Jordan curve `γ` of the plane
`x = a`, read in the complex coordinate of the plane, lie in the cut of the set `S` by the plane,
and let the rest of the cut be closed.  Let `S` be a smooth surface near the point `c₀` of the
curve, not tangent to the plane there, and let `O` be an open set that contains `c₀`.  Then there
is a smooth injective map `κ` of `ℝ³` into `O` with positive Jacobian determinant and `κ 0 = c₀`
such that `κ x` lies on `S` exactly when `x 0 = 0`, on the plane exactly when `x 1 = 0` and above
the plane exactly when `0 < x 1`; the points of the third coordinate axis go to points of the
curve, the points with `x 1 = 0` and `0 < x 0` to points inside the curve, and the points with
`x 1 = 0` and `x 0 < 0` to points outside the curve. -/
theorem exists_cornerChart_of_circle {S : Set (EuclideanSpace ℝ (Fin 3))} {a : ℝ}
    {γ : Circle → ℂ} (hγ : Continuous γ) (hγi : Function.Injective γ)
    (hγS : ∀ z ∈ range γ, levelPoint a z ∈ S) (hcl : IsClosed (levelPoint a ⁻¹' S \ range γ))
    {z₀ : ℂ} (hz₀ : z₀ ∈ range γ) (hs : IsSurfaceAt S (levelPoint a z₀))
    {w : EuclideanSpace ℝ (Fin 3)} (hw : IsVelocityIn S (levelPoint a z₀) w) (hw0 : w 0 ≠ 0)
    {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O) (hcO : levelPoint a z₀ ∈ O) :
    ∃ κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ κ ∧
      Function.Injective κ ∧ (∀ x, 0 < (fderiv ℝ κ x).det) ∧ κ 0 = levelPoint a z₀ ∧
      range κ ⊆ O ∧ (∀ x, κ x ∈ S ↔ x 0 = 0) ∧ (∀ x, κ x 0 = a ↔ x 1 = 0) ∧
      (∀ x, a < κ x 0 ↔ 0 < x 1) ∧
      (∀ x, x 0 = 0 → x 1 = 0 → planeCoord (κ x) ∈ range γ) ∧
      (∀ x, 0 < x 0 → x 1 = 0 → planeCoord (κ x) ∈ Jordan.inside (range γ)) ∧
      ∀ x, x 0 < 0 → x 1 = 0 → planeCoord (κ x) ∈ Jordan.outside (range γ) := by
  have hK : IsCompact (range γ) := isCompact_range hγ
  -- a neighbourhood of the corner that misses the rest of the cut
  set W : Set (EuclideanSpace ℝ (Fin 3)) := planeCoord ⁻¹' (levelPoint a ⁻¹' S \ range γ)ᶜ
    with hW
  have hWo : IsOpen W := hcl.isOpen_compl.preimage continuous_planeCoord
  have hcW : levelPoint a z₀ ∈ W := by
    show planeCoord (levelPoint a z₀) ∈ (levelPoint a ⁻¹' S \ range γ)ᶜ
    rw [planeCoord_levelPoint]
    exact fun h => h.2 hz₀
  obtain ⟨κ, hκs, hκi, hκd, hκ0, hκO, hκS, hκa, hκpos⟩ :=
    exists_cornerChart (a := a) hs (hγS z₀ hz₀) (levelPoint_apply_zero a z₀) hw hw0
      (hO.inter hWo) ⟨hcO, hcW⟩
  have hlev : ∀ x, x 1 = 0 → levelPoint a (planeCoord (κ x)) = κ x := fun x hx =>
    levelPoint_planeCoord_of_eq ((hκa x).2 hx)
  have haxis : ∀ x, x 0 = 0 → x 1 = 0 → planeCoord (κ x) ∈ range γ := by
    intro x hx0 hx1
    have hmemW : κ x ∈ W := (hκO (mem_range_self x)).2
    by_contra hcon
    refine hmemW ⟨?_, hcon⟩
    show levelPoint a (planeCoord (κ x)) ∈ S
    rw [hlev x hx1]
    exact (hκS x).2 hx0
  have hoff : ∀ x, x 0 ≠ 0 → x 1 = 0 → planeCoord (κ x) ∉ range γ := by
    intro x hx0 hx1 hmem
    have h := hγS _ hmem
    rw [hlev x hx1] at h
    exact hx0 ((hκS x).1 h)
  set f : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => planeCoord (κ x) with hf
  have hfc : Continuous f := continuous_planeCoord.comp hκs.continuous
  -- the two half planes
  set P : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < x 0 ∧ x 1 = 0} with hP
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 0 < 0 ∧ x 1 = 0} with hQ
  have hPc : IsPreconnected P := by
    have h1 : Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | 0 < x 0} :=
      convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin 3)).isLinear 0
    have h2 : Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | x 1 = 0} :=
      convex_hyperplane (EuclideanSpace.proj (1 : Fin 3)).isLinear 0
    exact (h1.inter h2).isPreconnected
  have hQc : IsPreconnected Q := by
    have h1 : Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | x 0 < 0} :=
      convex_halfSpace_lt (EuclideanSpace.proj (0 : Fin 3)).isLinear 0
    have h2 : Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | x 1 = 0} :=
      convex_hyperplane (EuclideanSpace.proj (1 : Fin 3)).isLinear 0
    exact (h1.inter h2).isPreconnected
  have hside : ∀ {T : Set (EuclideanSpace ℝ (Fin 3))}, IsPreconnected T →
      (∀ x ∈ T, x 0 ≠ 0 ∧ x 1 = 0) →
      (∀ x ∈ T, f x ∈ Jordan.inside (range γ)) ∨ ∀ x ∈ T, f x ∈ Jordan.outside (range γ) := by
    intro T hT hT0
    have hsub : f '' T ⊆ Jordan.inside (range γ) ∪ Jordan.outside (range γ) := by
      rintro _ ⟨x, hx, rfl⟩
      rw [Jordan.inside_union_outside]
      exact hoff x (hT0 x hx).1 (hT0 x hx).2
    rcases (hT.image f hfc.continuousOn).subset_or_subset (Jordan.isOpen_inside hK.isClosed)
      (Jordan.isOpen_outside hK.isClosed) (Jordan.disjoint_inside_outside _) hsub with h | h
    · exact Or.inl fun x hx => h (mem_image_of_mem f hx)
    · exact Or.inr fun x hx => h (mem_image_of_mem f hx)
  -- both domains of the curve come near the corner
  have hrange : range κ ∈ nhds (κ 0) := by
    have hne : (fderiv ℝ κ 0).det ≠ 0 := (hκd 0).ne'
    have hstrict : HasStrictFDerivAt κ
        (((fderiv ℝ κ 0).toContinuousLinearEquivOfDetNeZero hne :
          EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) 0 := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact hκs.contDiffAt.hasStrictFDerivAt (by simp)
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact Filter.range_mem_map
  have hnear : {z : ℂ | levelPoint a z ∈ range κ} ∈ nhds z₀ := by
    have h := (continuous_levelPoint a).continuousAt (x := z₀)
    rw [hκ0] at hrange
    exact h hrange
  have hexists : ∀ D : Set ℂ, z₀ ∈ closure D → Disjoint D (range γ) →
      ∃ x, x 0 ≠ 0 ∧ x 1 = 0 ∧ f x ∈ D := by
    intro D hD hdisj
    obtain ⟨z, ⟨x, hx⟩, hzD⟩ := mem_closure_iff_nhds.1 hD _ hnear
    have hx1 : x 1 = 0 := (hκa x).1 (by rw [hx]; rfl)
    have hfx : f x = z := by
      show planeCoord (κ x) = z
      rw [hx, planeCoord_levelPoint]
    refine ⟨x, fun hx0 => ?_, hx1, hfx ▸ hzD⟩
    exact Set.disjoint_left.1 hdisj hzD (hfx ▸ haxis x hx0 hx1)
  obtain ⟨xi, hxi0, hxi1, hxi⟩ := hexists (Jordan.inside (range γ))
    (frontier_subset_closure (by rw [Jordan.frontier_inside_range hγ hγi]; exact hz₀))
    (Jordan.disjoint_inside _)
  obtain ⟨xo, hxo0, hxo1, hxo⟩ := hexists (Jordan.outside (range γ))
    (frontier_subset_closure (by rw [Jordan.frontier_outside_range hγ hγi]; exact hz₀))
    (Jordan.disjoint_outside _)
  have hdisj := Set.disjoint_left.1 (Jordan.disjoint_inside_outside (range γ))
  have hPQ : ∀ x, x 0 ≠ 0 → x 1 = 0 → x ∈ P ∨ x ∈ Q := fun x hx0 hx1 => by
    rcases lt_or_gt_of_ne hx0 with h | h
    · exact Or.inr ⟨h, hx1⟩
    · exact Or.inl ⟨h, hx1⟩
  rcases hside hPc (fun x hx => ⟨hx.1.ne', hx.2⟩) with hPin | hPout
  · rcases hside hQc (fun x hx => ⟨hx.1.ne, hx.2⟩) with hQin | hQout
    · -- both half planes inside: impossible
      exfalso
      rcases hPQ xo hxo0 hxo1 with h | h
      · exact hdisj (hPin xo h) hxo
      · exact hdisj (hQin xo h) hxo
    · exact ⟨κ, hκs, hκi, hκd, hκ0, fun p hp => (hκO hp).1, hκS, hκa, hκpos, haxis,
        fun x hx0 hx1 => hPin x ⟨hx0, hx1⟩, fun x hx0 hx1 => hQout x ⟨hx0, hx1⟩⟩
  · rcases hside hQc (fun x hx => ⟨hx.1.ne, hx.2⟩) with hQin | hQout
    · -- the half planes are exchanged: turn the chart about the second axis
      obtain ⟨R, hR0, hR1, hR2, hRdet⟩ := exists_halfTurn
      have hRinv : ∀ x, R (R x) = x := by
        intro x
        ext i
        fin_cases i
        · show R (R x) 0 = x 0
          rw [hR0, hR0, neg_neg]
        · show R (R x) 1 = x 1
          rw [hR1, hR1]
        · show R (R x) 2 = x 2
          rw [hR2, hR2, neg_neg]
      have hRi : Function.Injective R := Function.LeftInverse.injective hRinv
      refine ⟨κ ∘ R, hκs.comp R.contDiff, hκi.comp hRi, fun x => ?_, ?_, ?_, fun x => ?_,
        fun x => ?_, fun x => ?_, fun x hx0 hx1 => ?_, fun x hx0 hx1 => ?_, fun x hx0 hx1 => ?_⟩
      · have h1 : fderiv ℝ (κ ∘ R) x = (fderiv ℝ κ (R x)).comp R := by
          rw [fderiv_comp x ((hκs.differentiable (by simp)) _) R.differentiableAt, R.fderiv]
        rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
          LinearMap.det_comp]
        have h2 : LinearMap.det (R : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = 1 :=
          hRdet
        rw [h2, mul_one]
        exact hκd _
      · show κ (R 0) = levelPoint a z₀
        rw [map_zero, hκ0]
      · rintro _ ⟨x, rfl⟩
        exact (hκO (mem_range_self (R x))).1
      · show κ (R x) ∈ S ↔ x 0 = 0
        rw [hκS, hR0, neg_eq_zero]
      · show κ (R x) 0 = a ↔ x 1 = 0
        rw [hκa, hR1]
      · show a < κ (R x) 0 ↔ 0 < x 1
        rw [hκpos, hR1]
      · exact haxis (R x) (by rw [hR0, hx0, neg_zero]) (by rw [hR1, hx1])
      · exact hQin (R x) ⟨by rw [hR0]; linarith, by rw [hR1, hx1]⟩
      · exact hPout (R x) ⟨by rw [hR0]; linarith, by rw [hR1, hx1]⟩
    · -- both half planes outside: impossible
      exfalso
      rcases hPQ xi hxi0 hxi1 with h | h
      · exact hdisj hxi (hPout xi h)
      · exact hdisj hxi (hQout xi h)

end Knot
