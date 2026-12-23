/-
Local primitives of a flat `SU(2)`-connection.
-/
import Canon.Lemmas.Gauge.TorsionExistence.LocalFrames
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Primitives of a connection

A primitive of an `SU(2)`-connection `A` on a set `U` is a function `h` to `SU(2)`, smooth at the
points of `U`, with `dh = h A` there: near `U` the connection is the pure gauge `h⁻¹ dh`.

## Main definitions and results

* `Gauge.IsPrimitiveOn A U h`: the function `h` is a primitive of `A` on `U`.
* `Gauge.IsPrimitiveOn.eventually_mul_inv_eq`: two primitives on an open set differ by a locally
  constant factor on the left.
* `Gauge.IsPrimitiveOn.mul_gauge`: primitives of gauge transforms.
* `Gauge.exists_isPrimitiveOn`: a flat connection has a primitive near every point.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set Metric

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A A' : Connection I M (specialUnitaryGroup (Fin 2) ℂ)} {U V : Set M}
  {h h' : M → specialUnitaryGroup (Fin 2) ℂ}

/-- The function `h` to `SU(2)` is a primitive of the connection `A` on the set `U`: at the points
of `U` it is smooth and its derivative is `dh = h A`. -/
structure IsPrimitiveOn (A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)) (U : Set M)
    (h : M → specialUnitaryGroup (Fin 2) ℂ) : Prop where
  /-- The function is smooth. -/
  contMDiffAt : ∀ x ∈ U,
    ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x
  /-- The derivative is the product of the function and the connection. -/
  deriv_eq : ∀ x ∈ U, ∀ v : TangentSpace I x,
    NormedSpace.fromTangentSpace (h x : Matrix (Fin 2) (Fin 2) ℂ)
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x v) =
        (h x : Matrix (Fin 2) (Fin 2) ℂ) * A x ![v]

/-- The inverse in `SU(2)` is the adjoint matrix. -/
theorem coe_inv_specialUnitaryGroup (a : specialUnitaryGroup (Fin 2) ℂ) :
    ((a⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      star (a : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

/-- The values of an `SU(2)`-connection are skew-adjoint. -/
theorem star_connection_apply (A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)) (x : M)
    (v : TangentSpace I x) : star (A x ![v]) = -A x ![v] := by
  rw [Matrix.star_eq_conjTranspose]
  exact ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (A.mem_lieAlgebra' x _)).1

omit [IsManifold I ∞ M] in
/-- The derivative of `q p*` for two maps `p`, `q` to `2 × 2` matrices. -/
theorem mfderiv_mul_star_apply {p q : M → Matrix (Fin 2) (Fin 2) ℂ} {x : M}
    (hp : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) p x)
    (hq : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) q x) :
    MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => q y * star (p y)) x ∧
      ∀ v : TangentSpace I x, NormedSpace.fromTangentSpace (q x * star (p x))
          (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => q y * star (p y)) x v) =
        q x * star (NormedSpace.fromTangentSpace (p x)
            (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) p x v)) +
          NormedSpace.fromTangentSpace (q x)
            (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) q x v) * star (p x) := by
  have hs : HasMFDerivAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (star ∘ p) x
      ((fderiv ℝ (star : Matrix (Fin 2) (Fin 2) ℂ → _) (p x)).comp
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) p x)) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (p x)).star.differentiableAt).hasFDerivAt.hasMFDerivAt.comp x
      hp.hasMFDerivAt
  have hd := hq.hasMFDerivAt.mul' hs
  refine ⟨hd.mdifferentiableAt, fun v => ?_⟩
  have h1 := congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v) hd.mfderiv
  refine h1.trans ?_
  have hD : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      fderiv ℝ (star : Matrix (Fin 2) (Fin 2) ℂ → _) X Y = star Y := fun X Y =>
    congrArg (fun L : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L Y)
      (hasFDerivAt_id (𝕜 := ℝ) X).star.fderiv
  rw [← hD (p x)]
  rfl

namespace IsPrimitiveOn

/-- A primitive on a set is a primitive on every smaller set. -/
theorem mono (hh : IsPrimitiveOn A U h) (hVU : V ⊆ U) : IsPrimitiveOn A V h :=
  ⟨fun x hx => hh.contMDiffAt x (hVU hx), fun x hx => hh.deriv_eq x (hVU hx)⟩

/-- A function that agrees near the points of `U` with a primitive on `U` is a primitive
there. -/
theorem congr_of_eventuallyEq (hh : IsPrimitiveOn A U h) (he : ∀ x ∈ U, h' =ᶠ[𝓝 x] h) :
    IsPrimitiveOn A U h' := by
  have he' : ∀ x ∈ U, (fun y => (h' y : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 x]
      fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ) := fun x hx =>
    (he x hx).fun_comp Subtype.val
  refine ⟨fun x hx => (hh.contMDiffAt x hx).congr_of_eventuallyEq (he' x hx), fun x hx v => ?_⟩
  rw [(he' x hx).mfderiv_eq, (he x hx).eq_of_nhds]
  exact hh.deriv_eq x hx v

/-- A primitive is differentiable, with derivative its `mfderiv`. -/
theorem hasMFDerivAt (hh : IsPrimitiveOn A U h) {x : M} (hx : x ∈ U) :
    HasMFDerivAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x) :=
  ((hh.contMDiffAt x hx).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The product of a constant, on the left, and a primitive is a primitive. -/
theorem const_mul (hh : IsPrimitiveOn A U h) (c : specialUnitaryGroup (Fin 2) ℂ) :
    IsPrimitiveOn A U fun y => c * h y := by
  refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
  · exact ((contDiff_const (c := (c : Matrix (Fin 2) (Fin 2) ℂ))).mul
      contDiff_id).comp_contMDiffAt (hh.contMDiffAt x hx)
  · have hd := ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
      (c : Matrix (Fin 2) (Fin 2) ℂ) x).mul' (hh.hasMFDerivAt hx)).mfderiv
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v) hd).trans ?_
    change (c : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace _
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
          (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x v) +
      (0 : Matrix (Fin 2) (Fin 2) ℂ) * (h x : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [hh.deriv_eq x hx v, zero_mul, add_zero, ← mul_assoc]
    rfl

/-- Two primitives of one connection on an open set differ by a locally constant factor on the
left. -/
theorem eventually_mul_inv_eq (hU : IsOpen U) (hh : IsPrimitiveOn A U h)
    (hh' : IsPrimitiveOn A U h') {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, h' y * (h y)⁻¹ = h' x * (h x)⁻¹ := by
  have hd := fun y (hy : y ∈ U) => mfderiv_mul_star_apply
    (hh.hasMFDerivAt hy).mdifferentiableAt (hh'.hasMFDerivAt hy).mdifferentiableAt
  have hev := Manifold.eventually_eq_of_mfderiv_eq_zero (I := I) hU
    (fun y hy => (hd y hy).1) (fun y hy => ?_) hx
  · filter_upwards [hev] with y hy
    exact Subtype.ext hy
  · refine ContinuousLinearMap.ext fun v => ?_
    refine ((hd y hy).2 v).trans ?_
    rw [hh.deriv_eq y hy v, hh'.deriv_eq y hy v, star_mul, star_connection_apply, neg_mul,
      mul_neg, mul_assoc, neg_add_cancel]
    rfl

/-- If the gauge transformation `g` carries `A` to `A'`, the product `h g` of a primitive of `A`
and `g` is a primitive of `A'`. -/
theorem mul_gauge (hh : IsPrimitiveOn A U h)
    (g : GaugeTransformation I M (specialUnitaryGroup (Fin 2) ℂ)) (hg : g.Carries A A') :
    IsPrimitiveOn A' U fun y => h y * ⟨g y, g.mem' y⟩ := by
  have hc := (GaugeTransformation.carries_iff g A A' g.isUnit').mp hg
  refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp_contMDiffAt
      ((hh.contMDiffAt x hx).prodMk_space (g.smooth' x))
  · have hd := ((hh.hasMFDerivAt hx).mul'
      ((g.smooth' x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v) hd).trans ?_
    change (h x : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace (g x)
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) g.toFun x v) +
      NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => (h z : Matrix (Fin 2) (Fin 2) ℂ)) x v) * g x = _
    rw [hh.deriv_eq x hx v, hc x v, mul_sub, ← mul_assoc, ← mul_assoc, sub_add_cancel]
    rfl

end IsPrimitiveOn

section Existence

variable [FiniteDimensional ℝ E] [I.Boundaryless]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Along a differentiable family of invertible `2 × 2` matrices `g` with `dg = g a`, the
derivative of the determinant is `det g` times the trace of `a`: it vanishes when `a` is
traceless. -/
theorem hasFDerivAt_det_eq_zero {g : E → Matrix (Fin 2) (Fin 2) ℂ}
    {a : E →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {z : E}
    (hd : HasFDerivAt g ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) (g z)).comp a) z)
    (ha : ∀ v, (a v).trace = 0) : HasFDerivAt (fun y => (g y).det) (0 : E →L[ℝ] ℂ) z := by
  let entry : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ := fun i j =>
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  have he : ∀ i j, HasFDerivAt (fun y => g y i j)
      ((entry i j).comp ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) (g z)).comp a))
      z := fun i j => (entry i j).hasFDerivAt.comp z hd
  have h2 := ((he 0 0).fun_mul (he 1 1)).fun_sub ((he 0 1).fun_mul (he 1 0))
  refine HasFDerivAt.congr_fderiv (h2.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => Matrix.det_fin_two (g y))) ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have ht := ha v
  rw [Matrix.trace_fin_two] at ht
  change g z 0 0 * (g z * a v) 1 1 + g z 1 1 * (g z * a v) 0 0 -
    (g z 0 1 * (g z * a v) 1 0 + g z 1 0 * (g z * a v) 0 1) = 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (g z 0 0 * g z 1 1 - g z 0 1 * g z 1 0) * ht

/-- **Local primitives.**  A flat `SU(2)`-connection on a manifold without boundary has a
primitive on a path-connected open neighbourhood of every point. -/
theorem exists_isPrimitiveOn (A : Connection I M (specialUnitaryGroup (Fin 2) ℂ))
    (hA : A.IsFlat) (x₀ : M) :
    ∃ (U : Set M) (h : M → specialUnitaryGroup (Fin 2) ℂ),
      IsOpen U ∧ IsPathConnected U ∧ x₀ ∈ U ∧ IsPrimitiveOn A U h := by
  classical
  obtain ⟨hs, hz⟩ := connectionInChart_spec A hA x₀
  set φ := extChartAt I x₀ with hφ
  obtain ⟨R, hR, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I) x₀) _ (mem_extChartAt_target x₀)
  obtain ⟨g, hg, hgd⟩ := exists_unitary_primitive (half_lt_self hR) (hs.mono hball)
    (fun z h => (hz z (hball h)).1) (fun z h => (hz z (hball h)).2)
  set c := φ x₀ with hc
  have hcB : c ∈ ball c (R / 2) := mem_ball_self (half_pos hR)
  have hsub : ball c (R / 2) ⊆ φ.target := (ball_subset_ball (by linarith)).trans hball
  have htr : ∀ z ∈ φ.target, ∀ v, (connectionInChart A x₀ z v).trace = 0 := by
    intro z _ v
    rw [connectionInChart_apply, Manifold.formInChart_apply]
    exact ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (A.mem_lieAlgebra' _ _)).2
  have hdetd : ∀ z ∈ ball c (R / 2), HasFDerivAt (fun y => (g y).det) (0 : E →L[ℝ] ℂ) z :=
    fun z hzB => hasFDerivAt_det_eq_zero (hgd z hzB).2.2 (htr z (hsub hzB))
  have hdet : ∀ z ∈ ball c (R / 2), (g z).det = (g c).det := fun z hzB =>
    (convex_ball c (R / 2)).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hdetd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => by
        rw [fderivWithin_of_isOpen isOpen_ball hw]
        exact (hdetd w hw).fderiv) hzB hcB
  have hmem : ∀ z ∈ ball c (R / 2), star (g c) * g z ∈ specialUnitaryGroup (Fin 2) ℂ := by
    intro z hzB
    have h1 : g c ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
      Matrix.mem_unitaryGroup_iff.2 (hgd c hcB).1
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨mul_mem (Unitary.star_mem h1)
      (Matrix.mem_unitaryGroup_iff.2 (hgd z hzB).1), ?_⟩
    rw [Matrix.det_mul, hdet z hzB, ← Matrix.det_mul, (hgd c hcB).2.1, Matrix.det_one]
  set U := φ.source ∩ φ ⁻¹' ball c (R / 2) with hU
  set f : M → Matrix (Fin 2) (Fin 2) ℂ := fun x => star (g c) * g (φ x) with hf
  refine ⟨U, fun x => if hx : x ∈ U then ⟨f x, hmem _ hx.2⟩ else 1,
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) isOpen_ball,
    ?_, ⟨mem_extChartAt_source x₀, hcB⟩, ?_⟩
  · have himg : φ.symm '' ball c (R / 2) = U := by
      rw [hU, inter_comm]
      refine Subset.antisymm ?_ fun x hx => ⟨φ x, hx.1, φ.left_inv hx.2⟩
      rintro _ ⟨z, hzB, rfl⟩
      exact ⟨by rw [mem_preimage, φ.right_inv (hsub hzB)]; exact hzB,
        φ.map_target (hsub hzB)⟩
    rw [← himg]
    exact ((convex_ball c (R / 2)).isPathConnected ⟨c, hcB⟩).image'
      ((continuousOn_extChartAt_symm x₀).mono hsub)
  have hUo : IsOpen U := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_ball
  have hev : ∀ x ∈ U, (fun y => Subtype.val (if hx : y ∈ U then (⟨f y, hmem _ hx.2⟩ :
      specialUnitaryGroup (Fin 2) ℂ) else 1)) =ᶠ[𝓝 x] f := by
    intro x hx
    filter_upwards [hUo.mem_nhds hx] with y hy
    rw [dif_pos hy]
  refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
  · have hxc : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source (I := I)]; exact hx.1
    exact (((contDiff_const (c := star (g c))).mul hg).contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := I) hxc) : ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ f
      x).congr_of_eventuallyEq (hev x hx)
  · have hxc : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source (I := I)]; exact hx.1
    obtain ⟨-, -, hd⟩ := hgd (φ x) hx.2
    have hm : HasMFDerivAt I 𝓘(ℝ, E) φ x (mfderiv I 𝓘(ℝ, E) φ x) :=
      (mdifferentiableAt_extChartAt hxc).hasMFDerivAt
    have hmd := ((HasFDerivAt.const_mul hd (star (g c))).hasMFDerivAt.comp x hm).mfderiv
    have hval : connectionInChart A x₀ (φ x) (tangentCoordChange I x x₀ x v) = A x ![v] := by
      rw [connectionInChart_apply, Manifold.formInChart_apply, φ.left_inv hx.1]
      congr 1
      funext k
      fin_cases k
      show tangentCoordChange I x₀ x x (tangentCoordChange I x x₀ x v) = v
      exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx.1⟩,
        mem_extChartAt_source x⟩).trans (tangentCoordChange_self (mem_extChartAt_source x))
    rw [(hev x hx).mfderiv_eq, dif_pos hx]
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v) hmd).trans ?_
    rw [← hval, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hxc]
    exact (mul_assoc _ _ _).symm

end Existence

end

end Gauge
