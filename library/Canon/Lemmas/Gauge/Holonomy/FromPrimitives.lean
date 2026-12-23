/-
Flat connections from local primitives.
-/
import Canon.Lemmas.Gauge.Holonomy.Primitive

/-!
# Flat connections from local primitives

Smooth functions to `SU(2)` on the sets of an open cover whose quotients are locally constant on
the overlaps are the primitives of a flat connection, the form `h⁻¹ dh`.

## Main results

* `Gauge.curvature_apply_eq`: the curvature at a point in terms of the connection read in the
  chart at the point.
* `Gauge.IsPrimitiveOn.curvature_eq_zero`: the curvature vanishes where there is a primitive.
* `Gauge.isFlat_of_forall_exists_isPrimitiveOn`: a connection with primitives is flat.
* `Gauge.exists_connection_of_local_primitives`: the connection of a family of local primitives.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The curvature at `x` is `dα + α ∧ α` at the coordinates of `x`, where `α` is the connection
read in the chart at `x`. -/
theorem curvature_apply_eq {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)} (A : Connection I M G)
    (x : M) (u v : TangentSpace I x) :
    A.curvature x ![u, v] =
      fderiv ℝ (connectionInChart A x) (extChartAt I x x) u v -
        fderiv ℝ (connectionInChart A x) (extChartAt I x x) v u +
        (connectionInChart A x (extChartAt I x x) u * connectionInChart A x (extChartAt I x x) v -
          connectionInChart A x (extChartAt I x x) v *
            connectionInChart A x (extChartAt I x x) u) := by
  set z := extChartAt I x x with hzdef
  have hz : z ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hnhds : (extChartAt I x).target ∈ 𝓝 z := (isOpen_extChartAt_target x).mem_nhds hz
  have hd : DifferentiableAt ℝ (Manifold.formInChartB I x A.toFun) z :=
    ((A.smooth' x).contDiffAt hnhds).differentiableAt (by simp)
  have hx : (extChartAt I x).symm z = x := (extChartAt I x).left_inv (mem_extChartAt_source x)
  have htc : ∀ w : E, tangentCoordChange I x x x w = w := fun w =>
    tangentCoordChange_self (mem_extChartAt_source x)
  have hw : ∀ w : E, connectionInChart A x z w = A x ![w] := by
    intro w
    rw [connectionInChart_apply, Manifold.formInChart_apply, hx]
    congr 1
    funext i
    fin_cases i
    exact htc w
  have e : ∀ w : E, fderiv ℝ (fun y => Manifold.formInChartB I x A.toFun y ![w]) z =
      (ContinuousLinearMap.apply ℝ _ w).comp (fderiv ℝ (connectionInChart A x) z) := by
    intro w
    have hfun : (fun y => Manifold.formInChartB I x A.toFun y ![w]) =
        fun y => connectionInChart A x y w :=
      funext fun y => (connectionInChart_apply A x y w).symm
    have hda : DifferentiableAt ℝ (connectionInChart A x) z :=
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
        (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)).symm.contDiff.contDiffAt.comp z
          ((A.smooth' x).contDiffAt hnhds)).differentiableAt (by simp)
    rw [hfun]
    exact ((ContinuousLinearMap.apply ℝ _ w).hasFDerivAt.comp z hda.hasFDerivAt).fderiv
  have hext : Manifold.extDeriv I A.toFun x ![u, v] =
      fderiv ℝ (connectionInChart A x) z u v - fderiv ℝ (connectionInChart A x) z v u := by
    have h1 : Manifold.formInChartB I x (Manifold.extDeriv I A.toFun) z ![u, v] =
        Manifold.extDeriv I A.toFun x ![u, v] := by
      rw [Manifold.formInChart_apply, hx]
      congr 1
      funext i
      exact htc _
    rw [← h1, Manifold.formInChart_extDeriv A.smooth' x hz, I.range_eq_univ, extDerivWithin_univ,
      ← congrFun (Manifold.extDeriv_self (Manifold.formInChartB I x A.toFun)) z]
    refine (Manifold.extDeriv_oneForm_apply hd u v).trans ?_
    rw [e v, e u]
    rfl
  unfold Connection.curvature
  refine Eq.trans (rfl : _ = Manifold.extDeriv I A.toFun x ![u, v] + _) ?_
  rw [hext, hw u, hw v]
  exact congrArg (_ + ·)
    (Manifold.wedgeOne_apply_one (I := I) (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ))
      A.toFun A.toFun x u v |>.trans rfl)

variable {A : Connection I M (specialUnitaryGroup (Fin 2) ℂ)} {U : Set M}
  {h : M → specialUnitaryGroup (Fin 2) ℂ}

/-- The derivative of a function to matrices, read in a chart, at the coordinates of a point. -/
theorem fderiv_comp_extChartAt_symm {f : M → Matrix (Fin 2) (Fin 2) ℂ} (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f ((extChartAt I x₀).symm z)) :
    DifferentiableAt ℝ (f ∘ (extChartAt I x₀).symm) z ∧ ∀ w : E,
      fderiv ℝ (f ∘ (extChartAt I x₀).symm) z w =
        NormedSpace.fromTangentSpace (f ((extChartAt I x₀).symm z))
          (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f ((extChartAt I x₀).symm z)
            (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) w)) := by
  set x := (extChartAt I x₀).symm z with hx
  have hxs : x ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hz
  have hs : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm z := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
    rw [I.range_eq_univ] at h
    exact mdifferentiableWithinAt_univ.1 h
  have hcomp := hf.hasMFDerivAt.comp z hs.hasMFDerivAt
  have hd : HasFDerivAt (𝕜 := ℝ) (E := E) (F := Matrix (Fin 2) (Fin 2) ℂ)
      (f ∘ (extChartAt I x₀).symm) _ z := hasMFDerivAt_iff_hasFDerivAt.1 hcomp
  refine ⟨hd.differentiableAt, fun w => ?_⟩
  refine (DFunLike.congr_fun hd.fderiv w).trans ?_
  have hzz : extChartAt I x₀ x = z := (extChartAt I x₀).right_inv hz
  have hsd := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hxs
  rw [hzz, I.range_eq_univ, mfderivWithin_univ] at hsd
  change NormedSpace.fromTangentSpace _
    (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm z w)) =
      _
  rw [hsd]
  rfl

/-- A connection with a primitive `h` read in a chart: it is `γ* dγ` for `γ` the function `h`
read in the chart. -/
theorem IsPrimitiveOn.connectionInChart_eq (hh : IsPrimitiveOn A U h) (x₀ : M) {z : E}
    (hz : z ∈ (extChartAt I x₀).target) (hzU : (extChartAt I x₀).symm z ∈ U) :
    connectionInChart A x₀ z =
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)
        (star (h ((extChartAt I x₀).symm z) : Matrix (Fin 2) (Fin 2) ℂ))).comp
        (fderiv ℝ ((fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) ∘ (extChartAt I x₀).symm) z) := by
  refine ContinuousLinearMap.ext fun w => ?_
  have h1 := (fderiv_comp_extChartAt_symm (I := I) x₀ hz
    ((hh.hasMFDerivAt hzU).mdifferentiableAt)).2 w
  rw [connectionInChart_apply, Manifold.formInChart_apply]
  change _ = star (h ((extChartAt I x₀).symm z) : Matrix (Fin 2) (Fin 2) ℂ) * _
  refine Eq.trans ?_ (congrArg
    (star (h ((extChartAt I x₀).symm z) : Matrix (Fin 2) (Fin 2) ℂ) * ·)
    (h1.trans (hh.deriv_eq _ hzU _))).symm
  rw [← mul_assoc, Matrix.mem_unitaryGroup_iff'.mp (h ((extChartAt I x₀).symm z)).2.1, one_mul]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The curvature vanishes on an open set with a primitive. -/
theorem IsPrimitiveOn.curvature_eq_zero (hh : IsPrimitiveOn A U h) (hU : IsOpen U) {x : M}
    (hxU : x ∈ U) : A.curvature x = 0 := by
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : w = ![w 0, w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hw, curvature_apply_eq]
  set φ := extChartAt I x with hφ
  set z := φ x with hzdef
  set γ : E → Matrix (Fin 2) (Fin 2) ℂ := (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) ∘ φ.symm
  have hx : φ.symm z = x := φ.left_inv (mem_extChartAt_source x)
  have hnh : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 z := by
    refine Filter.inter_mem ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)) ?_
    exact (continuousAt_extChartAt_symm x).preimage_mem_nhds (hU.mem_nhds (by rwa [hx]))
  have hγ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ γ y := by
    filter_upwards [hnh] with y hy
    have h1 := (hh.contMDiffAt _ hy.2).comp_contMDiffWithinAt y
      (contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x hy.1)
    rw [I.range_eq_univ] at h1
    exact contMDiffAt_iff_contDiffAt.1 (contMDiffWithinAt_univ.1 h1)
  set a := connectionInChart A x with ha
  have hs : ContDiffAt ℝ ∞ a z :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
      (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)).symm.contDiff.contDiffAt.comp z
        ((A.smooth' x).contDiffAt ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x)))
  have hev : ∀ᶠ y in 𝓝 z, ∀ t : E, γ y * a y t = fderiv ℝ γ y t := by
    filter_upwards [hnh] with y hy t
    rw [ha, hh.connectionInChart_eq x hy.1 hy.2]
    change γ y * (star (γ y) * fderiv ℝ γ y t) = _
    rw [← mul_assoc]
    have h1 : γ y * star (γ y) = 1 := Matrix.mem_unitaryGroup_iff.mp (h (φ.symm y)).2.1
    rw [h1, one_mul]
  have hγz := hγ.self_of_nhds
  have hγd : DifferentiableAt ℝ γ z := hγz.differentiableAt (by simp)
  have hγ2 : DifferentiableAt ℝ (fderiv ℝ γ) z :=
    (hγz.fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
  have had : DifferentiableAt ℝ a z := hs.differentiableAt (by simp)
  have key : ∀ s t : E, γ z * fderiv ℝ a z s t + fderiv ℝ γ z s * a z t =
      fderiv ℝ (fderiv ℝ γ) z s t := by
    intro s t
    have hat : HasFDerivAt (fun y => a y t)
        ((ContinuousLinearMap.apply ℝ _ t).comp (fderiv ℝ a z)) z :=
      ((ContinuousLinearMap.apply ℝ (Matrix (Fin 2) (Fin 2) ℂ) t).hasFDerivAt
        (x := a z)).comp z had.hasFDerivAt
    have e1 := hγd.hasFDerivAt.mul' hat
    have e2 : HasFDerivAt (fun y => fderiv ℝ γ y t)
        ((ContinuousLinearMap.apply ℝ _ t).comp (fderiv ℝ (fderiv ℝ γ) z)) z :=
      ((ContinuousLinearMap.apply ℝ (Matrix (Fin 2) (Fin 2) ℂ) t).hasFDerivAt
        (x := fderiv ℝ γ z)).comp z hγ2.hasFDerivAt
    have e3 := e1.unique (e2.congr_of_eventuallyEq (hev.mono fun y hy => hy t))
    exact congrArg (fun L : E →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L s) e3
  have hsymm : IsSymmSndFDerivAt ℝ γ z := hγz.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; norm_cast)
  have k1 := key (w 0) (w 1)
  have k2 := key (w 1) (w 0)
  rw [hsymm (w 0) (w 1), ← hev.self_of_nhds (w 0)] at k1
  rw [← hev.self_of_nhds (w 1)] at k2
  have h3 : γ z * (fderiv ℝ a z (w 0) (w 1) - fderiv ℝ a z (w 1) (w 0) +
      (a z (w 0) * a z (w 1) - a z (w 1) * a z (w 0))) = 0 := by
    have := k1.trans k2.symm
    simp only [mul_add, mul_sub, ← mul_assoc]
    rw [sub_add_sub_comm, this, sub_self]
  have h4 : star (γ z) * γ z = 1 := Matrix.mem_unitaryGroup_iff'.mp (h (φ.symm z)).2.1
  have h5 := congrArg (fun X => star (γ z) * X) h3
  simp only [← mul_assoc, h4, one_mul, mul_zero] at h5
  exact h5

/-- A connection which has a primitive near every point is flat. -/
theorem isFlat_of_forall_exists_isPrimitiveOn
    (hA : ∀ x : M, ∃ (U : Set M) (h : M → specialUnitaryGroup (Fin 2) ℂ),
      IsOpen U ∧ x ∈ U ∧ IsPrimitiveOn A U h) : A.IsFlat := fun x => by
  obtain ⟨U, h, hU, hxU, hh⟩ := hA x
  exact hh.curvature_eq_zero hU hxU

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- For a smooth function to `SU(2)` the form `h* dh` has values in the Lie algebra. -/
theorem star_mul_mfderiv_mem_lieAlgebra
    (hs : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x) {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
    star (h x : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace _
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
          (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) x v) ∈
      lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  set f : M → Matrix (Fin 2) (Fin 2) ℂ := fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ) with hf
  have hfd : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x :=
    (hs x hx).mdifferentiableAt (by simp)
  set X : Matrix (Fin 2) (Fin 2) ℂ :=
    NormedSpace.fromTangentSpace (f x) (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) f x v) with hX
  have h1 : f x * star (f x) = 1 := Matrix.mem_unitaryGroup_iff.mp (h x).2.1
  have h2 : star (f x) * f x = 1 := Matrix.mem_unitaryGroup_iff'.mp (h x).2.1
  refine (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩
  · have hc : (fun y => f y * star (f y)) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
      funext fun y => Matrix.mem_unitaryGroup_iff.mp (h y).2.1
    have h3 := (mfderiv_mul_star_apply (I := I) hfd hfd).2 v
    rw [hc, mfderiv_const] at h3
    change (0 : Matrix (Fin 2) (Fin 2) ℂ) = f x * star X + X * star (f x) at h3
    have h4 := congrArg (fun Y => star (f x) * Y * f x) h3.symm
    simp only [mul_zero, zero_mul, mul_add, add_mul] at h4
    rw [← mul_assoc, h2, one_mul, mul_assoc, mul_assoc, h2, mul_one] at h4
    rw [← Matrix.star_eq_conjTranspose, star_mul, star_star]
    exact eq_neg_of_add_eq_zero_left h4
  · let entry : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ := fun i j =>
      LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
    have he : ∀ i j, HasFDerivAt (fun Y : Matrix (Fin 2) (Fin 2) ℂ => Y i j) (entry i j) (f x) :=
      fun i j => (entry i j).hasFDerivAt
    have hdet := (((he 0 0).fun_mul (he 1 1)).fun_sub ((he 0 1).fun_mul (he 1 0))).hasMFDerivAt.comp
      x hfd.hasMFDerivAt
    have hev : (fun Y : Matrix (Fin 2) (Fin 2) ℂ => Y 0 0 * Y 1 1 - Y 0 1 * Y 1 0) ∘ f =
        fun _ => (1 : ℂ) := funext fun y => by
      change f y 0 0 * f y 1 1 - f y 0 1 * f y 1 0 = 1
      rw [← Matrix.det_fin_two]
      exact (h y).2.2
    rw [hev] at hdet
    have h5 := congrArg (fun L : TangentSpace I x →L[ℝ] ℂ => L v)
      (hdet.mfderiv.symm.trans mfderiv_const)
    change f x 0 0 * X 1 1 + f x 1 1 * X 0 0 - (f x 0 1 * X 1 0 + f x 1 0 * X 0 1) = 0 at h5
    obtain ⟨ha, hb, -⟩ := (SU2Rep.mem_specialUnitaryGroup_fin_two_iff (f x)).1 (h x).2
    rw [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [Matrix.star_apply]
    change star (f x 0 0) * X 0 0 + star (f x 1 0) * X 1 0 +
      (star (f x 0 1) * X 0 1 + star (f x 1 1) * X 1 1) = 0
    rw [ha, hb] at h5 ⊢
    simp only [RCLike.star_def, map_neg, Complex.conj_conj] at h5 ⊢
    linear_combination h5

/-- **The connection of local primitives.**  Smooth functions to `SU(2)` on the sets of an open
cover, with locally constant quotients on the overlaps, are primitives of one flat connection. -/
theorem exists_connection_of_local_primitives {ι : Type*} {U : ι → Set M}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i)
    {h : ι → M → specialUnitaryGroup (Fin 2) ℂ}
    (hs : ∀ i, ∀ x ∈ U i, ContMDiffAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun y => (h i y : Matrix (Fin 2) (Fin 2) ℂ)) x)
    (hq : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, h j y * (h i y)⁻¹ = h j x * (h i x)⁻¹) :
    ∃ A : Connection I M (specialUnitaryGroup (Fin 2) ℂ), A.IsFlat ∧
      ∀ i, IsPrimitiveOn A (U i) (h i) := by
  choose idx hidx using hcov
  let f : ι → M → Matrix (Fin 2) (Fin 2) ℂ := fun i y => (h i y : Matrix (Fin 2) (Fin 2) ℂ)
  let L : ∀ (i : ι) (x : M), TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun i x =>
    (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) (star (f i x))).comp
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (f i) x)
  have hfd : ∀ i, ∀ x ∈ U i, HasMFDerivAt I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (f i) x
      (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (f i) x) := fun i x hx =>
    ((hs i x hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have hL : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ v, L j x v = L i x v := by
    intro i j x hx v
    set c := h j x * (h i x)⁻¹ with hc
    have hev : f j =ᶠ[𝓝 x] (fun _ => (c : Matrix (Fin 2) (Fin 2) ℂ)) * f i := by
      filter_upwards [hq i j x hx] with y hy
      change ((h j y : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
        ((c * h i y : specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
      rw [hc, ← hy, inv_mul_cancel_right]
    have hd := ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
      (c : Matrix (Fin 2) (Fin 2) ℂ) x).mul' (hfd i x hx.1)).mfderiv
    rw [← hev.mfderiv_eq] at hd
    change star (f j x) * NormedSpace.fromTangentSpace _
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (f j) x v) =
      star (f i x) * NormedSpace.fromTangentSpace _
        (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (f i) x v)
    refine (congrArg (fun T : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ =>
      star (f j x) * T v) hd).trans ?_
    rw [hev.eq_of_nhds]
    change star ((c : Matrix (Fin 2) (Fin 2) ℂ) * f i x) *
        ((c : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace _
          (mfderiv I 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (f i) x v) + 0 * f i x) = _
    rw [zero_mul, add_zero, star_mul, mul_assoc (star (f i x)), ← mul_assoc (star (c : Matrix
      (Fin 2) (Fin 2) ℂ)), Matrix.mem_unitaryGroup_iff'.mp c.2.1, one_mul]
  let Φ := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)
  let A₀ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    Φ (L (idx x) x)
  have hval : ∀ (x : M) (w : Fin 1 → TangentSpace I x), A₀ x w = L (idx x) x (w 0) :=
    fun x w => rfl
  have hmem : ∀ (x : M) (w : Fin 1 → TangentSpace I x),
      A₀ x w ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := fun x w => by
    rw [hval]
    exact star_mul_mfderiv_mem_lieAlgebra (hs _) (hidx x) _
  have hsmooth : Manifold.IsSmoothForm I A₀ := by
    intro x₀ z hz
    refine ContDiffAt.contDiffWithinAt ?_
    set φ := extChartAt I x₀
    set i := idx (φ.symm z)
    have hnh : φ.target ∩ φ.symm ⁻¹' U i ∈ 𝓝 z := by
      refine Filter.inter_mem ((isOpen_extChartAt_target x₀).mem_nhds hz) ?_
      exact (continuousAt_extChartAt_symm'' hz).preimage_mem_nhds
        ((hU i).mem_nhds (hidx (φ.symm z)))
    set γ : E → Matrix (Fin 2) (Fin 2) ℂ := f i ∘ φ.symm
    have hγ : ContDiffAt ℝ ∞ γ z := by
      have h1 := (hs i _ (mem_of_mem_nhds hnh).2).comp_contMDiffWithinAt z
        (contMDiffWithinAt_extChartAt_symm_range (I := I) (n := ∞) x₀ hz)
      rw [I.range_eq_univ] at h1
      exact contMDiffAt_iff_contDiffAt.1 (contMDiffWithinAt_univ.1 h1)
    have hG : ContDiffAt ℝ ∞ (fun y => Φ ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)
        (star (γ y))).comp (fderiv ℝ γ y))) z :=
      Φ.contDiff.contDiffAt.comp z ((((ContinuousLinearMap.mul ℝ
        (Matrix (Fin 2) (Fin 2) ℂ)).contDiff.contDiffAt).comp z
          ((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff
            |>.contDiffAt.comp z hγ)).clm_comp (hγ.fderiv_right (m := ∞) le_rfl))
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [hnh] with y hy
    refine ContinuousAlternatingMap.ext fun w => ?_
    change L (idx (φ.symm y)) (φ.symm y)
        (tangentCoordChange I x₀ (φ.symm y) (φ.symm y) (w 0)) =
      star (γ y) * fderiv ℝ γ y (w 0)
    refine (hL i _ _ ⟨hy.2, hidx _⟩ _).trans ?_
    exact congrArg (star (γ y) * ·) ((fderiv_comp_extChartAt_symm (I := I) x₀ hy.1
      (hfd i _ hy.2).mdifferentiableAt).2 (w 0)).symm
  let A : Connection I M (specialUnitaryGroup (Fin 2) ℂ) := ⟨A₀, hsmooth, hmem⟩
  have hprim : ∀ i, IsPrimitiveOn A (U i) (h i) := by
    refine fun i => ⟨hs i, fun x hx v => ?_⟩
    have e : A x ![v] = L i x v := (hval x ![v]).trans (hL i _ x ⟨hx, hidx x⟩ v)
    rw [e]
    change _ = f i x * (star (f i x) * _)
    rw [← mul_assoc, Matrix.mem_unitaryGroup_iff.mp (h i x).2.1, one_mul]
    rfl
  exact ⟨A, isFlat_of_forall_exists_isPrimitiveOn fun x =>
    ⟨U (idx x), h (idx x), hU _, hidx x, hprim _⟩, hprim⟩

end

end Gauge
