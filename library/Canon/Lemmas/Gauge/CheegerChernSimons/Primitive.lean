/-
Local primitives of flat matrix connections on manifolds with boundary.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Analysis.FlatPrimitive
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.MFDerivZero
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Primitives of a matrix connection

A primitive of a connection `A` with values in a normed algebra on a set `U` is a function `h` to
the units, smooth at the points of `U`, with `dh = h A` there.  Two of them differ by a locally
constant factor on the left.  On a manifold with boundary a flat connection has a primitive near
every point: the connection read in a chart is extended across the boundary by Seeley's theorem,
and transported along the rays of the half-space, which is convex.

* `Gauge.IsUnitPrimitiveOn A U h`: the function `h` is a primitive of `A` on `U`.
* `Gauge.IsUnitPrimitiveOn.eventually_mul_inv_eq`: primitives differ by locally constant factors.
* `Gauge.exists_isUnitPrimitiveOn`: a flat connection has a primitive near every point, also on
  the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {A : Connection I M G} {U V : Set M} {h h' : M → 𝔸ˣ}

/-- The function `h` to the units is a primitive of the connection `A` on the set `U`: at the
points of `U` it is smooth and its derivative is `dh = h A`. -/
structure IsUnitPrimitiveOn (A : Connection I M G) (U : Set M) (h : M → 𝔸ˣ) : Prop where
  /-- The function is smooth. -/
  contMDiffAt : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (fun y => (h y : 𝔸)) x
  /-- The derivative is the product of the function and the connection. -/
  deriv_eq : ∀ x ∈ U, ∀ v : TangentSpace I x,
    NormedSpace.fromTangentSpace (h x : 𝔸) (mfderiv I 𝓘(ℝ, 𝔸) (fun y => (h y : 𝔸)) x v) =
      (h x : 𝔸) * A x ![v]

namespace IsUnitPrimitiveOn

/-- A primitive on a set is a primitive on every smaller set. -/
theorem mono (hh : IsUnitPrimitiveOn A U h) (hVU : V ⊆ U) : IsUnitPrimitiveOn A V h :=
  ⟨fun x hx => hh.contMDiffAt x (hVU hx), fun x hx => hh.deriv_eq x (hVU hx)⟩

/-- A primitive has its derivative. -/
theorem hasMFDerivAt (hh : IsUnitPrimitiveOn A U h) {x : M} (hx : x ∈ U) :
    HasMFDerivAt I 𝓘(ℝ, 𝔸) (fun y => (h y : 𝔸)) x
      (mfderiv I 𝓘(ℝ, 𝔸) (fun y => (h y : 𝔸)) x) :=
  ((hh.contMDiffAt x hx).mdifferentiableAt (by simp)).hasMFDerivAt

/-- The product of a constant, on the left, and a primitive is a primitive. -/
theorem const_mul (hh : IsUnitPrimitiveOn A U h) (c : 𝔸ˣ) :
    IsUnitPrimitiveOn A U fun y => c * h y := by
  refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
  · exact ((contDiff_const (c := (c : 𝔸))).mul contDiff_id).comp_contMDiffAt (hh.contMDiffAt x hx)
  · have hd := ((hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, 𝔸)) (c : 𝔸) x).mul'
      (hh.hasMFDerivAt hx)).mfderiv
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v) hd).trans ?_
    change (c : 𝔸) * NormedSpace.fromTangentSpace _
        (mfderiv I 𝓘(ℝ, 𝔸) (fun y => (h y : 𝔸)) x v) + (0 : 𝔸) * (h x : 𝔸) = _
    rw [hh.deriv_eq x hx v, zero_mul, add_zero, ← mul_assoc]
    rfl

variable [CompleteSpace 𝔸]

/-- The inverse of a primitive is smooth, with derivative `-A h⁻¹`. -/
theorem inv_spec (hh : IsUnitPrimitiveOn A U h) {x : M} (hx : x ∈ U) :
    ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (fun y => ((h y)⁻¹ : 𝔸ˣ).1) x ∧ ∀ v : TangentSpace I x,
      NormedSpace.fromTangentSpace ((h x)⁻¹ : 𝔸ˣ).1
        (mfderiv I 𝓘(ℝ, 𝔸) (fun y => ((h y)⁻¹ : 𝔸ˣ).1) x v) =
          -(A x ![v] * ((h x)⁻¹ : 𝔸ˣ).1) := by
  have he : (fun y => ((h y)⁻¹ : 𝔸ˣ).1) = fun y => Ring.inverse (h y : 𝔸) :=
    funext fun y => (Ring.inverse_unit _).symm
  have hs : ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (fun y => ((h y)⁻¹ : 𝔸ˣ).1) x := by
    rw [he]
    exact ContDiffAt.comp_contMDiffAt (g := Ring.inverse) (f := fun y => (h y : 𝔸))
      (contDiffAt_ringInverse ℝ (h x)) (hh.contMDiffAt x hx)
  refine ⟨hs, fun v => ?_⟩
  have hd := ((hasFDerivAt_ringInverse (𝕜 := ℝ) (h x)).hasMFDerivAt.comp x
    (hh.hasMFDerivAt hx)).mfderiv
  rw [show (Ring.inverse ∘ fun y => (h y : 𝔸)) = fun y => ((h y)⁻¹ : 𝔸ˣ).1 from he.symm] at hd
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v) hd).trans ?_
  change -(((h x)⁻¹ : 𝔸ˣ).1 * NormedSpace.fromTangentSpace (h x : 𝔸)
    (mfderiv I 𝓘(ℝ, 𝔸) (fun y => (h y : 𝔸)) x v) * ((h x)⁻¹ : 𝔸ˣ).1) = _
  rw [hh.deriv_eq x hx v, ← mul_assoc, Units.inv_mul, one_mul]

/-- Two primitives of one connection on an open set differ by a locally constant factor on the
left. -/
theorem eventually_mul_inv_eq (hU : IsOpen U) (hh : IsUnitPrimitiveOn A U h)
    (hh' : IsUnitPrimitiveOn A U h') {x : M} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, h' y * (h y)⁻¹ = h' x * (h x)⁻¹ := by
  have hd := fun y (hy : y ∈ U) => (hh'.hasMFDerivAt hy).mul'
    ((hh.inv_spec hy).1.mdifferentiableAt (by simp)).hasMFDerivAt
  have hev := Manifold.eventually_eq_of_mfderiv_eq_zero (I := I) hU
    (s := (fun y => (h' y : 𝔸)) * fun y => ((h y)⁻¹ : 𝔸ˣ).1)
    (fun y hy => (hd y hy).mdifferentiableAt) (fun y hy => ?_) hx
  · filter_upwards [hev] with y hy
    exact Units.ext hy
  · refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg (fun L : TangentSpace I y →L[ℝ] 𝔸 => L v) (hd y hy).mfderiv).trans ?_
    change (h' y : 𝔸) * NormedSpace.fromTangentSpace ((h y)⁻¹ : 𝔸ˣ).1
        (mfderiv I 𝓘(ℝ, 𝔸) (fun z => ((h z)⁻¹ : 𝔸ˣ).1) y v) +
      NormedSpace.fromTangentSpace (h' y : 𝔸)
        (mfderiv I 𝓘(ℝ, 𝔸) (fun z => (h' z : 𝔸)) y v) * ((h y)⁻¹ : 𝔸ˣ).1 = 0
    rw [(hh.inv_spec hy).2 v, hh'.deriv_eq y hy v, mul_neg, mul_assoc, neg_add_cancel]

/-- Two primitives on an open set have the same increments along every path inside the set. -/
theorem inv_mul_eq_of_path (hU : IsOpen U) (hh : IsUnitPrimitiveOn A U h)
    (hh' : IsUnitPrimitiveOn A U h') {a b : M} (γ : Path a b) (hγ : ∀ t, γ t ∈ U) :
    (h' a)⁻¹ * h' b = (h a)⁻¹ * h b := by
  have hc : IsLocallyConstant fun t => h' (γ t) * (h (γ t))⁻¹ :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      γ.continuous.continuousAt.eventually (hh.eventually_mul_inv_eq hU hh' (hγ t))
  have h1 := hc.apply_eq_of_preconnectedSpace 1 0
  simp only [γ.source, γ.target] at h1
  rw [mul_inv_eq_iff_eq_mul] at h1
  rw [h1]
  group

end IsUnitPrimitiveOn

end General

section Existence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]
  {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Submonoid 𝔸}

/-- A flat connection read in a chart is, near the centre of the chart, the restriction to the
half-space of a smooth form that is flat there. -/
theorem exists_connection_extension (A : Connection (𝓡∂ 3) M G) (hA : A.IsFlat) (x₀ : M) :
    ∃ (b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] 𝔸) (r : ℝ),
      0 < r ∧ ContDiff ℝ ∞ b ∧
      ∀ z ∈ range (𝓡∂ 3) ∩ ball (extChartAt (𝓡∂ 3) x₀ x₀) r,
        z ∈ (extChartAt (𝓡∂ 3) x₀).target ∧
        (∀ v, b z v = Manifold.formInChartB (𝓡∂ 3) x₀ A.toFun z ![v]) ∧
        ∀ u v, fderiv ℝ b z u v - fderiv ℝ b z v u + (b z u * b z v - b z v * b z u) = 0 := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  set I := 𝓡∂ 3
  set c := extChartAt I x₀ x₀
  set L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 3)) (F := 𝔸) (0 : Fin 1)).toContinuousLinearEquiv with hL
  have hLapp : ∀ (l : EuclideanSpace ℝ (Fin 3) →L[ℝ] 𝔸) v, L l ![v] = l v := fun l v => rfl
  set a := fun z => L.symm (Manifold.formInChartB I x₀ A.toFun z)
  have ha : ContDiffOn ℝ ∞ a (extChartAt I x₀).target :=
    L.symm.contDiff.comp_contDiffOn (A.smooth' x₀)
  obtain ⟨R, hR, hRt⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x₀)
  let ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hrange : range I = {y | 0 ≤ ℓ y} := range_modelWithCornersEuclideanHalfSpace 3
  obtain ⟨g, O, hO, hcO, hg, hga⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
    ℓ (e := EuclideanSpace.single 0 1) (by simp [ℓ]) (a := 0) (f := a) (U := ball c R)
    (ha.mono (hrange ▸ hRt)) (x := c) (ball_mem_nhds c hR)
  obtain ⟨R', hR', hR'O⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_ball) c ⟨hcO, mem_ball_self hR⟩
  obtain ⟨b, hb, hbg, -⟩ := FlatPrimitive.exists_contDiff_eqOn_ball (half_pos hR')
    (half_lt_self hR') (hg.mono (hR'O.trans inter_subset_left))
  refine ⟨b, R' / 2, half_pos hR', hb, fun z hz => ?_⟩
  have hzO : z ∈ O ∩ ball c R := hR'O (ball_subset_ball (by linarith) hz.2)
  have hzt : z ∈ (extChartAt I x₀).target := hRt ⟨hzO.2, hz.1⟩
  have hba : b =ᶠ[𝓝[range I] z] a := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.2)] with y hy hy'
    rw [hbg (ball_subset_closedBall hy'), hga y (hR'O (ball_subset_ball (by linarith) hy')).1]
    rwa [hrange] at hy
  have hform : Manifold.formInChartB I x₀ A.toFun =ᶠ[𝓝[range I] z] fun y => L (b y) := by
    filter_upwards [hba] with y hy
    rw [hy]
    exact (L.apply_symm_apply _).symm
  have hval : ∀ v, b z v = Manifold.formInChartB I x₀ A.toFun z ![v] := fun v => by
    rw [hform.eq_of_nhdsWithin hz.1, hLapp]
  refine ⟨hzt, hval, fun u v => ?_⟩
  have h0 : Manifold.formInChartB I x₀ A.curvature z = 0 := by
    ext w
    rw [Manifold.formInChart_apply, hA]
    rfl
  have hu : UniqueDiffWithinAt ℝ (range I) z := I.uniqueDiffOn z hz.1
  have hdb : DifferentiableAt ℝ b z := hb.differentiable (by simp) z
  have hd : DifferentiableAt ℝ (fun y => L (b y)) z := L.differentiableAt.comp z hdb
  unfold Connection.curvature at h0
  rw [Manifold.formInChart_add, Pi.add_apply, Manifold.formInChart_extDeriv A.smooth' x₀ hzt,
    hform.extDerivWithin_eq (hform.eq_of_nhdsWithin hz.1)] at h0
  have e1 : extDerivWithin (fun y => L (b y)) (range I) z =
      _root_.extDeriv (fun y => L (b y)) z := by
    simp only [extDerivWithin, _root_.extDeriv, hd.fderivWithin hu]
  rw [e1] at h0
  have h1 := congrArg (fun α : EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] 𝔸 => α ![u, v]) h0
  refine Eq.trans ?_ (h1.trans rfl)
  congr 1
  · rw [← congrFun (Manifold.extDeriv_self fun y => L (b y)) z]
    refine ((Manifold.extDeriv_oneForm_apply hd u v).trans ?_).symm
    have e : ∀ w, fderiv ℝ (fun y => L (b y) ![w]) z =
        (ContinuousLinearMap.apply ℝ 𝔸 w).comp (fderiv ℝ b z) := fun w =>
      ((ContinuousLinearMap.apply ℝ 𝔸 w).hasFDerivAt.comp z hdb.hasFDerivAt).fderiv
    rw [e v, e u]
    rfl
  · have k : ∀ w, Manifold.formInChartB I x₀ A.toFun z ![w] =
        A.toFun ((extChartAt I x₀).symm z)
          ![tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) w] := by
      intro w
      rw [Manifold.formInChart_apply]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [hval, hval, k, k]
    refine (Manifold.wedgeOne_apply_one (I := I) (ContinuousLinearMap.mul ℝ 𝔸) A.toFun A.toFun
      ((extChartAt I x₀).symm z) _ _).symm.trans ?_
    refine congrArg _ ?_
    funext i
    fin_cases i <;> rfl

/-- **Local primitives.**  A flat connection on a manifold with boundary has a primitive on an
open neighbourhood of every point. -/
theorem exists_isUnitPrimitiveOn (A : Connection (𝓡∂ 3) M G) (hA : A.IsFlat) (x₀ : M) :
    ∃ (U : Set M) (h : M → 𝔸ˣ), IsOpen U ∧ x₀ ∈ U ∧ IsUnitPrimitiveOn A U h := by
  classical
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  obtain ⟨b, r, hr, hb, hflat⟩ := exists_connection_extension A hA x₀
  set φ := extChartAt (𝓡∂ 3) x₀
  set c := φ x₀
  obtain ⟨g, hg, hgc, hgd⟩ := FlatPrimitive.exists_primitive_of_convex hb
    (𝓡∂ 3).convex_range (extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)) hr
    fun z hz => (hflat z hz).2.2
  set W : Set (EuclideanSpace ℝ (Fin 3)) := ball c r ∩ g ⁻¹' {y | IsUnit y}
  have hW : IsOpen W := isOpen_ball.inter (Units.isOpen.preimage hg.continuous)
  set U := φ.source ∩ φ ⁻¹' W
  have hUo : IsOpen U := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) hW
  have hcW : c ∈ W := ⟨mem_ball_self hr, by
    show IsUnit (g c)
    rw [show g c = 1 from hgc]
    exact isUnit_one⟩
  refine ⟨U, fun x => if hx : x ∈ U then hx.2.2.unit else 1, hUo,
    ⟨mem_extChartAt_source x₀, hcW⟩, ?_⟩
  have hev : ∀ x ∈ U, (fun y => ((if hx : y ∈ U then hx.2.2.unit else 1 : 𝔸ˣ) : 𝔸)) =ᶠ[𝓝 x]
      fun y => g (φ y) := by
    intro x hx
    filter_upwards [hUo.mem_nhds hx] with y hy
    rw [dif_pos hy]
    rfl
  refine ⟨fun x hx => ?_, fun x hx v => ?_⟩
  · have hxc : x ∈ (chartAt (EuclideanHalfSpace 3) x₀).source := by
      rw [← extChartAt_source (I := 𝓡∂ 3)]; exact hx.1
    exact (hg.contMDiff.contMDiffAt.comp x
      (contMDiffAt_extChartAt' (I := 𝓡∂ 3) hxc)).congr_of_eventuallyEq (hev x hx)
  · have hxc : x ∈ (chartAt (EuclideanHalfSpace 3) x₀).source := by
      rw [← extChartAt_source (I := 𝓡∂ 3)]; exact hx.1
    have hz : φ x ∈ range (𝓡∂ 3) ∩ ball c r :=
      ⟨extChartAt_target_subset_range x₀ (φ.map_source hx.1), hx.2.1⟩
    have hm : HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ x) :=
      (mdifferentiableAt_extChartAt hxc).hasMFDerivAt
    have hmd := ((hgd (φ x) hz).hasMFDerivAt.comp x hm).mfderiv
    have hval : b (φ x) (tangentCoordChange (𝓡∂ 3) x x₀ x v) = A x ![v] := by
      rw [(hflat _ hz).2.1, Manifold.formInChart_apply, φ.left_inv hx.1]
      congr 1
      funext k
      fin_cases k
      show tangentCoordChange (𝓡∂ 3) x₀ x x (tangentCoordChange (𝓡∂ 3) x x₀ x v) = v
      exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx.1⟩,
        mem_extChartAt_source x⟩).trans (tangentCoordChange_self (mem_extChartAt_source x))
    rw [(hev x hx).mfderiv_eq, dif_pos hx]
    refine (congrArg (fun L : TangentSpace (𝓡∂ 3) x →L[ℝ] 𝔸 => L v) hmd).trans ?_
    rw [← hval, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hxc]
    rfl

end Existence

end Gauge

end
