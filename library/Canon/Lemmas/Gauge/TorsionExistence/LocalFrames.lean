/-
Local parallel orthonormal frames of the adjoint bundle of a flat connection.
-/
import Canon.Lemmas.Gauge.TorsionExistence.RayTransport
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Frames
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SuTwoFrame
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.Manifold.DifferentialForm.Local

/-!
# Local parallel frames of a flat connection

A flat `SU(2)`-connection on a manifold without boundary has near every point a parallel
orthonormal frame of the adjoint bundle.  In the coordinates of a chart the connection has a
unitary primitive `g` on a ball (`Gauge.exists_unitary_primitive`), and the frame is
`g⁻¹ X g` for an orthonormal basis `X` of the Lie algebra.

## Main definitions and results

* `Gauge.IsParallelFrameOn A B U e`: the functions `e` are a smooth parallel orthonormal frame on
  the set `U`.
* `Gauge.exists_isParallelFrameOn`: frames exist near every point.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Set Metric IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section Frame

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}

/-- The functions `e` are a smooth parallel frame of the adjoint bundle of `A` on the set `U`,
orthonormal for the form `B`: at the points of `U` they are smooth, have values in the Lie
algebra, satisfy `de = e A - A e`, and are an orthonormal basis of the Lie algebra. -/
structure IsParallelFrameOn (A : Connection I M G) (B : LinearMap.BilinForm ℝ 𝔸) (U : Set M)
    (e : Fin r → M → 𝔸) : Prop where
  /-- The functions are smooth. -/
  contMDiffAt : ∀ i, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (e i) x
  /-- The values are in the Lie algebra. -/
  mem_span : ∀ i, ∀ x ∈ U, e i x ∈ Submodule.span ℝ (lieAlgebra G)
  /-- The functions are parallel. -/
  deriv_eq : ∀ i, ∀ x ∈ U, ∀ v : TangentSpace I x,
    NormedSpace.fromTangentSpace (e i x) (mfderiv I 𝓘(ℝ, 𝔸) (e i) x v) =
      e i x * A x ![v] - A x ![v] * e i x
  /-- The values are orthonormal. -/
  orthonormal : ∀ x ∈ U, ∀ i j, B (e i x) (e j x) = if i = j then 1 else 0
  /-- The values span the Lie algebra. -/
  sum_smul_eq : ∀ x ∈ U, ∀ Y ∈ Submodule.span ℝ (lieAlgebra G), ∑ i, B (e i x) Y • e i x = Y

variable {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {U V : Set M}
  {e : Fin r → M → 𝔸}

/-- Restriction of a frame to a smaller set. -/
theorem IsParallelFrameOn.mono (h : IsParallelFrameOn A B U e) (hVU : V ⊆ U) :
    IsParallelFrameOn A B V e :=
  ⟨fun i x hx => h.contMDiffAt i x (hVU hx), fun i x hx => h.mem_span i x (hVU hx),
    fun i x hx => h.deriv_eq i x (hVU hx), fun x hx => h.orthonormal x (hVU hx),
    fun x hx => h.sum_smul_eq x (hVU hx)⟩

end Frame

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- Conjugates of the frame of `su(2)` by a unitary matrix are again an orthonormal basis: their
values are in the Lie algebra, orthonormal for `-Re tr (X Y)`, and span it. -/
theorem suTwoFrame_conj {g : Matrix (Fin 2) (Fin 2) ℂ} (h1 : g * star g = 1)
    (h2 : star g * g = 1) :
    (∀ i, star g * suTwoFrame i * g ∈
        Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))) ∧
      (∀ i j, traceForm 2 (star g * suTwoFrame i * g) (star g * suTwoFrame j * g) =
        if i = j then 1 else 0) ∧
      ∀ Y ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)),
        ∑ i, traceForm 2 (star g * suTwoFrame i * g) Y • (star g * suTwoFrame i * g) = Y := by
  have horth : ∀ i j, traceForm 2 (star g * suTwoFrame i * g) (star g * suTwoFrame j * g) =
      if i = j then 1 else 0 := by
    intro i j
    have h : (star g * suTwoFrame i * g * (star g * suTwoFrame j * g)).trace =
        (suTwoFrame i * suTwoFrame j).trace := by
      calc (star g * suTwoFrame i * g * (star g * suTwoFrame j * g)).trace
          = (star g * suTwoFrame i * (g * star g) * suTwoFrame j * g).trace := by
            simp only [mul_assoc]
        _ = (star g * (suTwoFrame i * suTwoFrame j) * g).trace := by
            rw [h1, mul_one]; simp only [mul_assoc]
        _ = (suTwoFrame i * suTwoFrame j).trace := by
            rw [Matrix.trace_mul_cycle, h1, one_mul]
    rw [traceForm_apply, h, ← Complex.neg_re, suTwoFrame_orthonormal]
    split_ifs <;> simp
  refine ⟨fun i => Submodule.subset_span ?_, horth, fun Y hY => ?_⟩
  · obtain ⟨hX, ht⟩ := (mem_lieAlgebra_specialUnitaryGroup_iff _).1 (suTwoFrame_mem_lieAlgebra i)
    refine (mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩
    · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hX, mul_neg, neg_mul, mul_assoc]
    · rw [Matrix.trace_mul_cycle, h1, one_mul, ht]
  · obtain ⟨hY1, hY2⟩ := conjTranspose_eq_neg_of_mem_span_lieAlgebra hY
    obtain ⟨c, hc⟩ := exists_coordinates_suTwoFrame (Y := g * Y * star g)
      (by simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hY1, mul_neg, neg_mul, mul_assoc])
      (by rw [Matrix.trace_mul_cycle, h2, one_mul, hY2])
    have hsum : Y = ∑ l, c l • (star g * suTwoFrame l * g) := by
      calc Y = star g * (g * Y * star g) * g := by
            simp only [← mul_assoc, h2, one_mul]
            simp only [mul_assoc, h2, mul_one]
        _ = _ := by simp [hc, Finset.mul_sum, Finset.sum_mul]
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => by rw [bilin_sum_smul horth c i]

/-- The connection form read in the chart at `x₀`, as a field of linear maps on the model. -/
noncomputable def connectionInChart {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)}
    (A : Connection I M G) (x₀ : M) (z : E) : E →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm
    (Manifold.formInChartB I x₀ A.toFun z)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The values of the connection read in a chart. -/
theorem connectionInChart_apply {G : Submonoid (Matrix (Fin 2) (Fin 2) ℂ)}
    (A : Connection I M G) (x₀ : M) (z : E) (v : E) :
    connectionInChart A x₀ z v = Manifold.formInChartB I x₀ A.toFun z ![v] := by
  have h := congrArg (fun α : E [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => α ![v])
    ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).apply_symm_apply
      (Manifold.formInChartB I x₀ A.toFun z))
  exact h

omit [FiniteDimensional ℝ E] in
/-- A flat `SU(2)`-connection read in a chart is a smooth skew-adjoint form that satisfies
`da + a ∧ a = 0` on the target of the chart. -/
theorem connectionInChart_spec (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : A.IsFlat) (x₀ : M) :
    ContDiffOn ℝ ∞ (connectionInChart A x₀) (extChartAt I x₀).target ∧
      ∀ z ∈ (extChartAt I x₀).target,
        (∀ v, star (connectionInChart A x₀ z v) = -connectionInChart A x₀ z v) ∧
        ∀ u v, fderiv ℝ (connectionInChart A x₀) z u v - fderiv ℝ (connectionInChart A x₀) z v u +
          (connectionInChart A x₀ z u * connectionInChart A x₀ z v -
            connectionInChart A x₀ z v * connectionInChart A x₀ z u) = 0 := by
  have hs : ContDiffOn ℝ ∞ (connectionInChart A x₀) (extChartAt I x₀).target :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
      (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)).symm.contDiff).comp_contDiffOn (A.smooth' x₀)
  refine ⟨hs, fun z hz => ⟨fun v => ?_, fun u v => ?_⟩⟩
  · rw [connectionInChart_apply, Manifold.formInChart_apply, Matrix.star_eq_conjTranspose]
    exact ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (A.mem_lieAlgebra' _ _)).1
  · have hz' : (extChartAt I x₀).target ∈ 𝓝 z := (isOpen_extChartAt_target x₀).mem_nhds hz
    have hd : DifferentiableAt ℝ (Manifold.formInChartB I x₀ A.toFun) z :=
      ((A.smooth' x₀).contDiffAt hz').differentiableAt (by simp)
    have hda : DifferentiableAt ℝ (connectionInChart A x₀) z :=
      (hs.contDiffAt hz').differentiableAt (by simp)
    have h0 : Manifold.formInChartB I x₀ A.curvature z = 0 := by
      ext w
      rw [Manifold.formInChart_apply, hA]
      rfl
    unfold Connection.curvature at h0
    rw [Manifold.formInChart_add, Pi.add_apply,
      Manifold.formInChart_extDeriv A.smooth' x₀ hz, I.range_eq_univ, extDerivWithin_univ] at h0
    have h1 := congrArg (fun α : E [⋀^Fin 2]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => α ![u, v]) h0
    refine Eq.trans ?_ (h1.trans rfl)
    have e : ∀ w : E, fderiv ℝ (fun y => Manifold.formInChartB I x₀ A.toFun y ![w]) z =
        (ContinuousLinearMap.apply ℝ _ w).comp (fderiv ℝ (connectionInChart A x₀) z) := by
      intro w
      have hfun : (fun y => Manifold.formInChartB I x₀ A.toFun y ![w]) =
          fun y => connectionInChart A x₀ y w :=
        funext fun y => (connectionInChart_apply A x₀ y w).symm
      rw [hfun]
      exact ((ContinuousLinearMap.apply ℝ _ w).hasFDerivAt.comp z hda.hasFDerivAt).fderiv
    congr 1
    · rw [← congrFun (Manifold.extDeriv_self (Manifold.formInChartB I x₀ A.toFun)) z]
      refine ((Manifold.extDeriv_oneForm_apply hd u v).trans ?_).symm
      rw [e v, e u]
      rfl
    · have k : ∀ w : E, Manifold.formInChartB I x₀ A.toFun z ![w] =
          A.toFun ((extChartAt I x₀).symm z)
            ![tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z) w] := by
        intro w
        rw [Manifold.formInChart_apply]
        congr 1
        funext i
        fin_cases i
        rfl
      rw [connectionInChart_apply, connectionInChart_apply, k, k]
      refine (Manifold.wedgeOne_apply_one (I := I)
        (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)) A.toFun A.toFun
        ((extChartAt I x₀).symm z) _ _).symm.trans ?_
      refine congrArg _ ?_
      funext i
      fin_cases i <;> rfl

/-- **Local frames of a flat connection.**  Every point of a manifold without boundary has an
open neighbourhood on which a flat `SU(2)`-connection has a parallel frame of the adjoint bundle,
orthonormal for `-Re tr (X Y)`. -/
theorem exists_isParallelFrameOn (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : A.IsFlat) (x₀ : M) :
    ∃ U : Set M, IsOpen U ∧ x₀ ∈ U ∧
      ∃ e : Fin 3 → M → Matrix (Fin 2) (Fin 2) ℂ, IsParallelFrameOn A (traceForm 2) U e := by
  obtain ⟨hs, hz⟩ := connectionInChart_spec A hA x₀
  set φ := extChartAt I x₀ with hφ
  obtain ⟨R, hR, hball⟩ :=
    Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I) x₀) _ (mem_extChartAt_target x₀)
  obtain ⟨g, hg, hgd⟩ := exists_unitary_primitive (half_lt_self hR) (hs.mono hball)
    (fun z h => (hz z (hball h)).1) (fun z h => (hz z (hball h)).2)
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x₀) (R / 2),
    (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) isOpen_ball,
    ⟨mem_extChartAt_source x₀, mem_ball_self (half_pos hR)⟩,
    fun i x => star (g (φ x)) * suTwoFrame i * g (φ x), ?_⟩
  have hconj := fun x (hx : x ∈ φ.source ∩ φ ⁻¹' ball (φ x₀) (R / 2)) =>
    suTwoFrame_conj (hgd (φ x) hx.2).1 (hgd (φ x) hx.2).2.1
  have hf : ∀ i, ContDiff ℝ ∞ fun z => star (g z) * suTwoFrame i * g z := fun i =>
    ((((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff.comp
      hg).mul contDiff_const).mul hg)
  refine ⟨fun i x hx => ?_, fun i x hx => (hconj x hx).1 i, fun i x hx v => ?_,
    fun x hx => (hconj x hx).2.1, fun x hx => (hconj x hx).2.2⟩
  · have hxc : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source (I := I)]; exact hx.1
    exact (hf i).contMDiff.contMDiffAt.comp x (contMDiffAt_extChartAt' (I := I) hxc)
  · have hxc : x ∈ (chartAt H x₀).source := by rw [← extChartAt_source (I := I)]; exact hx.1
    obtain ⟨h1, h2, hd⟩ := hgd (φ x) hx.2
    have hsk := (hz (φ x) (φ.map_source hx.1)).1
    have hder := ((hd.star.mul_const' (suTwoFrame i)).mul' hd)
    have hm : HasMFDerivAt I 𝓘(ℝ, E) φ x (mfderiv I 𝓘(ℝ, E) φ x) :=
      (mdifferentiableAt_extChartAt hxc).hasMFDerivAt
    have hmd := (hder.hasMFDerivAt.comp x hm).mfderiv
    have hval : connectionInChart A x₀ (φ x) (tangentCoordChange I x x₀ x v) = A x ![v] := by
      rw [connectionInChart_apply, Manifold.formInChart_apply, φ.left_inv hx.1]
      congr 1
      funext k
      fin_cases k
      show tangentCoordChange I x₀ x x (tangentCoordChange I x x₀ x v) = v
      exact (tangentCoordChange_comp ⟨⟨mem_extChartAt_source x, hx.1⟩,
        mem_extChartAt_source x⟩).trans (tangentCoordChange_self (mem_extChartAt_source x))
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v) hmd).trans ?_
    rw [← hval, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hxc]
    set w := tangentCoordChange I x x₀ x v
    show star (g (φ x)) * suTwoFrame i * (g (φ x) * connectionInChart A x₀ (φ x) w) +
      star (g (φ x) * connectionInChart A x₀ (φ x) w) * suTwoFrame i * g (φ x) = _
    rw [star_mul, hsk]
    simp only [neg_mul, mul_assoc, sub_eq_add_neg]

end Gauge
