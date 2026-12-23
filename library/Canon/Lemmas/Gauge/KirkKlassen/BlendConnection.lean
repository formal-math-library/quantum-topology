/-
A smooth family of `SU(2)` connections on a closed three-manifold from blended frames.
-/
import Canon.Gauge.GaugeEquivalence
import Canon.Lemmas.Gauge.Holonomy.FromPrimitives
import Canon.Lemmas.Gauge.KirkKlassen.Blend
import Canon.Lemmas.Gauge.KirkKlassen.TubeForms

/-!
# The connection of blended frames

For a parameter `x = (a, b, X)` at which no blend vanishes outside the tube of radius `1 / 2`, the
form `χ B(a, b) + (1 - χ) ∑ weight i • F_i⁻¹ dF_i` is a connection on the whole manifold, smooth in
the parameter, `F_i` the blended frames and `χ` a cut-off inside the tube of radius `7 / 10`.  When
`x` holds the values of a representation it has the primitives `F_i` outside the tube of radius
`1 / 2` and is the normal form `B(a, b)` on the tube of radius `4 / 5`.

## Main definitions and results

* `Gauge.FrameCover.blendConnection`: the connection.
* `Gauge.FrameCover.contDiffOn_formInChart_blendConnection`: it is smooth in the parameter.
* `Gauge.FrameCover.isPrimitiveOn_blendFrame`, `Gauge.FrameCover.blendConnection_eq_tubeNormalForm`,
  `Gauge.FrameCover.curvature_blendConnection_eq_zero`: its form at a representation.
* `Gauge.FrameCover.gaugeEquivalent_blendConnection`: two choices of the vectors give gauge
  equivalent connections there.
-/

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator
open Set Filter

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

namespace Gauge

noncomputable section

universe u

/-- The derivative of `t ↦ diag (e^{2πit}, e^{-2πit})`. -/
theorem hasDerivAt_coe_torusAngle (t : ℝ) :
    HasDerivAt (fun t => (torusAngle t : Matrix (Fin 2) (Fin 2) ℂ))
      (-((torusAngle t : Matrix (Fin 2) (Fin 2) ℂ) * turnGenerator)) t := by
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp (2 * Real.pi * Complex.I * s))
      (Complex.exp (2 * Real.pi * Complex.I * t) * (2 * Real.pi * Complex.I)) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi * Complex.I)).cexp
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (-(2 * Real.pi * Complex.I * s)))
      (Complex.exp (-(2 * Real.pi * Complex.I * t)) * -(2 * Real.pi * Complex.I)) t := by
    simpa using
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Real.pi * Complex.I)).neg.cexp
  have hd : HasDerivAt (fun s : ℝ => ![Complex.exp (2 * Real.pi * Complex.I * s),
      Complex.exp (-(2 * Real.pi * Complex.I * s))])
      ![Complex.exp (2 * Real.pi * Complex.I * t) * (2 * Real.pi * Complex.I),
        Complex.exp (-(2 * Real.pi * Complex.I * t)) * -(2 * Real.pi * Complex.I)] t :=
    hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨h1, h2⟩)
  simp only [coe_torusAngle]
  refine ((LinearMap.toContinuousLinearMap
    (Matrix.diagonalLinearMap (Fin 2) ℝ ℂ)).hasFDerivAt.comp_hasDerivAt t hd).congr_deriv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [turnGenerator] <;> ring

/-- For a smooth family `γ (q, ·)` the form `γ* dγ` is smooth in `q` and the point. -/
theorem contDiffAt_star_mul_fderiv {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : P × E → Matrix (Fin 2) (Fin 2) ℂ} {p : P × E} (hγ : ContDiffAt ℝ ∞ γ p) :
    ContDiffAt ℝ ∞ (fun q : P × E =>
      ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
        (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)
        ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) (star (γ q))).comp
          (fderiv ℝ (fun z => γ (q.1, z)) q.2))) p := by
  have hf : ContDiffAt ℝ ∞ (fun r : (P × E) × E => γ (r.1.1, r.2)) (p, p.2) :=
    ContDiffAt.comp (g := γ) (f := fun r : (P × E) × E => (r.1.1, r.2)) (p, p.2) hγ
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt
  have hd : ContDiffAt ℝ ∞ (fun q : P × E => fderiv ℝ (fun z => γ (q.1, z)) q.2) p :=
    ContDiffAt.fderiv (f := fun q z => γ (q.1, z)) (n := ∞) hf contDiffAt_snd le_rfl
  refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := Matrix (Fin 2) (Fin 2) ℂ) (0 : Fin 1)).contDiff.contDiffAt.comp p ?_
  exact ((((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).contDiff.contDiffAt).comp p
    ((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff
      |>.contDiffAt.comp p hγ))).clm_comp hd

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Knot.Link (𝓡 3) Y 1}

/-- A function of the coordinates which is `1` up to radius `3 / 5` and `0` from `7 / 10` on. -/
def innerProfile (p : ℝ × ℂ) : ℂ :=
  (Real.smoothTransition ((49 / 100 - Complex.normSq p.2) / (13 / 100)) : ℂ)

theorem periodic_innerProfile (w : ℂ) :
    Function.Periodic (fun s => innerProfile (s, w)) (2 * Real.pi) := fun _ => rfl

theorem innerProfile_eq_zero {s : ℝ} {w : ℂ} (hw : 7 / 10 ≤ ‖w‖) : innerProfile (s, w) = 0 := by
  rw [innerProfile, Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)
  rw [Complex.normSq_eq_norm_sq]
  nlinarith

theorem innerProfile_eq_one {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 3 / 5) : innerProfile (s, w) = 1 := by
  rw [innerProfile, Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
  rw [Complex.normSq_eq_norm_sq, le_div_iff₀ (by norm_num : (0 : ℝ) < 13 / 100)]
  nlinarith [norm_nonneg w]

/-- The cut-off of the normal form. -/
def innerCut (T : Knot.Tube K) (y : Y) : ℝ := (tubeExtend T innerProfile y).re

omit [T2Space Y] in
theorem innerCut_apply_eq_one (T : Knot.Tube K) {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 3 / 5) :
    innerCut T (T 0 (s, w)) = 1 := by
  rw [innerCut, tubeExtend_apply T periodic_innerProfile, innerProfile_eq_one hw, Complex.one_re]

omit [T2Space Y] in
theorem innerCut_eq_zero (T : Knot.Tube K) {y : Y}
    (hy : ∀ s w, T 0 (s, w) = y → 7 / 10 ≤ ‖w‖) : innerCut T y = 0 := by
  rw [innerCut, tubeExtend]
  split_ifs with h
  · rw [show innerProfile h.choose = 0 from innerProfile_eq_zero (s := h.choose.1)
      (hy _ _ h.choose_spec), Complex.zero_re]
  · exact Complex.zero_re

variable [IsManifold (𝓡 3) ∞ Y] {T : Knot.Tube K} {x₀ : T.exterior} {N : ℕ}

theorem contMDiff_innerCut (T : Knot.Tube K) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (innerCut T) :=
  Complex.reCLM.contDiff.comp_contMDiff (contMDiff_tubeExtend T
    (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (Knot.contDiff_normSq.comp contDiff_snd)).div_const _)))
    periodic_innerProfile fun _ _ hw => innerProfile_eq_zero (le_trans (by norm_num) hw))

namespace FrameCover

variable (C : FrameCover T x₀) (c : Fin N → FundamentalGroup T.exterior x₀)
  (v : Fin C.size → Fin 2 → ℂ)

/-- The form `F_i⁻¹ dF_i` of the blended frame. -/
def frameForm (i : Fin C.size) (x : FrameParam N) (y : Y) :
    TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) y) (Matrix (Fin 2) (Fin 2) ℂ)
    (0 : Fin 1) ((ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)
      (star (C.blendFrame c v i x y : Matrix (Fin 2) (Fin 2) ℂ))).comp
      (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => (C.blendFrame c v i x z : Matrix (Fin 2) (Fin 2) ℂ)) y))

/-- The blend of the forms and the normal form. -/
def blendForm (x : FrameParam N) (y : Y) :
    TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  innerCut T y • tubeNormalForm T x.1 x.2.1 y +
    ∑ i, ((1 - innerCut T y) * C.weight i y) • C.frameForm c v i x y

/-- The parameters at which no blend vanishes outside the tube of radius `1 / 2`. -/
def blendDomain : Set (FrameParam N) :=
  {x | ∀ i, ∀ y ∈ tsupport (C.weight i) ∩ outerRegion T, C.blendVector c v i x y ≠ 0}

/-- The open part of the set `i` outside the closed tube of radius `1 / 2`. -/
def blendPart (i : Fin C.size) : Set Y :=
  {y | C.weight i y ≠ 0} ∩ (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)))ᶜ

omit [IsManifold (𝓡 3) ∞ Y] in
theorem mem_blendPart {i : Fin C.size} {y : Y} :
    y ∈ C.blendPart i ↔ C.weight i y ≠ 0 ∧ ∀ s w, T 0 (s, w) = y → 1 / 2 < ‖w‖ := by
  refine and_congr Iff.rfl ⟨fun h s w he => not_le.1 fun hw =>
    h ⟨(s, w), ⟨trivial, mem_closedBall_zero_iff.2 hw⟩, he⟩, ?_⟩
  rintro h ⟨⟨s, w⟩, ⟨-, hw⟩, he⟩
  exact not_le.2 (h s w he) (mem_closedBall_zero_iff.1 hw)

omit [IsManifold (𝓡 3) ∞ Y] in
theorem isOpen_blendPart (i : Fin C.size) : IsOpen (C.blendPart i) :=
  (isOpen_ne_fun (C.contMDiff_weight i).continuous continuous_const).inter
    (T.isCompact_image_closedBall 0 _).isClosed.isOpen_compl

omit [IsManifold (𝓡 3) ∞ Y] in
theorem mem_tsupport_inter_of_mem_blendPart {i : Fin C.size} {y : Y} (hy : y ∈ C.blendPart i) :
    y ∈ tsupport (C.weight i) ∩ outerRegion T :=
  ⟨subset_tsupport _ (C.mem_blendPart.1 hy).1, fun s w he =>
    ((C.mem_blendPart.1 hy).2 s w he).le⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Outside the closed tube of radius `1 / 2` the parts cover. -/
theorem exists_mem_blendPart {y : Y} (hy : ∀ s w, T 0 (s, w) = y → 1 / 2 < ‖w‖) :
    ∃ i, y ∈ C.blendPart i := by
  by_contra h
  push Not at h
  have h1 := C.sum_weight y fun s w he => (hy s w he).le
  rw [Finset.sum_eq_zero fun i _ => by_contra fun hi => h i (C.mem_blendPart.2 ⟨hi, hy⟩)] at h1
  exact zero_ne_one h1

variable {C c v}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A point where a coefficient of the blend does not vanish nearby lies in its support and
outside the tube of radius `1 / 2`. -/
theorem eventually_coeff_eq_zero_or_mem (i : Fin C.size) (y : Y) :
    (∀ᶠ z in 𝓝 y, (1 - innerCut T z) * C.weight i z = 0) ∨
      y ∈ tsupport (C.weight i) ∩ outerRegion T := by
  by_cases hi : y ∈ tsupport (C.weight i)
  swap
  · refine Or.inl ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hi] with z hz
    simp [hz]
  by_cases hy : y ∈ T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) (3 / 5))
  · refine Or.inl ?_
    filter_upwards [(T.isOpenMap 0 _ (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds hy] with z hz
    obtain ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := hz
    rw [innerCut_apply_eq_one T (mem_ball_zero_iff.1 hw).le, sub_self, zero_mul]
  · refine Or.inr ⟨hi, fun s w he => not_lt.1 fun hw => hy ⟨(s, w), ⟨trivial, ?_⟩, he⟩⟩
    exact mem_ball_zero_iff.2 (lt_trans hw (by norm_num))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The frame of a parameter of the domain is smooth at the points of its part. -/
theorem contMDiffAt_blendFrame_of_mem {x : FrameParam N} (hx : x ∈ C.blendDomain c v)
    {i : Fin C.size} {y : Y} (hy : y ∈ tsupport (C.weight i) ∩ outerRegion T) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      (fun z => (C.blendFrame c v i x z : Matrix (Fin 2) (Fin 2) ℂ)) y :=
  C.contMDiffAt_blendFrame c v i (x := fun _ => x) (η := id) contMDiffAt_const contMDiffAt_id
    (C.tsupport_subset i hy.1) (hx i y hy)

omit [IsManifold (𝓡 3) ∞ Y] in
theorem frameForm_apply (i : Fin C.size) (x : FrameParam N) (y : Y)
    (u : Fin 1 → TangentSpace (𝓡 3) y) :
    C.frameForm c v i x y u = star (C.blendFrame c v i x y : Matrix (Fin 2) (Fin 2) ℂ) *
      NormedSpace.fromTangentSpace (C.blendFrame c v i x y : Matrix (Fin 2) (Fin 2) ℂ)
        (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
          (fun z => (C.blendFrame c v i x z : Matrix (Fin 2) (Fin 2) ℂ)) y (u 0)) :=
  rfl

omit [IsManifold (𝓡 3) ∞ Y] in
theorem blendForm_apply (x : FrameParam N) (y : Y) (u : Fin 1 → TangentSpace (𝓡 3) y) :
    C.blendForm c v x y u = innerCut T y • tubeNormalForm T x.1 x.2.1 y u +
      ∑ i, ((1 - innerCut T y) * C.weight i y) • C.frameForm c v i x y u := by
  simp [blendForm, ContinuousAlternatingMap.sum_apply]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The blended form has values in the Lie algebra. -/
theorem blendForm_mem {x : FrameParam N} (hx : x ∈ C.blendDomain c v) (y : Y)
    (u : Fin 1 → TangentSpace (𝓡 3) y) :
    C.blendForm c v x y u ∈ lieAlgebra (specialUnitaryGroup (Fin 2) ℂ) := by
  rw [← coe_span_lieAlgebra_specialUnitaryGroup, SetLike.mem_coe, blendForm_apply]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span
    (tubeNormalForm_mem T _ _ y u))) (Submodule.sum_mem _ fun i _ => ?_)
  rcases eventually_coeff_eq_zero_or_mem i y with h | h
  · rw [h.self_of_nhds, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [frameForm_apply]
    exact star_mul_mfderiv_mem_lieAlgebra (U := {y})
      (fun z hz => by rw [mem_singleton_iff.1 hz]; exact contMDiffAt_blendFrame_of_mem hx h)
      (mem_singleton y) (u 0)

variable (C c v) in
/-- The blended form read in a chart is smooth in the parameter and the coordinates together. -/
theorem contDiffOn_formInChart_blendForm (y₀ : Y) :
    ContDiffOn ℝ ∞ (fun p : FrameParam N × EuclideanSpace ℝ (Fin 3) =>
        Manifold.formInChartB (𝓡 3) y₀ (C.blendForm c v p.1) p.2)
      (C.blendDomain c v ×ˢ (extChartAt (𝓡 3) y₀).target) := by
  rintro ⟨x, z⟩ ⟨hx, hz⟩
  refine ContDiffAt.contDiffWithinAt ?_
  set φ := extChartAt (𝓡 3) y₀
  let read (η : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :=
    Manifold.formInChartB (𝓡 3) y₀ η
  have hsplit : (fun p : FrameParam N × EuclideanSpace ℝ (Fin 3) =>
      Manifold.formInChartB (𝓡 3) y₀ (C.blendForm c v p.1) p.2) = fun p =>
        innerCut T (φ.symm p.2) • (p.1.1 • read (tubeNormalForm T 1 0) p.2 +
          p.1.2.1 • read (tubeNormalForm T 0 1) p.2) +
        ∑ i, ((1 - innerCut T (φ.symm p.2)) * C.weight i (φ.symm p.2)) •
          read (C.frameForm c v i p.1) p.2 := by
    funext p
    refine ContinuousAlternatingMap.ext fun u => ?_
    simp only [read, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, Manifold.formInChart_apply, φ]
    refine (blendForm_apply _ _ _).trans ?_
    congr 1
    exact congrArg _ (tubeNormalForm_apply_eq_add T _ _ _ _)
  rw [hsplit]
  have hsymm : ContMDiffAt 𝓘(ℝ, FrameParam N × EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞
      (fun p : FrameParam N × EuclideanSpace ℝ (Fin 3) => φ.symm p.2) (x, z) :=
    ((contMDiffOn_extChartAt_symm y₀).contMDiffAt
      ((isOpen_extChartAt_target y₀).mem_nhds hz)).comp (x, z) contDiffAt_snd.contMDiffAt
  have hcut : ContDiffAt ℝ ∞
      (fun p : FrameParam N × EuclideanSpace ℝ (Fin 3) => innerCut T (φ.symm p.2)) (x, z) :=
    contMDiffAt_iff_contDiffAt.1 ((contMDiff_innerCut T).contMDiffAt.comp (x, z) hsymm)
  have hread : ∀ a b : ℝ, ContDiffAt ℝ ∞ (fun p : FrameParam N × EuclideanSpace ℝ (Fin 3) =>
      read (tubeNormalForm T a b) p.2) (x, z) := by
    intro a b
    exact ((isSmoothForm_tubeNormalForm T a b y₀).contDiffAt
      ((isOpen_extChartAt_target y₀).mem_nhds hz)).comp (x, z)
      contDiffAt_snd
  refine ((hcut.smul (((contDiff_fst.comp contDiff_fst).contDiffAt.smul (hread 1 0)).add
    (((contDiff_fst.comp contDiff_snd).comp contDiff_fst).contDiffAt.smul (hread 0 1))))).add
      (ContDiffAt.sum fun i _ => ?_)
  have hy : φ.symm z = φ.symm z := rfl
  rcases eventually_coeff_eq_zero_or_mem i (φ.symm z) with h | h
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [hsymm.continuousAt.eventually h] with p hp
    rw [hp, zero_smul]
  have hw : ContDiffAt ℝ ∞ (fun p : FrameParam N × EuclideanSpace ℝ (Fin 3) =>
      C.weight i (φ.symm p.2)) (x, z) :=
    contMDiffAt_iff_contDiffAt.1 ((C.contMDiff_weight i).contMDiffAt.comp (x, z) hsymm)
  refine ((contDiffAt_const.sub hcut).mul hw).smul ?_
  -- the frame in the chart
  let γ : FrameParam N × EuclideanSpace ℝ (Fin 3) → Matrix (Fin 2) (Fin 2) ℂ := fun p =>
    (C.blendFrame c v i p.1 (φ.symm p.2) : Matrix (Fin 2) (Fin 2) ℂ)
  have hset := C.tsupport_subset i h.1
  have hne : C.blendVector c v i x (φ.symm z) ≠ 0 := hx i _ h
  have hγ : ContDiffAt ℝ ∞ γ (x, z) := contMDiffAt_iff_contDiffAt.1
    (C.contMDiffAt_blendFrame c v i contDiffAt_fst.contMDiffAt hsymm hset hne)
  have hG := contDiffAt_star_mul_fderiv hγ
  refine hG.congr_of_eventuallyEq ?_
  have hvne : ∀ᶠ p : FrameParam N × EuclideanSpace ℝ (Fin 3) in 𝓝 (x, z),
      C.blendVector c v i p.1 (φ.symm p.2) ≠ 0 :=
    (C.contMDiffAt_blendVector c i (v := fun _ => v) contMDiffAt_const
      contDiffAt_fst.contMDiffAt hsymm hset).continuousAt.eventually_ne hne
  filter_upwards [hvne, hsymm.continuousAt.preimage_mem_nhds ((C.isOpen_set i).mem_nhds hset),
    continuous_snd.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_target y₀).mem_nhds hz)]
    with p hp hps hpt
  have hsm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun y => (C.blendFrame c v i p.1 y : Matrix (Fin 2) (Fin 2) ℂ)) (φ.symm p.2) :=
    (C.contMDiffAt_blendFrame c v i (x := fun _ => p.1) (η := id) contMDiffAt_const
      contMDiffAt_id hps hp).mdifferentiableAt (by simp)
  refine ContinuousAlternatingMap.ext fun u => ?_
  refine (Manifold.formInChart_apply _ _ _ _).trans ((frameForm_apply i p.1 _ _).trans ?_)
  exact congrArg (star (γ p) * ·)
    ((fderiv_comp_extChartAt_symm (I := 𝓡 3) y₀ hpt hsm).2 (u 0)).symm

theorem isSmoothForm_blendForm {x : FrameParam N} (hx : x ∈ C.blendDomain c v) :
    Manifold.IsSmoothForm (𝓡 3) (C.blendForm c v x) := by
  intro y₀
  exact ContDiffOn.comp
    (g := fun p : FrameParam N × EuclideanSpace ℝ (Fin 3) =>
      Manifold.formInChartB (𝓡 3) y₀ (C.blendForm c v p.1) p.2)
    (f := fun z : EuclideanSpace ℝ (Fin 3) => (x, z))
    (C.contDiffOn_formInChart_blendForm c v y₀)
    (contDiffOn_const.prodMk contDiffOn_id) fun _ hz => ⟨hx, hz⟩

variable (C c v)

open Classical in
/-- The connection of the blended frames; trivial outside the domain. -/
def blendConnection (x : FrameParam N) :
    Connection (𝓡 3) Y (specialUnitaryGroup (Fin 2) ℂ) :=
  if hx : x ∈ C.blendDomain c v then
    ⟨C.blendForm c v x, isSmoothForm_blendForm hx, blendForm_mem hx⟩
  else Connection.trivial _ _ _

theorem blendConnection_eq {x : FrameParam N} (hx : x ∈ C.blendDomain c v) :
    (C.blendConnection c v x).toFun = C.blendForm c v x := by
  rw [blendConnection, dif_pos hx]

/-- The connection is smooth in the parameter. -/
theorem contDiffOn_formInChart_blendConnection (y₀ : Y) :
    ContDiffOn ℝ ∞ (fun p : FrameParam N × EuclideanSpace ℝ (Fin 3) =>
        Manifold.formInChartB (𝓡 3) y₀ (C.blendConnection c v p.1).toFun p.2)
      (C.blendDomain c v ×ˢ (extChartAt (𝓡 3) y₀).target) :=
  (C.contDiffOn_formInChart_blendForm c v y₀).congr fun _ hp => by
    rw [C.blendConnection_eq c v hp.1]

/-- On the tube of radius `3 / 5` the connection is the normal form. -/
theorem blendConnection_apply_of_norm_le {x : FrameParam N} (hx : x ∈ C.blendDomain c v)
    {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 3 / 5) :
    C.blendConnection c v x (T 0 (s, w)) = tubeNormalForm T x.1 x.2.1 (T 0 (s, w)) := by
  refine ContinuousAlternatingMap.ext fun u => ?_
  show (C.blendConnection c v x).toFun (T 0 (s, w)) u = _
  rw [C.blendConnection_eq c v hx, blendForm_apply, innerCut_apply_eq_one T hw]
  simp

variable {C c v} {h0 : torusPoint T (0, 0) = x₀}
  {σ : FundamentalGroup T.exterior x₀ →* specialUnitaryGroup (Fin 2) ℂ} {x : FrameParam N}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Near a point of two parts the frames differ by a constant. -/
theorem eventually_blendFrame_mul (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hd : x ∈ C.blendDomain c v) {i k : Fin C.size} (y : K.complement)
    (hi : (y : Y) ∈ C.blendPart i) (hk : (y : Y) ∈ C.blendPart k) :
    ∀ᶠ z in 𝓝 (y : Y), C.blendFrame c v k x z = σ (C.loop k i y) * C.blendFrame c v i x z := by
  have h := C.eventually_loop_eq k i (y := y)
    (C.tsupport_subset k (C.mem_tsupport_inter_of_mem_blendPart hk).1)
    (C.tsupport_subset i (C.mem_tsupport_inter_of_mem_blendPart hi).1)
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  filter_upwards [h, (C.isOpen_blendPart i).mem_nhds hi, (C.isOpen_blendPart k).mem_nhds hk,
    K.complement.isOpen.mem_nhds y.2] with z hz hzi hzk hzK
  rw [← hz ⟨z, hzK⟩ rfl]
  exact C.blendFrame_mul hc hx ⟨z, hzK⟩ (C.mem_tsupport_inter_of_mem_blendPart hzi).1
    (C.mem_tsupport_inter_of_mem_blendPart hzk).1
    (hd i z (C.mem_tsupport_inter_of_mem_blendPart hzi))

omit [IsManifold (𝓡 3) ∞ Y] in
/-- At a representation the forms of two frames agree where both are defined. -/
theorem frameForm_eq_frameForm (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hd : x ∈ C.blendDomain c v) {i k : Fin C.size} {y : Y} (hi : y ∈ C.blendPart i)
    (hk : y ∈ C.blendPart k) (u : Fin 1 → TangentSpace (𝓡 3) y) :
    C.frameForm c v k x y u = C.frameForm c v i x y u := by
  have hyK : y ∈ K.complement :=
    C.subset_complement i (C.tsupport_subset i (C.mem_tsupport_inter_of_mem_blendPart hi).1)
  set g : specialUnitaryGroup (Fin 2) ℂ := σ (C.loop k i ⟨y, hyK⟩)
  have hev := eventually_blendFrame_mul (v := v) hc hx hd ⟨y, hyK⟩ hi hk
  have hev' : (fun z => (C.blendFrame c v k x z : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 y]
      (fun _ => (g : Matrix (Fin 2) (Fin 2) ℂ)) *
        fun z => (C.blendFrame c v i x z : Matrix (Fin 2) (Fin 2) ℂ) :=
    hev.mono fun z hz => (congrArg Subtype.val hz).trans rfl
  have hfd := (contMDiffAt_blendFrame_of_mem hd
    (C.mem_tsupport_inter_of_mem_blendPart hi)).mdifferentiableAt (by simp)
  have hD := ((hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (g : Matrix (Fin 2) (Fin 2) ℂ) y).mul' hfd.hasMFDerivAt).mfderiv
  rw [← hev'.mfderiv_eq] at hD
  rw [frameForm_apply, frameForm_apply]
  refine (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ =>
    star (C.blendFrame c v k x y : Matrix (Fin 2) (Fin 2) ℂ) * L (u 0)) hD).trans ?_
  rw [hev'.eq_of_nhds]
  change star ((g : Matrix (Fin 2) (Fin 2) ℂ) * (C.blendFrame c v i x y : Matrix _ _ ℂ)) *
    ((g : Matrix (Fin 2) (Fin 2) ℂ) * NormedSpace.fromTangentSpace _
      (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun z => (C.blendFrame c v i x z : Matrix (Fin 2) (Fin 2) ℂ)) y (u 0)) +
      0 * (C.blendFrame c v i x y : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [zero_mul, add_zero, star_mul]
  have key : ∀ b a : Matrix (Fin 2) (Fin 2) ℂ,
      star b * star (g : Matrix (Fin 2) (Fin 2) ℂ) * ((g : Matrix (Fin 2) (Fin 2) ℂ) * a) =
        star b * a := fun b a => by
    rw [mul_assoc, ← mul_assoc (star (g : Matrix (Fin 2) (Fin 2) ℂ)),
      Matrix.mem_unitaryGroup_iff'.mp g.2.1, one_mul]
  exact key _ _

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Near the tube the frame of a part is diagonal. -/
theorem eventually_blendFrame_eq_angleFrame (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hv : ∀ j, C.inner j → v j = ![1, 0]) {i : Fin C.size} {y : Y} (hi : y ∈ C.blendPart i)
    (hy : y ∈ T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) (4 / 5))) :
    C.inner i ∧ ∀ᶠ z in 𝓝 y, C.blendFrame c v i x z = C.angleFrame i x z := by
  have hout : ∀ z ∈ T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) (4 / 5)), ∀ j, C.inner j = false →
      C.weight j z = 0 := by
    rintro _ ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩ j hj
    exact C.weight_eq_zero j hj s w (mem_ball_zero_iff.1 hw).le
  have hin : C.inner i = true := by
    by_contra h
    exact (C.mem_blendPart.1 hi).1 (hout y hy i (Bool.eq_false_iff.2 h))
  refine ⟨hin, ?_⟩
  filter_upwards [(C.isOpen_blendPart i).mem_nhds hi,
    (T.isOpenMap 0 _ (isOpen_univ.prod Metric.isOpen_ball)).mem_nhds hy] with z hzi hzy
  exact C.blendFrame_eq_angleFrame hc hx hv hin (C.mem_tsupport_inter_of_mem_blendPart hzi).1
    (hout z hzy) (C.mem_tsupport_inter_of_mem_blendPart hzi).2

/-- Near the tube the form of a frame is the normal form. -/
theorem frameForm_eq_tubeNormalForm (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hv : ∀ j, C.inner j → v j = ![1, 0]) {i : Fin C.size} {y : Y} (hi : y ∈ C.blendPart i)
    (hy : y ∈ T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) (4 / 5)))
    (u : Fin 1 → TangentSpace (𝓡 3) y) :
    C.frameForm c v i x y u = tubeNormalForm T x.1 x.2.1 y u := by
  obtain ⟨hin, hev⟩ := eventually_blendFrame_eq_angleFrame hc hx hv hi hy
  have hset := C.tsupport_subset i (C.mem_tsupport_inter_of_mem_blendPart hi).1
  have hls := (C.contMDiffAt_lift i hin y hset).mdifferentiableAt (by simp)
  obtain ⟨⟨s, w⟩, ⟨-, hw⟩, he⟩ := hy
  have hw1 := (C.mem_blendPart.1 hi).2 s w he
  have hw2 := mem_ball_zero_iff.1 hw
  set t₀ := -(x.1 * (C.lift i y).1 + x.2.1 * (C.lift i y).2)
  have hh : HasFDerivAt (fun r : ℝ × ℝ =>
      (torusAngle (-(x.1 * r.1 + x.2.1 * r.2)) : Matrix (Fin 2) (Fin 2) ℂ))
      ((x.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + x.2.1 • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        ((torusAngle t₀ : Matrix (Fin 2) (Fin 2) ℂ) * turnGenerator)) (C.lift i y) :=
    (HasFDerivAt.comp (f := fun r : ℝ × ℝ => -(x.1 * r.1 + x.2.1 * r.2)) (C.lift i y)
      (hasDerivAt_coe_torusAngle t₀).hasFDerivAt
      ((((hasFDerivAt_fst (𝕜 := ℝ) (p := C.lift i y)).const_mul x.1).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := C.lift i y)).const_mul x.2.1)).neg)).congr_fderiv
      (by ext <;> simp)
  have hev' : (fun z => (C.blendFrame c v i x z : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 y]
      (fun r : ℝ × ℝ => (torusAngle (-(x.1 * r.1 + x.2.1 * r.2)) : Matrix (Fin 2) (Fin 2) ℂ)) ∘
        C.lift i := hev.mono fun z hz => by
    simp only [Function.comp_apply, hz, angleFrame, if_pos hin]
  have hD := ((hh.hasMFDerivAt.comp y hls.hasMFDerivAt).congr_of_eventuallyEq hev').mfderiv
  have hval : (C.blendFrame c v i x y : Matrix (Fin 2) (Fin 2) ℂ) = torusAngle t₀ :=
    hev'.eq_of_nhds
  rw [frameForm_apply, tubeNormalForm_apply]
  refine (congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ =>
    star (C.blendFrame c v i x y : Matrix (Fin 2) (Fin 2) ℂ) * L (u 0)) hD).trans ?_
  have hu : u = ![u 0] := funext fun j => by fin_cases j; rfl
  conv_rhs => rw [hu]
  rw [turnForm_apply_eq T (C.isOpen_set i) (C.apply_lift i hin) hset hls
      ⟨s, w, he, hw1.le, hw2⟩ (u 0),
    parallelForm_apply_eq T (C.isOpen_set i) (C.apply_lift i hin) hset hls ⟨s, w, he, hw2⟩ (u 0),
    hval]
  let d : ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (C.lift i) y (u 0)
  change star (torusAngle t₀ : Matrix (Fin 2) (Fin 2) ℂ) *
    ((x.1 * d.1 + x.2.1 * d.2) • ((torusAngle t₀ : Matrix (Fin 2) (Fin 2) ℂ) * turnGenerator)) =
      (x.1 * d.1 + x.2.1 * d.2) • turnGenerator
  rw [mul_smul_comm, ← mul_assoc, Matrix.mem_unitaryGroup_iff'.mp (torusAngle t₀).2.1, one_mul]

/-- On the part of a set the connection is the form of its frame. -/
theorem blendConnection_eq_frameForm (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hv : ∀ j, C.inner j → v j = ![1, 0]) (hd : x ∈ C.blendDomain c v) {i : Fin C.size} {y : Y}
    (hi : y ∈ C.blendPart i) (u : Fin 1 → TangentSpace (𝓡 3) y) :
    C.blendConnection c v x y u = C.frameForm c v i x y u := by
  show (C.blendConnection c v x).toFun y u = _
  rw [C.blendConnection_eq c v hd, blendForm_apply]
  have hB : innerCut T y • tubeNormalForm T x.1 x.2.1 y u =
      innerCut T y • C.frameForm c v i x y u := by
    by_cases hy : y ∈ T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) (4 / 5))
    · rw [frameForm_eq_tubeNormalForm hc hx hv hi hy u]
    · rw [innerCut_eq_zero T fun s w he => le_trans (by norm_num) (not_lt.1 fun hw =>
        hy ⟨(s, w), ⟨trivial, mem_ball_zero_iff.2 hw⟩, he⟩)]
      simp
  have hF : ∀ k, ((1 - innerCut T y) * C.weight k y) • C.frameForm c v k x y u =
      ((1 - innerCut T y) * C.weight k y) • C.frameForm c v i x y u := fun k => by
    by_cases hk : C.weight k y = 0
    · simp [hk]
    · rw [frameForm_eq_frameForm hc hx hd hi
        (C.mem_blendPart.2 ⟨hk, (C.mem_blendPart.1 hi).2⟩) u]
  rw [hB, Finset.sum_congr rfl fun k _ => hF k, ← Finset.sum_smul, ← Finset.mul_sum,
    C.sum_weight y (C.mem_tsupport_inter_of_mem_blendPart hi).2, mul_one, ← add_smul,
    add_sub_cancel, one_smul]

/-- **The frames are primitives** of the connection outside the tube of radius `1 / 2`. -/
theorem isPrimitiveOn_blendFrame (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hv : ∀ j, C.inner j → v j = ![1, 0]) (hd : x ∈ C.blendDomain c v) (i : Fin C.size) :
    IsPrimitiveOn (C.blendConnection c v x) (C.blendPart i) (C.blendFrame c v i x) := by
  refine ⟨fun y hy => contMDiffAt_blendFrame_of_mem hd
    (C.mem_tsupport_inter_of_mem_blendPart hy), fun y hy u => ?_⟩
  rw [blendConnection_eq_frameForm hc hx hv hd hy, frameForm_apply, ← mul_assoc,
    Matrix.mem_unitaryGroup_iff.mp (C.blendFrame c v i x y).2.1, one_mul]
  rfl

/-- **The normal form.**  On the tube of radius `4 / 5` the connection is the normal form. -/
theorem blendConnection_eq_tubeNormalForm (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hv : ∀ j, C.inner j → v j = ![1, 0]) (hd : x ∈ C.blendDomain c v) {s : ℝ} {w : ℂ}
    (hw : ‖w‖ < 4 / 5) :
    C.blendConnection c v x (T 0 (s, w)) = tubeNormalForm T x.1 x.2.1 (T 0 (s, w)) := by
  by_cases hw' : ‖w‖ ≤ 3 / 5
  · exact C.blendConnection_apply_of_norm_le c v hd hw'
  have hy : ∀ s' w', T 0 (s', w') = T 0 (s, w) → 1 / 2 < ‖w'‖ := fun s' w' he => by
    obtain ⟨-, rfl, -⟩ := T.injective he
    linarith [not_le.1 hw']
  obtain ⟨i, hi⟩ := C.exists_mem_blendPart hy
  refine ContinuousAlternatingMap.ext fun u => ?_
  rw [blendConnection_eq_frameForm hc hx hv hd hi,
    frameForm_eq_tubeNormalForm hc hx hv hi ⟨(s, w), ⟨trivial, mem_ball_zero_iff.2 hw⟩, rfl⟩]

/-- The connection is flat outside the closed tube of radius `1 / 2`. -/
theorem curvature_blendConnection_eq_zero (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    (hv : ∀ j, C.inner j → v j = ![1, 0]) (hd : x ∈ C.blendDomain c v) {y : Y}
    (hy : ∀ s w, T 0 (s, w) = y → 1 / 2 < ‖w‖) :
    (C.blendConnection c v x).curvature y = 0 := by
  obtain ⟨i, hi⟩ := C.exists_mem_blendPart hy
  exact (isPrimitiveOn_blendFrame hc hx hv hd i).curvature_eq_zero (C.isOpen_blendPart i) hi

/-- **Two choices of the vectors** give gauge equivalent connections. -/
theorem gaugeEquivalent_blendConnection (hc : C.CoversLoops c) (hx : IsParamOf h0 c σ x)
    {v' : Fin C.size → Fin 2 → ℂ} (hv : ∀ j, C.inner j → v j = ![1, 0])
    (hv' : ∀ j, C.inner j → v' j = ![1, 0]) (hd : x ∈ C.blendDomain c v)
    (hd' : x ∈ C.blendDomain c v') :
    GaugeEquivalent (C.blendConnection c v x) (C.blendConnection c v' x) := by
  classical
  set O : Set Y := T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) (4 / 5))
  have hO : IsOpen O := T.isOpenMap 0 _ (isOpen_univ.prod Metric.isOpen_ball)
  have hcov : ∀ y, y ∉ O → ∃ i, y ∈ C.blendPart i := fun y hy =>
    C.exists_mem_blendPart fun s w he => lt_of_lt_of_le (by norm_num) (not_lt.1 fun hw =>
      hy ⟨(s, w), ⟨trivial, mem_ball_zero_iff.2 hw⟩, he⟩)
  let q : Fin C.size → Y → specialUnitaryGroup (Fin 2) ℂ := fun i y =>
    (C.blendFrame c v i x y)⁻¹ * C.blendFrame c v' i x y
  let g : Y → specialUnitaryGroup (Fin 2) ℂ := fun y =>
    if hy : y ∈ O then 1 else q (hcov y hy).choose y
  -- on every part the transformation is the quotient of its two frames
  have hg : ∀ i, ∀ y ∈ C.blendPart i, g y = q i y := by
    intro i y hi
    simp only [g]
    split_ifs with hy
    · simp only [q]
      rw [(eventually_blendFrame_eq_angleFrame hc hx hv hi hy).2.self_of_nhds,
        (eventually_blendFrame_eq_angleFrame hc hx hv' hi hy).2.self_of_nhds, inv_mul_cancel]
    · set k := (hcov y hy).choose
      have hk : y ∈ C.blendPart k := (hcov y hy).choose_spec
      have hyK : y ∈ K.complement :=
        C.subset_complement i (C.tsupport_subset i (C.mem_tsupport_inter_of_mem_blendPart hi).1)
      simp only [q]
      rw [(eventually_blendFrame_mul (v := v) hc hx hd ⟨y, hyK⟩ hi hk).self_of_nhds,
        (eventually_blendFrame_mul (v := v') hc hx hd' ⟨y, hyK⟩ hi hk).self_of_nhds]
      group
  have hgO : ∀ y ∈ O, g y = 1 := fun y hy => dif_pos hy
  have hgc : ∀ i, ∀ y ∈ C.blendPart i, ∀ᶠ z in 𝓝 y, g z = q i z := fun i y hi =>
    eventually_of_mem ((C.isOpen_blendPart i).mem_nhds hi) (hg i)
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞
      fun y => (g y : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro y
    by_cases hy : y ∈ O
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin 2) (Fin 2) ℂ))).congr_of_eventuallyEq ?_
      exact eventually_of_mem (hO.mem_nhds hy) fun z hz => congrArg Subtype.val (hgO z hz)
    · obtain ⟨i, hi⟩ := hcov y hy
      have h1 := contMDiffAt_blendFrame_of_mem hd (C.mem_tsupport_inter_of_mem_blendPart hi)
      have h2 := contMDiffAt_blendFrame_of_mem hd' (C.mem_tsupport_inter_of_mem_blendPart hi)
      refine (contDiff_mul (𝕜 := ℝ) (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp_contMDiffAt
        (((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff
          |>.comp_contMDiffAt h1).prodMk_space h2) |>.congr_of_eventuallyEq ?_
      exact (hgc i y hi).mono fun z hz => (congrArg Subtype.val hz).trans rfl
  let G : GaugeTransformation (𝓡 3) Y (specialUnitaryGroup (Fin 2) ℂ) :=
    { toFun := fun y => (g y : Matrix (Fin 2) (Fin 2) ℂ)
      smooth' := hsm
      mem' := fun y => (g y).2
      isUnit' := fun y => ⟨⟨(g y : Matrix (Fin 2) (Fin 2) ℂ), star (g y : Matrix (Fin 2) (Fin 2) ℂ),
        Matrix.mem_unitaryGroup_iff.mp (g y).2.1, Matrix.mem_unitaryGroup_iff'.mp (g y).2.1⟩, rfl⟩
      inverse_mem' := fun y => by
        rw [show (g y : Matrix (Fin 2) (Fin 2) ℂ) =
          ((⟨(g y : Matrix (Fin 2) (Fin 2) ℂ), star (g y : Matrix (Fin 2) (Fin 2) ℂ),
            Matrix.mem_unitaryGroup_iff.mp (g y).2.1,
            Matrix.mem_unitaryGroup_iff'.mp (g y).2.1⟩ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
              Matrix (Fin 2) (Fin 2) ℂ) from rfl, Ring.inverse_unit]
        exact (g y)⁻¹.2 }
  refine ⟨G, (GaugeTransformation.carries_iff G _ _ G.isUnit').2 fun y u => ?_⟩
  by_cases hy : y ∈ O
  · obtain ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := hy
    have hev : (fun z => (g z : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 (T 0 (s, w))] fun _ => 1 :=
      eventually_of_mem (hO.mem_nhds ⟨(s, w), ⟨trivial, hw⟩, rfl⟩) fun z hz =>
        congrArg Subtype.val (hgO z hz)
    show NormedSpace.fromTangentSpace _ (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
      (fun z => (g z : Matrix (Fin 2) (Fin 2) ℂ)) _ u) = _ * _ - _ * _
    rw [hev.mfderiv_eq, mfderiv_const,
      blendConnection_eq_tubeNormalForm hc hx hv hd (mem_ball_zero_iff.1 hw),
      blendConnection_eq_tubeNormalForm hc hx hv' hd' (mem_ball_zero_iff.1 hw)]
    show (0 : Matrix (Fin 2) (Fin 2) ℂ) =
      (g (T 0 (s, w)) : Matrix (Fin 2) (Fin 2) ℂ) * _ -
        _ * (g (T 0 (s, w)) : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hgO _ ⟨(s, w), ⟨trivial, hw⟩, rfl⟩, Submonoid.coe_one, one_mul, mul_one, sub_self]
  · obtain ⟨i, hi⟩ := hcov y hy
    set F := fun z => (C.blendFrame c v i x z : Matrix (Fin 2) (Fin 2) ℂ)
    set gm := fun z => (g z : Matrix (Fin 2) (Fin 2) ℂ)
    have hev : (fun z => (C.blendFrame c v' i x z : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 y] F * gm :=
      (hgc i y hi).mono fun z hz => by
        show _ = F z * gm z
        simp only [F, gm, hz, q, ← Submonoid.coe_mul, mul_inv_cancel_left]
    have hp := isPrimitiveOn_blendFrame hc hx hv hd i
    have hp' := isPrimitiveOn_blendFrame hc hx hv' hd' i
    have hD := ((hp.hasMFDerivAt hi).mul'
      ((hsm y).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [← hev.mfderiv_eq] at hD
    have h1 := congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L u) hD
    let dg : Matrix (Fin 2) (Fin 2) ℂ := mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) gm y u
    have h2 : NormedSpace.fromTangentSpace _
        (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
          (fun z => (C.blendFrame c v' i x z : Matrix (Fin 2) (Fin 2) ℂ)) y u) =
        F y * dg + NormedSpace.fromTangentSpace _
          (mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) F y u) * gm y := h1
    rw [hp'.deriv_eq y hi u, hp.deriv_eq y hi u, hev.eq_of_nhds] at h2
    show dg = gm y * _ - _ * gm y
    have h3 : star (F y) * F y = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (C.blendFrame c v i x y).2.1
    have h4 := congrArg (fun X => star (F y) * X) h2
    have h3' : star (F y) * (C.blendFrame c v i x y : Matrix (Fin 2) (Fin 2) ℂ) = 1 := h3
    simp only [Pi.mul_apply, mul_add, ← mul_assoc, h3, h3', one_mul] at h4
    rw [h4, add_sub_cancel_right]

end FrameCover

end

end Gauge
