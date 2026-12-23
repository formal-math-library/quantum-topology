/-
The limit forms as forms on the manifold, and convergence under isomorphisms of bundles.
-/
import Canon.Gauge.MatrixBundle.Isomorphism
import Canon.Lemmas.Gauge.Patching.GlobalLimit
import Canon.Lemmas.Gauge.Patching.PuncturedBundle

/-!
# Limit forms and convergence under isomorphisms

The limit of the forms of local gauges, given in one chart on each member of a cover, is a
one-form on that member; the forms of two members obey the rule of change of a connection when
the cocycle intertwines them.  If isomorphisms of a bundle with the original one are given by the
inverses of the local gauges, the pull-backs of the connections are the gauged forms, so their
convergence is smooth convergence under the isomorphisms.

## Main definitions

* `Gauge.MatrixBundle.limitForm`: the form of a limit given in the chart at a point.

## Main results

* `Gauge.MatrixBundle.contDiffOn_limitForm`, `Gauge.MatrixBundle.limitForm_mem`: smoothness and
  values.
* `Gauge.MatrixBundle.limitForm_compatible`: the rule of change.
* `Gauge.MatrixBundle.ofSubsingleton_symm_formInChartB_pullbackForm`,
  `Gauge.MatrixBundle.convergesSmoothly_of_near`: convergence under isomorphisms.
-/

open Set Filter
open scoped Manifold ContDiff Topology Ring

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle

open SmoothConvergence GaugePatching Gauge.MatrixBundle.Connection

universe w w'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸}

variable (I) in
/-- The one-form that has the values `α` in the chart at `c`, meant on the domain of the chart. -/
def limitForm (c : M) (α : E → E →L[ℝ] 𝔸) : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] 𝔸 :=
  GaugePatching.chartForm (I := I) (extChartAt I c)
    fun z => ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1) (α z)

omit [IsManifold I ∞ M] in
/-- The value of a limit form. -/
theorem limitForm_apply (c : M) (α : E → E →L[ℝ] 𝔸) (y : M) (v : TangentSpace I y) :
    limitForm I c α y ![v] = α (extChartAt I c y) (mfderiv I 𝓘(ℝ, E) (extChartAt I c) y v) :=
  rfl

omit [IsManifold I ∞ M] in
/-- A limit form has its values where the given form has them. -/
theorem limitForm_mem {c : M} {α : E → E →L[ℝ] 𝔸} {S : Set 𝔸} {y : M}
    (h : ∀ v, α (extChartAt I c y) v ∈ S) (v : Fin 1 → TangentSpace I y) :
    limitForm I c α y v ∈ S :=
  GaugePatching.chartForm_mem (fun w => h (w 0)) v

/-- A limit form is smooth where the given form is. -/
theorem contDiffOn_limitForm [I.Boundaryless] {c : M} {α : E → E →L[ℝ] 𝔸} {W : Set M}
    (hW : IsOpen W) (hWc : W ⊆ (extChartAt I c).source)
    (hα : ∀ y ∈ W, ∃ V, IsOpen V ∧ extChartAt I c y ∈ V ∧ ContDiffOn ℝ ∞ α V) (x₀ : M) :
    ContDiffOn ℝ ∞ (Manifold.formInChartB I x₀ (limitForm I c α))
      ((extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' W) := by
  have hO : IsOpen ((extChartAt I c).target ∩ (extChartAt I c).symm ⁻¹' W) :=
    (continuousOn_extChartAt_symm c).isOpen_inter_preimage (isOpen_extChartAt_target c) hW
  refine GaugePatching.contDiffOn_formInChartB_chartForm hW hO
    ((contMDiffOn_extChartAt (x := c)).mono (by rwa [← extChartAt_source I]))
    (fun y hy => ⟨(extChartAt I c).map_source (hWc hy), by
      rw [mem_preimage, (extChartAt I c).left_inv (hWc hy)]; exact hy⟩) (fun z hz => ?_) x₀
  obtain ⟨V, hV, hzV, hαV⟩ := hα _ hz.2
  rw [(extChartAt I c).right_inv hz.1] at hzV
  exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸)
    (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (hαV.contDiffAt (hV.mem_nhds hzV))).contDiffWithinAt

variable [I.Boundaryless]

/-- A differential is the derivative of the coordinate expression on the differential of the
chart. -/
theorem mfderiv_eq_fderiv_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    {c y : M} (hy : y ∈ (extChartAt I c).source) (hf : MDifferentiableAt I 𝓘(ℝ, F) f y)
    (v : TangentSpace I y) :
    NormedSpace.fromTangentSpace (f y) (mfderiv I 𝓘(ℝ, F) f y v) =
      fderiv ℝ (f ∘ (extChartAt I c).symm) (extChartAt I c y)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I c) y v) := by
  have hys : y ∈ (chartAt H c).source := by rwa [← extChartAt_source I]
  have hz : extChartAt I c y ∈ (extChartAt I c).target := (extChartAt I c).map_source hy
  have hl : (extChartAt I c).symm (extChartAt I c y) = y := (extChartAt I c).left_inv hy
  have h := fderiv_comp_extChartAt_symm (f := f) hz (by rw [hl]; exact hf)
    (mfderiv I 𝓘(ℝ, E) (extChartAt I c) y v)
  rw [h]
  generalize (extChartAt I c).symm (extChartAt I c y) = y' at hl ⊢
  subst hl
  refine congrArg (NormedSpace.fromTangentSpace (f y')) (congrArg (mfderiv I 𝓘(ℝ, F) f y') ?_)
  rw [Manifold.mfderiv_extChartAt_eq_tangentCoordChange hys]
  exact (((tangentCoordChange_comp ⟨⟨mem_extChartAt_source y', hy⟩, mem_extChartAt_source y'⟩).trans
    (tangentCoordChange_self (mem_extChartAt_source y')))).symm

/-- **The rule of change.**  Limit forms intertwined by a cocycle obey the rule of change of the
local forms of a connection. -/
theorem limitForm_compatible {ca cb : M} {αa αb : E → E →L[ℝ] 𝔸} {gab gba : M → 𝔸} {y : M}
    (ha : y ∈ (extChartAt I ca).source) (hb : y ∈ (extChartAt I cb).source)
    (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) gab y) (hinv : gba y * gab y = 1)
    (heq : fderiv ℝ (gab ∘ (extChartAt I ca).symm) (extChartAt I ca y) =
      transitionRhs (gab y, αa (extChartAt I ca y), (αb (extChartAt I cb y)).comp
        (fderiv ℝ (extChartAt I cb ∘ (extChartAt I ca).symm) (extChartAt I ca y))))
    (v : TangentSpace I y) :
    limitForm I cb αb y ![v] = gba y * limitForm I ca αa y ![v] * gab y +
      gba y * NormedSpace.fromTangentSpace (gab y) (mfderiv I 𝓘(ℝ, 𝔸) gab y v) := by
  have hbs : y ∈ (chartAt H cb).source := by rwa [← extChartAt_source I]
  have hd := mfderiv_eq_fderiv_chart (f := extChartAt I cb) ha
    ((contMDiffAt_extChartAt' (n := ∞) hbs).mdifferentiableAt (by simp)) v
  rw [limitForm_apply, limitForm_apply, mfderiv_eq_fderiv_chart ha hg, heq]
  have key : ∀ wa wb : E,
      fderiv ℝ (extChartAt I cb ∘ (extChartAt I ca).symm) (extChartAt I ca y) wa = wb →
        αb (extChartAt I cb y) wb = gba y * αa (extChartAt I ca y) wa * gab y +
          gba y * transitionRhs (gab y, αa (extChartAt I ca y), (αb (extChartAt I cb y)).comp
            (fderiv ℝ (extChartAt I cb ∘ (extChartAt I ca).symm) (extChartAt I ca y))) wa := by
    intro wa wb hw
    rw [transitionRhs_apply, ContinuousLinearMap.comp_apply, hw, mul_sub, ← mul_assoc,
      ← mul_assoc, hinv, one_mul, add_sub_cancel]
  exact key _ _ hd.symm

variable [CompleteSpace 𝔸]

/-- A pull-back form read in a chart, where the isomorphism is the inverse of a local gauge, is
the form in that gauge. -/
theorem ofSubsingleton_symm_formInChartB_pullbackForm {P : MatrixBundle.{w} I M G}
    {P' : MatrixBundle.{w'} I M G} {U W : Set M} (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G)
    (Φ : IsomorphismOn P' P U) (A : P.Connection) {σ : P.ι → M → 𝔸} (hW : IsOpen W)
    (hσ : P.IsLocalGauge W σ) {i : P.ι} {a : P'.ι}
    (hΦ : ∀ y ∈ W ∩ P.baseSet i, Φ.toFun i a y = (σ i y)⁻¹ʳ) {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) (hy : (extChartAt I x).symm z ∈ W ∩ P.baseSet i) :
    (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm
        (Manifold.formInChartB I x (Φ.pullbackForm A i a) z) = A.gaugedForm σ x z := by
  rw [A.gaugedForm_eq hG hW hσ hz hy.1 hy.2]
  set y := (extChartAt I x).symm z
  have hopen := hW.inter (P.isOpen_baseSet i)
  obtain ⟨u, hu⟩ := (hG _ (hσ.mem i y hy)).1
  have hev : Φ.toFun i a =ᶠ[𝓝 y] fun w => (σ i w)⁻¹ʳ :=
    eventually_of_mem (hopen.mem_nhds hy) hΦ
  have hs : MDifferentiableAt I 𝓘(ℝ, 𝔸) (σ i) y :=
    ((hσ.contMDiffOn i).contMDiffAt (hopen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd : HasMFDerivAt I 𝓘(ℝ, 𝔸) (Φ.toFun i a) y
      ((-ContinuousLinearMap.mulLeftRight ℝ 𝔸 ↑u⁻¹ ↑u⁻¹).comp (mfderiv I 𝓘(ℝ, 𝔸) (σ i) y)) :=
    (HasMFDerivAt.comp y (g := Ring.inverse) (hu ▸ hasFDerivAt_ringInverse u).hasMFDerivAt
      hs.hasMFDerivAt).congr_of_eventuallyEq hev
  ext v
  rw [gaugedFormAt_apply, Connection.chartForm_apply, fderiv_comp_extChartAt_symm hz hs]
  show Manifold.formInChartB I x (Φ.pullbackForm A i a) z (fun _ => v) = _
  rw [Manifold.formInChart_apply]
  set w : TangentSpace I y := tangentCoordChange I x y y v
  show (Φ.toFun i a y)⁻¹ʳ * (A.form i y (fun _ => w) * Φ.toFun i a y) +
      (Φ.toFun i a y)⁻¹ʳ * NormedSpace.fromTangentSpace (Φ.toFun i a y)
        (mfderiv I 𝓘(ℝ, 𝔸) (Φ.toFun i a) y w) = _
  rw [hd.mfderiv, hΦ y hy]
  show _ + _ * -((↑u⁻¹ : 𝔸) * NormedSpace.fromTangentSpace (σ i y)
      (mfderiv I 𝓘(ℝ, 𝔸) (σ i) y w) * ↑u⁻¹) = _
  have hvec : (fun _ : Fin 1 => w) = ![w] := by
    funext k
    fin_cases k
    rfl
  rw [hvec, ← hu, Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  simp only [mul_neg, ← mul_assoc, Units.mul_inv, one_mul, sub_eq_add_neg]
  rfl

omit [CompleteSpace 𝔸] in
/-- Convergence near every point gives smooth convergence under the isomorphisms. -/
theorem convergesSmoothly_of_near {P : MatrixBundle.{w} I M G} {P' : MatrixBundle.{w'} I M G}
    {U : Set M} (hU : IsOpen U) {Φ : ℕ → IsomorphismOn P' P U} {A : ℕ → P.Connection}
    {A' : P'.Connection}
    (h : ∀ i a x, ∀ z ∈ P.chartDomain i x ∩ P'.chartDomain a x ∩ (extChartAt I x).symm ⁻¹' U,
      TendstoNear atTop
        (fun n w => (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm
          (Manifold.formInChartB I x ((Φ n).pullbackForm (A n) i a) w))
        (fun w => (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm
          (Manifold.formInChartB I x (A'.form a) w)) z) :
    IsomorphismOn.ConvergesSmoothly Φ A A' := by
  intro i a x m K hK hKD
  set D := P.chartDomain i x ∩ P'.chartDomain a x ∩ (extChartAt I x).symm ⁻¹' U
  have hopen : ∀ {O : Set M}, IsOpen O →
      IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O) := fun hO =>
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO
  have hD : IsOpen D := by
    have hD' : D = ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P.baseSet i) ∩
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' P'.baseSet a) ∩
        ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := by
      ext w
      simp only [D, MatrixBundle.chartDomain, mem_inter_iff, mem_preimage]
      tauto
    rw [hD']
    exact ((hopen (P.isOpen_baseSet i)).inter (hopen (P'.isOpen_baseSet a))).inter (hopen hU)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [eventually_norm_iteratedFDeriv_lt hK (fun z hz => h i a x z (hKD hz)) m hε]
    with n hn z hz
  rw [Pi.zero_apply, dist_zero_left, iteratedFDerivWithin_of_isOpen m hD (hKD hz)]
  set e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := 𝔸) (0 : Fin 1)
  refine lt_of_eq_of_lt ?_ (hn z hz)
  rw [← e.symm.norm_iteratedFDeriv_comp_left
    (fun w => Manifold.formInChartB I x ((Φ n).pullbackForm (A n) i a) w -
      Manifold.formInChartB I x (A'.form a) w) z m]
  rfl

end Gauge.MatrixBundle
