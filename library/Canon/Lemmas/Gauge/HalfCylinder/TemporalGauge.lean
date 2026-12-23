/-
The temporal gauge of a connection on a half cylinder.
-/
import Canon.Gauge.MatrixBundle.HalfCylinder
import Canon.Lemmas.Analysis.HalfLineEquation
import Canon.Lemmas.Gauge.MatrixBundle.SpecialUnitaryCurve
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The temporal gauge

A connection `a + φ dt` on the pull-back of a bundle with group `SU(n)` or `SO(n)` to the half
cylinder is gauge equivalent to one with `φ = 0`: the gauge transformation is the solution of
`∂u/∂t = -φ u` with `u = 1` at time zero.

## Main result

* `Gauge.MatrixBundle.HalfCylinderConnection.exists_gaugeEquivalent_temporal_eq_zero`.
-/

open Set Filter
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle

attribute [local instance] Matrix.normedAlgebraReal

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The differential of a function with values in a normed space, read in a chart. -/
theorem fderiv_comp_symm_extChartAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I x₀).symm z)) :
    HasFDerivAt (f ∘ (extChartAt I x₀).symm)
      ((mvfderiv I f ((extChartAt I x₀).symm z)).comp
        (tangentCoordChange I x₀ ((extChartAt I x₀).symm z) ((extChartAt I x₀).symm z))) z := by
  set x := (extChartAt I x₀).symm z with hx
  have hxs : x ∈ (chartAt H x₀).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I x₀).map_target hz
  have hzz : extChartAt I x₀ x = z := (extChartAt I x₀).right_inv hz
  have hs : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm z := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := I) hz
    rw [I.range_eq_univ] at h
    exact mdifferentiableWithinAt_univ.1 h
  have hd : HasFDerivAt (𝕜 := ℝ) (E := E) (F := F) (f ∘ (extChartAt I x₀).symm) _ z :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hf.hasMFDerivAt.comp z hs.hasMFDerivAt)
  refine hd.congr_fderiv ?_
  have hsd := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := I) hxs
  rw [hzz, I.range_eq_univ, mfderivWithin_univ] at hsd
  rw [hsd]
  rfl

/-- The differential of a function with values in a normed space, read in the chart at the
point. -/
theorem mvfderiv_eq_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (v : E) :
    mvfderiv I f x v = fderiv ℝ (f ∘ (extChartAt I x).symm) (extChartAt I x x) v := by
  have hx : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have h := fderiv_comp_symm_extChartAt x (mem_extChartAt_target x) (by rwa [hx])
  have h' := h.fderiv
  rw [hx] at h'
  rw [h']
  refine congrArg (mvfderiv I f x) ?_
  exact (tangentCoordChange_self (I := I) (v := v) (mem_extChartAt_source (I := I) x)).symm

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- Products of differentiable functions with values in a normed algebra are differentiable. -/
theorem mdifferentiableAt_mul_of_algebra {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {f g : M → 𝔸} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x) :
    MDifferentiableAt I 𝓘(ℝ, 𝔸) (fun y => f y * g y) x :=
  ((contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸) (n := 1)).contMDiff.mdifferentiableAt one_ne_zero).comp x
    (hf.prodMk_space hg)

/-- The Leibniz rule for the differentials of functions with values in a normed algebra. -/
theorem mvfderiv_mul_apply' {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {f g : M → 𝔸} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, 𝔸) f x) (hg : MDifferentiableAt I 𝓘(ℝ, 𝔸) g x)
    (v : E) :
    mvfderiv I (fun y => f y * g y) x v = mvfderiv I f x v * g x + f x * mvfderiv I g x v := by
  have hx : (extChartAt I x).symm (extChartAt I x x) = x := extChartAt_to_inv x
  have h1 := fderiv_comp_symm_extChartAt x (mem_extChartAt_target x) (show MDifferentiableAt I
    𝓘(ℝ, 𝔸) f ((extChartAt I x).symm (extChartAt I x x)) by rwa [hx])
  have h2 := fderiv_comp_symm_extChartAt x (mem_extChartAt_target x) (show MDifferentiableAt I
    𝓘(ℝ, 𝔸) g ((extChartAt I x).symm (extChartAt I x x)) by rwa [hx])
  rw [mvfderiv_eq_fderiv (f := fun y => f y * g y) (mdifferentiableAt_mul_of_algebra hf hg),
    mvfderiv_eq_fderiv hf,
    mvfderiv_eq_fderiv hg]
  rw [show (fun y => f y * g y) ∘ (extChartAt I x).symm =
      (f ∘ (extChartAt I x).symm) * (g ∘ (extChartAt I x).symm) from rfl,
    fderiv_mul' h1.differentiableAt h2.differentiableAt]
  simp only [add_apply, smul_apply, Function.comp_apply, hx,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
  exact add_comm _ _

/-- Differentials depend only on the germ. -/
theorem mvfderiv_congr_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : M → F} {x : M} (h : f =ᶠ[𝓝 x] g) (hg : MDifferentiableAt I 𝓘(ℝ, F) g x)
    (v : E) : mvfderiv I f x v = mvfderiv I g x v := by
  rw [mvfderiv_eq_fderiv (hg.congr_of_eventuallyEq h), mvfderiv_eq_fderiv hg]
  refine DFunLike.congr_fun (Filter.EventuallyEq.fderiv_eq ?_) v
  have hc := continuousAt_extChartAt_symm (I := I) x
  exact h.comp_tendsto (by simpa [ContinuousAt, extChartAt_to_inv] using hc)

end Derivative

section Temporal

universe w

variable {n : Type} [Fintype n] [DecidableEq n] {𝕜 : Type} [RCLike 𝕜]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {P : MatrixBundle.{w} (𝓡 3) M (Matrix.specialUnitaryGroup n 𝕜)}

open Matrix (specialUnitaryGroup)

/-- The chart part of a member of the cover is open. -/
theorem isOpen_chartDomain (i : P.ι) (x₀ : M) : IsOpen (P.chartDomain i x₀) :=
  (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
    (P.isOpen_baseSet i)

/-- The transition function backwards is the inverse of that forwards. -/
theorem transition_mul_transition (i j : P.ι) {x : M} (hx : x ∈ P.baseSet i ∩ P.baseSet j) :
    P.transition i j x * P.transition j i x = 1 := by
  rw [P.transition_mul i j i x ⟨hx, hx.1⟩, P.transition_self i x hx.1]

/-- The transition function backwards is the adjoint of that forwards. -/
theorem star_transition (i j : P.ι) {x : M} (hx : x ∈ P.baseSet i ∩ P.baseSet j) :
    star (P.transition i j x) = P.transition j i x :=
  left_inv_eq_right_inv (Matrix.mem_unitaryGroup_iff'.1 (P.transition_mem i j x hx).1)
    (transition_mul_transition i j hx)

/-- A transition function is differentiable on the overlap. -/
theorem mdifferentiableAt_transition (i j : P.ι) {x : M} (hx : x ∈ P.baseSet i ∩ P.baseSet j) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, (Matrix n n 𝕜)) (P.transition i j) x :=
  ((P.contMDiffOn_transition i j).contMDiffAt
    (((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hx)).mdifferentiableAt (by simp)

namespace HalfCylinderConnection

variable (A : HalfCylinderConnection P)

/-- The map to temporal gauge is a solution of `∂u/∂t = -φ u` that is `1` at time zero. -/
def IsTemporalGauge (u : P.ι → ℝ → M → Matrix n n 𝕜) : Prop :=
  ∀ i, ∀ x ∈ P.baseSet i, u i 0 x = 1 ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => u i s x) (-A.temporal i t x * u i t x) (Ici 0) t

variable {A}

/-- The coefficient of `dt` is continuous in time. -/
theorem continuousOn_temporal (i : P.ι) {x : M} (hx : x ∈ P.baseSet i) :
    ContinuousOn (fun t => A.temporal i t x) (Ici 0) :=
  (A.smoothOn_temporal i).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    fun _ ht => ⟨ht, hx⟩

variable (A) in
/-- The map to temporal gauge exists. -/
theorem exists_isTemporalGauge : ∃ u, A.IsTemporalGauge u := by
  classical
  have h := fun i x (hx : x ∈ P.baseSet i) =>
    HalfLineEquation.exists_solution (continuousOn_temporal (A := A) i hx).neg
  choose U hU0 hU using h
  refine ⟨fun i t x => if hx : x ∈ P.baseSet i then U i x hx t else 1, fun i x hx => ?_⟩
  simp only [dif_pos hx]
  exact ⟨hU0 i x hx, fun t ht => hU i x hx t ht⟩

namespace IsTemporalGauge

variable {u : P.ι → ℝ → M → Matrix n n 𝕜} (hu : A.IsTemporalGauge u)
include hu

/-- The map to temporal gauge has its values in the group. -/
theorem mem {i : P.ι} {t : ℝ} {x : M} (ht : 0 ≤ t) (hx : x ∈ P.baseSet i) :
    u i t x ∈ specialUnitaryGroup n 𝕜 :=
  Matrix.mem_specialUnitaryGroup_of_hasDerivWithinAt (hu i x hx).1 (hu i x hx).2
    (fun s hs => by
      have h := A.temporal_mem_lieAlgebra i s hs x hx
      rw [Matrix.mem_lieAlgebra_specialUnitary_iff] at h ⊢
      exact ⟨by rw [star_neg, h.1], by rw [Matrix.trace_neg, h.2, neg_zero]⟩) ht

/-- The map to temporal gauge is a unit at each point. -/
theorem star_mul_self {i : P.ι} {t : ℝ} {x : M} (ht : 0 ≤ t) (hx : x ∈ P.baseSet i) :
    star (u i t x) * u i t x = 1 :=
  Matrix.mem_unitaryGroup_iff'.1 (hu.mem ht hx).1

/-- The map to temporal gauge respects the transition functions. -/
theorem compatible (i j : P.ι) {t : ℝ} (ht : 0 ≤ t) {x : M}
    (hx : x ∈ P.baseSet i ∩ P.baseSet j) :
    u j t x = P.transition j i x * u i t x * P.transition i j x := by
  have h1 : P.transition j i x * P.transition i j x = 1 :=
    transition_mul_transition j i ⟨hx.2, hx.1⟩
  refine HalfLineEquation.eqOn_Ici (continuousOn_temporal (A := A) j hx.2).neg (hu j x hx.2).2
    (v := fun s => P.transition j i x * u i s x * P.transition i j x) (fun s hs => ?_) ?_ ht
  · refine ((((hu i x hx.1).2 s hs).const_mul (P.transition j i x)).mul_const
      (P.transition i j x)).congr_deriv ?_
    simp only [Pi.neg_apply]
    rw [A.temporal_compatible i j s hs x hx]
    simp only [neg_mul, mul_neg, ← mul_assoc]
    rw [mul_assoc (P.transition j i x * A.temporal i s x) (P.transition i j x),
      transition_mul_transition i j hx, mul_one]
  · rw [(hu i x hx.1).1, (hu j x hx.2).1, mul_one, h1]

variable [Nonempty n]

/-- The map to temporal gauge is smooth in time and space. -/
theorem contMDiffOn (i : P.ι) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, (Matrix n n 𝕜)) ∞ (fun p : ℝ × M => u i p.1 p.2)
      (Ici 0 ×ˢ P.baseSet i) :=
  HalfLineEquation.contMDiffOn_solution (P.isOpen_baseSet i)
    (contDiff_neg.contMDiff.comp_contMDiffOn (A.smoothOn_temporal i))
    (fun x hx => (hu i x hx).1) fun t ht x hx => (hu i x hx).2 t ht

/-- At a fixed time the map to temporal gauge is differentiable. -/
theorem mdifferentiableAt (i : P.ι) {t : ℝ} (ht : 0 ≤ t) {x : M} (hx : x ∈ P.baseSet i) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, (Matrix n n 𝕜)) (u i t) x :=
  ((((hu.contMDiffOn i).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    fun y (hy : y ∈ P.baseSet i) => ⟨ht, hy⟩).contMDiffAt
      ((P.isOpen_baseSet i).mem_nhds hx))).mdifferentiableAt (by simp)

/-- The map to temporal gauge read in a chart is smooth in time and space. -/
theorem contDiffOn_chart (i : P.ι) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      u i p.1 ((extChartAt (𝓡 3) x₀).symm p.2)) (Ici 0 ×ˢ P.chartDomain i x₀) := by
  refine contMDiffOn_iff_contDiffOn.1 ((hu.contMDiffOn i).comp
    (contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_extChartAt_symm x₀).comp
      contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2.1)) fun p hp => ⟨hp.1, hp.2.2⟩)

/-- The differential of the map to temporal gauge, moved to `1`, lies in the Lie algebra. -/
theorem logDeriv_mem (i : P.ι) {t : ℝ} (ht : 0 ≤ t) {x : M} (hx : x ∈ P.baseSet i)
    (v : EuclideanSpace ℝ (Fin 3)) :
    star (u i t x) * mvfderiv (𝓡 3) (u i t) x v ∈
      lieAlgebra (specialUnitaryGroup n 𝕜) := by
  have hmd := hu.mdifferentiableAt i ht hx
  have hx' : (extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x) = x := extChartAt_to_inv x
  set z := extChartAt (𝓡 3) x x
  set f := u i t ∘ (extChartAt (𝓡 3) x).symm with hf
  have hd := fderiv_comp_symm_extChartAt (f := u i t) x (mem_extChartAt_target x)
    (by rwa [hx'])
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => z + s • v
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hγ0 : γ 0 = z := by simp only [γ, zero_smul, add_zero]
  have hcomp : HasDerivAt (f ∘ γ) (fderiv ℝ f z v) 0 :=
    hd.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm
  rw [mvfderiv_eq_fderiv hmd]
  have hD : IsOpen (P.chartDomain i x) := isOpen_chartDomain i x
  have hev : ∀ᶠ s in 𝓝[univ] (0 : ℝ), (f ∘ γ) s ∈ specialUnitaryGroup n 𝕜 := by
    rw [nhdsWithin_univ]
    filter_upwards [hγ.continuousAt.preimage_mem_nhds (hD.mem_nhds (show γ 0 ∈ P.chartDomain i x by
      rw [hγ0]
      exact ⟨mem_extChartAt_target x, show (extChartAt (𝓡 3) x).symm z ∈ P.baseSet i by
        rwa [hx']⟩))] with s hs
    exact hu.mem ht hs.2
  have h := Matrix.logDeriv_mem_lieAlgebra uniqueDiffWithinAt_univ (mem_univ (0 : ℝ))
    hcomp.hasDerivWithinAt hev
  have h0 : (f ∘ γ) 0 = u i t x := by rw [Function.comp_apply, hγ0, hf, Function.comp_apply, hx']
  rwa [h0] at h

omit hu [Nonempty n] in
/-- The local form of the transformed connection, as a linear map. -/
def transformedLinear (A : HalfCylinderConnection P) (u : P.ι → ℝ → M → Matrix n n 𝕜) (t : ℝ)
    (i : P.ι)
    (x : M) : TangentSpace (𝓡 3) x →L[ℝ] Matrix n n 𝕜 :=
  ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (star (u i t x))).comp
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (u i t x))).comp
    ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) (Matrix n n 𝕜)
         (0 : Fin 1)).symm
      ((A.spatial t).form i x)) +
  (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (star (u i t x))).comp (mvfderiv (𝓡 3) (u i t) x)

omit hu [Nonempty n] in
open scoped Classical in
/-- The local form of the transformed connection. -/
def transformedForm (A : HalfCylinderConnection P) (u : P.ι → ℝ → M → Matrix n n 𝕜) (t : ℝ)
    (i : P.ι)
    (x : M) : TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix n n 𝕜 :=
  if x ∈ P.baseSet i then
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) (Matrix n n 𝕜) (0 : Fin 1)
      (transformedLinear A u t i x)
  else 0

omit hu [Nonempty n] in
/-- The values of the transformed local form. -/
theorem transformedForm_apply {t : ℝ} {i : P.ι} {x : M} (hx : x ∈ P.baseSet i)
    (w : Fin 1 → TangentSpace (𝓡 3) x) :
    transformedForm A u t i x w =
      star (u i t x) * (A.spatial t).form i x w * u i t x +
        star (u i t x) * mvfderiv (𝓡 3) (u i t) x (w 0) := by
  have hw : (fun _ => w 0) = w := funext fun k => by rw [Subsingleton.elim k 0]
  rw [transformedForm, if_pos hx]
  simp [transformedLinear, mul_assoc, hw]

/-- The transformed local forms obey the rule of change on overlaps. -/
theorem transformedForm_compatible (i j : P.ι) {t : ℝ} (ht : 0 ≤ t) {x : M}
    (hx : x ∈ P.baseSet i ∩ P.baseSet j) (v : EuclideanSpace ℝ (Fin 3)) :
    transformedForm A u t j x ![v] =
      P.transition j i x * transformedForm A u t i x ![v] * P.transition i j x +
        P.transition j i x * mvfderiv (𝓡 3) (P.transition i j) x v := by
  set g := P.transition i j x with hg
  set h := P.transition j i x with hh
  set dg := mvfderiv (𝓡 3) (P.transition i j) x v
  set dh := mvfderiv (𝓡 3) (P.transition j i) x v
  set a := (A.spatial t).form i x ![v]
  set U := u i t x with hU
  set dU := mvfderiv (𝓡 3) (u i t) x v
  have hgh : g * h = 1 := transition_mul_transition i j hx
  have hgh' : ∀ y, g * (h * y) = y := fun y => by rw [← mul_assoc, hgh, one_mul]
  have hUU : ∀ y, star U * (U * y) = y := fun y => by
    rw [← mul_assoc, hu.star_mul_self ht hx.1, one_mul]
  have hopen : ∀ᶠ y in 𝓝 x, y ∈ P.baseSet i ∩ P.baseSet j :=
    ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hx
  have hmg := mdifferentiableAt_transition i j hx
  have hmh := mdifferentiableAt_transition j i (show x ∈ _ from ⟨hx.2, hx.1⟩)
  have hmu := hu.mdifferentiableAt i ht hx.1
  have hdh : g * dh = -(dg * h) := by
    have h1 : mvfderiv (𝓡 3) (fun y => P.transition i j y * P.transition j i y) x v = 0 := by
      rw [mvfderiv_congr_of_eventuallyEq (g := fun _ => (1 : Matrix n n 𝕜))
        (hopen.mono fun y hy => transition_mul_transition i j hy) mdifferentiableAt_const,
        mvfderiv_eq_fderiv mdifferentiableAt_const,
        show (fun _ : M => (1 : Matrix n n 𝕜)) ∘ (extChartAt (𝓡 3) x).symm =
          fun _ => (1 : Matrix n n 𝕜) from rfl]
      simp
    rw [mvfderiv_mul_apply' hmg hmh] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hd : mvfderiv (𝓡 3) (u j t) x v = (dh * U + h * dU) * g + h * U * dg := by
    rw [mvfderiv_congr_of_eventuallyEq
      (g := fun y => (P.transition j i y * u i t y) * P.transition i j y)
      (hopen.mono fun y hy => hu.compatible i j ht hy)
      (mdifferentiableAt_mul_of_algebra (mdifferentiableAt_mul_of_algebra hmh hmu) hmg),
      mvfderiv_mul_apply' (mdifferentiableAt_mul_of_algebra hmh hmu) hmg,
      mvfderiv_mul_apply' hmh hmu]
  have ha : (A.spatial t).form j x ![v] = h * a * g + h * dg :=
    (A.spatial t).compatible i j x hx v
  rw [transformedForm_apply hx.2, transformedForm_apply hx.1]
  show star (u j t x) * (A.spatial t).form j x ![v] * u j t x +
      star (u j t x) * mvfderiv (𝓡 3) (u j t) x v =
    h * (star U * a * U + star U * dU) * g + h * dg
  rw [ha, hd, hu.compatible i j ht hx]
  show star (h * U * g) * (h * a * g + h * dg) * (h * U * g) +
      star (h * U * g) * ((dh * U + h * dU) * g + h * U * dg) =
    h * (star U * a * U + star U * dU) * g + h * dg
  have hsg : star g = h := star_transition i j hx
  have hsh : star h = g := star_transition j i ⟨hx.2, hx.1⟩
  simp only [star_mul, hsg, hsh, mul_add, add_mul, mul_assoc, hgh', hUU]
  have hkey : h * (star U * (g * (dh * (U * g)))) = -(h * (star U * (dg * (h * (U * g))))) := by
    rw [← mul_assoc g dh, hdh]
    simp only [neg_mul, mul_neg, mul_assoc]
  rw [hkey]
  abel

/-- The transformed local forms read in a chart are smooth in time and space. -/
theorem contDiffOn_transformedForm (i : P.ι) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      Manifold.formInChartB (𝓡 3) x₀ (transformedForm A u p.1 i) p.2)
      (Ici 0 ×ˢ P.chartDomain i x₀) := by
  set S : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := Ici 0 ×ˢ P.chartDomain i x₀ with hS
  set φ := extChartAt (𝓡 3) x₀
  set U : ℝ × EuclideanSpace ℝ (Fin 3) → Matrix n n 𝕜 := fun p => u i p.1 (φ.symm p.2)
  have hUs : ContDiffOn ℝ ∞ U S := hu.contDiffOn_chart i x₀
  have hstar : ContDiffOn ℝ ∞ (fun p => star (U p)) S :=
    ((starL' ℝ : (Matrix n n 𝕜) ≃L[ℝ] (Matrix n n 𝕜)).toContinuousLinearMap.contDiff).comp_contDiffOn
      hUs
  have hud : UniqueDiffOn ℝ S := (uniqueDiffOn_Ici 0).prod (isOpen_chartDomain i x₀).uniqueDiffOn
  set e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin 3)) (F := (Matrix n n 𝕜)) (0 : Fin 1)
  have hsmooth : ContDiffOn ℝ ∞ (fun p => e
      (((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (star (U p))).comp
          ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip (U p))).comp
        (e.symm (Manifold.formInChartB (𝓡 3) x₀ ((A.spatial p.1).form i) p.2)) +
      (ContinuousLinearMap.mul ℝ (Matrix n n 𝕜) (star (U p))).comp
        ((fderivWithin ℝ U S p).comp (ContinuousLinearMap.inr ℝ ℝ _)))) S := by
    refine e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn ?_
    refine ((((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).contDiff.comp_contDiffOn hstar).clm_comp
      ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).flip.contDiff.comp_contDiffOn hUs)).clm_comp
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn
        (A.smoothOn_spatial i x₀))).add ?_
    exact ((ContinuousLinearMap.mul ℝ (Matrix n n 𝕜)).contDiff.comp_contDiffOn hstar).clm_comp
      ((hUs.fderivWithin hud le_rfl).clm_comp contDiffOn_const)
  refine hsmooth.congr fun p hp => ?_
  obtain ⟨t, z⟩ := p
  obtain ⟨ht, hz⟩ := hp
  have hxi : φ.symm z ∈ P.baseSet i := hz.2
  have hd := fderiv_comp_symm_extChartAt (f := u i t) x₀ hz.1
    (hu.mdifferentiableAt i ht hxi)
  have hslice : HasFDerivAt (fun y => U (t, y))
      ((fderivWithin ℝ U S (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ _)) z := by
    refine (((hUs.differentiableOn (by simp)) (t, z) ⟨ht, hz⟩).hasFDerivWithinAt.comp z
      ((hasFDerivAt_prodMk_right t z).hasFDerivWithinAt (s := P.chartDomain i x₀))
      fun y hy => ⟨ht, hy⟩).hasFDerivAt ((isOpen_chartDomain i x₀).mem_nhds hz)
  have heq := hslice.unique hd
  rw [heq]
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hw : (fun _ : Fin 1 => w 0) = w := funext fun k => by rw [Subsingleton.elim k 0]
  set T := tangentCoordChange (𝓡 3) x₀ (φ.symm z) (φ.symm z)
  refine (transformedForm_apply (A := A) (u := u) (t := t) hxi fun k => T (w k)).trans ?_
  show _ = (star (U (t, z)) * ((A.spatial t).form i (φ.symm z) (fun _ => T (w 0)) *
    U (t, z))) + star (U (t, z)) * mvfderiv (𝓡 3) (u i t) (φ.symm z) (T (w 0))
  have hw' : (fun _ : Fin 1 => T (w 0)) = fun k => T (w k) := funext fun k => by
    rw [Subsingleton.elim k 0]
  rw [hw', mul_assoc]

/-- The transformed connection on the slice of time `t`. -/
def transformedSlice (t : ℝ) (ht : 0 ≤ t) : P.Connection where
  form := transformedForm A u t
  smoothOn i x₀ := (hu.contDiffOn_transformedForm i x₀).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨ht, hz⟩
  mem_lieAlgebra i x hx w := by
    rw [transformedForm_apply hx]
    exact Matrix.add_mem_lieAlgebra
      (Matrix.conj_mem_lieAlgebra (hu.mem ht hx) ((A.spatial t).mem_lieAlgebra i x hx w))
      (hu.logDeriv_mem i ht hx (w 0))
  form_eq_zero i x hx := by rw [transformedForm, if_neg hx]
  compatible i j x hx v := hu.transformedForm_compatible i j ht hx v

/-- The connection in temporal gauge. -/
def transformed : HalfCylinderConnection P where
  spatial t := hu.transformedSlice (max t 0) (le_max_right t 0)
  temporal _ _ _ := 0
  smoothOn_spatial i x₀ := (hu.contDiffOn_transformedForm i x₀).congr fun p hp => by
    show Manifold.formInChartB (𝓡 3) x₀ (transformedForm A u (max p.1 0) i) p.2 = _
    rw [max_eq_left hp.1]
  smoothOn_temporal _ := contMDiffOn_const
  temporal_mem_lieAlgebra _ _ _ _ _ := by
    simp [lieAlgebra]
  temporal_compatible _ _ _ _ _ _ := by simp

/-- The gauge transformation to temporal gauge. -/
def gauge : GaugeTransformation P where
  toFun := u
  smoothOn := hu.contMDiffOn
  mem _ _ ht _ hx := hu.mem ht hx
  isUnit _ _ ht _ hx := Matrix.isUnit_of_mem_specialUnitary (hu.mem ht hx)
  inverse_mem _ _ ht _ hx := by
    rw [Matrix.inverse_eq_star (hu.mem ht hx)]
    exact Matrix.star_mem_specialUnitary (hu.mem ht hx)
  compatible i j _ ht _ hx := hu.compatible i j ht hx

/-- The gauge transformation carries the connection to the one in temporal gauge. -/
theorem carries : (hu.gauge).Carries A hu.transformed := by
  intro i t ht x hx
  have hinv : Ring.inverse (u i t x) = star (u i t x) := Matrix.inverse_eq_star (hu.mem ht hx)
  refine ⟨fun v => ?_, ?_⟩
  · show transformedForm A u (max t 0) i x ![v] = _
    rw [max_eq_left ht, transformedForm_apply hx, ← hinv]
    rfl
  · show (0 : Matrix n n 𝕜) = Ring.inverse (u i t x) * _ * u i t x +
      Ring.inverse (u i t x) * derivWithin (fun s => u i s x) (Ici 0) t
    rw [((hu i x hx).2 t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]
    simp [mul_assoc]

end IsTemporalGauge

/-- **Temporal gauge.**  A connection on the half cylinder is gauge equivalent to one with zero
coefficient of `dt`. -/
theorem exists_gaugeEquivalent_temporal_eq_zero [Nonempty n] (A : HalfCylinderConnection P) :
    ∃ A' : HalfCylinderConnection P, A.GaugeEquivalent A' ∧
      ∀ i t x, A'.temporal i t x = 0 :=
  have ⟨_, hu⟩ := A.exists_isTemporalGauge
  ⟨hu.transformed, ⟨hu.gauge, hu.carries⟩, fun _ _ _ => rfl⟩

end HalfCylinderConnection

end Temporal

end Gauge.MatrixBundle
