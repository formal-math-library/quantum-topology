/-
Sizes of paths of functions: derivatives in the time and along a frame in square mean.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.LocalAverage
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Sizes of paths of functions

Let `u t` be functions on a closed three-manifold with a frame.  The size of order `k` of the path
`u` adds up the squares of its derivatives up to the order `k`, in given directions among the time
and the vectors of the frame, in square mean for a measure on times and points.

## Main definitions

* `FurtherProofs.MonopoleKnot.pathDeriv e i u`: a derivative in the time or along the frame.
* `FurtherProofs.MonopoleKnot.pathSize e ρ D k u`: the size.

## Main results

* `FurtherProofs.MonopoleKnot.deriv_frameDeriv`: the derivatives in the time and along the frame
  commute.
* `FurtherProofs.MonopoleKnot.pathSize_add_le`: the size of a sum.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {u v : ℝ → Y → V}

/-- The functions of a smooth family are smooth. -/
theorem IsSmoothFunctionFamily.contMDiff {u : P → Y → V} (hu : IsSmoothFunctionFamily u) (p : P) :
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (u p) :=
  hu.comp (contMDiff_const.prodMk contMDiff_id)

/-- At each point a smooth family is smooth in the parameter. -/
theorem IsSmoothFunctionFamily.contDiff {u : P → Y → V} (hu : IsSmoothFunctionFamily u) (y : Y) :
    ContDiff ℝ ∞ fun p => u p y :=
  (hu.comp (contMDiff_id.prodMk (contMDiff_const (c := y)))).contDiff

theorem IsSmoothFunctionFamily.differentiableAt {u : P → Y → V} (hu : IsSmoothFunctionFamily u)
    (y : Y) (p : P) : DifferentiableAt ℝ (fun p => u p y) p :=
  (hu.contDiff y).differentiable (by simp) p

/-- A smooth change of parameters. -/
theorem IsSmoothFunctionFamily.comp_left {P' : Type*} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {u : P → Y → V} (hu : IsSmoothFunctionFamily u) {g : P' → P} (hg : ContDiff ℝ ∞ g) :
    IsSmoothFunctionFamily fun p => u (g p) :=
  hu.comp ((hg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

theorem IsSmoothFunctionFamily.add {u v : P → Y → V} (hu : IsSmoothFunctionFamily u)
    (hv : IsSmoothFunctionFamily v) : IsSmoothFunctionFamily fun p y => u p y + v p y :=
  ContMDiff.add hu hv

theorem IsSmoothFunctionFamily.sub {u v : P → Y → V} (hu : IsSmoothFunctionFamily u)
    (hv : IsSmoothFunctionFamily v) : IsSmoothFunctionFamily fun p y => u p y - v p y :=
  ContMDiff.sub hu hv

theorem IsSmoothFunctionFamily.smul {f : P → Y → ℝ} {u : P → Y → V} (hf : IsSmoothFunctionFamily f)
    (hu : IsSmoothFunctionFamily u) : IsSmoothFunctionFamily fun p y => f p y • u p y :=
  ContMDiff.smul hf hu

theorem IsSmoothFunctionFamily.sum {ι : Type*} {s : Finset ι} {u : ι → P → Y → V}
    (hu : ∀ i, IsSmoothFunctionFamily (u i)) :
    IsSmoothFunctionFamily fun p y => ∑ i ∈ s, u i p y :=
  ContMDiff.sum fun i _ => hu i

/-- A bounded linear map applied to a smooth family. -/
theorem IsSmoothFunctionFamily.clm_comp {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {u : P → Y → V} (hu : IsSmoothFunctionFamily u) (l : V →L[ℝ] V') :
    IsSmoothFunctionFamily fun p y => l (u p y) :=
  l.contMDiff.comp hu

/-- The derivative along the frame of a bounded linear map applied to a function. -/
theorem frameDeriv_clm_comp {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {u : Y → V}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u) (l : V →L[ℝ] V') (i : Fin 3) :
    frameDeriv e i (fun y => l (u y)) = fun y => l (frameDeriv e i u y) :=
  funext fun _ => frameDeriv_clm_apply e i l (hu.mdifferentiableAt (by simp))

/-- The derivative of a path of functions in the time or along a vector field of the frame. -/
def pathDeriv (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) :
    Option (Fin 3) → (ℝ → Y → V) → ℝ → Y → V
  | none, u => fun t y => deriv (fun s => u s y) t
  | some i, u => fun t => frameDeriv e i (u t)

variable [IsManifold (𝓡 3) ∞ Y]

/-- The derivatives along the frame of a smooth family form a smooth family. -/
theorem IsSmoothFunctionFamily.frameDeriv (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    {u : P → Y → V} (hu : IsSmoothFunctionFamily u) (i : Fin 3) :
    IsSmoothFunctionFamily fun p => frameDeriv e i (u p) :=
  SeibergWitten.contMDiff_frameDeriv_family he i hu

/-- The derivatives of a smooth path form smooth paths. -/
theorem IsSmoothFunctionFamily.pathDeriv (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    (hu : IsSmoothFunctionFamily u) (i : Option (Fin 3)) :
    IsSmoothFunctionFamily (pathDeriv e i u) := by
  cases i with
  | none => exact hu.deriv
  | some i => exact hu.frameDeriv he i

/-- The derivatives of a smooth family of paths form a smooth family. -/
theorem isSmoothFunctionFamily_pathDeriv (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    {u : P → ℝ → Y → V} (hu : IsSmoothFunctionFamily fun p : ℝ × P => u p.2 p.1)
    (i : Option (Fin 3)) : IsSmoothFunctionFamily fun p : ℝ × P => pathDeriv e i (u p.2) p.1 := by
  cases i with
  | none =>
    have h := (ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ
      (hu.contMDiffOn (s := univ ×ˢ univ))).clm_apply (contMDiffOn_const (c := ((1 : ℝ), (0 : P))))
    rw [univ_prod_univ, contMDiffOn_univ] at h
    refine h.congr fun q => ?_
    exact (((hu.contDiff q.2).differentiable (by simp) q.1).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (t, q.1.2)) q.1.1 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
  | some i => exact hu.frameDeriv he i

/-- A smooth family read in a chart. -/
theorem IsSmoothFunctionFamily.contDiffOn_chart {u : P → Y → V} (hu : IsSmoothFunctionFamily u)
    (x₀ : Y) : ContDiffOn ℝ ∞ (fun q : P × Space => u q.1 ((extChartAt (𝓡 3) x₀).symm q.2))
      (univ ×ˢ (extChartAt (𝓡 3) x₀).target) := fun q hq => by
  have h : ContMDiffAt 𝓘(ℝ, P × Space) (𝓡 3) ∞
      (fun q : P × Space => (extChartAt (𝓡 3) x₀).symm q.2) q :=
    ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hq.2)).comp q
        contDiff_snd.contMDiff.contMDiffAt
  exact (hu.contMDiffAt.comp q
    (contDiff_fst.contMDiff.contMDiffAt.prodMk h)).contDiffAt.contDiffWithinAt

/-- The derivative along a frame, read in a chart at the point. -/
theorem frameDeriv_eq_fderiv {f : Y → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) (i : Fin 3) (y : Y) :
    frameDeriv e i f y = fderiv ℝ (fun z => f ((extChartAt (𝓡 3) y).symm z)) (extChartAt (𝓡 3) y y)
      (chartVectorField (e i) y (extChartAt (𝓡 3) y y)) := by
  have h := fderiv_comp_extChartAt_symm_chartVectorField (e i) y (mem_extChartAt_target y)
    (hf.mdifferentiableAt (by simp))
  rw [(extChartAt (𝓡 3) y).left_inv (mem_extChartAt_source y)] at h
  exact h.symm

/-- **The derivative in the time commutes with the derivatives along the frame.** -/
theorem deriv_frameDeriv (hu : IsSmoothFunctionFamily u) (i : Fin 3) (t : ℝ) (y : Y) :
    deriv (fun s => frameDeriv e i (u s) y) t =
      frameDeriv e i (fun y => deriv (fun s => u s y) t) y := by
  set φ := extChartAt (𝓡 3) y
  set v := chartVectorField (e i) y (φ y)
  set G : ℝ × Space → V := fun q => u q.1 (φ.symm q.2)
  have hT : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless y
  have hy : φ y ∈ φ.target := mem_extChartAt_target y
  have hG : ∀ s, ∀ z ∈ φ.target, ContDiffAt ℝ ∞ G (s, z) := fun s z hz =>
    (hu.contDiffOn_chart y).contDiffAt ((isOpen_univ.prod hT).mem_nhds ⟨mem_univ s, hz⟩)
  have h1 : ∀ s, fderiv ℝ (fun z => u s (φ.symm z)) (φ y) v = fderiv ℝ G (s, φ y) (0, v) :=
    fun s => DFunLike.congr_fun (((hG s _ hy).differentiableAt (by simp)).hasFDerivAt.comp (φ y)
      (hasFDerivAt_prodMk_right s (φ y))).fderiv v
  have hD : DifferentiableAt ℝ (fderiv ℝ G) (t, φ y) :=
    ((hG t _ hy).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h3 : deriv (fun s => fderiv ℝ G (s, φ y) (0, v)) t =
      fderiv ℝ (fderiv ℝ G) (t, φ y) (1, 0) (0, v) :=
    ((ContinuousLinearMap.apply ℝ V ((0 : ℝ), v)).hasFDerivAt.comp_hasDerivAt t
      (hD.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t _)))).deriv
  have h4 : fderiv ℝ (fun z => fderiv ℝ G (t, z) (1, 0)) (φ y) v =
      fderiv ℝ (fderiv ℝ G) (t, φ y) (0, v) (1, 0) :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : Space))).hasFDerivAt.comp
      (φ y) (hD.hasFDerivAt.comp (φ y) (hasFDerivAt_prodMk_right t (φ y)))).fderiv v
  have h5 : (fun z => deriv (fun s => u s (φ.symm z)) t) =ᶠ[𝓝 (φ y)]
      fun z => fderiv ℝ G (t, z) (1, 0) := by
    filter_upwards [hT.mem_nhds hy] with z hz
    exact (((hG t z hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun s => (s, z)) t ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))).deriv
  rw [frameDeriv_eq_fderiv (hu.deriv.contMDiff t), h5.fderiv_eq, h4,
    ← ((hG t _ hy).of_le (m := 2) (by norm_cast)).isSymmSndFDerivAt (by simp) (1, 0) (0, v), ← h3]
  exact congrArg (fun f => deriv f t) (funext fun s =>
    (frameDeriv_eq_fderiv (hu.contMDiff s) i y).trans (h1 s))

variable [MeasurableSpace Y]

/-- The squares of the derivatives of a path up to the order `k` in the directions of `D`, in square
mean for the measure `ρ`. -/
def pathSize (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (ρ : Measure (ℝ × Y))
    (D : Finset (Option (Fin 3))) : ℕ → (ℝ → Y → V) → ℝ≥0∞
  | 0, u => ∫⁻ p, ‖u p.1 p.2‖ₑ ^ 2 ∂ρ
  | k + 1, u => (∫⁻ p, ‖u p.1 p.2‖ₑ ^ 2 ∂ρ) + ∑ i ∈ D, pathSize e ρ D k (pathDeriv e i u)

variable {ρ : Measure (ℝ × Y)} {D D' : Finset (Option (Fin 3))} {j k : ℕ}

omit [IsManifold (𝓡 3) ∞ Y] in
theorem pathSize_zero_le (u : ℝ → Y → V) : ∫⁻ p, ‖u p.1 p.2‖ₑ ^ 2 ∂ρ ≤ pathSize e ρ D k u := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_self_add

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The size increases with the order. -/
theorem pathSize_mono (h : j ≤ k) (u : ℝ → Y → V) : pathSize e ρ D j u ≤ pathSize e ρ D k u := by
  induction j generalizing u k with
  | zero => exact pathSize_zero_le u
  | succ j ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (j.succ_pos.trans_le h)
    exact add_le_add_right (Finset.sum_le_sum fun i _ => ih (Nat.succ_le_succ_iff.1 h) _) _

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The size increases with the directions. -/
theorem pathSize_mono_directions (h : D ⊆ D') (k : ℕ) (u : ℝ → Y → V) :
    pathSize e ρ D k u ≤ pathSize e ρ D' k u := by
  induction k generalizing u with
  | zero => exact le_rfl
  | succ k ih =>
    exact add_le_add_right ((Finset.sum_le_sum fun i _ => ih _).trans
      (Finset.sum_le_sum_of_subset h)) _

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A derivative costs one order. -/
theorem pathSize_pathDeriv_le {i : Option (Fin 3)} (hi : i ∈ D) (u : ℝ → Y → V) :
    pathSize e ρ D k (pathDeriv e i u) ≤ pathSize e ρ D (k + 1) u :=
  (Finset.single_le_sum (f := fun i => pathSize e ρ D k (pathDeriv e i u))
    (fun _ _ => zero_le) hi).trans le_add_self

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] in
/-- The derivative of a sum. -/
theorem pathDeriv_add (hu : IsSmoothFunctionFamily u) (hv : IsSmoothFunctionFamily v)
    (i : Option (Fin 3)) : pathDeriv e i (fun t y => u t y + v t y) =
      fun t y => pathDeriv e i u t y + pathDeriv e i v t y := by
  funext t y
  cases i with
  | none =>
    exact deriv_fun_add (hu.differentiableAt y t)
      (hv.differentiableAt y t)
  | some i =>
    exact frameDeriv_fun_add e i ((hu.contMDiff t).mdifferentiableAt (by simp))
      ((hv.contMDiff t).mdifferentiableAt (by simp))

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] in
/-- The derivative of a difference. -/
theorem pathDeriv_sub (hu : IsSmoothFunctionFamily u) (hv : IsSmoothFunctionFamily v)
    (i : Option (Fin 3)) : pathDeriv e i (fun t y => u t y - v t y) =
      fun t y => pathDeriv e i u t y - pathDeriv e i v t y := by
  have h := pathDeriv_add (e := e) (hu.sub hv) hv i
  simp only [sub_add_cancel] at h
  funext t y
  exact eq_sub_of_add_eq (congrFun (congrFun h t) y).symm

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] in
/-- The derivative of a product. -/
theorem pathDeriv_smul {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hu : IsSmoothFunctionFamily u) (i : Option (Fin 3)) :
    pathDeriv e i (fun t y => f t y • u t y) =
      fun t y => f t y • pathDeriv e i u t y + pathDeriv e i f t y • u t y := by
  funext t y
  cases i with
  | none =>
    exact deriv_fun_smul (hf.differentiableAt y t)
      (hu.differentiableAt y t)
  | some i =>
    exact frameDeriv_fun_smul e i ((hf.contMDiff t).mdifferentiableAt (by simp))
      ((hu.contMDiff t).mdifferentiableAt (by simp))

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] in
/-- The chain rule. -/
theorem pathDeriv_comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : ℝ → Y → ℝ}
    (hf : IsSmoothFunctionFamily f) (i : Option (Fin 3)) :
    pathDeriv e i (fun t y => φ (f t y)) = fun t y => deriv φ (f t y) * pathDeriv e i f t y := by
  funext t y
  have h := (hφ.differentiable (by simp) (f t y)).hasDerivAt
  cases i with
  | none => exact (h.comp t (hf.differentiableAt y t).hasDerivAt).deriv
  | some i =>
    have h1 := ((h.hasFDerivAt.hasMFDerivAt).comp y
      ((hf.contMDiff t).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun h1 (e i y)).trans (mul_comm (frameDeriv e i (f t) y) _)

theorem add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow a b one_le_two
  norm_num at h
  simpa using h

/-- The square of an integral. -/
theorem lintegral_sq_le {S : Type*} [MeasurableSpace S] {μ : Measure S} {g : S → ℝ≥0∞}
    (hg : AEMeasurable g μ) : (∫⁻ s, g s ∂μ) ^ 2 ≤ μ univ * ∫⁻ s, g s ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two (f := fun _ => 1)
    aemeasurable_const hg
  simp only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_const] at h
  refine (pow_le_pow_left' h 2).trans_eq ?_
  rw [mul_pow]
  simp only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

variable [BorelSpace Y] (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
include he

/-- The size of a sum. -/
theorem pathSize_add_le (k : ℕ) (hu : IsSmoothFunctionFamily u) (hv : IsSmoothFunctionFamily v) :
    pathSize e ρ D k (fun t y => u t y + v t y) ≤
      2 * (pathSize e ρ D k u + pathSize e ρ D k v) := by
  have h0 : ∀ {u v : ℝ → Y → V}, IsSmoothFunctionFamily u →
      ∫⁻ p, ‖u p.1 p.2 + v p.1 p.2‖ₑ ^ 2 ∂ρ ≤
        2 * ((∫⁻ p, ‖u p.1 p.2‖ₑ ^ 2 ∂ρ) + ∫⁻ p, ‖v p.1 p.2‖ₑ ^ 2 ∂ρ) := fun {u v} hu => by
    rw [← lintegral_add_left (hu.continuous.enorm.measurable.pow_const 2),
      ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun p => le_trans ?_ (add_sq_le _ _)
    gcongr
    exact enorm_add_le _ _
  induction k generalizing u v with
  | zero => exact h0 hu
  | succ k ih =>
    have h : ∑ i ∈ D, pathSize e ρ D k (pathDeriv e i fun t y => u t y + v t y) ≤
        2 * (∑ i ∈ D, pathSize e ρ D k (pathDeriv e i u) +
          ∑ i ∈ D, pathSize e ρ D k (pathDeriv e i v)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pathDeriv_add hu hv]
      exact ih (hu.pathDeriv he i) (hv.pathDeriv he i)
    refine (add_le_add (h0 hu) h).trans_eq ?_
    simp only [pathSize]
    ring

omit he [BorelSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The size of the path of zero functions. -/
theorem pathSize_zero_fun (k : ℕ) : pathSize e ρ D k (fun _ _ => (0 : V)) = 0 := by
  have h : ∀ i, pathDeriv e i (fun _ _ => (0 : V)) = fun _ _ => 0 := fun i => by
    cases i with
    | none => exact funext fun t => funext fun _ => deriv_const t 0
    | some i =>
      funext _ y
      simp only [pathDeriv, frameDeriv, mfderiv_const]
      rfl
  induction k with
  | zero => simp [pathSize]
  | succ k ih => simp [pathSize, h, ih]

/-- The size of a finite sum. -/
theorem pathSize_sum_le {ι : Type*} (s : Finset ι) (k : ℕ) {u : ι → ℝ → Y → V}
    (hu : ∀ i, IsSmoothFunctionFamily (u i)) :
    pathSize e ρ D k (fun t y => ∑ i ∈ s, u i t y) ≤
      2 ^ s.card * ∑ i ∈ s, pathSize e ρ D k (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pathSize_zero_fun]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine (pathSize_add_le he k (hu i) (.sum hu)).trans ?_
    rw [pow_succ', mul_assoc]
    gcongr
    rw [mul_add]
    refine add_le_add (le_mul_of_one_le_left' (one_le_pow₀ (by norm_num))) ih

omit [BorelSpace Y] in
/-- Smooth paths have finite size for a finite measure carried by a compact set. -/
theorem pathSize_ne_top [IsFiniteMeasure ρ] {K : Set (ℝ × Y)} (hK : IsCompact K) (hρ : ρ Kᶜ = 0)
    (k : ℕ) (hu : IsSmoothFunctionFamily u) : pathSize e ρ D k u ≠ ⊤ := by
  have h0 : ∀ {u : ℝ → Y → V}, IsSmoothFunctionFamily u → ∫⁻ p, ‖u p.1 p.2‖ₑ ^ 2 ∂ρ ≠ ⊤ :=
    fun {u} hu => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal C ^ 2 * ρ univ)
      (ENNReal.mul_ne_top (by simp) (measure_ne_top ρ univ)) ?_
    rw [← lintegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [mem_ae_iff.2 hρ] with p hp
    rw [← ofReal_norm]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hC p hp)) 2
  induction k generalizing u with
  | zero => exact h0 hu
  | succ k ih =>
    exact ENNReal.add_ne_top.2 ⟨h0 hu, ENNReal.sum_ne_top.2 fun i _ => ih (hu.pathDeriv he i)⟩

variable [CompactSpace Y] {K : Set P}

/-- **Smooth coefficients are bounded** in every order, uniformly on compact sets of parameters. -/
theorem exists_pathSize_clm_le {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (hK : IsCompact K) (k : ℕ) {B : P → Y → V →L[ℝ] V'} (hB : IsSmoothFunctionFamily B) :
    ∃ C : ℝ≥0, ∀ s ∈ K, ∀ u : ℝ → Y → V, IsSmoothFunctionFamily u →
      pathSize e ρ D k (fun t y => B s y (u t y)) ≤ C * pathSize e ρ D k u := by
  have h0 : ∀ {B : P → Y → V →L[ℝ] V'}, IsSmoothFunctionFamily B → ∃ C : ℝ≥0, ∀ s ∈ K,
      ∀ u : ℝ → Y → V, ∫⁻ p, ‖B s p.2 (u p.1 p.2)‖ₑ ^ 2 ∂ρ ≤ C * ∫⁻ p, ‖u p.1 p.2‖ₑ ^ 2 ∂ρ := by
    intro B hB
    obtain ⟨C, hC⟩ :=
      (hK.prod isCompact_univ).exists_bound_of_continuousOn hB.continuous.continuousOn
    refine ⟨C.toNNReal ^ 2, fun s hs u => ?_⟩
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun p => ?_
    rw [ENNReal.coe_pow, ← mul_pow]
    gcongr
    refine ((B s p.2).le_opENorm _).trans ?_
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC (s, p.2) ⟨hs, mem_univ _⟩)
  induction k generalizing B with
  | zero =>
    obtain ⟨C, hC⟩ := h0 hB
    exact ⟨C, fun s hs u _ => hC s hs u⟩
  | succ k ih =>
    have h1 : ∀ i ∈ D, ∃ C : ℝ≥0, ∀ s ∈ K, ∀ u : ℝ → Y → V, IsSmoothFunctionFamily u →
        pathSize e ρ D k (pathDeriv e i fun t y => B s y (u t y)) ≤
          C * pathSize e ρ D (k + 1) u := fun i hi => by
      obtain ⟨C, hC⟩ := ih hB
      cases i with
      | none =>
        refine ⟨C, fun s hs u hu => ?_⟩
        have h : pathDeriv e none (fun t y => B s y (u t y)) =
            fun t y => B s y (pathDeriv e none u t y) := funext fun t => funext fun y =>
          ((B s y).hasFDerivAt.comp_hasDerivAt t
            (hu.differentiableAt y t).hasDerivAt).deriv
        rw [h]
        exact (hC s hs _ (hu.pathDeriv he none)).trans (by gcongr; exact pathSize_pathDeriv_le hi u)
      | some i =>
        obtain ⟨C', hC'⟩ := ih (hB.frameDeriv he i)
        refine ⟨2 * (C' + C), fun s hs u hu => ?_⟩
        have h : pathDeriv e (some i) (fun t y => B s y (u t y)) = fun t y =>
            frameDeriv e i (B s) y (u t y) + B s y (pathDeriv e (some i) u t y) :=
          funext fun t => funext fun y => frameDeriv_fun_bilin e i (.id ℝ (V →L[ℝ] V'))
            ((hB.contMDiff s).mdifferentiableAt (by simp))
            ((hu.contMDiff t).mdifferentiableAt (by simp))
        have hs' : ∀ {B : P → Y → V →L[ℝ] V'} {u : ℝ → Y → V}, IsSmoothFunctionFamily B →
            IsSmoothFunctionFamily u → IsSmoothFunctionFamily fun t y => B s y (u t y) :=
          fun hB hu => ((hB.contMDiff s).comp contMDiff_snd).clm_apply hu
        rw [h]
        refine (pathSize_add_le he k (hs' (hB.frameDeriv he i) hu)
          (hs' hB (hu.pathDeriv he (some i)))).trans ?_
        push_cast
        rw [mul_assoc, add_mul]
        gcongr
        · exact (hC' s hs u hu).trans (by gcongr; exact pathSize_mono k.le_succ u)
        · exact (hC s hs _ (hu.pathDeriv he (some i))).trans
            (by gcongr; exact pathSize_pathDeriv_le hi u)
    obtain ⟨C₀, hC₀⟩ := h0 hB
    choose! C hC using h1
    refine ⟨C₀ + ∑ i ∈ D, C i, fun s hs u hu => ?_⟩
    push_cast
    rw [add_mul, Finset.sum_mul]
    refine add_le_add ((hC₀ s hs u).trans (by gcongr; exact pathSize_zero_le u))
      (Finset.sum_le_sum fun i hi => hC i hi s hs u hu)

omit [BorelSpace Y] in
/-- Smooth families of constant paths are bounded in every order. -/
theorem exists_pathSize_const_le [IsFiniteMeasure ρ] (hK : IsCompact K) (k : ℕ) {v : P → Y → V}
    (hv : IsSmoothFunctionFamily v) :
    ∃ C : ℝ≥0, ∀ s ∈ K, pathSize e ρ D k (fun _ => v s) ≤ C := by
  have h0 : ∀ {v : P → Y → V}, IsSmoothFunctionFamily v → ∃ C : ℝ≥0, ∀ s ∈ K,
      ∫⁻ p, ‖v s p.2‖ₑ ^ 2 ∂ρ ≤ C := fun {v} hv => by
    obtain ⟨C, hC⟩ :=
      (hK.prod isCompact_univ).exists_bound_of_continuousOn hv.continuous.continuousOn
    refine ⟨(ENNReal.ofReal C ^ 2 * ρ univ).toNNReal, fun s hs => ?_⟩
    rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (by simp) (measure_ne_top ρ univ)),
      ← lintegral_const]
    refine lintegral_mono fun p => ?_
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC (s, p.2) ⟨hs, mem_univ _⟩)
  induction k generalizing v with
  | zero => exact h0 hv
  | succ k ih =>
    have h1 : ∀ i : Option (Fin 3), ∃ C : ℝ≥0, ∀ s ∈ K,
        pathSize e ρ D k (pathDeriv e i fun _ => v s) ≤ C := fun i => by
      cases i with
      | none =>
        obtain ⟨C, hC⟩ := ih (v := fun _ _ => 0) contMDiff_const
        refine ⟨C, fun s hs => le_trans (le_of_eq ?_) (hC s hs)⟩
        exact congrArg _ (funext fun t => funext fun y => deriv_const t (v s y))
      | some i => exact ih (hv.frameDeriv he i)
    obtain ⟨C₀, hC₀⟩ := h0 hv
    choose C hC using h1
    refine ⟨C₀ + ∑ i ∈ D, C i, fun s hs => ?_⟩
    push_cast
    exact add_le_add (hC₀ s hs) (Finset.sum_le_sum fun i _ => hC i s hs)

end FurtherProofs.MonopoleKnot
