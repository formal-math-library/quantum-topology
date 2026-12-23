/-
Paths of pairs over the complement of a link as sections over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.SingularForms.Descent
import Canon.Lemmas.FurtherProofs.SingularForms.Hessian

/-!
# Paths of pairs over the complement of a link

Paths of functions and of pairs on an open part of the three-sphere are functions and sections over
the cylinder over a manifold above it.  Both are smooth at the same time, and derivatives in time
correspond.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.isSmoothAt_readPair_path`: smooth paths are smooth
  sections.
* `FurtherProofs.InstantonKnot.IsReading.contDiffOn_of_contMDiffAt`: the converse for functions.
* `FurtherProofs.InstantonKnot.IsReading.iteratedDeriv_readPair`: derivatives in time.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Set Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.IsReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N}

/-- The inverses of the turning matrices are smooth. -/
theorem smoothOn_inv (h : IsReading V G A₀ R F p) (i j : Fin 3) :
    SmoothOn (fun x => (R x)⁻¹ i j) V := by
  have h1 : SmoothOn (fun x => ∑ a, G x i a * R x j a) V :=
    ContDiffOn.sum fun a _ => (h.smoothOn_gram i a).mul (h.smoothOn j a)
  refine h1.congr fun x hx => ?_
  have h2 := h.mul_mul_transpose hx
  rw [Matrix.mul_assoc] at h2
  exact congrFun₂ (Matrix.inv_eq_right_inv h2) i j

section Functions

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {g : ℝ → ℍ[ℝ] → W}

/-- **Smoothness of paths downstairs.** -/
theorem contDiffOn_of_contMDiffAt [I.Boundaryless] (h : IsReading V G A₀ R F p) (hV : V ⊆ range p)
    (hg : ∀ t y, p y ∈ V → ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, W) ∞
      (fun q : ℝ × N => g q.1 (p q.2)) (t, y)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => g q.1 (‖q.2‖⁻¹ • q.2)) {q | ‖q.2‖⁻¹ • q.2 ∈ V} := by
  rintro ⟨t, x⟩ hx
  obtain ⟨y, hy⟩ := hV hx
  have hyV : p y ∈ V := hy ▸ hx
  have hx0 : x ≠ 0 := fun h0 => by
    have := h.norm_eq_one y
    simp [hy, h0] at this
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := h.exists_section hyV
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × E => g q.1 (p ((extChartAt I y).symm q.2)))
      (t, Ψ (p y)) := by
    rw [hΨ0.self_of_nhds]
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × E => (q.1, (extChartAt I y).symm q.2)) (t, extChartAt I y y) :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk (((contMDiffOn_extChartAt_symm y).contMDiffAt
        (extChartAt_target_mem_nhds y)).comp (t, extChartAt I y y)
          contDiff_snd.contMDiff.contMDiffAt)
    refine (ContMDiffAt.comp (g := fun q : ℝ × N => g q.1 (p q.2)) _ ?_ h2).contDiffAt
    rw [extChartAt_to_inv]
    exact hg t y hyV
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => g q.1 (‖q.2‖⁻¹ • q.2)) (t, p y) := by
    refine (ContDiffAt.comp (f := fun q : ℝ × ℍ[ℝ] => (q.1, Ψ q.2)) (t, p y) h1
      (contDiffAt_fst.prodMk (hΨ.comp (t, p y) contDiffAt_snd))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually hΨ1] with q hq using congrArg (g q.1) hq.symm
  rw [hy] at h2
  refine ((ContDiffAt.comp (f := fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) (t, x) h2
    (contDiffAt_fst.prodMk ((contDiffAt_inv_norm_smul hx0).comp (t, x) contDiffAt_snd))
    ).congr_of_eventuallyEq (.of_forall fun q => ?_)).contDiffWithinAt
  obtain hq | hq := eq_or_ne q.2 0
  · simp [hq]
  · simp [norm_inv_norm_smul hq]

variable (hg : ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => g q.1 (‖q.2‖⁻¹ • q.2)) {q | ‖q.2‖⁻¹ • q.2 ∈ V})
include hg

/-- The derivative in time of a smooth path of functions is smooth. -/
private theorem contDiffOn_deriv (h : IsReading V G A₀ R F p) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => deriv (fun s => g s (‖q.2‖⁻¹ • q.2)) q.1)
      {q | ‖q.2‖⁻¹ • q.2 ∈ V} := by
  have hO : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ V} := h.isOpen.preimage continuous_snd
  refine ((hg.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := (1, 0)))
    ).congr fun q hq => ?_
  have h1 := ((hg q hq).contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)
  exact (h1.hasFDerivAt.comp_hasDerivAt q.1
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv

variable (h : IsReading V G A₀ R F p) (hy : p y ∈ V) (t : ℝ)
include h hy

/-- Smooth paths of functions give smooth functions on the cylinder over the manifold. -/
private theorem contMDiffAt_comp_path :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, W) ∞ (fun q : ℝ × N => g q.1 (p q.2)) (t, y) := by
  have h1 : (t, p y) ∈ {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ V} := by simpa [h.norm_eq_one y] using hy
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ (fun q : ℝ × N => (q.1, p q.2)) (t, y) :=
    contMDiffAt_fst.prodMk_space (h.contMDiff.contMDiffAt.comp (t, y) contMDiffAt_snd)
  refine (((hg _ h1).contDiffAt ((h.isOpen.preimage continuous_snd).mem_nhds h1)).comp_contMDiffAt
    (f := fun q : ℝ × N => (q.1, p q.2)) (x := (t, y)) h2).congr_of_eventuallyEq
      (.of_forall fun z => ?_)
  simp [h.norm_eq_one z.2]

/-- A smooth path of functions is differentiable in time. -/
private theorem differentiableAt_path : DifferentiableAt ℝ (fun s => g s (p y)) t :=
  ((contMDiffAt_comp_path hg h hy t).comp (f := fun s : ℝ => (s, y)) t
    (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)

end Functions

/-- Paths of pairs are smooth sections over the cylinder if they are smooth functions. -/
theorem isSmoothAt_cylinder_iff [CompleteSpace E] (h : IsReading V G A₀ R F p) (hy : p y ∈ V)
    {f : ℝ × N → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} {t : ℝ} :
    (F.prod F.forms).cylinder.IsSmoothAt f (t, y) ↔
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) ∞ f
        (t, y) := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h2 : (F.prod F.forms).cylinder.read k f =ᶠ[𝓝 (t, y)] f := by
    filter_upwards [continuousAt_snd.eventually ((T.isOpen_source k).mem_nhds hk)] with z hz
    refine WithLp.ofLp_injective 2 (Prod.ext ((h1 z.2 hz).2.2.1 _) (PiLp.ext fun i => ?_))
    refine (F.forms_turn_apply k z.2 _ i).trans ?_
    simp [(h1 z.2 hz).2.1, (h1 z.2 hz).2.2.1, Matrix.one_apply]
  exact (MetricBundle.isSmoothAt_iff (F := (F.prod F.forms).cylinder) (k := k) hk).trans
    ⟨fun h => h.congr_of_eventuallyEq h2.symm, fun h => h.congr_of_eventuallyEq h2⟩

variable {u : PairPath}
  (h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => (u q.1).1 (‖q.2‖⁻¹ • q.2)) {q | ‖q.2‖⁻¹ • q.2 ∈ V})
  (h2 : ∀ a, ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => (u q.1).2 a (‖q.2‖⁻¹ • q.2))
    {q | ‖q.2‖⁻¹ • q.2 ∈ V}) (h : IsReading V G A₀ R F p)
include h1 h2 h

/-- **Smooth paths of pairs** are smooth sections over the cylinder. -/
theorem isSmoothAt_readPair_path [CompleteSpace E] (t : ℝ) (hy : p y ∈ V) :
    (F.prod F.forms).cylinder.IsSmoothAt (fun q => readPair R p (u q.1) q.2) (t, y) := by
  have h3 (i : Fin 3) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun q : ℝ × N => ∑ a, R (p q.2) i a • (u q.1).2 a (p q.2)) (t, y) :=
    contMDiffAt_finsetSum fun a _ => ContMDiffAt.smul
      ((h.contMDiffAt_comp (h.smoothOn i a) hy).comp (t, y) contMDiffAt_snd)
      (contMDiffAt_comp_path (g := fun s => (u s).2 a) (h2 a) h hy t)
  exact (h.isSmoothAt_cylinder_iff hy).2 (WithLp.contDiff_toLp.contMDiff.contMDiffAt.comp _
    ((contMDiffAt_comp_path (g := fun s => (u s).1) h1 h hy t).prodMk_space
      ((PiLp.contDiff_toLp (p := 2)).contMDiff.contMDiffAt.comp _ (contMDiffAt_pi_space.2 h3))))

/-- The derivatives in time of a smooth path of pairs are smooth. -/
theorem contDiffOn_iterate_timeDeriv (j : ℕ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => (timeDeriv^[j] u q.1).1 (‖q.2‖⁻¹ • q.2))
      {q | ‖q.2‖⁻¹ • q.2 ∈ V} ∧ ∀ a, ContDiffOn ℝ ∞
        (fun q : ℝ × ℍ[ℝ] => (timeDeriv^[j] u q.1).2 a (‖q.2‖⁻¹ • q.2))
          {q | ‖q.2‖⁻¹ • q.2 ∈ V} := by
  induction j generalizing u with
  | zero => exact ⟨h1, h2⟩
  | succ j ih => exact ih (contDiffOn_deriv (g := fun s => (u s).1) h1 h) fun a =>
      contDiffOn_deriv (g := fun s => (u s).2 a) (h2 a) h

/-- The derivative in time of a path of pairs. -/
private theorem deriv_readPair (hy : p y ∈ V) (t : ℝ) :
    deriv (fun s => readPair R p (u s) y) t = readPair R p (timeDeriv u t) y := by
  have h3 (i : Fin 3) : HasDerivAt (fun s => ∑ a, R (p y) i a • (u s).2 a (p y))
      (∑ a, R (p y) i a • (timeDeriv u t).2 a (p y)) t := HasDerivAt.fun_sum fun a _ =>
    (differentiableAt_path (g := fun s => (u s).2 a) (h2 a) h hy t).hasDerivAt.const_smul
      (R (p y) i a)
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).symm
    |>.hasFDerivAt.comp_hasDerivAt t
      ((differentiableAt_path (g := fun s => (u s).1) h1 h hy t).hasDerivAt.prodMk
        ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm.hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_pi.2 h3)))).deriv

/-- **The derivatives in time of a path of pairs.** -/
theorem iteratedDeriv_readPair (hy : p y ∈ V) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s => readPair R p (u s) y) t = readPair R p (timeDeriv^[j] u t) y := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ', funext (deriv_readPair h1 h2 h hy)]
    exact ih (contDiffOn_deriv (g := fun s => (u s).1) h1 h) fun a =>
      contDiffOn_deriv (g := fun s => (u s).2 a) (h2 a) h

end FurtherProofs.InstantonKnot.IsReading
