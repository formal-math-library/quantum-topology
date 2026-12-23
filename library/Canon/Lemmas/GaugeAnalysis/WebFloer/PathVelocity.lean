/-
The velocity of a smooth path of forms and of a trajectory.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Star
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FormPairs
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The velocity of a path of forms

## Main results

* `GaugeAnalysis.velocity`: the velocity of a path of forms, as a path of pairs.
* `GaugeAnalysis.contDiffAt_path`: a smooth path at a time and a point.
* `GaugeAnalysis.hasDerivAt_path`: the velocity is the derivative of the path along the time axis.
* `GaugeAnalysis.velocity_mem_cylinderSections`: the velocity of a trajectory is a decaying section.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

variable {P : BifoldBundle A}

/-- The velocity of a path of forms, as a path of pairs. -/
def velocity (B : ℝ → FrameOneForm A) : ℝ → FramePair A :=
  fun t => ((0 : FrameZeroForm A), fun i x μ => deriv (fun s => B s i x μ) t)

/-- A smooth path at a time and a point. -/
theorem contDiffAt_path {B : ℝ → FrameOneForm A} {i : A.Index} {μ : Fin 3}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) {t : ℝ}
    {x : Coord 3} (hx : x ∈ A.domain i) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (t, x) :=
  h.contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ _, hx⟩)

/-- The velocity is the derivative of the path along the time axis. -/
theorem hasDerivAt_path {B : ℝ → FrameOneForm A} {i : A.Index} {μ : Fin 3}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) {t : ℝ}
    {x : Coord 3} (hx : x ∈ A.domain i) :
    HasDerivAt (fun s => B s i x μ)
      (fderiv ℝ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (t, x) (1, 0)) t :=
  show HasDerivAt ((fun p : ℝ × Coord 3 => B p.1 i p.2 μ) ∘ fun s => (s, x)) _ t from
    ((contDiffAt_path h hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

variable {g : BifoldMetric A} {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm A}
  {B : ℝ → FrameOneForm A}

/-- The velocity of a trajectory is a decaying section. -/
theorem velocity_mem_cylinderSections {π : Perturbation A U w}
    (h : IsFlowLine g π L α β B) (hα : P.IsConnection α) (hβ : P.IsConnection β) :
    velocity B ∈ cylinderSections P := by
  obtain ⟨hc, hs, -, hl, hr⟩ := h
  have hfd : ∀ i μ, EqOn (fun p : ℝ × Coord 3 => (velocity B p.1).2 i p.2 μ)
      (fun p => fderiv ℝ (fun q : ℝ × Coord 3 => B q.1 i q.2 μ) p (1, 0))
      (univ ×ˢ A.domain i) := fun i μ p hp => (hasDerivAt_path (hs i μ) hp.2).deriv
  have hsm : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (velocity B p.1).2 i p.2 μ)
      (univ ×ˢ A.domain i) := fun i μ =>
    (((hs i μ).fderiv_of_isOpen (isOpen_univ.prod (A.isOpen_domain i)) le_rfl).clm_apply
      contDiffOn_const).congr (hfd i μ)
  have hzero : ∀ t i, ∀ y ∉ A.domain i, ∀ μ, deriv (fun s => B s i y μ) t = 0 :=
    fun t i y hy μ => by
    simp [fun s => congrFun ((hc s).2.1 i y hy) μ]
  refine ⟨fun t => ⟨(pairForms P).zero_mem.1, fun i μ => ?_,
    fun i y hy => funext (hzero t i y hy), fun i y μ => ?_,
    fun i j V ψ hV r hr hf μ => ?_⟩, fun i => ⟨contDiffOn_const, hsm i⟩, ?_⟩
  · exact (hsm i μ).comp (contDiffOn_const.prodMk contDiffOn_id) fun y hy => ⟨mem_univ _, hy⟩
  · show star (deriv (fun s => B s i y μ) t) = -deriv (fun s => B s i y μ) t
    by_cases hy : y ∈ A.domain i
    · have d := (hasDerivAt_path (hs i μ) (t := t) hy).differentiableAt.hasDerivAt
      exact (d.star.congr_of_eventuallyEq (Eventually.of_forall fun s =>
        ((hc s).2.2.1 i y μ).symm)).unique d.neg
    · rw [hzero t i y hy μ]
      exact FlatModel.star_zero_end.trans neg_zero.symm
  · have dj : ∀ ν, HasDerivAt (fun s => B s j (ψ r) ν) (deriv (fun s => B s j (ψ r) ν) t) t :=
      fun ν => (hasDerivAt_path (hs j ν) (hV.2.2.1 hr)).differentiableAt.hasDerivAt
    have di : HasDerivAt (fun s => B s i r μ) (deriv (fun s => B s i r μ) t) t :=
      (hasDerivAt_path (hs i μ) (hV.2.1 hr)).differentiableAt.hasDerivAt
    have d1 := (HasDerivAt.fun_sum (u := Finset.univ)
      fun ν _ => (dj ν).const_smul (jacobian ψ r ν μ)).mul_const (P.transition i j r (ψ r))
    have d2 := (di.const_mul (P.transition i j r (ψ r))).sub_const
      (pderiv μ (fun z => P.transition i j z (ψ z)) r)
    exact (d1.congr_of_eventuallyEq (Eventually.of_forall fun s =>
      ((hc s).2.2.2 i j V ψ hV r hr hf μ).symm)).unique d2
  obtain ⟨δ, hδ, hl⟩ := hl
  obtain ⟨δ', hδ', hr⟩ := hr
  refine ⟨min δ δ', lt_min hδ hδ', fun i C hC hCD k => ?_⟩
  obtain ⟨c, hc1⟩ := hl i C hC hCD (k + 1)
  obtain ⟨c', hc2⟩ := hr i C hC hCD (k + 1)
  refine ⟨(|c| + |c'|) * ‖((1, 0) : ℝ × Coord 3)‖, fun t _ x hx => ?_⟩
  have hmem : (univ : Set ℝ) ×ˢ A.domain i ∈ 𝓝 (t, x) :=
    (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ _, hCD hx⟩
  refine ⟨by simp [velocity]; positivity, fun μ => ?_⟩
  have key : ∀ a : FrameOneForm A, P.IsConnection a → ∀ b e : ℝ,
      ‖iteratedFDeriv ℝ (k + 1) (fun p : ℝ × Coord 3 => B p.1 i p.2 μ - a i p.2 μ) (t, x)‖ ≤
        b * e → ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (velocity B p.1).2 i p.2 μ) (t, x)‖ ≤
          ‖((1, 0) : ℝ × Coord 3)‖ * (b * e) := fun a ha b e hbe => by
    set f : ℝ × Coord 3 → End3 := fun p => B p.1 i p.2 μ - a i p.2 μ
    have hf : ContDiffOn ℝ ∞ f (univ ×ˢ A.domain i) :=
      (hs i μ).sub ((ha.1 i μ).comp contDiffOn_snd fun p hp => hp.2)
    have he : (fun p : ℝ × Coord 3 => (velocity B p.1).2 i p.2 μ) =ᶠ[𝓝 (t, x)]
        fun p => fderiv ℝ f p (1, 0) := eventually_of_mem hmem fun p hp => by
      show deriv (fun s => B s i p.2 μ) p.1 = _
      rw [← deriv_sub_const (a i p.2 μ)]
      exact (hasDerivAt_path (B := fun s => B s - a) hf hp.2).deriv
    have hkd : ContDiffAt ℝ k (fderiv ℝ f) (t, x) :=
      (hf.contDiffAt hmem).fderiv_right (WithTop.coe_le_coe.2 le_top)
    rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
    refine (norm_iteratedFDeriv_clm_apply_const hkd (le_refl _)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact mul_le_mul_of_nonneg_left hbe (norm_nonneg _)
  have hexp : ∀ d, min δ δ' ≤ d → Real.exp (-d * |t|) ≤ Real.exp (-min δ δ' * |t|) := fun d hd =>
    Real.exp_le_exp.2 (by nlinarith [abs_nonneg t])
  rcases le_total t 0 with ht | ht
  · refine (key α hα _ _ ((hc1 t ht x hx).2 μ)).trans ?_
    rw [mul_comm, mul_right_comm (|c| + |c'|)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_le_of_nonneg (le_abs_self c)
      (abs_nonneg c')) (hexp δ (min_le_left _ _)) (Real.exp_pos _).le (by positivity))
        (norm_nonneg _)
  · refine (key β hβ _ _ ((hc2 t ht x hx).2 μ)).trans ?_
    rw [mul_comm, mul_right_comm (|c| + |c'|)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul ((le_abs_self c').trans
      (le_add_of_nonneg_left (abs_nonneg c))) (hexp δ' (min_le_right _ _)) (Real.exp_pos _).le
        (by positivity)) (norm_nonneg _)

end GaugeAnalysis

end
