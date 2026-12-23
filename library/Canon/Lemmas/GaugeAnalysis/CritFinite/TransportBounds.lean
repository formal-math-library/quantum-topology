/-
Bounds on solutions of transport equations along one coordinate of a box.
-/
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Topology.Instances.RealVectorSpace
import Canon.Lemmas.Analysis.DiracBootstrap.LocalBound
import Canon.Lemmas.Gauge.RadialGauge.Conjugation
import Canon.Lemmas.GaugeAnalysis.CritFinite.BoundedFamily

/-!
# Bounds on families of transports

On a box, a solution of `∂ₜ U = -a U + h` is bounded of the order to which the coefficients and
its values at one time are.  For `a` the time component of a connection form the bound is one
order better when the curvature is bounded to that order: the covariant derivative of the solution
along the other coordinates solves the same equation, with the curvature applied to the solution
for `h`.  The same holds for differences of two solutions scaled by numbers.

## Main definitions

* `GaugeAnalysis.transportCurvature`.

## Main results

* `GaugeAnalysis.IsBoundedFamily.of_linearEquation`: the bound of the same order.
* `GaugeAnalysis.IsBoundedFamily.of_transport`: one order better.
* `GaugeAnalysis.IsBoundedFamily.of_transport_sub`: one order better for scaled differences.
* `GaugeAnalysis.IsBoundedFamily.of_unitary_transport_sub`: uniform bounds for scaled differences of
  unitary solutions, with no bound on the coefficient.
-/

open Set Filter Module DiracSystem Gauge.RadialGauge
open scoped ContDiff Topology

noncomputable section

namespace GaugeAnalysis

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {ι : Type*} {t₀ t₁ t₂ : ℝ} {Ω : Set Y} {k : ℕ}

/-- The curvature `∂ᵥ α(w) - ∂_w α(v) + [α(v), α(w)]` of the coefficients `α` of a connection
form. -/
def transportCurvature (α : ℝ × Y → ℝ × Y →L[ℝ] 𝔸) (v w x : ℝ × Y) : 𝔸 :=
  fderiv ℝ (fun z => α z w) x v - fderiv ℝ (fun z => α z v) x w +
    (α x v * α x w - α x w * α x v)

omit [FiniteDimensional ℝ Y] in
/-- The derivative of the restriction to a time. -/
theorem fderiv_slice {f : ℝ × Y → V} {y : Y} (hf : DifferentiableAt ℝ f (t₀, y)) (v : Y) :
    fderiv ℝ (fun z => f (t₀, z)) y v = fderiv ℝ f (t₀, y) (0, v) := by
  have h : HasFDerivAt (fun z : Y => (t₀, z)) (ContinuousLinearMap.inr ℝ ℝ Y) y :=
    (hasFDerivAt_const t₀ y).prodMk (hasFDerivAt_id y)
  have h2 := hf.hasFDerivAt.comp y h
  rw [show (fun z => f (t₀, z)) = f ∘ fun z => (t₀, z) from rfl, h2.fderiv]
  simp

omit [FiniteDimensional ℝ Y] in
/-- The derivative along time of a map of a box. -/
theorem hasDerivAt_line {f : ℝ × Y → V} {s : ℝ} {y : Y} (hf : DifferentiableAt ℝ f (s, y)) :
    HasDerivAt (fun r => f (r, y)) (fderiv ℝ f (s, y) (1, 0)) s :=
  hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))

namespace IsBoundedFamily

/-- **Restriction to a time.**  A bounded family on a box is bounded on each slice. -/
theorem slice (hΩ : IsOpen Ω) (ht : t₀ ∈ Ioo t₁ t₂) {f : ι → ℝ × Y → V}
    (h : IsBoundedFamily k f (Ioo t₁ t₂ ×ˢ Ω)) : IsBoundedFamily k (fun n y => f n (t₀, y)) Ω := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C, -, hC⟩ := h.exists_norm_le
    exact of_norm_le hΩ (fun n => (h.contDiffOn n).comp (by fun_prop) fun y hy => ⟨ht, hy⟩)
      fun n y hy => hC n _ ⟨ht, hy⟩
  | succ k ih =>
    obtain ⟨C, -, hC⟩ := h.exists_norm_le
    refine of_fderiv_apply (finBasis ℝ Y) hΩ
      (fun n => (h.contDiffOn n).comp (by fun_prop) fun y hy => ⟨ht, hy⟩)
      (fun n y hy => hC n _ ⟨ht, hy⟩) fun e =>
        (ih (h.fderiv_apply (0, finBasis ℝ Y e))).congr fun n y hy => ?_
    exact fderiv_slice ((h.contDiffAt n ⟨ht, hy⟩).differentiableAt (by simp)) _

/-- **A linear equation.**  Solutions of `∂ₜ U = -a U + h` are bounded of the order to which the
coefficients and the values at one time are. -/
theorem of_linearEquation (hΩ : IsOpen Ω) (ht : t₀ ∈ Ioo t₁ t₂) {U a h : ι → ℝ × Y → 𝔸}
    (hU : ∀ n, ContDiffOn ℝ ∞ (U n) (Ioo t₁ t₂ ×ˢ Ω))
    (ha : IsBoundedFamily k a (Ioo t₁ t₂ ×ˢ Ω)) (hh : IsBoundedFamily k h (Ioo t₁ t₂ ×ˢ Ω))
    (h0 : IsBoundedFamily k (fun n y => U n (t₀, y)) Ω)
    (heq : ∀ n, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω,
      _root_.fderiv ℝ (U n) x (1, 0) = -a n x * U n x + h n x) :
    IsBoundedFamily k U (Ioo t₁ t₂ ×ˢ Ω) := by
  have hO : IsOpen (Ioo t₁ t₂ ×ˢ Ω) := isOpen_Ioo.prod hΩ
  induction k generalizing U a h with
  | zero =>
    obtain ⟨K, hK, hKa⟩ := ha.exists_norm_le
    obtain ⟨ε, -, hεh⟩ := hh.exists_norm_le
    obtain ⟨δ, -, hδ⟩ := h0.exists_norm_le
    obtain ⟨G, hG⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t₂ - t₁)).exists_bound_of_continuousOn
      (f := gronwallBound δ K ε)
      fun x _ => (hasDerivAt_gronwallBound δ K ε x).continuousAt.continuousWithinAt
    refine of_norm_le hO hU (C := G) fun n x hx => ?_
    obtain ⟨t, y⟩ := x
    obtain ⟨ht', hy⟩ := hx
    obtain ⟨σ, hσ, hσt⟩ : ∃ σ : ℝ, |σ| = 1 ∧ t = t₀ + σ * |t - t₀| := by
      rcases le_total t₀ t with hle | hle
      · exact ⟨1, abs_one, by rw [abs_of_nonneg (sub_nonneg.2 hle)]; ring⟩
      · exact ⟨-1, by simp, by rw [abs_of_nonpos (sub_nonpos.2 hle)]; ring⟩
    have hmem : ∀ s ∈ Icc 0 |t - t₀|, t₀ + σ * s ∈ Ioo t₁ t₂ := fun s hs => by
      refine (convex_Ioo (𝕜 := ℝ) t₁ t₂).segment_subset ht ht' ?_
      rw [segment_eq_uIcc, mem_uIcc]
      rcases abs_eq (zero_le_one (α := ℝ)) |>.1 hσ with rfl | rfl
      · left; constructor <;> linarith [hs.1, hs.2]
      · right; constructor <;> linarith [hs.1, hs.2]
    have hder : ∀ s ∈ Icc 0 |t - t₀|, HasDerivAt (fun r => U n (t₀ + σ * r, y))
        (σ • (-a n (t₀ + σ * s, y) * U n (t₀ + σ * s, y) + h n (t₀ + σ * s, y))) s := fun s hs => by
      refine ((hasDerivAt_line (((hU n).differentiableOn (by simp)).differentiableAt
        (hO.mem_nhds ⟨hmem s hs, hy⟩))).scomp s
          (((hasDerivAt_id' s).const_mul σ).const_add t₀)).congr_deriv ?_
      rw [mul_one, heq n (t₀ + σ * s, y) ⟨hmem s hs, hy⟩]
    have hb := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r => U n (t₀ + σ * r, y))
      (δ := δ) (K := K) (ε := ε) (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
      (by simpa using hδ n y hy) (fun s hs => by
        have hs' := hmem s (Ico_subset_Icc_self hs)
        rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]
        refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) (hεh n _ ⟨hs', hy⟩))
        rw [norm_neg]
        exact mul_le_mul_of_nonneg_right (hKa n _ ⟨hs', hy⟩) (norm_nonneg _))
      |t - t₀| (right_mem_Icc.2 (abs_nonneg _))
    simp only [sub_zero, ← hσt] at hb
    refine hb.trans ((le_abs_self _).trans (hG _ ⟨abs_nonneg _, ?_⟩))
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  | succ k ih =>
    have hk := ih hU (ha.of_le k.le_succ) (hh.of_le k.le_succ) (h0.of_le k.le_succ) heq
    obtain ⟨C, -, hC⟩ := hk.exists_norm_le
    have hd : ∀ {f : ι → ℝ × Y → 𝔸} (_ : ∀ n, ContDiffOn ℝ ∞ (f n) (Ioo t₁ t₂ ×ˢ Ω)) (n : ι)
        {x : ℝ × Y}, x ∈ Ioo t₁ t₂ ×ˢ Ω → DifferentiableAt ℝ (f n) x := fun hf n _ hx =>
      ((hf n).differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)
    refine of_fderiv_apply ((Basis.singleton Unit ℝ).prod (finBasis ℝ Y)) hO hU hC ?_
    rintro (⟨⟩ | e)
    · refine (((ha.of_le k.le_succ).clm (-ContinuousLinearMap.id ℝ 𝔸)).mul hk |>.add
        (hh.of_le k.le_succ)).congr fun n x hx => ?_
      simpa using heq n x hx
    simp only [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
    set v : ℝ × Y := (0, finBasis ℝ Y e) with hv
    refine ih (fun n => ((hU n).fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const)
      (ha.of_le k.le_succ)
      (h := fun n x => _root_.fderiv ℝ (h n) x v - _root_.fderiv ℝ (a n) x v * U n x)
      ((hh.fderiv_apply v).sub ((ha.fderiv_apply v).mul hk))
      ((h0.fderiv_apply (finBasis ℝ Y e)).congr fun n y hy => ?_) fun n x hx => ?_
    · exact (fderiv_slice (hd hU n ⟨ht, hy⟩) _).symm
    rw [fderiv_fderiv_apply_comm hO (hU n) hx]
    have e' : (fun z => _root_.fderiv ℝ (U n) z ((1 : ℝ), (0 : Y))) =ᶠ[𝓝 x]
        fun z => h n z - a n z * U n z :=
      eventuallyEq_of_mem (hO.mem_nhds hx) fun z hz => by
        simp only [heq n z hz, neg_mul]
        abel
    rw [e'.fderiv_eq, fderiv_fun_sub (hd hh.contDiffOn n hx)
      ((hd ha.contDiffOn n hx).fun_mul (hd hU n hx)), _root_.sub_apply,
      fderiv_mul_apply (hd ha.contDiffOn n hx) (hd hU n hx)]
    simp only [neg_mul]
    abel

end IsBoundedFamily

variable {α α' : ι → ℝ × Y → ℝ × Y →L[ℝ] 𝔸} {U U' : ι → ℝ × Y → 𝔸}

omit [FiniteDimensional ℝ Y] in
/-- The covariant derivative of a solution along a vector solves the equation with the curvature
applied to the solution. -/
theorem fderiv_covariant {O : Set (ℝ × Y)} (hO : IsOpen O) {f : ℝ × Y → 𝔸}
    (hf : ContDiffOn ℝ ∞ f O) {β : ℝ × Y → ℝ × Y →L[ℝ] 𝔸}
    (hβ : ∀ v, ContDiffOn ℝ ∞ (fun z => β z v) O) {u : ℝ × Y}
    (heq : ∀ z ∈ O, fderiv ℝ f z u = -β z u * f z) {x : ℝ × Y} (hx : x ∈ O) (v : ℝ × Y) :
    fderiv ℝ (fun z => fderiv ℝ f z v + β z v * f z) x u =
      -β x u * (fderiv ℝ f x v + β x v * f x) + transportCurvature β u v x * f x := by
  have hd : ∀ {g : ℝ × Y → 𝔸}, ContDiffOn ℝ ∞ g O → DifferentiableAt ℝ g x := fun hg =>
    (hg.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)
  rw [fderiv_fun_add (hd ((hf.fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const))
      ((hd (hβ v)).fun_mul (hd hf)), _root_.add_apply, fderiv_mul_apply (hd (hβ v)) (hd hf),
    fderiv_fderiv_apply_comm hO hf hx,
    (eventuallyEq_of_mem (hO.mem_nhds hx) heq).fderiv_eq,
    fderiv_mul_apply (hd (hβ u)).fun_neg (hd hf), fderiv_fun_neg, heq x hx, transportCurvature]
  simp only [_root_.neg_apply]
  noncomm_ring

namespace IsBoundedFamily

/-- **Transport gains one order over the coefficients.**  A solution of `∂ₜ U = -α(∂ₜ) U` is
bounded of order `k + 1` when `α` and its curvature are bounded of order `k` and the values at one
time are of order `k + 1`. -/
theorem of_transport (hΩ : IsOpen Ω) (ht : t₀ ∈ Ioo t₁ t₂)
    (hU : ∀ n, ContDiffOn ℝ ∞ (U n) (Ioo t₁ t₂ ×ˢ Ω))
    (hα : ∀ v, IsBoundedFamily k (fun n x => α n x v) (Ioo t₁ t₂ ×ˢ Ω))
    (hF : ∀ y, IsBoundedFamily k (fun n => transportCurvature (α n) (1, 0) (0, y))
      (Ioo t₁ t₂ ×ˢ Ω))
    (h0 : IsBoundedFamily (k + 1) (fun n y => U n (t₀, y)) Ω)
    (heq : ∀ n, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω,
      _root_.fderiv ℝ (U n) x (1, 0) = -α n x (1, 0) * U n x) :
    IsBoundedFamily (k + 1) U (Ioo t₁ t₂ ×ˢ Ω) := by
  have hO : IsOpen (Ioo t₁ t₂ ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have hk : IsBoundedFamily k U (Ioo t₁ t₂ ×ˢ Ω) :=
    of_linearEquation hΩ ht hU (hα (1, 0)) (const hO (0 : 𝔸)) (h0.of_le k.le_succ)
      fun n x hx => by rw [heq n x hx, add_zero]
  obtain ⟨C, -, hC⟩ := hk.exists_norm_le
  refine of_fderiv_apply ((Basis.singleton Unit ℝ).prod (finBasis ℝ Y)) hO hU hC ?_
  rintro (⟨⟩ | e)
  · refine ((hα (1, 0)).clm (-ContinuousLinearMap.id ℝ 𝔸) |>.mul hk).congr fun n x hx => ?_
    simpa using heq n x hx
  simp only [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
  set v : ℝ × Y := (0, finBasis ℝ Y e)
  have hZ : IsBoundedFamily k (fun n x => _root_.fderiv ℝ (U n) x v + α n x v * U n x)
      (Ioo t₁ t₂ ×ˢ Ω) := by
    refine of_linearEquation hΩ ht
      (fun n => (((hU n).fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const).add
        (((hα v).contDiffOn n).mul (hU n))) (hα (1, 0)) ((hF (finBasis ℝ Y e)).mul hk)
      (((h0.fderiv_apply (finBasis ℝ Y e)).add
        (((hα v).slice hΩ ht).mul (h0.of_le k.le_succ))).congr fun n y hy => ?_)
      fun n x hx => fderiv_covariant hO (hU n) (fun w => (hα w).contDiffOn n) (heq n) hx v
    exact congrArg (· + _)
      (fderiv_slice (((hU n).differentiableOn (by simp)).differentiableAt
        (hO.mem_nhds ⟨ht, hy⟩)) _).symm
  exact (hZ.sub ((hα v).mul hk)).congr fun n x _ => by simp

/-- **Scaled differences of transports gain one order.**  If `c (α' - α)`, `c (F' - F)`, `α`, `α'`
and `F` are bounded of order `k`, the second solution is bounded of order `k + 1` and so are the
scaled differences at one time, then the scaled differences are bounded of order `k + 1`. -/
theorem of_transport_sub (hΩ : IsOpen Ω) (ht : t₀ ∈ Ioo t₁ t₂) (c : ι → ℝ)
    (hU : ∀ n, ContDiffOn ℝ ∞ (U n) (Ioo t₁ t₂ ×ˢ Ω))
    (hU' : IsBoundedFamily (k + 1) U' (Ioo t₁ t₂ ×ˢ Ω))
    (hα : ∀ v, IsBoundedFamily k (fun n x => α n x v) (Ioo t₁ t₂ ×ˢ Ω))
    (hα' : ∀ v, IsBoundedFamily k (fun n x => α' n x v) (Ioo t₁ t₂ ×ˢ Ω))
    (hF : ∀ y, IsBoundedFamily k (fun n => transportCurvature (α n) (1, 0) (0, y))
      (Ioo t₁ t₂ ×ˢ Ω))
    (hdα : ∀ v, IsBoundedFamily k (fun n x => c n • (α' n x v - α n x v)) (Ioo t₁ t₂ ×ˢ Ω))
    (hdF : ∀ y, IsBoundedFamily k (fun n x => c n • (transportCurvature (α' n) (1, 0) (0, y) x -
      transportCurvature (α n) (1, 0) (0, y) x)) (Ioo t₁ t₂ ×ˢ Ω))
    (h0 : IsBoundedFamily (k + 1) (fun n y => c n • (U' n (t₀, y) - U n (t₀, y))) Ω)
    (heq : ∀ n, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω,
      _root_.fderiv ℝ (U n) x (1, 0) = -α n x (1, 0) * U n x)
    (heq' : ∀ n, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω,
      _root_.fderiv ℝ (U' n) x (1, 0) = -α' n x (1, 0) * U' n x) :
    IsBoundedFamily (k + 1) (fun n x => c n • (U' n x - U n x)) (Ioo t₁ t₂ ×ˢ Ω) := by
  have hO : IsOpen (Ioo t₁ t₂ ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have hd : ∀ {f : ι → ℝ × Y → 𝔸} (_ : ∀ n, ContDiffOn ℝ ∞ (f n) (Ioo t₁ t₂ ×ˢ Ω)) (n : ι)
      {x : ℝ × Y}, x ∈ Ioo t₁ t₂ ×ˢ Ω → DifferentiableAt ℝ (f n) x := fun hf n _ hx =>
    ((hf n).differentiableOn (by simp)).differentiableAt (hO.mem_nhds hx)
  have hW : ∀ n, ContDiffOn ℝ ∞ (fun x => c n • (U' n x - U n x)) (Ioo t₁ t₂ ×ˢ Ω) := fun n =>
    ((hU'.contDiffOn n).sub (hU n)).const_smul (c n)
  have hdW : ∀ n v, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω, _root_.fderiv ℝ (fun z => c n • (U' n z - U n z)) x v =
      c n • (_root_.fderiv ℝ (U' n) x v - _root_.fderiv ℝ (U n) x v) := fun n v x hx => by
    rw [fderiv_fun_const_smul ((hd hU'.contDiffOn n hx).fun_sub (hd hU n hx)),
      fderiv_fun_sub (hd hU'.contDiffOn n hx) (hd hU n hx)]
    simp
  have hkU' := hU'.of_le k.le_succ
  have hk : IsBoundedFamily k (fun n x => c n • (U' n x - U n x)) (Ioo t₁ t₂ ×ˢ Ω) := by
    refine of_linearEquation hΩ ht hW (hα (1, 0))
      (((hdα (1, 0)).clm (-ContinuousLinearMap.id ℝ 𝔸)).mul hkU') (h0.of_le k.le_succ)
      fun n x hx => ?_
    rw [hdW n _ x hx, heq n x hx, heq' n x hx]
    simp only [_root_.neg_apply, ContinuousLinearMap.id_apply, smul_sub, mul_smul_comm,
      smul_mul_assoc, sub_mul, mul_sub, neg_mul, smul_neg, neg_sub]
    abel
  obtain ⟨C, -, hC⟩ := hk.exists_norm_le
  refine of_fderiv_apply ((Basis.singleton Unit ℝ).prod (finBasis ℝ Y)) hO hW hC ?_
  rintro (⟨⟩ | e)
  · refine (((hα (1, 0)).mul hk).add ((hdα (1, 0)).mul hkU')).clm
      (-ContinuousLinearMap.id ℝ 𝔸) |>.congr fun n x hx => ?_
    simp only [Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      Basis.singleton_apply]
    rw [hdW n _ x hx, heq n x hx, heq' n x hx]
    simp only [_root_.neg_apply, ContinuousLinearMap.id_apply, smul_sub, mul_smul_comm,
      smul_mul_assoc, sub_mul, mul_sub, neg_mul, smul_neg]
    abel
  simp only [Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply]
  set v : ℝ × Y := (0, finBasis ℝ Y e)
  set F := fun n => transportCurvature (α n) ((1 : ℝ), (0 : Y)) v
  set F' := fun n => transportCurvature (α' n) ((1 : ℝ), (0 : Y)) v
  have hZ' : IsBoundedFamily k (fun n x => _root_.fderiv ℝ (U' n) x v + α' n x v * U' n x)
      (Ioo t₁ t₂ ×ˢ Ω) := (hU'.fderiv_apply v).add ((hα' v).mul hkU')
  have hY : IsBoundedFamily k (fun n x => c n • (_root_.fderiv ℝ (U' n) x v + α' n x v * U' n x -
      (_root_.fderiv ℝ (U n) x v + α n x v * U n x))) (Ioo t₁ t₂ ×ˢ Ω) := by
    refine of_linearEquation hΩ ht (fun n => ((hZ'.contDiffOn n).sub
        ((((hU n).fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const).add
          (((hα v).contDiffOn n).mul (hU n)))).const_smul (c n)) (hα (1, 0))
      (h := fun n x => -(c n • (α' n x (1, 0) - α n x (1, 0))) *
          (_root_.fderiv ℝ (U' n) x v + α' n x v * U' n x) +
        (c n • (F' n x - F n x) * U' n x + F n x * (c n • (U' n x - U n x))))
      ((((hdα (1, 0)).clm (-ContinuousLinearMap.id ℝ 𝔸)).mul hZ').add
        (((hdF _).mul hkU').add ((hF _).mul hk)))
      (((h0.fderiv_apply (finBasis ℝ Y e)).add ((((hdα v).mul hkU').slice hΩ ht).add
        (((hα v).mul hk).slice hΩ ht))).congr fun n y hy => ?_) fun n x hx => ?_
    · dsimp only
      rw [fderiv_slice (f := fun z => c n • (U' n z - U n z)) (hd hW n ⟨ht, hy⟩),
        hdW n _ _ ⟨ht, hy⟩]
      simp only [v, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub]
      abel
    have hZ : ∀ {f : ι → ℝ × Y → 𝔸} {β : ι → ℝ × Y → ℝ × Y →L[ℝ] 𝔸}
        (_ : ∀ n, ContDiffOn ℝ ∞ (f n) (Ioo t₁ t₂ ×ˢ Ω))
        (_ : ∀ w n, ContDiffOn ℝ ∞ (fun z => β n z w) (Ioo t₁ t₂ ×ˢ Ω)),
        ContDiffOn ℝ ∞ (fun z => _root_.fderiv ℝ (f n) z v + β n z v * f n z)
          (Ioo t₁ t₂ ×ˢ Ω) := fun hf hβ =>
      (((hf n).fderiv_of_isOpen hO le_rfl).clm_apply contDiffOn_const).add ((hβ v n).mul (hf n))
    have d' : DifferentiableAt ℝ
        (fun z => _root_.fderiv ℝ (U' n) z v + α' n z v * U' n z) x :=
      ((hZ hU'.contDiffOn fun w => (hα' w).contDiffOn).differentiableOn
        (by simp)).differentiableAt (hO.mem_nhds hx)
    have d : DifferentiableAt ℝ (fun z => _root_.fderiv ℝ (U n) z v + α n z v * U n z) x :=
      ((hZ hU fun w => (hα w).contDiffOn).differentiableOn
        (by simp)).differentiableAt (hO.mem_nhds hx)
    rw [fderiv_fun_const_smul (d'.fun_sub d), _root_.smul_apply, fderiv_fun_sub d' d,
      _root_.sub_apply,
      fderiv_covariant hO (hU'.contDiffOn n) (fun w => (hα' w).contDiffOn n) (heq' n) hx v,
      fderiv_covariant hO (hU n) (fun w => (hα w).contDiffOn n) (heq n) hx v]
    simp only [F, F', smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub, mul_add,
      neg_mul, smul_neg, neg_sub]
    abel
  refine ((hY.sub ((hdα v).mul hkU')).sub ((hα v).mul hk)).congr fun n x hx => ?_
  rw [hdW n _ x hx]
  simp only [smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub]
  abel

omit [FiniteDimensional ℝ Y] in
/-- **Scaled differences of unitary transports.**  They are uniformly bounded when their values at
one time and the scaled differences of the coefficients are, with no bound on the coefficients. -/
theorem of_unitary_transport_sub [StarRing 𝔸] [CStarRing 𝔸] (hΩ : IsOpen Ω)
    (ht : t₀ ∈ Ioo t₁ t₂) (c : ι → ℝ) {a a' : ι → ℝ × Y → 𝔸}
    (hU : ∀ n, ContDiffOn ℝ ∞ (U n) (Ioo t₁ t₂ ×ˢ Ω))
    (hU' : ∀ n, ContDiffOn ℝ ∞ (U' n) (Ioo t₁ t₂ ×ˢ Ω))
    (hu : ∀ n, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω, U n x ∈ unitary 𝔸)
    (hu' : ∀ n, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω, U' n x ∈ unitary 𝔸)
    (ha : ∀ n, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω, star (a n x) = -a n x) {D D₀ : ℝ}
    (hda : ∀ n, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω, ‖c n • (a' n x - a n x)‖ ≤ D)
    (h0 : ∀ n, ∀ y ∈ Ω, ‖c n • (U' n (t₀, y) - U n (t₀, y))‖ ≤ D₀)
    (heq : ∀ n, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω, _root_.fderiv ℝ (U n) x (1, 0) = -a n x * U n x)
    (heq' : ∀ n, ∀ x ∈ Ioo t₁ t₂ ×ˢ Ω, _root_.fderiv ℝ (U' n) x (1, 0) = -a' n x * U' n x) :
    IsBoundedFamily 0 (fun n x => c n • (U' n x - U n x)) (Ioo t₁ t₂ ×ˢ Ω) := by
  have hO : IsOpen (Ioo t₁ t₂ ×ˢ Ω) := isOpen_Ioo.prod hΩ
  have : StarModule ℝ 𝔸 :=
    ⟨fun r z => by simpa using map_real_smul (starAddEquiv : 𝔸 ≃+ 𝔸) continuous_star r z⟩
  refine of_norm_le hO (fun n => ((hU' n).sub (hU n)).const_smul (c n)) (C := D₀ + D * (t₂ - t₁))
    fun n x hx => ?_
  obtain ⟨t, y⟩ := x
  obtain ⟨ht', hy⟩ := hx
  have hmem : ∀ s ∈ uIcc t₀ t, (s, y) ∈ Ioo t₁ t₂ ×ˢ Ω := fun s hs =>
    ⟨(convex_Ioo (𝕜 := ℝ) t₁ t₂).segment_subset ht ht' (by rwa [segment_eq_uIcc]), hy⟩
  set p : ℝ → 𝔸 := fun s => c n • (star (U n (s, y)) * U' n (s, y) - 1)
  have hp : ∀ s ∈ uIcc t₀ t, U n (s, y) * p s = c n • (U' n (s, y) - U n (s, y)) := fun s hs => by
    simp only [p, mul_smul_comm, mul_sub, mul_one, ← mul_assoc,
      Unitary.mul_star_self_of_mem (hu n _ (hmem s hs)), one_mul]
  have hder : ∀ s ∈ uIcc t₀ t, HasDerivWithinAt p
      (c n • (star (U n (s, y)) * ((a n (s, y) - a' n (s, y)) * U' n (s, y)))) (uIcc t₀ t) s :=
    fun s hs => by
      have hd : ∀ {f : ι → ℝ × Y → 𝔸} (_ : ∀ n, ContDiffOn ℝ ∞ (f n) (Ioo t₁ t₂ ×ˢ Ω)),
          DifferentiableAt ℝ (f n) (s, y) := fun hf =>
        ((hf n).differentiableOn (by simp)).differentiableAt (hO.mem_nhds (hmem s hs))
      refine ((((((hasDerivAt_line (hd hU)).star.mul
        (hasDerivAt_line (hd hU'))).sub_const 1)).fun_const_smul (c n)).congr_deriv
          ?_).hasDerivWithinAt
      rw [heq n _ (hmem s hs), heq' n _ (hmem s hs), star_mul, star_neg, ha n _ (hmem s hs),
        neg_neg]
      congr 1
      noncomm_ring
  have hb := (convex_uIcc t₀ t).norm_image_sub_le_of_norm_hasDerivWithin_le hder (C := D)
    (fun s hs => by
      rw [← mul_smul_comm, ← smul_mul_assoc,
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu n _ (hmem s hs))),
        CStarRing.norm_mul_mem_unitary _ (hu' n _ (hmem s hs)), ← norm_neg, ← smul_neg, neg_sub]
      exact hda n _ (hmem s hs)) left_mem_uIcc right_mem_uIcc
  have h1 := hp t right_mem_uIcc
  have h2 := hp t₀ left_mem_uIcc
  have hn : ∀ s ∈ uIcc t₀ t, ‖p s‖ = ‖c n • (U' n (s, y) - U n (s, y))‖ := fun s hs => by
    rw [← hp s hs, CStarRing.norm_mem_unitary_mul _ (hu n _ (hmem s hs))]
  have hlen : ‖t - t₀‖ ≤ t₂ - t₁ := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
  rw [← hn t right_mem_uIcc]
  refine (norm_le_insert' _ (p t₀)).trans (add_le_add ?_ (hb.trans ?_))
  · rw [hn t₀ left_mem_uIcc]
    exact h0 n y hy
  · exact mul_le_mul_of_nonneg_left hlen ((norm_nonneg _).trans (hda n _ (hmem t₀ left_mem_uIcc)))

end IsBoundedFamily

end GaugeAnalysis
