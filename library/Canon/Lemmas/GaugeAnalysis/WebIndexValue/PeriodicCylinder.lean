/-
Smooth functions on the product of the line and a torus that decay with all derivatives.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Canon.Lemmas.Analysis.EllipticTorus.Embedding

/-!
# Decaying periodic functions on the cylinder over a torus

For functions on `ℝ × (ι → ℝ)`, periodic in the second variable, whose derivatives of every order
decay like `exp (-δ |t|)`: the calculus of the directional derivatives, the coefficients at each
time, their derivatives in time and their decay in the lattice, and the Fourier series in the
second variable of a family of decaying functions of the time.

## Main definitions

* `GaugeAnalysis.WebIndexValue.IsDecaying`, `GaugeAnalysis.WebIndexValue.IsSlicePeriodic`,
  `GaugeAnalysis.WebIndexValue.sliceCoeff`, `GaugeAnalysis.WebIndexValue.dirDeriv`.

## Main results

* `GaugeAnalysis.WebIndexValue.hasDerivAt_sliceCoeff`: coefficients commute with the time derivative.
* `GaugeAnalysis.WebIndexValue.exists_sliceCoeff_bound`: they decay in the lattice and in time.
* `GaugeAnalysis.WebIndexValue.exists_isDecaying_series`: sums of series decay.
-/

open MeasureTheory Set EllipticTorus
open scoped ContDiff

noncomputable section

namespace GaugeAnalysis.WebIndexValue

variable {ι : Type*} [Fintype ι] {δ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- All derivatives decay exponentially in the time. -/
def IsDecaying (δ : ℝ) (f : ℝ × P → E) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k, ∃ C, ∀ p, ‖iteratedFDeriv ℝ k f p‖ ≤ C * Real.exp (-δ * |p.1|)

/-- The derivative in a fixed direction. -/
def dirDeriv (v : ℝ × P) (f : ℝ × P → E) : ℝ × P → E := fun p => fderiv ℝ f p v

theorem IsDecaying.contDiff {f : ℝ × P → E} (hf : IsDecaying δ f) : ContDiff ℝ ∞ f := hf.1

/-- A decaying function is bounded by an exponential. -/
theorem IsDecaying.exists_bound {f : ℝ × P → E} (hf : IsDecaying δ f) :
    ∃ C, ∀ p, ‖f p‖ ≤ C * Real.exp (-δ * |p.1|) := by
  obtain ⟨C, hC⟩ := hf.2 0
  exact ⟨C, fun p => by simpa using hC p⟩

/-- A slower rate is allowed. -/
theorem IsDecaying.mono {f : ℝ × P → E} (hf : IsDecaying δ f) {δ' : ℝ} (h : δ' ≤ δ) :
    IsDecaying δ' f := by
  refine ⟨hf.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨C, fun p => (hC p).trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
  · exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg p.1])
  · exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC p)) (Real.exp_pos _)

/-- Directional derivatives decay. -/
theorem IsDecaying.dirDeriv {f : ℝ × P → E} (hf : IsDecaying δ f) (v : ℝ × P) :
    IsDecaying δ (dirDeriv v f) := by
  refine ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 (k + 1)
  refine ⟨‖ContinuousLinearMap.apply ℝ E v‖ * C, fun p => ?_⟩
  refine ((ContinuousLinearMap.apply ℝ E v).norm_iteratedFDeriv_comp_left
    ((hf.1.fderiv_right (m := ∞) (by simp)).contDiffAt (x := p))
    (by exact_mod_cast le_top)).trans ?_
  rw [norm_iteratedFDeriv_fderiv, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _)

/-- Iterated directional derivatives decay. -/
theorem IsDecaying.iterate_dirDeriv {f : ℝ × P → E} (hf : IsDecaying δ f) (v : ℝ × P) (k : ℕ) :
    IsDecaying δ ((WebIndexValue.dirDeriv v)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.dirDeriv v

/-- Linear maps keep decay. -/
theorem IsDecaying.clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ × P → E} (hf : IsDecaying δ f) : IsDecaying δ fun p => L (f p) := by
  refine ⟨L.contDiff.comp hf.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨‖L‖ * C, fun p => (L.norm_iteratedFDeriv_comp_left hf.1.contDiffAt
    (by exact_mod_cast le_top)).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC p) (norm_nonneg _)

/-- Sums decay. -/
theorem IsDecaying.add {f g : ℝ × P → E} (hf : IsDecaying δ f) (hg : IsDecaying δ g) :
    IsDecaying δ fun p => f p + g p := by
  refine ⟨hf.1.add hg.1, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  obtain ⟨D, hD⟩ := hg.2 k
  refine ⟨C + D, fun p => ?_⟩
  rw [show (fun p => f p + g p) = f + g from rfl, iteratedFDeriv_add_apply
    (hf.1.contDiffAt.of_le (by exact_mod_cast le_top))
    (hg.1.contDiffAt.of_le (by exact_mod_cast le_top)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC p) (hD p))

/-- Negatives decay. -/
theorem IsDecaying.neg {f : ℝ × P → E} (hf : IsDecaying δ f) : IsDecaying δ fun p => -f p := by
  simpa using hf.clm_comp (-ContinuousLinearMap.id ℝ E)

/-- Differences decay. -/
theorem IsDecaying.sub {f g : ℝ × P → E} (hf : IsDecaying δ f) (hg : IsDecaying δ g) :
    IsDecaying δ fun p => f p - g p := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Composition with a linear map that scales the time keeps decay, at the scaled rate. -/
theorem IsDecaying.comp_linear {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {f : ℝ × P → E} (hf : IsDecaying δ f) (L : ℝ × Q →L[ℝ] ℝ × P) {r : ℝ}
    (hr : ∀ p, (L p).1 = r * p.1) : IsDecaying (δ * |r|) fun p => f (L p) := by
  refine ⟨hf.1.comp L.contDiff, fun k => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨C * ‖L‖ ^ k, fun p => ?_⟩
  rw [show (fun p => f (L p)) = f ∘ L from rfl,
    L.iteratedFDeriv_comp_right hf.1 p (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    show -(δ * |r|) * |p.1| = -δ * |(L p).1| by rw [hr, abs_mul]; ring, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (pow_nonneg (norm_nonneg _) _)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Periodicity in the second variable. -/
def IsSlicePeriodic (f : ℝ × (ι → ℝ) → E) : Prop := ∀ t, IsPeriodic fun x => f (t, x)

omit [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Compositions keep periodicity. -/
theorem IsSlicePeriodic.comp {f : ℝ × (ι → ℝ) → E} (hf : IsSlicePeriodic f) (L : E → F) :
    IsSlicePeriodic fun p => L (f p) := fun t x n => congrArg L (hf t x n)

/-- Derivatives of periodic functions are periodic. -/
theorem IsSlicePeriodic.dirDeriv {f : ℝ × (ι → ℝ) → E} (hf : IsSlicePeriodic f)
    (v : ℝ × (ι → ℝ)) : IsSlicePeriodic (dirDeriv v f) := fun t x n => by
  have e : (fun p => f (p + (0, fun i => (n i : ℝ)))) = f := funext fun ⟨s, y⟩ => by
    simpa using hf s y n
  show fderiv ℝ f _ v = fderiv ℝ f (t, x) v
  conv_rhs => rw [← e, fderiv_comp_add_right]
  simp

variable {f : ℝ × (ι → ℝ) → ℂ}

/-- The coefficient at each time. -/
def sliceCoeff (f : ℝ × (ι → ℝ) → ℂ) (n : ι → ℤ) (t : ℝ) : ℂ := coeff (fun x => f (t, x)) n

/-- Slices of smooth functions are smooth. -/
theorem contDiff_slice (hf : IsDecaying δ f) (t : ℝ) : ContDiff ℝ ∞ fun x => f (t, x) :=
  hf.1.comp (contDiff_const.prodMk contDiff_id)

/-- The coefficient is bounded by the bound of the function. -/
theorem norm_sliceCoeff_le {C : ℝ} (hC : ∀ p, ‖f p‖ ≤ C * Real.exp (-δ * |p.1|)) (n : ι → ℤ)
    (t : ℝ) : ‖sliceCoeff f n t‖ ≤ C * Real.exp (-δ * |t|) :=
  norm_coeff_le (fun x _ => hC (t, x)) n

/-- Coefficients commute with the derivative in time. -/
theorem hasDerivAt_sliceCoeff (hδ : 0 ≤ δ) (hf : IsDecaying δ f) (n : ι → ℤ) (t : ℝ) :
    HasDerivAt (sliceCoeff f n) (sliceCoeff (dirDeriv (1, 0) f) n t) t := by
  obtain ⟨C, hC⟩ := (hf.dirDeriv (1, 0)).exists_bound
  have hC0 : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (hC (0, 0))
  have hd : ∀ (s : ℝ) (x : ι → ℝ), HasDerivAt (fun r => f (r, x)) (dirDeriv (1, 0) f (s, x)) s :=
    fun s x => ((hf.1.differentiable (by simp)) (s, x)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
  have hcont : ∀ {g : ℝ × (ι → ℝ) → ℂ}, IsDecaying δ g → ∀ s,
      Continuous fun x => character (-n) x • g (s, x) := fun hg s =>
    (contDiff_character (-n) (k := 0)).continuous.smul (contDiff_slice hg s).continuous
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => C)
    (F := fun s x => character (-n) x • f (s, x))
    (F' := fun s x => character (-n) x • dirDeriv (1, 0) f (s, x)) Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hcont hf s).aestronglyMeasurable)
    (integrableOn_unitCube (hcont hf t)) (hcont (hf.dirDeriv _) t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s _ => by
      rw [norm_smul, norm_character, one_mul]
      exact (hC (s, x)).trans (mul_le_of_le_one_right hC0
        (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s]))))
    (integrableOn_const (by simp [volume_unitCube]))
    (Filter.Eventually.of_forall fun x s _ => (hd s x).const_mul (character (-n) x))).2

/-- Iterated derivatives of a coefficient are coefficients. -/
theorem iteratedDeriv_sliceCoeff (hδ : 0 ≤ δ) (hf : IsDecaying δ f) (n : ι → ℤ) (k : ℕ) :
    iteratedDeriv k (sliceCoeff f n) = sliceCoeff ((dirDeriv (1, 0))^[k] f) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun t => (hasDerivAt_sliceCoeff hδ (hf.iterate_dirDeriv _ k) n t).deriv

/-- Coefficients are smooth in time. -/
theorem contDiff_sliceCoeff (hδ : 0 ≤ δ) (hf : IsDecaying δ f) (n : ι → ℤ) :
    ContDiff ℝ ∞ (sliceCoeff f n) := by
  refine contDiff_of_differentiable_iteratedDeriv fun m _ => ?_
  rw [iteratedDeriv_sliceCoeff hδ hf]
  exact fun t => (hasDerivAt_sliceCoeff hδ (hf.iterate_dirDeriv _ m) n t).differentiableAt

/-- The coefficient of a derivative along the torus. -/
theorem sliceCoeff_dirDeriv_snd (hf : IsDecaying δ f) (hp : IsSlicePeriodic f) (v : ι → ℝ)
    (n : ι → ℤ) (t : ℝ) :
    sliceCoeff (dirDeriv (0, v) f) n t =
      (2 * Real.pi * Complex.I * ∑ i, (n i : ℂ) * (v i : ℂ)) * sliceCoeff f n t := by
  have e : (fun x => dirDeriv (0, v) f (t, x)) = fun x => fderiv ℝ (fun y => f (t, y)) x v :=
    funext fun x => by
      have h := ((hf.1.differentiable (by simp)) (t, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      rw [show (fun y => f (t, y)) = f ∘ fun y => (t, y) from rfl, h.fderiv]
      simp [WebIndexValue.dirDeriv]
  rw [sliceCoeff, e, coeff_fderiv_apply (hp t) ((contDiff_slice hf t).of_le (by simp))]
  rfl

/-- The coefficients decay in the lattice and in time. -/
theorem exists_sliceCoeff_bound (r : ℕ) :
    ∀ {f : ℝ × (ι → ℝ) → ℂ}, IsDecaying δ f → IsSlicePeriodic f →
      ∃ C, ∀ n t, weight n ^ r * ‖sliceCoeff f n t‖ ≤ C * Real.exp (-δ * |t|) := by
  classical
  induction r with
  | zero =>
    intro f hf _
    obtain ⟨C, hC⟩ := hf.exists_bound
    exact ⟨C, fun n t => by simpa using norm_sliceCoeff_le hC n t⟩
  | succ r ih =>
    intro f hf hp
    obtain ⟨C, hC⟩ := ih hf hp
    choose D hD using fun i : ι => ih (hf.dirDeriv (0, Pi.single i 1))
      (hp.dirDeriv (0, Pi.single i 1))
    refine ⟨C + ∑ i, D i, fun n t => ?_⟩
    have hi : ∀ i, |(n i : ℝ)| * (weight n ^ r * ‖sliceCoeff f n t‖) ≤
        D i * Real.exp (-δ * |t|) := fun i => by
      have h := hD i n t
      rw [sliceCoeff_dirDeriv_snd hf hp] at h
      simp only [Pi.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
        Complex.ofReal_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos] at h
      refine le_trans ?_ h
      have h0 : 0 ≤ |(n i : ℝ)| * (weight n ^ r * ‖sliceCoeff f n t‖) :=
        mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (weight_pos n).le _) (norm_nonneg _))
      calc |(n i : ℝ)| * (weight n ^ r * ‖sliceCoeff f n t‖)
          ≤ 2 * Real.pi * (|(n i : ℝ)| * (weight n ^ r * ‖sliceCoeff f n t‖)) :=
            le_mul_of_one_le_left h0 (by linarith [Real.two_le_pi])
        _ = _ := by ring
    calc weight n ^ (r + 1) * ‖sliceCoeff f n t‖
        = weight n ^ r * ‖sliceCoeff f n t‖ +
            ∑ i, |(n i : ℝ)| * (weight n ^ r * ‖sliceCoeff f n t‖) := by
          rw [← Finset.sum_mul, pow_succ, weight]; ring
      _ ≤ C * Real.exp (-δ * |t|) + ∑ i, D i * Real.exp (-δ * |t|) :=
          add_le_add (hC n t) (Finset.sum_le_sum fun i _ => hi i)
      _ = (C + ∑ i, D i) * Real.exp (-δ * |t|) := by rw [add_mul, Finset.sum_mul]

/-- A series of decaying terms decays. -/
theorem exists_isDecaying_series {α : Type*} [Countable α] (hδ : 0 ≤ δ)
    {g : α → ℝ × P → E} [CompleteSpace E] (hg : ∀ a, ContDiff ℝ ∞ (g a))
    (hb : ∀ k, ∃ v : α → ℝ, Summable v ∧
      ∀ a p, ‖iteratedFDeriv ℝ k (g a) p‖ ≤ v a * Real.exp (-δ * |p.1|)) :
    IsDecaying δ (fun p => ∑' a, g a p) ∧
      ∀ p k, iteratedFDeriv ℝ k (fun q => ∑' a, g a q) p = ∑' a, iteratedFDeriv ℝ k (g a) p := by
  choose v hv hvb using hb
  have hv0 : ∀ k a, 0 ≤ v k a := fun k a => by
    simpa using (norm_nonneg _).trans (hvb k a (0, 0))
  have hb' : ∀ (k : ℕ) (a : α) p, ((k : ℕ∞) ≤ ⊤) → ‖iteratedFDeriv ℝ k (g a) p‖ ≤ v k a :=
    fun k a p _ => (hvb k a p).trans (mul_le_of_le_one_right (hv0 k a)
      (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg p.1])))
  have e : ∀ p k, iteratedFDeriv ℝ k (fun q => ∑' a, g a q) p =
      ∑' a, iteratedFDeriv ℝ k (g a) p := fun p k =>
    iteratedFDeriv_tsum_apply hg (fun k _ => hv k) hb' le_top p
  refine ⟨⟨contDiff_tsum hg (fun k _ => hv k) hb', fun k => ⟨∑' a, v k a, fun p => ?_⟩⟩, e⟩
  rw [e, ← tsum_mul_right]
  exact tsum_of_norm_bounded ((hv k).mul_right _).hasSum fun a => hvb k a p

end GaugeAnalysis.WebIndexValue

end
