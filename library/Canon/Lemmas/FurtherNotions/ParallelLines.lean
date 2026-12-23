/-
A parallel family of lines of functions is determined by its line at one time.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

/-!
# Parallel lines of functions

Spaces `V t` of functions of one finite dimension vary with the time `t`, and `A t` are operators
on functions.  A family `F` of non-zero functions in the `V t` is a parallel line when its
derivative is `A t (F t)` up to a multiple of `F t`.  If a parallel line passes through every vector
of every `V t`, then two of them that agree at one time agree at all times.

No continuity of the operators or of the multiples is assumed: near a time the coefficients of a
parallel line in a frame of parallel lines satisfy equations of order one, whose multiples are those
of the frame, and these cancel against the coefficients of the line through a sum of two vectors.

## Main results

* `FurtherNotions.ParallelLines.eq_smul`: parallel lines that agree at one time agree at all times.
-/

open Filter Topology Matrix

noncomputable section

namespace FurtherNotions.ParallelLines

variable {P ι : Type*}

/-- Independent functions have an invertible matrix of values at some points. -/
theorem exists_det_ne_zero [Fintype ι] [DecidableEq ι] {b : ι → P → ℂ}
    (hb : LinearIndependent ℂ b) : ∃ p : ι → P, (Matrix.of fun i j => b i (p j)).det ≠ 0 := by
  have htop : Submodule.span ℂ (Set.range fun (p : P) (i : ι) => b i p) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h0 : ∑ i, f (fun j => if i = j then 1 else 0) • b i = 0 := funext fun p => by
      have h := hker (Submodule.subset_span ⟨p, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at h
      exact (Finset.sum_apply _ _ _).trans
        ((Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h)
    refine hf (LinearMap.ext fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Fintype.linearIndependent_iff.1 hb _ h0 i, smul_zero]
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range fun (p : P) (i : ι) => b i p)
  rw [htop] at hspan
  let B : Module.Basis s ℂ (ι → ℂ) := .mk hli (by rw [Subtype.range_coe, hspan])
  let e : ι ≃ s := (Pi.basisFun ℂ ι).indexEquiv B
  choose p hp using fun j : ι => hs (e j).2
  refine ⟨p, fun h0 => ?_⟩
  have hcol : LinearIndependent ℂ (Matrix.of fun i j => b i (p j)).col := by
    have h := hli.comp e e.injective
    rwa [← show (fun j i => b i (p j)) = Subtype.val ∘ e from funext hp] at h
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_cols_iff_isUnit.1 hcol)).ne_zero h0

/-- The determinant of a matrix of differentiable functions is differentiable. -/
theorem differentiableAt_det [Fintype ι] [DecidableEq ι] {M : ℝ → Matrix ι ι ℂ} {t : ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun τ => M τ i j) t) :
    DifferentiableAt ℝ (fun τ => (M τ).det) t := by
  simp only [Matrix.det_apply]
  exact DifferentiableAt.fun_sum fun σ _ =>
    (DifferentiableAt.fun_finsetProd fun i _ => hM _ _).const_smul _

variable (V : ℝ → Submodule ℂ (P → ℂ)) (A : ℝ → (P → ℂ) →ₗ[ℂ] (P → ℂ))

/-- The non-zero functions `F t` in the spaces `V t` give a parallel line: at every time the
derivative of `F` is `A t (F t)` up to a multiple of `F t`. -/
def IsParallelLine (F : ℝ → P → ℂ) : Prop :=
  (∀ t, F t ∈ V t ∧ F t ≠ 0) ∧
    ∀ t, ∃ a : ℂ, ∀ p, HasDerivAt (fun τ => F τ p) (A t (F t) p + a * F t p) t

variable {V A}

/-- Parallel lines that are independent at `t₀` are a frame near `t₀`, in which the coefficients of
every parallel line satisfy equations of order one. -/
theorem exists_coefficients [Fintype ι] [DecidableEq ι] {E : ι → ℝ → P → ℂ}
    (hE : ∀ i, IsParallelLine V A (E i)) {t₀ : ℝ} (hli : LinearIndependent ℂ fun i => E i t₀)
    (hfd : ∀ t, FiniteDimensional ℂ (V t)) (hdim : ∀ t, Module.finrank ℂ (V t) = Fintype.card ι) :
    ∃ (U : Set ℝ) (a : ι → ℝ → ℂ), IsOpen U ∧ t₀ ∈ U ∧
      (∀ t ∈ U, LinearIndependent ℂ fun i => E i t) ∧
      ∀ G, IsParallelLine V A G → ∃ (f : ι → ℝ → ℂ) (b : ℝ → ℂ), ∀ t ∈ U,
        G t = ∑ i, f i t • E i t ∧ ∀ i, HasDerivAt (f i) ((b t - a i t) * f i t) t := by
  obtain ⟨p, hp⟩ := exists_det_ne_zero hli
  choose a ha using fun i => (hE i).2
  let M : ℝ → Matrix ι ι ℂ := fun t => Matrix.of fun i j => E i t (p j)
  have hM : ∀ t i j, DifferentiableAt ℝ (fun τ => M τ i j) t := fun t i j =>
    (ha i t (p j)).differentiableAt
  have hind : ∀ t, (M t).det ≠ 0 → LinearIndependent ℂ fun i => E i t := fun t ht => by
    refine Fintype.linearIndependent_iff.2 fun c hc => congrFun ?_
    refine Matrix.eq_zero_of_vecMul_eq_zero ht (funext fun j => ?_)
    have := congrFun hc (p j)
    rwa [Finset.sum_apply] at this
  refine ⟨{t | (M t).det ≠ 0}, a, ?_, hp, hind, fun G hG => ?_⟩
  · exact isOpen_ne_fun
      (continuous_iff_continuousAt.2 fun t => (differentiableAt_det (hM t)).continuousAt)
      continuous_const
  choose b hb using hG.2
  let f : ι → ℝ → ℂ := fun i t => ((M t).updateRow i fun j => G t (p j)).det / (M t).det
  have hf : ∀ t, (M t).det ≠ 0 → G t = ∑ i, f i t • E i t := fun t ht => by
    have hspan : Submodule.span ℂ (Set.range fun i => E i t) = V t :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => ((hE i).1 t).1))
        ((finrank_span_eq_card (hind t ht)).trans (hdim t).symm)
    have hmem := (hG.1 t).1
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    have hg : (fun j => G t (p j)) = (M t)ᵀ *ᵥ c := funext fun j => by
      rw [← hc, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have key : ∀ i, f i t = c i := fun i => by
      have : ((M t).updateRow i fun j => G t (p j)).det = (M t).det * c i := by
        rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec, hg,
          Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
          Matrix.one_mulVec]
        rfl
      exact (congrArg (· / (M t).det) this).trans (mul_div_cancel_left₀ _ ht)
    simp only [key, hc]
  have hfd' : ∀ t, (M t).det ≠ 0 → ∀ i, DifferentiableAt ℝ (f i) t := fun t ht i => by
    refine (differentiableAt_det fun i' j => ?_).fun_div (differentiableAt_det (hM t)) ht
    rcases eq_or_ne i' i with rfl | hne
    · simpa using (hb t (p j)).differentiableAt
    · simpa [Matrix.updateRow_ne hne] using hM t i' j
  refine ⟨f, b, fun t ht => ⟨hf t ht, fun i => ?_⟩⟩
  have hnear : ∀ᶠ τ in 𝓝 t, (M τ).det ≠ 0 :=
    (differentiableAt_det (hM t)).continuousAt.eventually_ne ht
  have h0 : ∑ i, (deriv (f i) t - (b t - a i t) * f i t) • E i t = 0 := funext fun x => by
    have h1 : HasDerivAt (fun τ => G τ x)
        (∑ i, (deriv (f i) t * E i t x + f i t * (A t (E i t) x + a i t * E i t x))) t := by
      refine (HasDerivAt.fun_sum fun i _ =>
        (hfd' t ht i).hasDerivAt.mul (ha i t x)).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with τ hτ
      rw [hf τ hτ, Finset.sum_apply]
      rfl
    have h2 := h1.unique (hb t x)
    rw [hf t ht, map_sum] at h2
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 ⊢
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h1 := Fintype.linearIndependent_iff.1 (hind t ht) _ h0 i
  rw [← sub_eq_zero.1 h1]
  exact (hfd' t ht i).hasDerivAt

/-- Where a parallel line passes through every vector, the lines of those that agree at a time with
one of a frame agree with it near that time. -/
theorem eventually_eq_smul_frame [Fintype ι] [DecidableEq ι]
    (hex : ∀ t, ∀ s ∈ V t, s ≠ 0 → ∃ F, IsParallelLine V A F ∧ F t = s)
    (hfd : ∀ t, FiniteDimensional ℂ (V t)) (hdim : ∀ t, Module.finrank ℂ (V t) = Fintype.card ι)
    {E : ι → ℝ → P → ℂ} (hE : ∀ i, IsParallelLine V A (E i)) {t₀ : ℝ}
    (hli : LinearIndependent ℂ fun i => E i t₀) {G : ℝ → P → ℂ} (hG : IsParallelLine V A G) (i₀ : ι)
    (h₀ : ∃ c : ℂ, G t₀ = c • E i₀ t₀) : ∀ᶠ t in 𝓝 t₀, ∃ c : ℂ, G t = c • E i₀ t := by
  obtain ⟨c, hc⟩ := h₀
  have huniq : ∀ x y : ι → ℂ, ∑ i, x i • E i t₀ = ∑ i, y i • E i t₀ → x = y := fun x y h =>
    funext fun i => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hli (fun i => x i - y i)
      (by simp [sub_smul, h]) i)
  have hne : ∀ i, E i₀ t₀ + E i t₀ ≠ 0 := fun i e => by
    have := congrFun (huniq (Pi.single i₀ 1 + Pi.single i 1) 0 (by simpa [add_smul,
      Finset.sum_add_distrib, Pi.single_apply] using e)) i₀
    rcases eq_or_ne i₀ i with rfl | h
    · simp at this
    · simp [h] at this
  choose S hS hS₀ using fun i => hex t₀ _ (add_mem ((hE i₀).1 t₀).1 ((hE i).1 t₀).1) (hne i)
  obtain ⟨U, a, hU, ht₀, hind, hco⟩ := exists_coefficients hE hli hfd hdim
  obtain ⟨f, b, hf⟩ := hco G hG
  choose s d hs using fun i => hco (S i) (hS i)
  have hf₀ : (fun i => f i t₀) = Pi.single i₀ c := huniq _ _ (by
    rw [← (hf t₀ ht₀).1, hc]
    simp [Pi.single_apply])
  have hs₀ : ∀ i, (fun j => s i j t₀) = Pi.single i₀ 1 + Pi.single i 1 := fun i => huniq _ _ (by
    rw [← (hs i t₀ ht₀).1, hS₀]
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply])
  have hc₀ : f i₀ t₀ ≠ 0 := by
    rw [congrFun hf₀ i₀, Pi.single_eq_same]
    rintro rfl
    exact (hG.1 t₀).2 (by rw [hc, zero_smul])
  have hnear : ∀ᶠ t in 𝓝 t₀, t ∈ U ∧ f i₀ t ≠ 0 ∧ ∀ i, i ≠ i₀ → s i i₀ t ≠ 0 ∧ s i i t ≠ 0 := by
    refine (hU.eventually_mem ht₀).and ((((hf t₀ ht₀).2 i₀).continuousAt.eventually_ne hc₀).and
      (eventually_all.2 fun i => ?_))
    rcases eq_or_ne i i₀ with rfl | hi
    · exact .of_forall fun _ h => absurd rfl h
    · have h1 : s i i₀ t₀ ≠ 0 := by simp [congrFun (hs₀ i) i₀, hi.symm]
      have h2 : s i i t₀ ≠ 0 := by simp [congrFun (hs₀ i) i, hi]
      filter_upwards [((hs i t₀ ht₀).2 i₀).continuousAt.eventually_ne h1,
        ((hs i t₀ ht₀).2 i).continuousAt.eventually_ne h2] with t h1 h2 _ using ⟨h1, h2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  refine ⟨f i₀ t, ?_⟩
  rw [(hf t (hball t ht).1).1]
  refine Finset.sum_eq_single i₀ (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ _) h
  let φ : ℝ → ℂ := fun τ => f i τ * s i i₀ τ / (f i₀ τ * s i i τ)
  have hφ : ∀ τ ∈ Metric.ball t₀ ε, HasDerivAt φ 0 τ := fun τ hτ => by
    obtain ⟨hτU, h0, h⟩ := hball τ hτ
    obtain ⟨h1, h2⟩ := h i hi
    refine ((((hf τ hτU).2 i).mul ((hs i τ hτU).2 i₀)).div
      (((hf τ hτU).2 i₀).mul ((hs i τ hτU).2 i)) (mul_ne_zero h0 h2)).congr_deriv ?_
    simp only [Pi.mul_apply]
    field_simp
    ring
  have hconst : φ t = φ t₀ := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball t₀ ε).isPreconnected
    (fun τ hτ => (hφ τ hτ).differentiableAt.differentiableWithinAt)
    (fun τ hτ => (hφ τ hτ).deriv) ht (Metric.mem_ball_self hε)
  have hfi : f i t₀ = 0 := by simp [congrFun hf₀ i, hi]
  obtain ⟨-, h0, h⟩ := hball t ht
  obtain ⟨h1, h2⟩ := h i hi
  have : f i t = 0 := by simpa [φ, hfi, h0, h1, h2] using hconst
  rw [this, zero_smul]

/-- **Parallel lines that agree at one time agree at all times**, where one passes through every
vector of the spaces, which have one finite dimension. -/
theorem eq_smul (hex : ∀ t, ∀ s ∈ V t, s ≠ 0 → ∃ F, IsParallelLine V A F ∧ F t = s)
    (hfd : ∀ t, FiniteDimensional ℂ (V t)) {N : ℕ} (hdim : ∀ t, Module.finrank ℂ (V t) = N)
    {F G : ℝ → P → ℂ} (hF : IsParallelLine V A F) (hG : IsParallelLine V A G) {t₀ : ℝ}
    (h₀ : ∃ c : ℂ, G t₀ = c • F t₀) (t : ℝ) : ∃ c : ℂ, G t = c • F t := by
  classical
  have hcont : ∀ {F}, IsParallelLine V A F → ∀ p, Continuous fun t => F t p := fun hF p =>
    continuous_iff_continuousAt.2 fun t => let ⟨_, h⟩ := hF.2 t; (h p).continuousAt
  have hiff : ∀ t, (∃ c : ℂ, G t = c • F t) ↔ ∀ p q, G t p * F t q = G t q * F t p := fun t => by
    constructor
    · rintro ⟨c, hc⟩ p q
      simp only [hc, Pi.smul_apply, smul_eq_mul]
      ring
    · intro h
      obtain ⟨q, hq⟩ := Function.ne_iff.1 (hF.1 t).2
      exact ⟨G t q / F t q, funext fun p => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hq, h p q]⟩
  have hclosed : IsClosed {t | ∃ c : ℂ, G t = c • F t} := by
    simp only [hiff, Set.ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun q => isClosed_eq
      ((hcont hG p).mul (hcont hF q)) ((hcont hG q).mul (hcont hF p))
  have hopen : IsOpen {t | ∃ c : ℂ, G t = c • F t} := isOpen_iff_eventually.2 fun t₀ h₀ => by
    have := hfd t₀
    let v₀ : V t₀ := ⟨F t₀, (hF.1 t₀).1⟩
    have hs : LinearIndepOn ℂ id ({v₀} : Set (V t₀)) :=
      (linearIndepOn_singleton_iff ℂ).2 fun e => (hF.1 t₀).2 (congrArg Subtype.val e)
    let B := Module.Basis.extend hs
    let _ := FiniteDimensional.fintypeBasisIndex B
    choose E hE hE₀ using fun i => hex t₀ _ (B i).2 fun e => B.ne_zero i (Subtype.ext e)
    have hli : LinearIndependent ℂ fun i => E i t₀ := by
      simp only [hE₀]
      exact B.linearIndependent.map' (V t₀).subtype (Submodule.ker_subtype _)
    have hcard : ∀ t, Module.finrank ℂ (V t) = Fintype.card _ := fun t =>
      (hdim t).trans ((hdim t₀).symm.trans (Module.finrank_eq_card_basis B))
    let i₀ := (⟨v₀, Module.Basis.subset_extend hs rfl⟩ : hs.extend (Set.subset_univ _))
    have hi₀ : E i₀ t₀ = F t₀ :=
      (hE₀ i₀).trans (congrArg Subtype.val (Module.Basis.extend_apply_self hs i₀))
    have key : ∀ {H}, IsParallelLine V A H → (∃ c : ℂ, H t₀ = c • F t₀) →
        ∀ᶠ t in 𝓝 t₀, ∃ c : ℂ, H t = c • E i₀ t := fun hH h =>
      eventually_eq_smul_frame hex hfd hcard hE hli hH i₀ (hi₀ ▸ h)
    filter_upwards [key hF ⟨1, (one_smul _ _).symm⟩, key hG h₀] with t ⟨a, ha⟩ ⟨b, hb⟩
    have ha0 : a ≠ 0 := fun h => (hF.1 t).2 (by rw [ha, h, zero_smul])
    exact ⟨b * a⁻¹, by rw [hb, ha, smul_smul, inv_mul_cancel_right₀ ha0]⟩
  exact Set.eq_univ_iff_forall.1 (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, h₀⟩) t

end FurtherNotions.ParallelLines

end
