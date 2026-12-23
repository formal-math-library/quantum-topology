/-
Solutions of evolution equations whose limits have no eigenvalue near the imaginary axis.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.OrientationDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.PathGrowth
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.HyperbolicTerm
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Evolution equations with a gap

Let `T` be a solvable operator, and let `B(t)` be terms of order zero with limits at both ends of
the line.  If no eigenvalue of `-T + B` has a real part between `-η` and `η` for both limits, then
the solutions of the equation `x' - T x + B(t) x = 0` which grow with a rate less than `η` are paths
of vectors which decay exponentially in every order.

## Main definition

* `FurtherProofs.InstantonKnot.HasGap T η B`: no eigenvalue of `-T + B` has a real part between
  `-η` and `η`.

## Main results

* `FurtherProofs.InstantonKnot.HasGap.exists_isHyperbolic`: lower bounds.
* `FurtherProofs.InstantonKnot.HasGap.exists_pos`: there is a gap if no eigenvalue is imaginary.
* `FurtherProofs.InstantonKnot.HasGap.exists_solvesPath`: solutions decay.
-/

open Asymptotics Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (RegularOperator SolvableOperator)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S} {η : ℝ}
  {B₀ B₁ : Completion S →L[ℝ] Completion S}

/-- The bounded operator `B` and its adjoint act on the vectors, and no eigenvalue of `-T + B` has a
real part between `-η` and `η`. -/
def HasGap (T : End ℝ S) (η : ℝ) (B : Completion S →L[ℝ] Completion S) : Prop :=
  ∃ Q Q' : End ℝ S, (∀ v : S, B v = Q v) ∧ (∀ v : S, ContinuousLinearMap.adjoint B v = Q' v) ∧
    ∀ m τ x y, |m| ≤ η → IsWeakEigenvector (-T + Q') m τ x y → x = 0 ∧ y = 0

/-- Operators on the vectors with formal adjoints. -/
theorem hasGap_of_inner_eq {Q Q' : End ℝ S} (hB : ∀ v : S, B₀ v = Q v)
    (hQQ' : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q' w⟫)
    (h : ∀ m τ x y, |m| ≤ η → IsWeakEigenvector (-T + Q') m τ x y → x = 0 ∧ y = 0) :
    HasGap T η B₀ := by
  refine ⟨Q, Q', hB, fun v => ext_inner_left ℝ fun x => ?_, h⟩
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u => rw [ContinuousLinearMap.adjoint_inner_right, hB, Completion.inner_coe,
      Completion.inner_coe, hQQ']

/-- Paths which are bounded by exponentials at both ends. -/
theorem mem_weightedBounded_of_isBigO {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] {x : ℝ → X} (hx : Continuous x) {a b : ℝ}
    (h₀ : x =O[atBot] fun t => Real.exp (-a * t)) (h₁ : x =O[atTop] fun t => Real.exp (-b * t)) :
    x ∈ weightedBounded (weightExponent a b) := by
  obtain ⟨C, hC⟩ := h₀.bound
  obtain ⟨D, hD⟩ := h₁.bound
  obtain ⟨p, hp⟩ := eventually_atBot.1 hC
  obtain ⟨q, hq⟩ := eventually_atTop.1 hD
  simp only [Real.norm_eq_abs, Real.abs_exp] at hp hq
  have h0 (E c t : ℝ) (h : ‖x t‖ ≤ E * Real.exp (-c * t)) : ‖x t‖ ≤ |E| * Real.exp (-c * t) :=
    h.trans (mul_le_mul_of_nonneg_right (le_abs_self E) (Real.exp_pos _).le)
  refine mem_weightedBounded_weightExponent_iff.2 ⟨hx,
    exists_norm_le_exp_of_eqOn hx (T := Iic 0) (p := p) (q := 0) (w := (Iic p).indicator x)
      (D := |C|) (fun t ht h => (indicator_of_mem (mem_Iic.2 (le_of_lt ?_)) x).symm) fun t _ => ?_,
    exists_norm_le_exp_of_eqOn hx (T := Ici 0) (p := 0) (q := q) (w := (Ici q).indicator x)
      (D := |D|) (fun t ht h => (indicator_of_mem (mem_Ici.2 (le_of_lt ?_)) x).symm) fun t _ => ?_⟩
  · exact not_le.1 fun h1 => h ⟨h1, ht⟩
  · by_cases h : t ≤ p
    · simpa only [indicator_of_mem (mem_Iic.2 h)] using h0 C a t (hp t h)
    · rw [indicator_of_notMem (notMem_Iic.2 (not_le.1 h)), norm_zero]
      positivity
  · exact not_le.1 fun h1 => h ⟨ht, h1⟩
  · by_cases h : q ≤ t
    · simpa only [indicator_of_mem (mem_Ici.2 h)] using h0 D b t (hq t h)
    · rw [indicator_of_notMem (notMem_Ici.2 (not_le.1 h)), norm_zero]
      positivity

namespace HasGap

theorem mono {r : ℝ} (h : HasGap T η B₀) (hr : r ≤ η) : HasGap T r B₀ :=
  have ⟨Q, Q', hQ, hQ', h⟩ := h
  ⟨Q, Q', hQ, hQ', fun m τ x y hm => h m τ x y (hm.trans hr)⟩

/-- **Lower bounds** for the constant equation after a small weight. -/
theorem exists_isHyperbolic (h : HasGap T η B₀) (hT : RegularOperator T) {m : ℝ} (hm : |m| ≤ η) :
    ∃ c > 0, IsHyperbolic (-T) (B₀ - m • .id ℝ _) c := by
  obtain ⟨Q, Q', hQ, hQ', h⟩ := h
  exact FurtherProofs.InstantonKnot.exists_isHyperbolic hT.neg hQ hQ' fun τ x y => h m τ x y hm

/-- **There is a gap** if no eigenvalue is imaginary. -/
theorem exists_pos (h : HasGap T 0 B₀) (hT : RegularOperator T) : ∃ η > 0, HasGap T η B₀ := by
  obtain ⟨Q, Q', hQ, hQ', h⟩ := h
  obtain ⟨η, hη, h1⟩ := exists_forall_isWeakEigenvector hT.neg (Q := Q) (Q' := Q') (C := ‖B₀‖)
    (fun u => by simpa only [hQ, Completion.norm_coe] using B₀.le_opNorm (u : Completion S))
    fun u v => by
      rw [← Completion.inner_coe, ← Completion.inner_coe u, ← hQ, ← hQ',
        ContinuousLinearMap.adjoint_inner_right]
  refine ⟨η, hη, Q, Q', hQ, hQ', fun m τ x y hm => ?_⟩
  rcases eq_or_ne m 0 with rfl | h0
  exacts [h 0 τ x y abs_zero.le, h1 m τ x y h0 hm]

/-- The gap in the coefficients of an eigenbasis. -/
private theorem exists_isClear (h : HasGap T η B₀) (hT : RegularOperator T) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (Completion S)) (e : ι → S) (lam : ι → ℝ) (c : ℝ),
      Countable ι ∧ (∀ k, toCompletion (e k) = b k) ∧
      (∀ k, (-(toCompletion ∘ₗ T)) (e k) = lam k • b k) ∧ 0 < c ∧
      ∀ m ∈ Icc (-η) η, IsClear b lam (B₀ - m • ContinuousLinearMap.id ℝ _) c := by
  by_contra hG
  obtain ⟨Q, Q', -, hQ', h⟩ := h
  obtain ⟨ι, b, e, lam, hb, he, hfin⟩ := exists_eigenBasis hT.neg
  obtain ⟨c, hc, h1⟩ := FurtherProofs.InstantonKnot.exists_isClear (b := b) hfin (B := B₀)
    (isCompact_Icc (a := -η) (b := η)) fun m hm ω => by
      rintro ⟨x, y, p, q, h0, h2⟩
      exact h0 (h m ω x y (abs_le.2 hm)
        ((isWeakEigenvector_iff hb he hQ' hT.neg.isSymmetric).2 ⟨p, q, h2⟩))
  refine hG ⟨ι, b, e, lam, c, countable_of_eigenvalues hfin, hb, fun k => ?_, hc, h1⟩
  rw [← hb, ← Completion.coe_smul, ← he, LinearMap.neg_apply, LinearMap.neg_apply,
    Completion.coe_neg]
  rfl

/-- **Solutions decay at both ends** if they grow slowly. -/
theorem mem_weightedBounded (h₀ : HasGap T η B₀) (h₁ : HasGap T η B₁) (hT : RegularOperator T)
    {B : ℝ → Completion S →L[ℝ] Completion S} {x : ℝ → Completion S}
    (hs : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B 0 x) (hB : Continuous B) (hx : Continuous x)
    (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁)) {δ : ℝ} (hδ : |δ| < η)
    (hx₀ : x =O[atBot] fun t => Real.exp (-δ * t)) (hx₁ : x =O[atTop] fun t => Real.exp (-δ * t))
    {r : ℝ} (hr : |r| < η) : x ∈ weightedBounded (weightExponent (-r) r) := by
  obtain ⟨ι, b, e, lam, c, hι, hb, he, hc, h2⟩ := h₀.exists_isClear hT
  obtain ⟨ι', b', e', lam', c', hι', hb', he', hc', h2'⟩ := h₁.exists_isClear hT
  refine mem_weightedBounded_of_isBigO hx ?_ ?_
  · exact isBigO_exp_atBot hb he hc h2 hs continuous_const hx hB hB₀ (isBigO_zero _ _) hx₀
      (abs_lt.1 hδ).2 (neg_lt_neg (abs_lt.1 hr).2)
  · exact isBigO_exp_atTop hb' he' hc' h2' hs continuous_const hx hB hB₁ (isBigO_zero _ _) hx₁
      (abs_lt.1 hδ).1 (abs_lt.1 hr).2

/-- **Bounded solutions after a small weight** are decaying paths of vectors. -/
theorem exists_solvesPath (h₀ : HasGap T η B₀) (h₁ : HasGap T η B₁) {hT : SolvableOperator T}
    (hc : HasSmoothCore hT) {K : ℝ → End ℝ S} {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)}
    (hK : IsOrderZero hT K B) (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁))
    {δ : ℝ} (hδ : |δ| < η) (x : ℝ →ᵇ Completion S)
    (hx : IsWeak toCompletion (-(toCompletion ∘ₗ T)) (fun t => B t - δ • .id ℝ _) 0 x) :
    ∃ r > 0, ∃ v ∈ weightedPaths hT (-r) r, SolvesPath T K 0 v ∧
      ∀ t, (v t : Completion S) = Real.exp (-δ * t) • x t := by
  have hη : 0 < η := (abs_nonneg δ).trans_lt hδ
  have h1 (l : Filter ℝ) :
      (fun t => Real.exp (-δ * t) • x t) =O[l] fun t => Real.exp (-δ * t) :=
    .of_bound ‖x‖ (.of_forall fun t => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (x.norm_coe_le_norm t) (norm_nonneg _))
  have h2 : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun _ => ((0 : S) : Completion S))
      fun t => Real.exp (-δ * t) • x t := by
    have h3 := hx.expSmul (φ := fun t => -δ * t) (d := fun _ => -δ) fun t => by
      simpa using (hasDerivAt_id t).const_mul (-δ)
    simpa [Completion.coe_zero] using h3
  refine ⟨η / 2, half_pos hη, ?_⟩
  obtain ⟨v, hv, hv1, hv2⟩ := hK.exists_mem_weightedPaths hc (f := 0) (zero_mem _)
    (h₀.mem_weightedBounded h₁ hT.toRegularOperator (by
      simpa [Completion.coe_zero, Pi.zero_def] using h2) B.continuous (by fun_prop) hB₀ hB₁ hδ
      (h1 atBot) (h1 atTop) (r := η / 2) (by rw [abs_of_pos (half_pos hη)]; exact half_lt_self hη))
    h2
  exact ⟨v, hv, hv1, hv2⟩

end HasGap

end FurtherProofs.InstantonKnot
