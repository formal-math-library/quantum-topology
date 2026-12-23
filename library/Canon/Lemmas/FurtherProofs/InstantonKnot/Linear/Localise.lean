/-
Localisation of lower bounds of operators of first order.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.AdjointPair

/-!
# Localisation

Let `ρ i` be finitely many cut-offs whose squares have the sum one.  The square of the norm of `D u`
is the sum of those of `D (ρ i u)`, up to the terms with the derivatives of the cut-offs: the mixed
terms cancel.  So an operator is bounded below if it is so on the products with each cut-off, and if
the cut-offs are slow.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.sum_norm_sq_diracOperator_jetSmul`: the formula.
* `FurtherProofs.InstantonKnot.MetricBundle.norm_sq_le_of_localise`: the lower bound.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (IsDiracSymbol coeFn_lpSmul inner_lpSmul lpSmul norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {κ : Type*} [Fintype κ] {ρ : κ → M → ℝ}

/-- The derivative of a sum of squares which is constant. -/
private theorem sum_mul_frameDeriv (hρ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (ρ i))
    (hsum : ∀ x, ∑ i, ρ i x ^ 2 = 1) (x : M) (j : Fin n) :
    ∑ i, ρ i x * frameDeriv T.frame j (ρ i) x = 0 := by
  have h1 := frameDeriv_finsetSum T.frame j Finset.univ (f := fun i y => ρ i y * ρ i y) (x := x)
    fun i _ => ((hρ i).mul (hρ i)).mdifferentiableAt (by simp)
  have h2 : (fun y => ∑ i, ρ i y * ρ i y) = fun _ => (1 : ℝ) := funext fun y => by
    simpa only [sq] using hsum y
  have h3 : frameDeriv T.frame j (fun _ => (1 : ℝ)) x = 0 := by
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  simp only [h2, h3, frameDeriv_mul_of_contMDiff (hρ _) (hρ _), mul_comm (frameDeriv _ _ _ _),
    ← two_mul, ← Finset.mul_sum] at h1
  linarith

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The square of the norm of the symbol at a covector. -/
theorem norm_sq_sum_smul (hγ : IsDiracSymbol γ) (ξ : Fin n → ℝ) (p : V) :
    ‖∑ j, ξ j • γ j p‖ ^ 2 = (∑ j, ξ j ^ 2) * ‖p‖ ^ 2 := by
  have h1 : ‖∑ j, ξ j • γ j p‖ ^ 2 = ∑ j, ∑ k, ξ j * ξ k * ⟪γ k p, γ j p⟫ := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, mul_assoc]
  have h2 : ∑ j, ∑ k, ξ j * ξ k * ⟪γ j p, γ k p⟫ + ∑ j, ∑ k, ξ j * ξ k * ⟪γ k p, γ j p⟫ =
      2 * ((∑ j, ξ j ^ 2) * ‖p‖ ^ 2) := by
    simp only [← Finset.sum_add_distrib, ← mul_add, hγ.inner_add_inner, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, real_inner_self_eq_norm_sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ j, ∑ k, ξ j * ξ k * ⟪γ j p, γ k p⟫ = ∑ j, ∑ k, ξ j * ξ k * ⟪γ k p, γ j p⟫ :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]
  linarith

/-- The squares of the norms of the products with the cut-offs. -/
private theorem sum_norm_sq_lpSmul {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (hρ : ∀ i, IsBoundedCutoff T.frame (ρ i))
    (hsum : ∀ x, ∑ i, ρ i x ^ 2 = 1) (p : Lp X 2 T.volume) :
    ∑ i, ‖lpSmul X (hρ i) p‖ ^ 2 = ‖p‖ ^ 2 := by
  have h1 : ∑ i, lpSmul X (hρ i) (lpSmul X (hρ i) p) = p := Lp.ext <| by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i => lpSmul X (hρ i) (lpSmul X (hρ i) p),
      ae_all_iff.2 fun i => coeFn_lpSmul (hρ i) (lpSmul X (hρ i) p),
      ae_all_iff.2 fun i => coeFn_lpSmul (hρ i) p] with x h1 h2 h3
    simp only [h1, h2, h3, smul_smul, ← Finset.sum_smul, ← sq, hsum, one_smul]
  simp only [← real_inner_self_eq_norm_sq, inner_lpSmul (hρ _) p, ← inner_sum, h1]

namespace MetricBundle

/-- **The formula of localisation.** -/
theorem sum_norm_sq_diracOperator_jetSmul (hρ : ∀ i, IsBoundedCutoff T.frame (ρ i))
    (hsum : ∀ x, ∑ i, ρ i x ^ 2 = 1)
    (hB : ∀ i f, B (lpSmul V (hρ i) f) = lpSmul W (hρ i) (B f)) (J : F.jets) :
    ∑ i, ‖F.diracOperator γ B (F.jetSmul (hρ i) J)‖ ^ 2 =
      ‖F.diracOperator γ B J‖ ^ 2 + ∑ i, ‖T.lpSymbol γ (hρ i) (F.jetValue J)‖ ^ 2 := by
  set p := F.diracOperator γ B J
  set v := F.jetValue J
  have h2 : ∑ i, lpSmul W (hρ i) (T.lpSymbol γ (hρ i) v) = 0 := Lp.ext <| by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i =>
        lpSmul W (hρ i) (T.lpSymbol γ (hρ i) v), Lp.coeFn_zero W 2 T.volume,
      ae_all_iff.2 fun i => coeFn_lpSmul (hρ i) (T.lpSymbol γ (hρ i) v),
      ae_all_iff.2 fun i => T.coeFn_lpSymbol (γ := γ) (hρ i) v] with x h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Finset.smul_sum, smul_smul, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_smul, sum_mul_frameDeriv (fun i => (hρ i).contMDiff) hsum, zero_smul]
  have h3 (i : κ) : ‖F.diracOperator γ B (F.jetSmul (hρ i) J)‖ ^ 2 = ‖lpSmul W (hρ i) p‖ ^ 2 +
      2 * ⟪p, lpSmul W (hρ i) (T.lpSymbol γ (hρ i) v)⟫ + ‖T.lpSymbol γ (hρ i) v‖ ^ 2 := by
    rw [diracOperator_jetSmul (hρ i) J (hB i _), norm_add_sq_real, inner_lpSmul]
  simp only [h3, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, h2, inner_zero_right,
    mul_zero, add_zero, sum_norm_sq_lpSmul hρ hsum]

/-- **Lower bounds can be localised** by slow cut-offs. -/
theorem norm_sq_le_of_localise (hγ : IsDiracSymbol γ) (hρ : ∀ i, IsBoundedCutoff T.frame (ρ i))
    (hsum : ∀ x, ∑ i, ρ i x ^ 2 = 1)
    (hB : ∀ i f, B (lpSmul V (hρ i) f) = lpSmul W (hρ i) (B f)) {b c : ℝ}
    (hb : ∀ x, ∑ i, ∑ j, frameDeriv T.frame j (ρ i) x ^ 2 ≤ b) (J : F.jets)
    (hlow : ∀ i, c * ‖F.jetValue (F.jetSmul (hρ i) J)‖ ^ 2 ≤
      ‖F.diracOperator γ B (F.jetSmul (hρ i) J)‖ ^ 2) :
    (c - b) * ‖F.jetValue J‖ ^ 2 ≤ ‖F.diracOperator γ B J‖ ^ 2 := by
  set v := F.jetValue J
  have h1 : ∑ i, ‖F.jetValue (F.jetSmul (hρ i) J)‖ ^ 2 = ‖v‖ ^ 2 := by
    simp only [jetValue_jetSmul, sum_norm_sq_lpSmul hρ hsum]
    rfl
  have h2 : ∑ i, ‖T.lpSymbol γ (hρ i) v‖ ^ 2 ≤ b * ‖v‖ ^ 2 := by
    have hi (i : κ) : Integrable (fun x => ‖T.lpSymbol γ (hρ i) v x‖ ^ 2) T.volume :=
      (Lp.memLp _).integrable_norm_pow two_ne_zero
    rw [norm_sq_eq_integral (ae_eq_refl v), Finset.sum_congr rfl fun i _ =>
      norm_sq_eq_integral (ae_eq_refl (T.lpSymbol γ (hρ i) v)), ← integral_finsetSum _ fun i _ =>
        hi i, ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => hi i)
      (((Lp.memLp v).integrable_norm_pow two_ne_zero).const_mul b) ?_
    filter_upwards [ae_all_iff.2 fun i => T.coeFn_lpSymbol (γ := γ) (hρ i) v] with x hx
    simp only [hx, norm_sq_sum_smul hγ, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlow i
  rw [← Finset.mul_sum, h1, sum_norm_sq_diracOperator_jetSmul hρ hsum hB] at h3
  linarith

end MetricBundle

end FurtherProofs.InstantonKnot
