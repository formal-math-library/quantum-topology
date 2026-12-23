/-
Linear combinations of slice terms and the linearised equation with coefficients.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Kernels
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Linear combinations of slice terms

Let a connection be critical for a linear combination of slice terms.  The coefficients of the
solutions of the linearised equation, together with the derivatives of the functions of the terms
along these solutions, form an isotropic space, since the extended Hessian is symmetric.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceTerm.combination R c`: the linear combination.
* `FurtherProofs.InstantonKnot.SliceTerm.linearised R c hA`: the solutions of the linearised
  equation at `A`, as seen by the coefficients and the functions.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.norm_hessian_combination_sub_le`: the extended Hessian
  depends continuously on the coefficients.
* `FurtherProofs.InstantonKnot.SliceTerm.inner_linearised`: the linearised equation is isotropic.
* `FurtherProofs.InstantonKnot.SliceTerm.tendsto_function_slope`: difference quotients.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A B : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {ι : Type*} [Fintype ι] (R : ι → SliceTerm F)
  (c : ι → ℝ)

/-- The linear combination of slice terms. -/
def combination : SliceTerm F := (Finset.univ.toList.map fun j => c j • R j).sum

/-- Additive functions of a combination. -/
private theorem apply_combination {V : Type*} [AddCommMonoid V] (f : SliceTerm F → V)
    (h0 : f 0 = 0) (hadd : ∀ P Q, f (P + Q) = f P + f Q) :
    f (combination R c) = ∑ j, f (c j • R j) := by
  rw [combination, ← Finset.sum_map_toList]
  induction (Finset.univ : Finset ι).toList with
  | nil => exact h0
  | cons j l ih => rw [List.map_cons, List.sum_cons, hadd, ih, List.map_cons, List.sum_cons]

theorem combination_toFun (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (combination R c).toFun A = ∑ j, c j • (R j).toFun A :=
  apply_combination R c (fun P => P.toFun A) rfl fun _ _ => rfl

theorem combination_function (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    (combination R c).function A = ∑ j, c j * (R j).function A :=
  apply_combination R c (fun P => P.function A) rfl fun _ _ => rfl

variable {R} in
/-- Linear combinations of smooth terms are smooth. -/
theorem isSmoothTerm_combination (hR : ∀ j, (R j).IsSmoothTerm) :
    (combination R c).IsSmoothTerm := by
  rw [combination]
  induction (Finset.univ : Finset ι).toList with
  | nil => exact (isSmoothTerm_ofField .zero : (0 : SliceTerm F).IsSmoothTerm)
  | cons j l ih =>
    have h : (c j • R j).IsSmoothTerm := isSmoothTerm_ofField ((hR j).smul (c j))
    rw [List.map_cons, List.sum_cons]
    exact isSmoothTerm_ofField (h.add ih)

/-- **Common bounds** for all combinations with small coefficients. -/
theorem exists_add_combination_bound_le (S : SliceTerm F) : ∃ K : ℝ≥0, ∀ c : ι → ℝ, ‖c‖ ≤ 1 →
    (S + combination R c).bound ≤ K ∧ (S + combination R c).majorant.bound ≤ K := by
  have h (P Q : SliceTerm F) : (P + Q).bound = 2 * (P.bound + Q.bound) := (two_mul _).symm
  have h' (P Q : SliceTerm F) : (P + Q).majorant.bound = P.majorant.bound + Q.majorant.bound := rfl
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ c : ι → ℝ, ‖c‖ ≤ 1 →
      (combination R c).bound ≤ K ∧ (combination R c).majorant.bound ≤ K := by
    simp only [combination]
    induction (Finset.univ : Finset ι).toList with
    | nil => exact ⟨0, fun c _ => ⟨le_of_eq (add_zero 0), le_rfl⟩⟩
    | cons j l ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨2 * (3 * (R j).bound + K) + (2 * (R j).majorant.bound + K), fun c hc => ?_⟩
      have h1 : ‖c j‖₊ ≤ 1 := (norm_le_pi_norm c j).trans hc
      have h2 : (c j • R j).bound = (1 + ‖c j‖₊) * (R j).bound + ‖c j‖₊ * (R j).bound := rfl
      have h3 : (c j • R j).majorant.bound = (1 + ‖c j‖₊) * (R j).majorant.bound := rfl
      rw [List.map_cons, List.sum_cons, h, h', h2, h3]
      constructor
      · refine le_trans ?_ le_self_add
        calc _ ≤ 2 * ((1 + 1) * (R j).bound + 1 * (R j).bound + K) := by gcongr; exact (hK c hc).1
          _ = _ := by ring
      · refine le_trans ?_ le_add_self
        calc _ ≤ (1 + 1) * (R j).majorant.bound + K := by gcongr; exact (hK c hc).2
          _ = _ := by ring
  refine ⟨2 * (S.bound + K) + (S.majorant.bound + K), fun c hc => ?_⟩
  rw [h, h']
  exact ⟨le_add_right (by gcongr; exact (hK c hc).1), le_add_left (by gcongr; exact (hK c hc).2)⟩

variable [T2Space N]

omit [T2Space N] in
/-- The derivative of the gradient of a combination. -/
theorem combination_deriv {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
    (ha : F.IsConnection a) :
    (combination R c).deriv A a = ∑ j, c j • (R j).deriv A a := by
  funext x
  refine ((combination R c).hasDerivAt_line hA ha x).unique ?_
  simp only [combination_toFun, Finset.sum_apply, Pi.smul_apply]
  exact HasDerivAt.fun_sum fun j _ => ((R j).hasDerivAt_line hA ha x).const_smul (c j)

/-- The extended Hessian of a combination. -/
theorem hessianTerm_combination (hA : F.IsConnection A) (u : SmoothSection F.imaginaryPairs) :
    (combination R c).hessianTerm hA u = ∑ j, c j • (R j).hessianTerm hA u := by
  let e (x : N) : SmoothSection F.imaginaryPairs →ₗ[ℝ]
      WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
    { toFun := fun u => (u x).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let i : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →ₗ[ℝ] WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
    (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
  refine DFunLike.ext _ _ fun x => Subtype.ext ?_
  refine Eq.trans ?_ (map_sum (e x) _ _).symm
  have h := congrFun (combination_deriv R c hA (isConnection_snd u)) x
  refine (congrArg i h).trans ?_
  rw [Finset.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ =>
    (map_smul i _ _).trans (map_smul (e x) (c j) ((R j).hessianTerm hA u)).symm

/-- Combinations with near coefficients have near Hessians. -/
theorem norm_hessian_combination_sub_le (c c' : ι → ℝ) (hA : F.IsConnection A)
    (u : SmoothSection F.imaginaryPairs) :
    ‖(combination R c).hessian hA u - (combination R c').hessian hA u‖ ≤
      (∑ j, |c j - c' j| * (R j).majorant.bound) * ‖u‖ := by
  have h : (combination R c).hessian hA u - (combination R c').hessian hA u =
      ∑ j, (c j - c' j) • (R j).hessianTerm hA u := by
    simp only [sub_smul, Finset.sum_sub_distrib, ← hessianTerm_combination]
    exact add_sub_add_left_eq_sub _ _ _
  rw [h, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((R j).norm_hessianTerm_le hA u) (abs_nonneg _)

/-- **The linearised equation**: the coefficients of its solutions, with the derivatives of the
functions along them. -/
def linearised (hA : F.IsConnection A) :
    Submodule ℝ (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) where
  carrier := {p | ∃ u, (combination R c).hessian hA u + ∑ j, p.1 j • (R j).gradientPair hA = 0 ∧
    ∀ j, p.2 j = ⟪(R j).gradientPair hA, u⟫}
  add_mem' := by
    rintro p q ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩
    refine ⟨u + v, ?_, fun j => ?_⟩
    · simp only [Prod.fst_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib, map_add]
      rw [add_add_add_comm, hu, hv, add_zero]
    · rw [Prod.snd_add, PiLp.add_apply, hu', hv', inner_add_right]
  zero_mem' := ⟨0, by simp, fun j => by simp⟩
  smul_mem' := by
    rintro r p ⟨u, hu, hu'⟩
    refine ⟨r • u, ?_, fun j => ?_⟩
    · simp only [Prod.smul_fst, PiLp.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul]
      rw [← smul_add, hu, smul_zero]
    · rw [Prod.smul_snd, PiLp.smul_apply, hu', real_inner_smul_right, smul_eq_mul]

variable {R c}

/-- **The linearised equation is isotropic.** -/
theorem inner_linearised (hA : F.IsConnection A) {p q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}
    (hp : p ∈ linearised R c hA) (hq : q ∈ linearised R c hA) : ⟪p.1, q.2⟫ = ⟪q.1, p.2⟫ := by
  obtain ⟨u, hu, hu'⟩ := hp
  obtain ⟨v, hv, hv'⟩ := hq
  have h1 : ⟪p.1, q.2⟫ = -⟪(combination R c).hessian hA u, v⟫ := by
    rw [eq_neg_of_add_eq_zero_left hu, inner_neg_left, neg_neg, sum_inner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hv', real_inner_smul_left]; exact mul_comm _ _
  have h2 : ⟪q.1, p.2⟫ = -⟪(combination R c).hessian hA v, u⟫ := by
    rw [eq_neg_of_add_eq_zero_left hv, inner_neg_left, neg_neg, sum_inner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hu', real_inner_smul_left]; exact mul_comm _ _
  rw [h1, h2, isSymmetric_hessian hA u v, real_inner_comm]

/-- The derivative of the function of a slice term along a pair. -/
theorem inner_gradientPair (S : SliceTerm F) (hA : F.IsConnection A)
    (u : SmoothSection F.imaginaryPairs) :
    ⟪S.gradientPair hA, u⟫ = ∫ x, ⟪S.toFun A x, (u x).1.snd⟫ ∂T.volume := by
  rw [SmoothSection.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x => (WithLp.prod_inner_apply _ _).trans
    ((congrArg (· + _) (inner_zero_left _)).trans (zero_add _)))

omit [T2Space N] in
/-- **Difference quotients of the function of a slice term** along convergent directions. -/
theorem tendsto_function_slope (S : SliceTerm F) (hA : F.IsConnection A)
    {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hb : F.IsConnection b)
    {B : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hB : ∀ n, F.IsConnection (B n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) (h : TendstoUniformly B b atTop) :
    Tendsto (fun n => (δ n)⁻¹ * (S.function (A + δ n • B n) - S.function A)) atTop
      (𝓝 (∫ x, ⟪S.toFun A x, b x⟫ ∂T.volume)) := by
  have h1 : HasDerivAt (fun s : ℝ => S.function (A + s • b)) (∫ x, ⟪S.toFun A x, b x⟫ ∂T.volume)
      0 := by
    have h1 := S.hasDerivAt_function 0 (hA.line hb)
    have h2 (x : N) : deriv (fun s : ℝ => (A + s • b) x) 0 = b x := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (A x)).deriv
    simpa only [h2, zero_smul, add_zero] using h1
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 h1).comp
    (tendsto_nhdsWithin_iff.2 ⟨hδ0, Eventually.of_forall fun n => (hδ n).ne'⟩)
  have h3 : Tendsto (fun n => (δ n)⁻¹ * (S.function (A + δ n • B n) -
      S.function (A + δ n • b))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set C : ℝ := S.bound * T.volume.real univ
    have hC : 0 ≤ C := by positivity
    filter_upwards [Metric.tendstoUniformly_iff.1 h (ε / (C + 1)) (by positivity)] with n hn
    have h4 := abs_function_sub_le (S := S) (hA.add (hb.const_smul (δ n)))
      (((hB n).sub hb).const_smul (δ n)) (d := δ n * (ε / (C + 1))) fun x => by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hδ n).le, Pi.sub_apply, norm_sub_rev,
          ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hn x).le (hδ n).le
    rw [smul_sub, add_assoc, add_sub_cancel] at h4
    rw [dist_zero_right, norm_mul, norm_inv, Real.norm_of_nonneg (hδ n).le,
      inv_mul_lt_iff₀ (hδ n)]
    refine h4.trans_lt ?_
    have h5 : C * (ε / (C + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    calc _ = δ n * (C * (ε / (C + 1))) := by ring
      _ < _ := mul_lt_mul_of_pos_left h5 (hδ n)
  refine (zero_add (∫ x, ⟪S.toFun A x, b x⟫ ∂T.volume)) ▸ (h3.add h2).congr fun n => ?_
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
  ring

end FurtherProofs.InstantonKnot.SliceTerm
