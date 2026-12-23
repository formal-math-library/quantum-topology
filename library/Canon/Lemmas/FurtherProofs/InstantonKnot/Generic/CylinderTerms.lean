/-
Derivatives of cylinder functions along solutions of the linearised equation.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.KernelLimits

/-!
# Cylinder functions and the linearised equation

Let a connection be critical for a combination of cylinder functions.  The solutions of the
linearised equation with variable coefficients are seen by the coefficients and by the derivatives
of the functions.  So they form an isotropic space.

## Main results

* `FurtherProofs.InstantonKnot.tendsto_eval_slope`: difference quotients of perturbations along
  convergent directions.
* `FurtherProofs.InstantonKnot.exists_isotropic`: the isotropic space.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis
open FarTopology.Excision FarTopology.Excision.ParallelFrame
open FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  [CompactSpace M] [T2Space M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B b : FrameOneForm A} {U w : Set M} (L : SpinLift P (U \ (∅ ∪ w)))

include g ho hA

/-- **Difference quotients of a perturbation** along connections with convergent quotients. -/
theorem tendsto_eval_slope (π : InstantonWeb.Perturbation A U w) {s : Finset (Patch A)}
    (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2)) (hB : P.IsConnection B)
    (hb : P.IsOneForm b) {C : ℕ → FrameOneForm A} (hC : ∀ n, P.IsConnection (C n)) {δ : ℕ → ℝ}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0))
    (h : ∀ ε > 0, ∀ᶠ n in atTop, IsFrameBound s ((δ n)⁻¹ • (C n - B) - b) ε) :
    Tendsto (fun n => (δ n)⁻¹ * (π.eval L (C n) - π.eval L B)) atTop
      (𝓝 (deriv (fun t : ℝ => π.eval L (B + t • b)) 0)) := by
  borelize M
  obtain ⟨S, -, hS⟩ := exists_sliceTerm_eval (I := 𝓡 3) g ho hA hB L π
  obtain ⟨K, hK, hbound⟩ := exists_norm_toForm_le ho hA g P hs hB
  have hq (n : ℕ) : P.IsOneForm ((δ n)⁻¹ • (C n - B)) := isOneForm_smul _ (isOneForm_sub (hC n) hB)
  have hS' {B' : FrameOneForm A} (hB' : P.IsConnection B') :
      S.function (toForm (I := 𝓡 3) g ho hA (B' - B)) = π.eval L B' := by
    have h := isOneForm_sub hB' hB
    rw [hS _ (isConnection_toForm g ho hA hB h), ofForm_toForm g ho hA hB h, add_sub_cancel]
  have h0 := isConnection_toForm (I := 𝓡 3) g ho hA hB (isOneForm_sub hB hB)
  have h1 := S.tendsto_function_slope h0 (isConnection_toForm g ho hA hB hb)
    (fun n => isConnection_toForm g ho hA hB (hq n)) hδ hδ0 <|
      Metric.tendstoUniformly_iff.2 fun ε hε => by
        filter_upwards [h (ε / 2 / K) (by positivity)] with n hn x
        have h2 := hbound _ _ (isOneForm_sub_of_isOneForm (hq n) hb) (by positivity) hn x
        rw [mul_div_cancel₀ _ hK.ne', toForm_sub] at h2
        rw [dist_comm, dist_eq_norm]
        exact h2.trans_lt (half_lt_self hε)
  have h2 := hasDerivAt_eval_line (I := 𝓡 3) g ho hA π L hB hB hb
  rw [← isTermOf_smul g ho hA π L hB hS B hB, ← integral_const_mul] at h2
  refine (h1.congr fun n => ?_).trans_eq (congrArg 𝓝 (Eq.trans (integral_congr_ae
    (ae_of_all _ fun p => ?_)) h2.deriv.symm))
  · rw [← toForm_smul, smul_inv_smul₀ (hδ n).ne', ← toForm_add, sub_self, zero_add, hS' (hC n),
      ← sub_self B, hS' hB]
  · show _ = 4 * ⟪(1 / 4 : ℝ) • S.toFun _ p, _⟫
    rw [real_inner_smul_left]
    ring

/-- **The linearised equation is isotropic**: its solutions, as seen by the coefficients and the
functions. -/
theorem exists_isotropic {N : ℕ} (D : Fin N → CylinderDatum A U w) (c : Fin N → ℝ)
    (hB : P.IsConnection B) :
    ∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)),
      (∀ p ∈ W, ∀ q ∈ W, ⟪p.1, q.2⟫ = ⟪q.1, p.2⟫) ∧
      ∀ (m : EuclideanSpace ℝ (Fin N)), ∀ u ∈ pairForms P,
        (∀ i, ∀ x ∈ A.domain i, (extendedHessian g (combination D c) L B u).1 i x = 0 ∧
          (extendedHessian g (combination D c) L B u).2 i x +
            ∑ j, m j • InstantonWeb.Perturbation.gradient [(1, D j)] g L B i x = 0) →
        (m, WithLp.toLp 2 fun j => deriv (fun t : ℝ => (D j).eval L (B + t • u.2)) 0) ∈ W := by
  borelize M
  choose Q hQ using fun j => exists_isTermOf (I := 𝓡 3) g ho hA [(1, D j)] L hB
  have hS := isTermOf_combination g ho hA L D c hB hQ
  have ha := isConnection_toForm (I := 𝓡 3) g ho hA hB (isOneForm_sub hB hB)
  refine ⟨(SliceTerm.linearised Q c ha).comap
    (LinearMap.prodMap LinearMap.id ((1 / 4 : ℝ) • LinearMap.id)), fun p hp q hq => ?_,
    fun m u hu h => ⟨pairEquiv g ho hA hB ⟨u, hu⟩, ?_, fun j => ?_⟩⟩
  · have h := SliceTerm.inner_linearised ha hp hq
    simp only [LinearMap.prodMap_apply, LinearMap.smul_apply, LinearMap.id_apply,
      real_inner_smul_right] at h
    linarith
  · let e (x : M) : SmoothSection (quaternionBundle (I := 𝓡 3) g ho hA hB).imaginaryPairs →ₗ[ℝ]
        WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
      { toFun := fun u => (u x).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let f : FrameOneForm A →ₗ[ℝ] M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
      { toFun := toForm (I := 𝓡 3) g ho hA, map_add' := toForm_add g ho hA,
        map_smul' := toForm_smul g ho hA }
    let l : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →ₗ[ℝ] WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :=
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.inr ℝ _ _
    set v := extendedHessian g (combination D c) L B u
    have h1 : f (v.2 + ∑ j, m j • InstantonWeb.Perturbation.gradient [(1, D j)] g L B) = 0 := by
      refine Eq.trans ?_ f.map_zero
      refine (toForm_indicator g ho hA _).symm.trans
        (congrArg f (funext fun i => funext fun x => ?_))
      by_cases hx : x ∈ A.domain i
      · refine (indicator_of_mem hx _).trans (Eq.trans ?_ (h i x hx).2)
        simp [Finset.sum_apply]
      · exact indicator_of_notMem hx _
    refine DFunLike.ext _ _ fun x => Subtype.ext ?_
    have h2 : e x ((SliceTerm.combination Q c).hessian ha (pairEquiv g ho hA hB ⟨u, hu⟩)) =
        l (f v.2 x) := by
      refine (toPair_extendedHessian g ho hA hB hS hB ⟨u, hu⟩ x).symm.trans
        (WithLp.ofLp_injective 2 (Prod.ext ?_ rfl))
      exact (congrArg spinValue (h _ _ (ConvexCharts.inv_spec
        (mem_baseChart (I := 𝓡 3) g ho hA x)).1).1).trans (map_zero spinCLM)
    have h3 (j : Fin N) : e x ((Q j).gradientPair ha) =
        l (f (InstantonWeb.Perturbation.gradient [(1, D j)] g L B) x) :=
      congrArg (fun a : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => l (a x)) (hQ j B hB)
    have h4 : f v.2 x + ∑ j, m j • f (InstantonWeb.Perturbation.gradient [(1, D j)] g L B) x =
        0 := by
      simpa only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        Pi.zero_apply] using congrFun h1 x
    replace h4 := congrArg l h4
    simp only [map_add, map_sum, map_smul, map_zero] at h4
    exact (map_add (e x) _ _).trans ((congrArg₂ (· + ·) h2 ((map_sum (e x) _ _).trans
      (Finset.sum_congr rfl fun j _ => (map_smul (e x) _ _).trans
        (congrArg (m j • ·) (h3 j))))).trans h4)
  · have h1 := (hasDerivAt_eval_line (I := 𝓡 3) g ho hA [(1, D j)] L hB hB hu.2).deriv
    simp only [eval_singleton] at h1
    rw [SliceTerm.inner_gradientPair, hQ j B hB]
    refine (congrArg (1 / 4 * ·) h1).trans ?_
    rw [one_div]
    exact inv_mul_cancel_left₀ four_ne_zero _

end FurtherProofs.InstantonKnot
