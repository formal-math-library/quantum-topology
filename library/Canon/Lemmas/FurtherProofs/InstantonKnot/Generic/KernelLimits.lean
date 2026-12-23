/-
Kernels of the extended Hessian at limits of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CriticalLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.TermCombination
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Hessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PerturbationTerm

/-!
# Kernels at limits of connections

Let connections converge together with the coefficients of a combination of cylinder functions.
Functions that see the kernel of the extended Hessian at the limit see the kernels near the limit.
So non-degeneracy is an open condition.

## Main definition

* `FurtherProofs.InstantonKnot.Detects g π L B T`: the functions in `T` see the kernel of the
  extended Hessian at `B`.

## Main results

* `FurtherProofs.InstantonKnot.eventually_detects`: limits of connections.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Set Filter Manifold MeasureTheory InstantonWeb GaugeAnalysis SmoothConvergence
open FurtherProofs.InstantonKnot.Official

noncomputable section

namespace FurtherProofs.InstantonKnot

section Official

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A} {U w : Set M}
  (L : SpinLift P (U \ (∅ ∪ w))) {N : ℕ} (D : Fin N → CylinderDatum A U w) (c : Fin N → ℝ)

namespace Official

/-- A combination of slice terms reads the combination of the cylinder functions. -/
theorem isTermOf_combination (hB : P.IsConnection B)
    {R : Fin N → SliceTerm (quaternionBundle (I := I) g ho hA hB)}
    (hR : ∀ j, IsTermOf g ho hA [(1, D j)] L hB (R j)) :
    IsTermOf g ho hA (combination D c) L hB (SliceTerm.combination R c) := fun B' hB' => by
  rw [gradient_combination g L D c hB', SliceTerm.combination_toFun]
  have h (s : Finset (Fin N)) : toForm (I := I) g ho hA (∑ j ∈ s, c j •
      InstantonWeb.Perturbation.gradient [(1, D j)] g L B') =
        ∑ j ∈ s, c j • (R j).toFun (toForm (I := I) g ho hA (B' - B)) := by
    classical
    induction s using Finset.induction with
    | empty =>
      have h := toForm_sub (I := I) g ho hA 0 0
      simpa using h
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, toForm_add, toForm_smul, ih, ← hR j _ hB']
  exact (h Finset.univ).symm

end Official

end Official

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} (g : BifoldMetric A) {P : BifoldBundle A} {U w : Set M}
  (π : InstantonWeb.Perturbation A U w) (L : SpinLift P (U \ (∅ ∪ w)))

/-- The functions in `T` see the kernel of the extended Hessian at `B`: their derivatives at `B` do
not all vanish on a pair of the kernel which is not zero. -/
def Detects (B : FrameOneForm A) (T : Set (CylinderDatum A U w)) : Prop :=
  ∀ u ∈ pairForms P, (∀ i, ∀ x ∈ A.domain i,
    (extendedHessian g π L B u).1 i x = 0 ∧ (extendedHessian g π L B u).2 i x = 0) →
    (∀ D ∈ T, deriv (fun t : ℝ => D.eval L (B + t • u.2)) 0 = 0) → u = 0

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {g π L} (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {T : Set (CylinderDatum A U w)}

section Pairs

variable [MeasurableSpace M] [BorelSpace M] {B B' : FrameOneForm A} (hB : P.IsConnection B)

/-- The kernel in terms of slice terms. -/
theorem detects_iff (hB' : P.IsConnection B')
    {Q : CylinderDatum A U w → SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)}
    (hQ : ∀ D, IsTermOf g ho hA [(1, D)] L hB (Q D))
    {S : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)} (hS : IsTermOf g ho hA π L hB S)
    (ha : (quaternionBundle (I := 𝓡 3) g ho hA hB).IsConnection
      (toForm (I := 𝓡 3) g ho hA (B' - B))) :
    Detects g π L B' T ↔ S.IsDetected (Q '' T) ha := by
  have h1 (u : pairForms P) : S.hessian ha (pairEquiv g ho hA hB u) = 0 ↔
      ∀ i, ∀ x ∈ A.domain i, (extendedHessian g π L B' u.1).1 i x = 0 ∧
        (extendedHessian g π L B' u.1).2 i x = 0 := by
    rw [← toPair_extendedHessian_eq_zero_iff g ho hA hB hS hB' u]
    simp only [toPair_extendedHessian g ho hA hB hS hB' u]
    exact ⟨fun h p => congrArg (fun v => (v p).1) h, fun h =>
      DFunLike.ext _ _ fun p => Subtype.ext (h p)⟩
  have h2 (u : pairForms P) : (∀ R ∈ Q '' T, ⟪R.gradientPair ha, pairEquiv g ho hA hB u⟫ = 0) ↔
      ∀ D ∈ T, deriv (fun t : ℝ => D.eval L (B' + t • u.1.2)) 0 = 0 := by
    refine forall_mem_image.trans (forall₂_congr fun D _ => ?_)
    have h := hasDerivAt_eval_line (I := 𝓡 3) g ho hA [(1, D)] L hB hB' u.2.2
    have e (B : FrameOneForm A) : InstantonWeb.Perturbation.eval [(1, D)] L B = D.eval L B := by
      simp [InstantonWeb.Perturbation.eval]
    simp only [e] at h
    rw [h.deriv, SliceTerm.inner_gradientPair, hQ D B' hB', mul_eq_zero_iff_left four_ne_zero]
    rfl
  refine ⟨fun h v hv hj => ?_, fun h u hu hu0 hj => ?_⟩
  · obtain ⟨u, rfl⟩ := (pairEquiv (I := 𝓡 3) g ho hA hB).surjective v
    rw [show u = 0 from Subtype.ext (h u.1 u.2 ((h1 u).1 hv) ((h2 u).1 hj)), map_zero]
  · exact congrArg Subtype.val ((pairEquiv (I := 𝓡 3) g ho hA hB).map_eq_zero_iff.1
      (h (pairEquiv g ho hA hB ⟨u, hu⟩) ((h1 ⟨u, hu⟩).2 hu0) ((h2 ⟨u, hu⟩).2 hj)))

end Pairs

include ho hA

omit [T2Space M] in
/-- Bounds of the components bound the length of a one-form. -/
theorem exists_norm_toForm_le {s : Finset (Patch A)} (g : BifoldMetric A) (P : BifoldBundle A)
    (hs : ∀ p : M, ∃ a ∈ s, p ∈ a.point '' cube 3 (1 / 2)) {B : FrameOneForm A}
    (hB : P.IsConnection B) : ∃ C, 0 < C ∧ ∀ (b : FrameOneForm A) (N : ℝ), P.IsOneForm b →
      0 ≤ N → IsFrameBound s b N → ∀ p, ‖toForm (I := 𝓡 3) g ho hA b p‖ ≤ C * N := by
  obtain ⟨K, hK, h⟩ := exists_formDensity_le g P hs
  refine ⟨√K + 1, by positivity, fun b N hb hN hbN p => ?_⟩
  have h1 := h b N hb hbN p
  have h2 := ConvexCharts.inv_spec (mem_baseChart (I := 𝓡 3) g ho hA p)
  have h3 : ‖toForm (I := 𝓡 3) g ho hA b p‖ ^ 2 = formDensity g P b b p / 4 := by
    rw [← real_inner_self_eq_norm_sq, ← h2.2, inner_toForm g ho hA hB hb hb h2.1,
      formDensity_chart hb hb h2.1]
  refine (le_of_sq_le_sq (h3.trans_le ?_) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hN)
  rw [mul_pow, Real.sq_sqrt hK]
  linarith [le_abs_self (formDensity g P b b p), abs_nonneg (formDensity g P b b p),
    Real.norm_eq_abs (formDensity g P b b p)]

/-- **Kernels at limits.**  Functions that see the kernel at the limit see the kernels near it. -/
theorem eventually_detects {t : Finset (Patch A)} {N : ℕ} {D : Fin N → CylinderDatum A U w}
    {c : ℕ → Fin N → ℝ} {c₀ : Fin N → ℝ} {B : ℕ → FrameOneForm A} {B₀ : FrameOneForm A}
    (ht : ∀ p : M, ∃ a ∈ t, p ∈ a.point '' cube 3 (1 / 2)) (hc : Tendsto c atTop (𝓝 c₀))
    (hB : ∀ n, P.IsConnection (B n)) (hB₀ : P.IsConnection B₀)
    (hlim : ∀ ε > 0, ∀ᶠ n in atTop, IsFrameBound t (B n - B₀) ε)
    (h : Detects g (combination D c₀) L B₀ T) :
    ∀ᶠ n in atTop, Detects g (combination D (c n)) L (B n) T := by
  borelize M
  choose Q hQ using fun D => exists_isTermOf (I := 𝓡 3) g ho hA [(1, D)] L hB₀
  have hS c := isTermOf_combination g ho hA L D c hB₀ fun j => hQ (D j)
  have ha {B : FrameOneForm A} (hB : P.IsConnection B) :=
    isConnection_toForm (I := 𝓡 3) g ho hA hB₀ (isOneForm_sub hB hB₀)
  obtain ⟨C, hC, hbound⟩ := exists_norm_toForm_le ho hA g P ht hB₀
  have hd : Tendsto (fun n => ⨆ x, ‖toForm (I := 𝓡 3) g ho hA (B n - B₀) x‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hlim _ (div_pos (half_pos hε) hC)] with n hn
    have h1 := Real.iSup_le (fun x => (hbound _ _ (isOneForm_sub (hB n) hB₀)
      (div_pos (half_pos hε) hC).le hn x).trans_eq (mul_div_cancel₀ _ hC.ne')) (half_pos hε).le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => norm_nonneg _)]
    exact h1.trans_lt (half_lt_self hε)
  have hη : Tendsto (fun n => ∑ j, |c n j - c₀ j| * (Q (D j)).majorant.bound) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum Finset.univ fun j _ => ((tendsto_sub_nhds_zero_iff.2
      (tendsto_pi_nhds.1 hc j)).abs).mul_const ((Q (D j)).majorant.bound : ℝ)
    simpa using h1
  refine (((detects_iff ho hA hB₀ hB₀ hQ (hS c₀) (ha hB₀)).1 h).eventually (fun n => ha (hB n)) hd
    (fun n x => ?_) hη fun n u => SliceTerm.norm_hessian_combination_sub_le _ _ _ _ u).mono
      fun n hn => (detects_iff ho hA hB₀ (hB n) hQ (hS (c n)) (ha (hB n))).2 hn
  rw [← Pi.sub_apply, ← toForm_sub, sub_self, sub_zero]
  exact le_ciSup (isCompact_range (MetricBundle.IsSmooth.continuous_norm (ha (hB n)).1)).bddAbove x

end FurtherProofs.InstantonKnot
