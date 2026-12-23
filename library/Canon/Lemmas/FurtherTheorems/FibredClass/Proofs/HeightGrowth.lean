/-
Classes with a height that grows along the orbits of a field.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Height
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.Average
import Canon.Manifold3.ThurstonNorm.Proofs.CoverLift

/-!
# Growth of heights along the orbits of a field

## Main result

* `FurtherTheorems.FibredClass.IsHeight.isPositiveAlong`: a class is positive along a field when one of
  its heights on the universal covering is higher after a fixed time along every orbit.
-/

open Set Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.FibredClass

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N} {v : RealFirstCohomology N x₀}
  {X : (x : N) → TangentSpace (𝓡∂ 3) x}
  {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]

/-- Every class has a closed form and, over a simply connected space, a height whose changes along
the orbits of a field are the integrals of the form. -/
theorem exists_represents_isHeight [T2Space N] [CompactSpace N] [ConnectedSpace N] (π : C(Y, N))
    (hX : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)))
    (v : RealFirstCohomology N x₀) :
    ∃ η k, Represents η v ∧ IsHeight π v k ∧ ∀ c : C(ℝ, Y), IsMIntegralCurve (fun t => π (c t)) X →
      ∀ T, ∫ t in (0 : ℝ)..T, η (π (c t)) ![X (π (c t))] = k (c T) - k (c 0) := by
  have := fundamentalGroup_fg_of_compact x₀
  obtain ⟨d, b, hb⟩ := exists_basis_range_realClass (N := N) (x₀ := x₀)
  have hv : v ∈ Submodule.span ℝ (range (realClass (X := N) (x₀ := x₀))) :=
    Submodule.span_mono (Submodule.subset_span.trans hb.symm.subset) (b.mem_span v)
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨φ, rfl⟩ := hv
    obtain ⟨g, -, hg, -, hgφ⟩ := exists_smooth_regular_inducing φ
    obtain ⟨h1, h2⟩ := CircleLattice.smooth_closed_angularForm hg fun y => Circle.norm_coe _
    obtain ⟨θ, hθ⟩ := Circle.exists_lift_of_simplyConnected (g.comp π)
    exact ⟨_, θ, ⟨h1, h2, fun c γ hc hγ =>
      ((Checks.FibredForm.isIntegral_angularForm hg).windingNumber_eq_iff hc hγ _).1 (hgφ _)⟩,
      isHeight_of_exp_eq hgφ hθ, fun c hc T =>
        integral_angularForm_eq hg hX hc (θ.comp c).continuous (fun t => hθ (c t)) T⟩
  | zero =>
    exact ⟨0, 0, represents_sum_smul (∅ : Finset (Fin 0)) 0 (b := 0) (β := 0) nofun,
      ⟨continuous_const, fun _ _ _ _ => sub_self 0⟩,
      fun c hc T => intervalIntegral.integral_zero.trans (sub_self 0).symm⟩
  | add v w _ _ hv hw =>
    obtain ⟨η, k, hη, hk, hi⟩ := hv
    obtain ⟨η', k', hη', hk', hi'⟩ := hw
    refine ⟨_, _, hη.add hη', hk.add hk', fun c hc T => ?_⟩
    have hint := fun {η} {u : RealFirstCohomology N x₀} (hη : Represents η u) =>
      ((hη.contMDiff_apply hX).continuous.comp hc.continuous).intervalIntegrable
        (μ := MeasureTheory.volume) 0 T
    refine (intervalIntegral.integral_add (hint hη) (hint hη')).trans ?_
    refine (congrArg₂ (· + ·) (hi c hc T) (hi' c hc T)).trans ?_
    ring
  | smul s v _ hv =>
    obtain ⟨η, k, hη, hk, hi⟩ := hv
    refine ⟨_, _, hη.smul s, hk.smul s, fun c hc T => ?_⟩
    rw [← mul_sub, ← hi c hc]
    exact intervalIntegral.integral_const_mul s _

/-- **Growth of heights.**  A class is positive along a field tangent to the boundary when one of
its heights on the universal covering is higher after a fixed time along every orbit. -/
theorem IsHeight.isPositiveAlong [T2Space N] [CompactSpace N] [ConnectedSpace N] {π : C(Y, N)}
    (hπ : IsCoveringMap π) (hπs : Function.Surjective π)
    (hX : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡∂ 3) N)))
    (htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x → @id (EuclideanSpace ℝ (Fin 3)) (X x) 0 = 0)
    {h : Y → ℝ} (hh : IsHeight π v h) {T : ℝ} (hT : 0 < T)
    (hup : ∀ c : C(ℝ, Y), IsMIntegralCurve (fun t => π (c t)) X → h (c 0) < h (c T)) :
    IsPositiveAlong X v := by
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  obtain ⟨η, k, hη, hk, hi⟩ := exists_represents_isHeight π hX v
  obtain ⟨u, hu⟩ := IsHeight.exists_sub_eq (hπ.isOpenMap.isQuotientMap π.continuous hπs) hh hk
  obtain ⟨Θ, hΘ, hΘ0, hΘi, hΘadd⟩ := exists_contMDiff_flow_of_tangent hX htan
  have hΘu : ∀ γ : ℝ → N, IsMIntegralCurve γ X → ∀ t, γ t = Θ t (γ 0) := fun γ hγ t =>
    Manifold.eqOn_Ioo_of_isMIntegralCurveOn (hX.of_le (by simp)) (a := -(|t| + 1)) (b := |t| + 1)
      (t₀ := 0) ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
      (hγ.isMIntegralCurveOn _) ((hΘi _).isMIntegralCurveOn _) (hΘ0 _).symm
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hlift : ∀ γ : ℝ → N, IsMIntegralCurve γ X → ∃ c : C(ℝ, Y), (fun t => π (c t)) = γ :=
    fun γ hγ => by
      obtain ⟨y, hy⟩ := hπs (γ 0)
      obtain ⟨c, ⟨-, hc⟩, -⟩ := hπ.existsUnique_continuousMap_lifts ⟨γ, hγ.continuous⟩ 0 y hy
      exact ⟨c, hc⟩
  -- the rise after time `T` is a continuous function of the starting point
  have hg := (hη.contMDiff_apply hX).continuous
  let r : N → ℝ := fun x => (∫ t in (0 : ℝ)..T, η (Θ t x) ![X (Θ t x)]) + (u (Θ T x) - u x)
  have hr : ∀ c : C(ℝ, Y), IsMIntegralCurve (fun t => π (c t)) X →
      r (π (c 0)) = h (c T) - h (c 0) := fun c hc => by
    have h1 := fun t => hΘu _ hc t
    have h2 := (intervalIntegral.integral_congr (μ := MeasureTheory.volume) (a := 0) (b := T)
      fun t _ => congrArg (fun x => η x ![X x]) (h1 t)).symm.trans (hi c hc T)
    show (∫ t in (0 : ℝ)..T, η (Θ t (π (c 0))) ![X (Θ t (π (c 0)))]) + _ = _
    rw [h2, ← h1, ← hu, ← hu]
    ring
  have hrc : Continuous r :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by
      exact hg.comp (hΘ.continuous.comp continuous_swap)) 0 T).add
      ((u.continuous.comp (hΘ.continuous.comp (Continuous.prodMk_right T))).sub u.continuous)
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hrc.continuousOn
  have hδ : 0 < r x₁ := by
    obtain ⟨c, hc⟩ := hlift _ (hΘi x₁)
    have h1 := hr c (hc ▸ hΘi x₁)
    rw [show π (c 0) = x₁ from (congrFun hc 0).trans (hΘ0 x₁)] at h1
    rw [h1]
    exact sub_pos.2 (hup c (hc ▸ hΘi x₁))
  have hrise : ∀ (n : ℕ) (c : C(ℝ, Y)), IsMIntegralCurve (fun t => π (c t)) X →
      h (c 0) + n * r x₁ ≤ h (c (n * T)) := fun n c hc => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := (show r x₁ ≤ r (π (c (0 + n * T))) from hx₁ (mem_univ _)).trans_eq
        (hr (c.comp ⟨fun t => t + n * T, by fun_prop⟩) (hc.comp_add _))
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_add] at h2
      push_cast
      rw [add_mul, one_mul, add_mul, one_mul, add_comm (n * T)]
      linarith
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn u.continuous.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₁ (mem_univ _))
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * B / r x₁)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  refine isPositiveAlong_of_integral_pos hX htan hη (mul_pos hn0 hT) fun γ hγ => ?_
  obtain ⟨c, rfl⟩ := hlift γ hγ
  rw [hi c hγ]
  have h1 := hrise n c hγ
  have h2 := abs_le.1 (hB (π (c 0)) (mem_univ _))
  have h3 := abs_le.1 (hB (π (c (n * T))) (mem_univ _))
  rw [← hu] at h2 h3
  rw [div_lt_iff₀ hδ] at hn
  linarith [h2.1, h3.2]

end FurtherTheorems.FibredClass
