/-
The holonomy representations of a smooth family of flat connections.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.Transport
import Canon.Lemmas.Gauge.KirkKlassen.Family
import Canon.Lemmas.Manifold.SmoothFormTopology.AlongCurve
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Mathlib.Analysis.ODE.Gronwall

/-!
# The path of holonomy representations

* `Gauge.continuousOn_of_hasDerivWithinAt_mul`: the end value of the solution of `k' = k c`,
  `k 0 = 1` depends continuously on a parameter of the coefficient `c`.
* `Gauge.continuous_of_hasHolonomyAlong`: the holonomy along a smooth path depends continuously on
  the time of a smooth family of connections.
* `Gauge.exists_continuous_hasHolonomy`: the holonomy representations of a smooth family of flat
  `SL(n, ℂ)` connections on a compact 3-manifold with boundary form a path of representations.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

/-- The end value of the solution of `k' = k c`, `k 0 = 1` on `[0, 1]` depends continuously on a
parameter `t ∈ [0, 1]` of the coefficient `c`. -/
theorem continuousOn_of_hasDerivWithinAt_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {c k : ℝ → ℝ → 𝔸} (hc : ContinuousOn (Function.uncurry c) (Icc 0 1 ×ˢ Icc 0 1))
    (hk0 : ∀ t, k t 0 = 1) (hk : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (k t) (k t s * c t s) (Icc 0 1) s) :
    ContinuousOn (fun t => k t 1) (Icc 0 1) := by
  intro t₀ ht₀
  have hcpt : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨K, hK⟩ := hcpt.exists_bound_of_continuousOn hc
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := k t₀) (s := Icc (0 : ℝ) 1)
    fun s hs => (hk t₀ ht₀ s hs).continuousWithinAt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 zero_le_one))
  have hu := hcpt.uniformContinuousOn_of_continuous hc
  -- the bound for the difference
  have hbound : ∀ ε : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, (∀ s ∈ Icc (0 : ℝ) 1, ‖c t s - c t₀ s‖ ≤ ε) →
      ‖k t 1 - k t₀ 1‖ ≤ gronwallBound 0 K (C * ε) 1 := by
    intro ε t ht hε
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => k t s - k t₀ s)
      (f' := fun s => k t s * c t s - k t₀ s * c t₀ s) (δ := 0) (K := K) (ε := C * ε) (a := 0)
      (b := 1) (fun s hs => ((hk t ht s hs).sub (hk t₀ ht₀ s hs)).continuousWithinAt)
      (fun s hs => ((hk t ht s (Ico_subset_Icc_self hs)).sub
        (hk t₀ ht₀ s (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE_of_mem hs)) (by simp [hk0]) (fun s hs => ?_) 1
      (right_mem_Icc.2 zero_le_one)
    · simpa using h
    · have hs' := Ico_subset_Icc_self hs
      rw [show k t s * c t s - k t₀ s * c t₀ s =
        (k t s - k t₀ s) * c t s + k t₀ s * (c t s - c t₀ s) by noncomm_ring]
      refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
        ((norm_mul_le _ _).trans (mul_le_mul (hC s hs') (hε s hs') (norm_nonneg _) hC0)))
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (hK (t, s) ⟨ht, hs'⟩) (norm_nonneg _)
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro η hη
  have hg : Tendsto (fun ε => gronwallBound 0 K (C * ε) 1) (𝓝 0) (𝓝 0) := by
    have h := ((gronwallBound_continuous_ε 0 K 1).comp (continuous_const.mul continuous_id)).tendsto
      (0 : ℝ) (f := (fun ε => gronwallBound 0 K ε 1) ∘ fun ε => C * ε)
    simpa [gronwallBound_ε0, Function.comp_def] using h
  obtain ⟨ε, hε, hεη⟩ := ((Metric.tendsto_nhds.1 hg η hη).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin |>.exists
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1 hu ε hεη
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds t₀ hδ)]
    with t ht htδ
  have h := hbound ε t ht fun s hs => by
    have h1 := hδε (t, s) ⟨ht, hs⟩ (t₀, s) ⟨ht₀, hs⟩ (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt htδ hδ)
    rw [dist_eq_norm] at h1
    exact h1.le
  rw [dist_eq_norm]
  refine h.trans_lt ?_
  rw [Real.dist_eq, sub_zero] at hε
  exact (le_abs_self _).trans_lt hε

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} {A : Icc (0 : ℝ) 1 → Connection I M G}
  (hA : IsSmoothForm ((𝓡∂ 1).prod I)
    (fun p : Icc (0 : ℝ) 1 × M => (A p.1 p.2).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) E)))
  {Γ : ℝ → M} (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc 0 1))

include hA hΓ

/-- The value of a smooth family of connections on the velocity of a smooth path is continuous,
jointly in the time of the family and that of the path. -/
theorem continuousOn_apply_velocity_family :
    ContinuousOn (fun p : ℝ × ℝ => A (projIcc 0 1 zero_le_one p.1) (Γ p.2)
      ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) p.2 (1 : ℝ)]) (Icc 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨t₀, s₀⟩ ⟨ht₀, hs₀⟩
  set x₀ := Γ s₀ with hx₀
  set e := extChartAt I x₀ with he
  have hsrc : ∀ᶠ s in 𝓝[Icc 0 1] s₀, Γ s ∈ e.source :=
    (hΓ s₀ hs₀).continuousWithinAt.eventually (extChartAt_source_mem_nhds (I := I) x₀)
  have hsm : ContDiffWithinAt ℝ ∞ (e ∘ Γ) (Icc 0 1) s₀ :=
    contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiffAt_extChartAt' (mem_chart_source H x₀)).comp_contMDiffWithinAt s₀ (hΓ s₀ hs₀))
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∈ e.source → derivWithin (e ∘ Γ) (Icc 0 1) s =
      tangentCoordChange I (Γ s) x₀ (Γ s) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) s (1 : ℝ)) := by
    intro s hs hse
    rw [he, extChartAt_source] at hse
    have h1 := ((hΓ s hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h2 := (hasMFDerivAt_extChartAt (I := I) hse).comp_hasMFDerivWithinAt s h1
    rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt, mfderiv_chartAt_eq_tangentCoordChange hse] at h2
    have h3 : HasFDerivWithinAt (e ∘ Γ) ((tangentCoordChange I (Γ s) x₀ (Γ s)).comp
        (show ℝ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) s)) (Icc 0 1) s := h2
    exact h3.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  have hd : ContinuousWithinAt (derivWithin (e ∘ Γ) (Icc 0 1)) (Icc 0 1) s₀ :=
    (hsm.fderivWithin_right (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by simp)
      hs₀).continuousWithinAt.clm_apply continuousWithinAt_const
  -- the part of the square on which the path is in the chart
  set S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ (Icc 0 1 ∩ Γ ⁻¹' e.source)
  have hS : S ∈ 𝓝[Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1] (t₀, s₀) := by
    rw [nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hsrc)
  have hform : ContinuousWithinAt (fun p : ℝ × ℝ => familyInChart A x₀ (p.1, e (Γ p.2))) S
      (t₀, s₀) :=
    ContinuousWithinAt.comp (f := fun p : ℝ × ℝ => (p.1, e (Γ p.2)))
      (t := Icc (0 : ℝ) 1 ×ˢ e.target)
      ((contDiffOn_familyInChart hA x₀).continuousOn _ ⟨ht₀, mem_extChartAt_target x₀⟩)
      (continuousWithinAt_fst.prodMk (ContinuousWithinAt.comp (g := e ∘ Γ) (t := Icc 0 1)
        (f := Prod.snd) hsm.continuousWithinAt continuousWithinAt_snd fun p hp => hp.2.1))
      fun p hp => ⟨hp.1, e.map_source hp.2.2⟩
  have hd' : ContinuousWithinAt (fun p : ℝ × ℝ => (![derivWithin (e ∘ Γ) (Icc 0 1) p.2] :
      Fin 1 → E)) S (t₀, s₀) := continuousWithinAt_pi.2 fun i => by
    rw [Subsingleton.elim i 0]
    exact ContinuousWithinAt.comp (g := derivWithin (e ∘ Γ) (Icc 0 1)) (t := Icc 0 1)
      (f := Prod.snd) hd continuousWithinAt_snd fun p hp => hp.2.1
  have hval : ∀ p ∈ S, A (projIcc 0 1 zero_le_one p.1) (Γ p.2)
      ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) p.2 (1 : ℝ)] =
        familyInChart A x₀ (p.1, e (Γ p.2)) ![derivWithin (e ∘ Γ) (Icc 0 1) p.2] := by
    rintro ⟨t, s⟩ ⟨-, hs, hse⟩
    rw [hvel s hs hse]
    refine (formInChartB_extChartAt (A (projIcc 0 1 zero_le_one t)).toFun hse
      ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) s (1 : ℝ)]).symm.trans
      (congrArg _ (funext fun i => ?_))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  exact ((hform.eval hd').congr hval (hval _ ⟨ht₀, hs₀, mem_extChartAt_source x₀⟩)
    ).mono_of_mem_nhdsWithin hS

/-- The holonomy along a smooth path depends continuously on the time of a smooth family of
connections. -/
theorem continuous_of_hasHolonomyAlong {g : Icc (0 : ℝ) 1 → Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ t, (A t).HasHolonomyAlong Γ (g t)) : Continuous g := by
  choose k hk0 hk _ hk1 using fun t => (hg t).2
  have h := continuousOn_of_hasDerivWithinAt_mul
    (c := fun t s => A (projIcc 0 1 zero_le_one t) (Γ s)
      ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) s (1 : ℝ)])
    (k := fun t => k (projIcc 0 1 zero_le_one t))
    (continuousOn_apply_velocity_family hA hΓ) (fun t => hk0 _) fun t _ s hs => hk _ s hs
  refine (continuousOn_iff_continuous_domRestrict.1 h).congr fun t => ?_
  rw [hk1 t]
  simp [projIcc_val]

end Family

/-- **The path of holonomy representations.**  The holonomy representations of a smooth family of
flat `SL(n, ℂ)` connections on a compact 3-manifold with boundary are a path of representations:
the value on every class of loops is continuous in the time. -/
theorem exists_continuous_hasHolonomy {n : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {A : Icc (0 : ℝ) 1 → Connection (𝓡∂ 3) M (specialLinearMker n)}
    (hA : IsSmoothForm ((𝓡∂ 1).prod (𝓡∂ 3))
      (fun p : Icc (0 : ℝ) 1 × M => (A p.1 p.2).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)))))
    (hflat : ∀ t, (A t).IsFlat) (x₀ : M) :
    ∃ ρ : Icc (0 : ℝ) 1 → FundamentalGroup M x₀ →* specialLinearMker n,
      (∀ t, (A t).HasHolonomy x₀ (ρ t)) ∧ ∀ γ, Continuous fun t => ρ t γ := by
  choose τ hτ using fun t => exists_isUnitTransport (A t) (hflat t)
  have hdet : ∀ t p, ((Units.coeHom _).comp ((τ t).holonomyHom x₀)) p ∈ specialLinearMker n := by
    intro t p
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    change (((τ t).holonomyHom x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) :
      (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).det = 1
    rw [PathTransport.holonomyHom_mk, ← PathTransport.toFun_symm, (hτ t).map_det_eq_one (hflat t)]
  have hρ : ∀ t, (A t).HasHolonomy x₀
      (((Units.coeHom _).comp ((τ t).holonomyHom x₀)).codRestrict _ (hdet t)) := fun t =>
    (hτ t).hasHolonomy (exists_isUnitPrimitiveOn (A t) (hflat t)) fun p => rfl
  refine ⟨_, hρ, fun γ => ?_⟩
  obtain ⟨δ, hδ, hc⟩ := exists_contMDiffOn_loop_homotopic (I := 𝓡∂ 3) γ⁻¹
  have e : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ.symm) :=
    inv_injective <| hc.symm.trans (inv_inv _).symm
  refine Continuous.subtype_mk (continuous_of_hasHolonomyAlong hA hδ fun t => ?_) _
  have h := hρ t δ hδ
  rwa [← e] at h

end Gauge
