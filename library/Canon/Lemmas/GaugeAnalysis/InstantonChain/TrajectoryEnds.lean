/-
The classes at the two ends of an orbit of trajectories.
-/
import Canon.InstantonFloer.Natural
import Canon.Lemmas.GaugeAnalysis.InstantonChain.ChainClasses

/-!
# An orbit of trajectories joins one class to one class

A trajectory tends pointwise to its ends, so the trajectories of one orbit start in one class of
critical points and end in one class.  The chains of oriented critical points of different classes
differ, even up to sign.  Hence an orbit that carries something carries the oriented critical
points of one class only, to chains of one class, and its homomorphism is zero on the summands of
all the other classes.

## Main results

* `GaugeAnalysis.InstantonChain.gaugeRel_ends`: the ends of two trajectories with one orbit.
* `GaugeAnalysis.InstantonChain.gaugeRel_of_carries`: an orbit carries one class to one class.
* `GaugeAnalysis.InstantonChain.trajectoryHom_eq_zero_of_not_gaugeRel`: the other summands.
-/

open scoped Quaternion ContDiff
open Metric Filter SingularInstanton

noncomputable section

namespace GaugeAnalysis.InstantonChain

variable {U V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {f : Form → ℝ} {v : Fin 3 → ℍ[ℝ] → ℝ}
  {θ : Form}

/-- For a positive definite metric a trajectory tends at each point of `V` to its two ends. -/
theorem tendsto_ends {α β : Form} {A : ℝ → Form} (h : IsFlowLine V G A₀ f α β A) (a : Fin 3)
    {x : ℍ[ℝ]} (hx : x ∈ V) (hG : (G x).PosDef) :
    Tendsto (fun t => A t a x) atBot (nhds (α a x)) ∧
      Tendsto (fun t => A t a x) atTop (nhds (β a x)) := by
  constructor
  · obtain ⟨δ, hδ, hC⟩ := h.2.2.2.1
    obtain ⟨C, hC⟩ := hC 0 0
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun t =>
      Real.sqrt (G x a a) * (C * Real.exp (δ * t))) (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ ?_)
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      refine (norm_snd_le_pairNorm hG ((0 : ℍ[ℝ] → ℍ[ℝ]), A t - α) a).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      simpa [abs_of_nonpos ht] using hC t ht x hx
    · simpa using ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hδ)).const_mul
        C).const_mul (Real.sqrt (G x a a))
  · obtain ⟨δ, hδ, hC⟩ := h.2.2.2.2
    obtain ⟨C, hC⟩ := hC 0 0
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun t =>
      Real.sqrt (G x a a) * (C * Real.exp (-δ * t))) (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ ?_)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      refine (norm_snd_le_pairNorm hG ((0 : ℍ[ℝ] → ℍ[ℝ]), A t - β) a).trans
        (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      simpa [abs_of_nonneg ht] using hC t ht x hx
    · simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul
        C).const_mul (Real.sqrt (G x a a))

/-- Trajectories with one orbit start at gauge equivalent connections and end at gauge
equivalent connections. -/
theorem gaugeRel_ends (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hG : ∀ x ∈ V, (G x).PosDef) {α β α' β' : Form} {A A' : ℝ → Form}
    (h : IsFlowLine V G A₀ f α β A) (h' : IsFlowLine V G A₀ f α' β' A')
    (hO : trajectoryOrbit V A = trajectoryOrbit V A') :
    GaugeRel V α α' ∧ GaugeRel V β β' := by
  have hself : A' ∈ trajectoryOrbit V A := hO ▸ ⟨fun _ => 1,
    ⟨contDiffOn_const, fun _ _ => norm_one⟩, 0, fun t b y hy => by
      rw [add_zero, gaugeTransform_of_eq_one hU hV (fun _ _ => rfl) _ b hy]⟩
  obtain ⟨g, hg, c, hgc⟩ := hself
  have key : ∀ b, ∀ y ∈ V, ∀ (l : Filter ℝ) (γ γ' : Form), l.NeBot → Tendsto (· + c) l l →
      Tendsto (fun t => A t b y) l (nhds (γ b y)) → Tendsto (fun t => A' t b y) l (nhds (γ' b y)) →
        γ' b y = gaugeTransform g γ b y := by
    intro b y hy l γ γ' hne hc ht ht'
    refine tendsto_nhds_unique ht' (((((ht.comp hc).const_mul (g y)⁻¹).mul_const (g y)).add_const
      ((g y)⁻¹ * frameDeriv b g y)).congr fun t => ?_)
    rw [hgc t b y hy]
    rfl
  refine ⟨⟨g, hg, fun b y hy => ?_⟩, ⟨g, hg, fun b y hy => ?_⟩⟩
  · exact key b y hy atBot α α' atBot_neBot (tendsto_atBot_add_const_right _ c tendsto_id)
      (tendsto_ends h b hy (hG y hy)).1 (tendsto_ends h' b hy (hG y hy)).1
  · exact key b y hy atTop β β' atTop_neBot (tendsto_atTop_add_const_right _ c tendsto_id)
      (tendsto_ends h b hy (hG y hy)).2 (tendsto_ends h' b hy (hG y hy)).2

/-- Two oriented critical points with one chain up to sign lie in one class. -/
theorem gaugeRel_of_chain_eq (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (p q : Generator V G A₀ f v θ) {k l : ℤ} (hk : IsUnit k)
    (h : k • (QuotientAddGroup.mk (Finsupp.single p 1) : Chain V G A₀ f v θ) =
      l • QuotientAddGroup.mk (Finsupp.single q 1)) : GaugeRel V p.1.1 q.1.1 := by
  classical
  have hE := gaugeRel_equivalence (U := U) hU hV
  let S : (Generator V G A₀ f v θ →₀ ℤ) →+ ZMod 2 :=
    Finsupp.liftAddHom fun r => if GaugeRel V p.1.1 r.1.1 then Int.castAddHom (ZMod 2) else 0
  have hS : ∀ r m, S (Finsupp.single r m) =
      if GaugeRel V p.1.1 r.1.1 then (m : ZMod 2) else 0 := fun r m => by
    by_cases hr : GaugeRel V p.1.1 r.1.1 <;> simp [S, hr]
  have hle : relations V G A₀ f v θ ≤ S.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro x (⟨r, s, ε, δ, hrs, hne, hε, hδ, rfl⟩ | ⟨r, s, g, hg, hrs, -, -, rfl⟩) <;>
      show S _ = 0 <;> rw [map_sub, hS, hS]
    · have hodd : ((ε * δ : ℤ) : ZMod 2) = 1 := by
        rcases hε.eq_zero_or with rfl | rfl | rfl <;> rcases hδ.eq_zero_or with rfl | rfl | rfl <;>
          first | exact absurd rfl hne | decide
      rw [hrs, hodd, Int.cast_one, sub_self]
    · have hiff : GaugeRel V p.1.1 r.1.1 ↔ GaugeRel V p.1.1 s.1.1 :=
        ⟨fun hp => hE.trans hp ⟨g, hg, hrs⟩, fun hp => hE.trans hp (hE.symm ⟨g, hg, hrs⟩)⟩
      rw [if_congr hiff rfl rfl, sub_self]
  by_contra hn
  have e := congrArg (QuotientAddGroup.lift _ S hle) h
  rw [map_zsmul, map_zsmul] at e
  simp only [QuotientAddGroup.lift_mk, hS, if_pos (hE.refl p.1.1), if_neg hn, smul_zero] at e
  rcases Int.isUnit_iff.1 hk with rfl | rfl <;> simp at e

/-- **An orbit carries one class to one class**: two oriented critical points that it carries are
gauge equivalent, and their chains go to multiples of two gauge equivalent ones. -/
theorem gaugeRel_of_carries (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hG : ∀ x ∈ V, (G x).PosDef) {O : Set (ℝ → Form)} {p p' : Generator V G A₀ f v θ}
    {x x' : Chain V G A₀ f v θ}
    (h : Carries V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single p 1)) x)
    (h' : Carries V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single p' 1)) x') :
    GaugeRel V p.1.1 p'.1.1 ∧ ∃ q q' : Generator V G A₀ f v θ, GaugeRel V q.1.1 q'.1.1 ∧
      (∃ k : ℤ, x = k • QuotientAddGroup.mk (Finsupp.single q 1)) ∧
      ∃ k : ℤ, x' = k • QuotientAddGroup.mk (Finsupp.single q' 1) := by
  obtain ⟨r, q, A, σ, τ, rfl, hA, -, -, -, -, hτ, hc, rfl⟩ := h
  obtain ⟨r', q', A', σ', τ', hO, hA', -, -, -, -, hτ', hc', rfl⟩ := h'
  have hE := gaugeRel_equivalence (U := U) hU hV
  obtain ⟨h1, h2⟩ := gaugeRel_ends hU hV hG hA hA' hO
  have hp : GaugeRel V p.1.1 r.1.1 :=
    gaugeRel_of_chain_eq hU hV p r isUnit_one ((one_zsmul _).trans hc)
  have hp' : GaugeRel V p'.1.1 r'.1.1 :=
    gaugeRel_of_chain_eq hU hV p' r' isUnit_one ((one_zsmul _).trans hc')
  exact ⟨hE.trans (hE.trans hp h1) (hE.symm hp'), q, q', h2, ⟨_, rfl⟩, _, rfl⟩

/-- The homomorphism of an orbit that carries `p` is zero on the oriented critical points of the
other classes. -/
theorem trajectoryHom_eq_zero_of_not_gaugeRel (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hG : ∀ x ∈ V, (G x).PosDef) {O : Set (ℝ → Form)} {p r : Generator V G A₀ f v θ}
    {x : Chain V G A₀ f v θ}
    (h : Carries V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single p 1)) x)
    (hr : ¬ GaugeRel V p.1.1 r.1.1) :
    trajectoryHom V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single r 1)) = 0 := by
  have hnone : ∀ y, ¬ Carries V G A₀ f v θ O (QuotientAddGroup.mk (Finsupp.single r 1)) y :=
    fun y hy => hr (gaugeRel_of_carries hU hV hG h hy).1
  simp [trajectoryHom, trajectoryImage, dif_neg fun h' => hnone _ (h' : ∃! y, _).choose_spec.1]

end GaugeAnalysis.InstantonChain

end
