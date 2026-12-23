/-
Orbits next to the two axes of a box in an ordered family.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Confine
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepBoxes

/-!
# Orbits next to the axes of a box

If no connection leaves a centre, the orbits which come close to it off its first axis rise above
the upper level; if none arrives, those which come close to it off its second axis come from below
the lower one.  Two points of a box on one orbit and close to the first axis have the same
invariants: the direction of the first coordinate and the second coordinate scaled by the norm of
the first.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.precomp`: the boxes changed by linear maps;
* `HandleCalculus.Cerf.IsOrderedFamily.exists_radius_exit`, `exists_radius_enter`: what comes
  close to a centre;
* `HandleCalculus.Cerf.IsOrderedFamily.exists_radius_orbit`: the invariants of an orbit.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition Rechart

/-- A point of the domain is flowed to the unit first coordinate. -/
theorem exists_boxFlow_fst_unit {p : ℂ × ℂ} (h0 : p.1 ≠ 0) (h : ‖p.1‖ * ‖p.2‖ < 2) :
    ∃ t : ℝ, boxFlow t p ∈ (boxDomain : Set (ℂ × ℂ)) ∧
      boxFlow t p = (‖p.1‖⁻¹ • p.1, ‖p.1‖ • p.2) := by
  have hn : 0 < ‖p.1‖ := norm_pos_iff.2 h0
  have e : boxFlow (Real.log ‖p.1‖) p = (‖p.1‖⁻¹ • p.1, ‖p.1‖ • p.2) := by
    rw [boxFlow_apply, Real.exp_neg, Real.exp_log hn]
  refine ⟨_, ?_, e⟩
  rw [e]
  refine ⟨?_, ?_⟩ <;> simp only [norm_smul, norm_inv, norm_norm]
  · rw [inv_mul_cancel₀ hn.ne']
    exact one_lt_two
  · exact h

/-- A point of the domain is flowed to the unit second coordinate. -/
theorem exists_boxFlow_snd_unit {p : ℂ × ℂ} (h0 : p.2 ≠ 0) (h : ‖p.1‖ * ‖p.2‖ < 2) :
    ∃ t : ℝ, boxFlow t p ∈ (boxDomain : Set (ℂ × ℂ)) ∧
      boxFlow t p = (‖p.2‖ • p.1, ‖p.2‖⁻¹ • p.2) := by
  have hn : 0 < ‖p.2‖ := norm_pos_iff.2 h0
  have e : boxFlow (-Real.log ‖p.2‖) p = (‖p.2‖ • p.1, ‖p.2‖⁻¹ • p.2) := by
    rw [boxFlow_apply, neg_neg, Real.exp_neg, Real.exp_log hn]
  refine ⟨_, ?_, e⟩
  rw [e]
  refine ⟨?_, ?_⟩ <;> simp only [norm_smul, norm_inv, norm_norm]
  · rwa [mul_comm]
  · rw [inv_mul_cancel₀ hn.ne']
    exact one_lt_two

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {m : ℕ}
  {g : M → ℝ} {a b : ℝ} {W : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M}
  {c : Fin m → ℂ × ℂ → M}

namespace IsOrderedFamily

variable (F : IsOrderedFamily g a b W ψ c)
include F

/-- The boxes changed by linear maps which commute with the flow of boxes. -/
theorem precomp (L : Fin m → (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ))
    (hm : ∀ i, ∀ p ∈ boxDomain, L i p ∈ (boxDomain : Set (ℂ × ℂ)))
    (hL : ∀ i t p, boxFlow t (L i p) = L i (boxFlow t p)) :
    IsOrderedFamily g a b W ψ fun i p => c i (L i p) where
  isMorse := F.isMorse
  smooth := F.smooth
  isFlow := F.isFlow
  pseudo := F.pseudo
  exists_index := F.exists_index
  eventuallyEq := F.eventuallyEq
  isFlowBox u i := isFlowBox_precomp (F.isFlowBox u i) (L i) (hm i) (hL i)
  disjoint i j hij := (F.disjoint hij).mono
    (by rintro _ ⟨p, hp, rfl⟩; exact mem_image_of_mem (c i) (hm i p hp))
    (by rintro _ ⟨p, hp, rfl⟩; exact mem_image_of_mem (c j) (hm j p hp))
  centre p := by simpa using F.centre p

variable [T2Space M] [CompactSpace M]

/-- Near the first axis two points of a box on one orbit have the same invariants. -/
theorem exists_radius_orbit (k : Fin m) :
    ∃ r, 0 < r ∧ ∀ u, ∀ p ∈ (boxDomain : Set (ℂ × ℂ)), ∀ q ∈ (boxDomain : Set (ℂ × ℂ)),
      p.1 ≠ 0 → q.1 ≠ 0 → ‖p.1‖ * ‖p.2‖ < r → ‖q.1‖ * ‖q.2‖ < r → ∀ t,
      ψ u t (c k p) = c k q →
        ‖p.1‖ • p.2 = ‖q.1‖ • q.2 ∧ ‖p.1‖⁻¹ • p.1 = ‖q.1‖⁻¹ • q.1 := by
  have hbox := F.isFlowBox 0 k
  set γ := g (c k 0)
  have hd : ∀ e : ℂ, ‖e‖ = 1 → ((e, 0) : ℂ × ℂ) ∈ boxDomain := fun e he =>
    ⟨he.trans_lt one_lt_two, by simp⟩
  have hlt : ∀ e ∈ sphere (0 : ℂ) 1, g (c k (e, 0)) < γ := fun e he => by
    rw [mem_sphere_zero_iff_norm] at he
    refine lt_of_tendsto_atTop F.isMorse.1 (F.pseudo 0) (F.isFlow 0) (fun hc => ?_)
      (box_tendsto_center hbox (he.trans_lt one_lt_two))
    have e' : c k (e, 0) = c k 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr fun t => ((F.pseudo 0).flow_eq_self (F.isFlow 0) hc t).symm)
      (box_tendsto_center hbox (he.trans_lt one_lt_two))
    have h1 := congrArg Prod.fst (hbox.injOn (hd e he) (by simp [boxDomain]) e')
    simp only [Prod.fst_zero] at h1
    simp [h1] at he
  have hcont : ContinuousOn (fun e : ℂ => g (c k (e, 0))) (sphere 0 1) := fun e he => by
    rw [mem_sphere_zero_iff_norm] at he
    exact (F.isMorse.1.continuous.continuousAt.comp (ContinuousAt.comp (g := c k)
      (f := fun e : ℂ => (e, (0 : ℂ)))
      (hbox.isLocalDiffeomorphAt _ (hd e he)).contMDiffAt.continuousAt
      (by fun_prop))).continuousWithinAt
  obtain ⟨e₀, he₀, hmax⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ hcont
  obtain ⟨v, hv, hreg⟩ : ∃ v ∈ Ioo (g (c k (e₀, 0))) γ,
      v ∉ g '' {p | IsCriticalPoint (𝓡 4) g p} :=
    (((Ioo_infinite (hlt e₀ he₀)).sdiff
      (F.isMorse.finite_setOf_isCriticalPoint.image g)).nonempty).elim fun v hv => ⟨v, hv.1, hv.2⟩
  have hcut : ∀ u, IsFlowCut (W u) fun x => g x - v := fun u =>
    isFlowCut_sub_const F.isMorse.1 (F.pseudo u) fun p hp e => hreg ⟨p, hp, e⟩
  obtain ⟨δ, hδ, -, hcross⟩ := exists_boxFlow_side_eq_zero (h := fun x => g x - v) hbox
    (F.isMorse.1.continuous.sub continuous_const) (sub_pos.2 hv.2)
    fun e he => sub_neg.2 ((hmax (mem_sphere_zero_iff_norm.2 he)).trans_lt hv.1)
  refine ⟨min δ 1, lt_min hδ one_pos, fun u p hp q hq hp1 hq1 hpr hqr t ht => ?_⟩
  have h2 : (1 : ℝ) < 2 := one_lt_two
  obtain ⟨a₁, ha₁, ea⟩ := exists_boxFlow_fst_unit hp1
    ((hpr.trans_le (min_le_right _ _)).trans h2)
  obtain ⟨b₁, hb₁, eb⟩ := exists_boxFlow_fst_unit hq1
    ((hqr.trans_le (min_le_right _ _)).trans h2)
  set p' := boxFlow a₁ p
  set q' := boxFlow b₁ q
  have hu : ∀ {z : ℂ}, z ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 := fun hz => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have hp' : ‖p'.1‖ = 1 ∧ ‖p'.2‖ < δ := by
    rw [ea]
    refine ⟨hu hp1, ?_⟩
    simp only [norm_smul, norm_norm]
    exact hpr.trans_le (min_le_left _ _)
  have hq' : ‖q'.1‖ = 1 ∧ ‖q'.2‖ < δ := by
    rw [eb]
    refine ⟨hu hq1, ?_⟩
    simp only [norm_smul, norm_norm]
    exact hqr.trans_le (min_le_left _ _)
  obtain ⟨s, hs, hs0⟩ := hcross p' hp'.1 hp'.2
  obtain ⟨s', hs', hs0'⟩ := hcross q' hq'.1 hq'.2
  have e1 := crossPoint_eq_of_box (hcut u) (F.isFlow u) (F.isFlowBox u k) ha₁ hs hs0
  have e2 := crossPoint_eq_of_box (hcut u) (F.isFlow u) (F.isFlowBox u k) hb₁ hs' hs0'
  have hflow : ψ u (b₁ + t - a₁) (c k p') = c k q' := by
    rw [← (F.isFlowBox u k).flow_eq p hp a₁ ha₁, ← (F.isFlow u).map_add,
      show b₁ + t - a₁ + a₁ = b₁ + t by ring, (F.isFlow u).map_add, ht,
      (F.isFlowBox u k).flow_eq q hq b₁ hb₁]
  have e3 := crossPoint_flow (hcut u) (F.isFlow u) e1.1 (b₁ + t - a₁)
  rw [hflow, e1.2, e2.2] at e3
  have e4 := (F.isFlowBox u k).injOn hs' hs e3
  simp only [boxFlow_apply, Prod.mk.injEq] at e4
  obtain ⟨e5, e6⟩ := e4
  have hss : s' = s := by
    have := congrArg norm e5
    simp only [norm_smul, hp'.1, hq'.1, mul_one, Real.norm_eq_abs, Real.abs_exp] at this
    linarith [Real.exp_injective this]
  subst hss
  have e7 := smul_right_injective ℂ (Real.exp_pos _).ne' e5
  have e8 := smul_right_injective ℂ (Real.exp_pos _).ne' e6
  rw [ea, eb] at e7 e8
  exact ⟨e8.symm, e7.symm⟩

variable [FiniteDimensional ℝ P]

/-- If no connection leaves a centre, the orbits which come close to it off its first axis rise
above the upper level, for all nearby members. -/
theorem exists_radius_exit {u₀ : P} {k : Fin m}
    (hno : ∀ k' e, ¬IsConnection (ψ u₀) (c k) (c k') e) :
    ∃ r, 0 < r ∧ ∀ᶠ u in 𝓝 u₀, ∀ p ∈ (boxDomain : Set (ℂ × ℂ)), p.2 ≠ 0 →
      ‖p.1‖ * ‖p.2‖ < r → ∃ t, b < g (ψ u t (c k p)) := by
  have hev : ∀ᶠ z : P × ℂ in 𝓝 (u₀, 0), ∀ e ∈ sphere (0 : ℂ) 1,
      ∃ t, b < g (ψ z.1 t (c k (z.2, e))) := by
    refine (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
      (P := fun (z : P × ℂ) e => ∃ t, b < g (ψ z.1 t (c k (z.2, e)))) fun e he => ?_
    rw [mem_sphere_zero_iff_norm] at he
    obtain ⟨t, ht⟩ := F.exists_lt_of_forall_not_isConnection he fun k' => hno k' e
    have hd : ((0 : ℂ), e) ∈ boxDomain := ⟨by simp, he.trans_lt one_lt_two⟩
    have hx : ContinuousAt (fun w : (P × ℂ) × ℂ => c k (w.1.2, w.2)) ((u₀, 0), e) :=
      ContinuousAt.comp (g := c k) (f := fun w : (P × ℂ) × ℂ => (w.1.2, w.2))
        ((F.isFlowBox u₀ k).isLocalDiffeomorphAt _ hd).contMDiffAt.continuousAt (by fun_prop)
    have hc : ContinuousAt (fun w : (P × ℂ) × ℂ => g (ψ w.1.1 t (c k (w.1.2, w.2))))
        ((u₀, 0), e) :=
      F.isMorse.1.continuous.continuousAt.comp' (ContinuousAt.comp'
        (g := fun q : P × ℝ × M => ψ q.1 q.2.1 q.2.2)
        (F.smooth.contMDiff_flow F.isFlow).continuous.continuousAt
        ((continuousAt_fst.fst).prodMk (continuousAt_const.prodMk hx)))
    exact (hc.eventually (lt_mem_nhds ht)).mono fun w hw => ⟨t, hw⟩
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  refine ⟨min r 1, lt_min hr one_pos, hpa.mono fun u hu p hp hp2 hpr => ?_⟩
  obtain ⟨t₀, ht₀, e₀⟩ := exists_boxFlow_snd_unit hp2
    ((hpr.trans_le (min_le_right _ _)).trans one_lt_two)
  obtain ⟨t, ht⟩ := hab hu (hball (‖p.2‖ • p.1) (by
      rw [mem_ball_zero_iff, norm_smul, norm_norm, mul_comm]
      exact hpr.trans_le (min_le_left _ _))) (‖p.2‖⁻¹ • p.2) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hp2)])
  refine ⟨t + t₀, ?_⟩
  rwa [(F.isFlow u).map_add, (F.isFlowBox u k).flow_eq p hp t₀ ht₀, e₀]

/-- If no connection arrives at a centre, the orbits which come close to it off its second axis
come from below the lower level, for all nearby members. -/
theorem exists_radius_enter {u₀ : P} {l : Fin m}
    (hno : ∀ l' e, ¬IsConnection (ψ u₀) (c l') (c l) e) :
    ∃ r, 0 < r ∧ ∀ᶠ u in 𝓝 u₀, ∀ p ∈ (boxDomain : Set (ℂ × ℂ)), p.1 ≠ 0 →
      ‖p.1‖ * ‖p.2‖ < r → ∃ t, g (ψ u t (c l p)) < a := by
  have hev : ∀ᶠ z : P × ℂ in 𝓝 (u₀, 0), ∀ e ∈ sphere (0 : ℂ) 1,
      ∃ t, g (ψ z.1 t (c l (e, z.2))) < a := by
    refine (isCompact_sphere (0 : ℂ) 1).eventually_forall_of_forall_eventually
      (P := fun (z : P × ℂ) e => ∃ t, g (ψ z.1 t (c l (e, z.2))) < a) fun e he => ?_
    rw [mem_sphere_zero_iff_norm] at he
    obtain ⟨⟨p, hp, hbot⟩, -⟩ := exists_limits F.isMorse (F.pseudo u₀) (F.isFlow u₀) (c l (e, 0))
    have hin : c l (e, 0) ∈ IsFlowCut.crossed (ψ u₀) fun x => g x - a := by
      by_contra h
      obtain ⟨l', e', t, hl, -⟩ := F.exists_connection_of_notMem he h
      exact hno l' e' hl
    have hlow := ((mem_crossed_sub_iff (F.isFlowCut u₀) (F.isFlow u₀) hp
      ((F.pseudo u₀).eq_zero_iff.2 (F.critical l)) hbot
      (box_tendsto_center (F.isFlowBox u₀ l) (he.trans_lt one_lt_two))).1 hin).1
    obtain ⟨t, ht⟩ := (((F.isMorse.1.continuous.tendsto p).comp hbot).eventually
      (eventually_lt_nhds hlow)).exists
    have hd : (e, (0 : ℂ)) ∈ boxDomain := ⟨he.trans_lt one_lt_two, by simp⟩
    have hx : ContinuousAt (fun w : (P × ℂ) × ℂ => c l (w.2, w.1.2)) ((u₀, 0), e) :=
      ContinuousAt.comp (g := c l) (f := fun w : (P × ℂ) × ℂ => (w.2, w.1.2))
        ((F.isFlowBox u₀ l).isLocalDiffeomorphAt _ hd).contMDiffAt.continuousAt (by fun_prop)
    have hc : ContinuousAt (fun w : (P × ℂ) × ℂ => g (ψ w.1.1 t (c l (w.2, w.1.2))))
        ((u₀, 0), e) :=
      F.isMorse.1.continuous.continuousAt.comp' (ContinuousAt.comp'
        (g := fun q : P × ℝ × M => ψ q.1 q.2.1 q.2.2)
        (F.smooth.contMDiff_flow F.isFlow).continuous.continuousAt
        ((continuousAt_fst.fst).prodMk (continuousAt_const.prodMk hx)))
    exact (hc.eventually (eventually_lt_nhds ht)).mono fun w hw => ⟨t, hw⟩
  rw [nhds_prod_eq, eventually_prod_iff] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := hev
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  refine ⟨min r 1, lt_min hr one_pos, hpa.mono fun u hu p hp hp1 hpr => ?_⟩
  obtain ⟨t₀, ht₀, e₀⟩ := exists_boxFlow_fst_unit hp1
    ((hpr.trans_le (min_le_right _ _)).trans one_lt_two)
  obtain ⟨t, ht⟩ := hab hu (hball (‖p.1‖ • p.2) (by
      rw [mem_ball_zero_iff, norm_smul, norm_norm]
      exact hpr.trans_le (min_le_left _ _))) (‖p.1‖⁻¹ • p.1) (by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hp1)])
  refine ⟨t + t₀, ?_⟩
  rwa [(F.isFlow u).map_add, (F.isFlowBox u l).flow_eq p hp t₀ ht₀, e₀]

end IsOrderedFamily

end HandleCalculus.Cerf

end
