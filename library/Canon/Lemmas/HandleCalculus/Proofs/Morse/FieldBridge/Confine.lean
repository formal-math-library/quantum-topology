/-
The connections of the fields near one whose connections all end at one zero.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Connection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Confining the connections of nearby fields

An orbit out of a zero of index two which is not a connection rises above the upper level, so the
directions of connections form a closed set.  If all connections of a member end at one zero, then
so do those of the nearby members, and these start near the given ones.  A transverse connection
is isolated in parameter and direction, so transverse connections are finitely many.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.eventually_not_isConnection`: directions of no connection;
* `HandleCalculus.Cerf.IsOrderedFamily.eventually_connection_mem`: confinement;
* `HandleCalculus.Cerf.IsOrderedFamily.eventually_eq_of_transverse`: isolation;
* `HandleCalculus.Cerf.IsOrderedFamily.finite_connections`: finiteness.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition Rechart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {m : ℕ} {g : M → ℝ} {a b : ℝ} {c : Fin m → ℂ × ℂ → M}

namespace IsOrderedFamily

section

variable {W : P → M → EuclideanSpace ℝ (Fin 4)} {ψ : P → ℝ → M → M}
  (F : IsOrderedFamily g a b W ψ c)
include F

/-- Points of the second unit circles lie on different orbits. -/
theorem eq_of_flow_eq {u : P} {l l' : Fin m} {e e' : ℂ} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) {t : ℝ}
    (h : ψ u t (c l (0, e)) = c l' (0, e')) : t = 0 ∧ l = l' ∧ e = e' := by
  have h3 := (F.isFlowBox u l').tendsto_snd (he'.trans_lt one_lt_two)
  rw [← h, (tendsto_flow_iff (F.isFlow u) t).2] at h3
  obtain rfl : l = l' := F.eq_of_value (congrArg g
    (tendsto_nhds_unique ((F.isFlowBox u l).tendsto_snd (he.trans_lt one_lt_two)) h3))
  obtain ⟨ht, hee⟩ := box_core_eq (F.isFlow u).reverse (isFlowBox_swap (F.isFlowBox u l)) he he'
    (t := -t) (by rw [neg_neg]; exact h)
  exact ⟨neg_eq_zero.1 ht, rfl, hee⟩

variable [CompactSpace M]

/-- An orbit out of a centre rises above the upper level unless it is a connection. -/
theorem exists_lt_of_forall_not_isConnection {u : P} {l : Fin m} {e : ℂ} (he : ‖e‖ = 1)
    (h : ∀ k, ¬IsConnection (ψ u) (c l) (c k) e) : ∃ t, b < g (ψ u t (c l (0, e))) := by
  obtain ⟨-, ⟨p, hp, htop⟩⟩ := exists_limits F.isMorse (F.pseudo u) (F.isFlow u) (c l (0, e))
  have hpc := (F.pseudo u).eq_zero_iff.1 hp
  have hap : a < g p := (F.middle l).1.trans ((lt_of_tendsto_atBot F.isMorse.1 (F.pseudo u)
    (F.isFlow u) (F.not_critical_snd l he)
    ((F.isFlowBox u l).tendsto_snd (he.trans_lt one_lt_two))).trans
    (lt_of_tendsto_atTop F.isMorse.1 (F.pseudo u) (F.isFlow u) (F.not_critical_snd l he) htop))
  have hpb : b < g p := (not_lt.1 fun hpb => by
    obtain ⟨k, rfl⟩ := F.exists_centre hpc hap hpb
    exact h k ⟨he, htop⟩).lt_of_ne (F.ne_right hpc).symm
  exact (((F.isMorse.1.continuous.tendsto p).comp htop).eventually (lt_mem_nhds hpb)).exists

variable [FiniteDimensional ℝ P]

/-- Near a direction of no connection all directions are of no connection. -/
theorem eventually_not_isConnection {u₀ : P} {l : Fin m} {z₀ : Circle}
    (h : ∀ k, ¬IsConnection (ψ u₀) (c l) (c k) (z₀ : ℂ)) :
    ∀ᶠ q : P × Circle in 𝓝 (u₀, z₀), ∀ k, ¬IsConnection (ψ q.1) (c l) (c k) (q.2 : ℂ) := by
  obtain ⟨t, ht⟩ := F.exists_lt_of_forall_not_isConnection (Circle.norm_coe z₀) h
  have hd : ((0 : ℂ), (z₀ : ℂ)) ∈ boxDomain :=
    ⟨by simp, (Circle.norm_coe z₀).trans_lt one_lt_two⟩
  have hx : ContinuousAt (fun q : P × Circle => c l (0, (q.2 : ℂ))) (u₀, z₀) :=
    ContinuousAt.comp' ((F.isFlowBox u₀ l).isLocalDiffeomorphAt _ hd).contMDiffAt.continuousAt
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hg : ContinuousAt (fun q : P × Circle => g (ψ q.1 t (c l (0, (q.2 : ℂ))))) (u₀, z₀) :=
    F.isMorse.1.continuous.continuousAt.comp' (ContinuousAt.comp'
      (g := fun q : P × ℝ × M => ψ q.1 q.2.1 q.2.2)
      (F.smooth.contMDiff_flow F.isFlow).continuous.continuousAt
      (continuousAt_fst.prodMk (continuousAt_const.prodMk hx)))
  filter_upwards [hg.eventually (lt_mem_nhds ht)] with q hq k hk
  exact (hq.trans_le (((F.pseudo q.1).monotone_height (F.isFlow q.1) F.isMorse.1 _).ge_of_tendsto
    ((F.isMorse.1.continuous.tendsto _).comp hk.2) t)).not_gt (F.middle k).2

/-- If all connections of a member end at one centre, those of the nearby members end there and
start near these. -/
theorem eventually_connection_mem {u₀ : P} {k₀ : Fin m}
    (hone : ∀ l k e, IsConnection (ψ u₀) (c l) (c k) e → k = k₀) {N : Set (Fin m × Circle)}
    (hN : IsOpen N)
    (hS : ∀ l (z : Circle), IsConnection (ψ u₀) (c l) (c k₀) (z : ℂ) → (l, z) ∈ N) :
    ∀ᶠ u in 𝓝 u₀, ∀ l k (z : Circle),
      IsConnection (ψ u) (c l) (c k) (z : ℂ) → k = k₀ ∧ (l, z) ∈ N := by
  have h1 : ∀ k, ∀ᶠ u in 𝓝 u₀, k ≠ k₀ → ∀ l e, ¬IsConnection (ψ u) (c l) (c k) e := fun k => by
    rcases eq_or_ne k k₀ with rfl | hne
    · exact Eventually.of_forall fun u h => absurd rfl h
    · exact (F.eventually_no_connection_into fun l e h => hne (hone l k e h)).mono
        fun u hu _ => hu
  have h2 : ∀ l, ∀ᶠ u in 𝓝 u₀, ∀ z ∈ (univ : Set Circle),
      (l, z) ∈ N ∨ ∀ k, ¬IsConnection (ψ u) (c l) (c k) (z : ℂ) := fun l => by
    refine isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun u (z : Circle) => (l, z) ∈ N ∨ ∀ k, ¬IsConnection (ψ u) (c l) (c k) (z : ℂ))
      fun z _ => ?_
    by_cases hz : (l, z) ∈ N
    · have hl : Continuous fun q : P × Circle => (l, q.2) :=
        continuous_const.prodMk continuous_snd
      exact (hl.continuousAt.eventually_mem (hN.mem_nhds hz)).mono fun q hq => .inl hq
    · refine (F.eventually_not_isConnection fun k hk => hz (hS l z ?_)).mono fun q hq => .inr hq
      rwa [← hone l k z hk]
  filter_upwards [eventually_all.2 h1, eventually_all.2 h2] with u hu1 hu2 l k z hk
  refine ⟨?_, (hu2 l z (mem_univ z)).resolve_right fun h => h k hk⟩
  by_contra hne
  exact hu1 k hne l z hk

end

section

variable {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → ℝ → M → M}
  (F : IsOrderedFamily g a b W ψ c)
include F

/-- A transverse connection is isolated in parameter and direction. -/
theorem eventually_eq_of_transverse {l k : Fin m} {p : ℝ × ℝ}
    (h : IsTransverseConnection ψ (c l) (c k) p) :
    ∀ᶠ q in 𝓝 p, IsConnection (ψ q.1) (c l) (c k) (Circle.exp q.2 : ℂ) → q = p := by
  obtain ⟨t, γ, hγ, hγ0, hγ2, hev, hbij⟩ := h
  have hd : DifferentiableAt ℝ (fun q => (γ q).2) p := hγ.snd.differentiableAt (by simp)
  have hne : ∀ᶠ q in 𝓝[≠] p, (γ q).2 ≠ 0 :=
    hd.hasFDerivAt.eventually_ne (c := (0 : ℂ))
      (let ⟨K, _, hK⟩ := (LinearMap.injective_iff_antilipschitz _).1 hbij.injective; ⟨K, hK⟩)
  filter_upwards [F.eventually_isConnection_iff hγ.continuousAt hγ0 hγ2 hev,
    eventually_nhdsWithin_iff.1 hne] with q hq hq0 hc
  by_contra hqp
  exact hq0 hqp (hq.1 hc)

/-- Transverse connections with one end are finitely many. -/
theorem finite_connections [CompactSpace M] {u₀ : ℝ} {k₀ : Fin m}
    (hone : ∀ l k e, IsConnection (ψ u₀) (c l) (c k) e → k = k₀)
    (htr : ∀ l θ, IsConnection (ψ u₀) (c l) (c k₀) (Circle.exp θ : ℂ) →
      IsTransverseConnection ψ (c l) (c k₀) (u₀, θ)) :
    {p : Fin m × Circle | IsConnection (ψ u₀) (c p.1) (c k₀) (p.2 : ℂ)}.Finite := by
  set S := {p : Fin m × Circle | IsConnection (ψ u₀) (c p.1) (c k₀) (p.2 : ℂ)}
  have hclosed : IsClosed S := by
    refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun p hp => ?_)
    have h := (F.eventually_not_isConnection (u₀ := u₀) (l := p.1) (z₀ := p.2)
      fun k hk => hp (by simpa [S, ← hone _ _ _ hk] using hk))
    rw [nhds_prod_eq] at h
    rw [show 𝓝 p = 𝓝 (p.1, p.2) from rfl, nhds_prod_eq, nhds_discrete, eventually_prod_iff]
    obtain ⟨_, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h
    exact ⟨(· = p.1), rfl, pb, hpb, fun {l} hl {z} hz hk => hab hpa.self_of_nhds hz k₀ (hl ▸ hk)⟩
  refine hclosed.isCompact.finite (isDiscrete_iff_nhdsNE.2 fun p hp => ?_)
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective p.2
  have hθS : IsConnection (ψ u₀) (c p.1) (c k₀) (Circle.exp θ : ℂ) := by rw [hθ]; exact hp
  have h1 : ∀ᶠ θ' in 𝓝 θ,
      IsConnection (ψ u₀) (c p.1) (c k₀) (Circle.exp θ' : ℂ) → θ' = θ :=
    (((continuous_const.prodMk continuous_id).tendsto θ).eventually
      (F.eventually_eq_of_transverse (htr _ _ hθS))).mono fun _ h hc => congrArg Prod.snd (h hc)
  have h2 : ∀ᶠ z : Circle in 𝓝 p.2, IsConnection (ψ u₀) (c p.1) (c k₀) (z : ℂ) → z = p.2 := by
    rw [← hθ, ← isLocalHomeomorph_circleExp.map_nhds_eq θ, eventually_map]
    exact h1.mono fun θ' h hc => congrArg Circle.exp (h hc)
  rw [← disjoint_iff, disjoint_principal_right]
  refine eventually_nhdsWithin_iff.2 ?_
  rw [show 𝓝 p = 𝓝 (p.1, p.2) from rfl, nhds_prod_eq, nhds_discrete, eventually_prod_iff]
  exact ⟨(· = p.1), rfl, _, h2, fun {l} hl {z} hz hne hq =>
    hne (Prod.ext hl (hz (hl ▸ hq)))⟩

end

end IsOrderedFamily

end HandleCalculus.Cerf

end
