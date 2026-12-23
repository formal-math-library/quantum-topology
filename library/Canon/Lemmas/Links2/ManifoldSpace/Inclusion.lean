import Canon.Bordism.Higher.SubmanifoldSpace
import Canon.Lemmas.Links2.ManifoldSpace.Limit
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Embeddings near the inclusion

A submanifold that coincides on a compact set with the image of an embedding of `M₀` near the
inclusion is near `M₀`: the topology of the space of submanifolds gives local convergence with all
derivatives.

## Main results

* `Published2.ManifoldSpace.tendstoJets_of_displacement`: small displacements with all derivatives.
* `Published2.ManifoldSpace.tendstoAt_of_basicNhd`: submanifolds in the basic neighbourhoods of `M₀`
  tend to `M₀`.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter P}

/-- Functions that arise from `σ` by displacements with small derivatives tend to `σ`. -/
theorem tendstoJets_of_displacement {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {φ : P → A → V} {σ : A → V} {a₀ : A} (hσ : ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ σ a)
    (h : ∀ m : ℕ, ∀ᶠ z : P × A in l ×ˢ 𝓝 a₀, ∃ g : V → V, ContDiff ℝ ∞ g ∧
      (∀ᶠ a in 𝓝 z.2, φ z.1 a = σ a + g (σ a)) ∧
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i g (σ z.2)‖ < 1 / (m + 1)) :
    TendstoJets ⊤ l φ σ a₀ := by
  have hle (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  refine ⟨hσ, ?_, fun k _ => ?_⟩
  · filter_upwards [h 0, tendsto_snd.eventually hσ] with z hz hz'
    obtain ⟨g, hg, hφ, -⟩ := hz
    exact (hz'.add (hg.contDiffAt.comp z.2 hz')).congr_of_eventuallyEq hφ
  have hc (i : ℕ) : ContinuousAt (iteratedFDeriv ℝ i σ) a₀ :=
    hσ.self_of_nhds.continuousAt_iteratedFDeriv (hle i)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ᶠ a in 𝓝 a₀, ∀ i ≤ k, 1 ≤ i → ‖iteratedFDeriv ℝ i σ a‖ ≤ D ^ i := by
    let D : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), (‖iteratedFDeriv ℝ i σ a₀‖ + 1)
    have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => by positivity)
    refine ⟨D, (eventually_all_finite (Set.finite_le_nat k)).2 fun i hi => ?_⟩
    filter_upwards [(hc i).norm.eventually_lt continuousAt_const (lt_add_one _)] with a ha hi'
    refine ha.le.trans (le_trans ?_ (le_self_pow₀ hD (by omega)))
    exact (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i σ a₀‖ + 1)
      (fun i _ => by positivity) (Finset.mem_range_succ_iff.2 hi)).trans (by simp [D])
  have h0 : Tendsto (fun z : P × A => iteratedFDeriv ℝ k (φ z.1) z.2 - iteratedFDeriv ℝ k σ z.2)
      (l ×ˢ 𝓝 a₀) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    have hlim : Tendsto (fun m : ℕ => k.factorial * (1 / ((m : ℝ) + 1)) * D ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (k.factorial : ℝ) |>.mul_const (D ^ k)
    obtain ⟨m, hm, hkm⟩ := ((hlim.eventually (gt_mem_nhds hη)).and (eventually_ge_atTop k)).exists
    filter_upwards [h m, tendsto_snd.eventually hD, tendsto_snd.eventually hσ.eventually_nhds]
      with z hz hzD hzσ
    obtain ⟨g, hg, hφ, hgm⟩ := hz
    obtain ⟨O, hO, hOo, hzO⟩ := eventually_nhds_iff.1 hzσ
    have hs : ContDiffAt ℝ k σ z.2 := hzσ.self_of_nhds.of_le (hle k)
    rw [dist_zero_right, (EventuallyEq.iteratedFDeriv ℝ hφ k).eq_of_nhds,
      fun_iteratedFDeriv_add_apply (g := fun a => g (σ a)) hs
        ((hg.contDiffAt.of_le (hle k)).comp z.2 hs),
      add_sub_cancel_left]
    refine lt_of_le_of_lt ?_ hm
    rw [← iteratedFDerivWithin_of_isOpen k hOo hzO]
    refine norm_iteratedFDerivWithin_comp_le (t := univ) hg.contDiffOn
      (fun a ha => (hO a ha).contDiffWithinAt) (hle k) uniqueDiffOn_univ hOo.uniqueDiffOn
      (mapsTo_univ _ _) hzO (fun i hi => ?_) fun i hi hik => ?_
    · rw [iteratedFDerivWithin_univ]
      exact (hgm i (hi.trans hkm)).le
    · rw [iteratedFDerivWithin_of_isOpen i hOo hzO]
      exact hzD i hik hi
  simpa using h0.add ((hc k).tendsto.comp tendsto_snd)

/-- The size of the displacement of a map near the inclusion. -/
theorem norm_sub_lt_of_isNearInclusion {M : Set V} {k : ℕ} {ε : M → ℝ} {j : M → V}
    (h : IsNearInclusion M k ε j) (x : M) : ‖j x - x‖ < ε x := by
  obtain ⟨g, -, hg, hb⟩ := h x
  simpa [← hg.self_of_nhds] using hb 0 zero_le

/-- Submanifolds that get into all basic neighbourhoods of `M₀` tend to `M₀` near each point. -/
theorem tendstoAt_of_basicNhd [FiniteDimensional ℝ V] {d : ℕ} {U : Set V} (hU : IsOpen U)
    {M : P → ClosedSubmanifold U d} {M₀ : ClosedSubmanifold U d}
    (h : ∀ (K : Set V) (k : ℕ) (ε : ℝ), IsCompact K → K ⊆ U → 0 < ε →
      ∀ᶠ q in l, M q ∈ M₀.basicNhd K k fun _ => ε) {x : V} (hx : x ∈ U) :
    TendstoAt l (fun q => (M q).1) M₀.1 x := by
  have := FiniteDimensional.proper ℝ V
  by_cases hxM : x ∈ M₀.1
  swap
  · have hx' : x ∉ closure M₀.1 := fun h => hxM (M₀.2.2.1 ⟨h, hx⟩)
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (hU.mem_nhds hx) (isClosed_closure.isOpen_compl.mem_nhds hx'))
    refine tendstoAt_of_eventually_notMem ?_ hx'
    filter_upwards [tendsto_fst.eventually (h (Metric.closedBall x (r / 2)) 0 (r / 2)
      (isCompact_closedBall _ _)
      ((Metric.closedBall_subset_closedBall (by linarith)).trans fun y hy => (hrU hy).1)
      (half_pos hr)), tendsto_snd.eventually (Metric.closedBall_mem_nhds x (half_pos hr))]
      with z hz hz' hzM
    obtain ⟨j, -, hj, hK⟩ := hz
    obtain ⟨⟨m, hm⟩, -⟩ := hK.le ⟨hzM, hz'⟩
    have h1 := norm_sub_lt_of_isNearInclusion hj m
    refine (hrU (Metric.mem_closedBall.2 ?_ : (m : V) ∈ _)).2 (subset_closure m.2)
    rw [hm, ← dist_eq_norm] at h1
    have h2 := Metric.mem_closedBall.1 hz'
    have h3 := dist_triangle_left (m : V) x z.2
    linarith
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  set K := Metric.closedBall x r
  let S (m : ℕ) : Set (P × (M₀.1 → V)) := {z | IsNearInclusion M₀.1 m (fun _ => 1 / (m + 1)) z.2 ∧
    (M z.1).1 ∩ K = range z.2 ∩ K}
  have hS : Antitone S := fun m m' hm z hz => ⟨fun y => by
    obtain ⟨g, hg, hgz, hb⟩ := hz.1 y
    exact ⟨g, hg, hgz, fun i hi => (hb i (hi.trans hm)).trans_le (Nat.one_div_le_one_div hm)⟩, hz.2⟩
  let l' : Filter (P × (M₀.1 → V)) := l.comap Prod.fst ⊓ ⨅ m, 𝓟 (S m)
  have hSl (m : ℕ) : S m ∈ l' := mem_inf_of_right (mem_iInf_of_mem m (mem_principal_self _))
  have hl : l ≤ l'.map Prod.fst := by
    intro B hB
    obtain ⟨s, hs, t, ht, hst⟩ := mem_inf_iff.1 (mem_map.1 hB)
    obtain ⟨Q, hQ, hQs⟩ := mem_comap.1 hs
    obtain ⟨m, hm⟩ := (mem_iInf_of_directed (fun i j => ⟨max i j,
      by simpa using hS (le_max_left i j), by simpa using hS (le_max_right i j)⟩) t).1 ht
    filter_upwards [hQ, h K m (1 / (m + 1)) (isCompact_closedBall _ _) hrU (by positivity)]
      with q hq hqm
    obtain ⟨j, -, hj, hK⟩ := hqm
    have : (q, j) ∈ Prod.fst ⁻¹' B := hst ▸ ⟨hQs hq, hm ⟨hj, hK⟩⟩
    exact this
  refine TendstoAt.of_map M₀.2.2.2 hxM hl ?_
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional_quotient
    (tangentSpace M₀.1 x).closed_of_finiteDimensional
  obtain ⟨_, σ, hσ, hσx, hπσ, hσM, -, -⟩ := (tendstoAt_const l').exists_graph M₀.2.2.2 hxM π
    (finrank_tangentSpace M₀.2.2.2 hxM) fun v hv h0 => by simpa [h0] using (hπ ⟨v, hv⟩).symm
  have hσc : Tendsto σ (𝓝 (π x)) (𝓝 x) := by
    simpa only [hσx] using hσ.contDiffAt.self_of_nhds.continuousAt.tendsto
  have hσm : ∀ᶠ a in 𝓝 (π x), σ a ∈ M₀.1 := by
    filter_upwards [hσc.eventually hσM, hπσ] with a ha ha'
    exact ha.2 (by rw [ha'])
  let φ (z : P × (M₀.1 → V)) (a : tangentSpace M₀.1 x) : V :=
    open Classical in if h : σ a ∈ M₀.1 then z.2 ⟨σ a, h⟩ else x
  have hφ : TendstoJets ⊤ l' φ σ (π x) := by
    refine tendstoJets_of_displacement hσ.contDiffAt fun m => ?_
    filter_upwards [tendsto_fst.eventually (hSl m), tendsto_snd.eventually hσm.eventually_nhds,
      tendsto_snd.eventually hσ.contDiffAt] with z hz ha hc
    obtain ⟨g, hg, hgz, hb⟩ := hz.1 ⟨σ z.2, ha.self_of_nhds⟩
    refine ⟨g, hg, ?_, hb⟩
    obtain ⟨O, hO, hOz⟩ := mem_nhds_subtype _ _ _ |>.1 hgz
    filter_upwards [ha, hc.continuousAt.tendsto hO] with a ha' haO
    have h1 : g (σ a) = z.1.2 ⟨σ a, ha'⟩ - σ a := hOz (a := ⟨σ a, ha'⟩) haO
    simp only [φ, dif_pos ha', h1, add_sub_cancel]
  have hα : TendstoJets ⊤ l' (fun z a => π (φ z a)) id (π x) :=
    (TendstoJets.comp (.const π.contDiff (σ (π x))) hφ).congr (.of_forall fun _ => rfl) hπσ
  obtain ⟨β, t, hβ, -, htα, -, hβα, hαβ⟩ := hα.exists_inverse le_top
    (by rw [fderiv_id]; exact ⟨.refl ℝ _, rfl⟩)
  have hβ' : TendstoJets ⊤ l' β id (π x) := hβ.congr (.of_forall fun _ => rfl) htα
  have hH : TendstoJets ⊤ l' (fun z a => φ z (β z a)) σ (π x) := TendstoJets.comp (g := id) hφ hβ'
  refine tendstoAt_of_graph (π := π) hH hπσ hσM hαβ ?_
  have hπx := (π.continuous.tendsto x).comp (tendsto_snd (f := l') (g := 𝓝 x))
  obtain ⟨pa, ha, pb, hb, hab⟩ := eventually_prod_iff.1 hβα
  obtain ⟨ρ, hρ, hρx⟩ := Metric.nhds_basis_ball.mem_iff.1
    (inter_mem hσM (π.continuous.continuousAt.eventually (hb.and hσm)))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hρ)
  filter_upwards [tendsto_fst.eventually ha, tendsto_fst.eventually (hSl m),
    tendsto_snd.eventually (Metric.ball_mem_nhds x (half_pos hρ)),
    tendsto_snd.eventually (Metric.closedBall_mem_nhds x hr),
    (tendsto_fst.prodMk hπx).eventually (hβ'.tendsto_apply.eventually hσm)]
    with z hz hzS hzρ hzK hzβ
  constructor
  · intro hzM
    obtain ⟨⟨y, hy⟩, -⟩ := hzS.2.le ⟨hzM, hzK⟩
    have hyx : (y : V) ∈ Metric.ball x ρ := by
      have h1 := norm_sub_lt_of_isNearInclusion hzS.1 y
      rw [hy, ← dist_eq_norm] at h1
      have h2 := dist_triangle_left (y : V) x z.2
      have h3 := Metric.mem_ball.1 hzρ
      rw [Metric.mem_ball]
      linarith
    obtain ⟨hyσ, hyb, hσy⟩ := hρx hyx
    have h1 : φ z.1 (π y) = z.2 := by
      simp only [φ, dif_pos hσy, ← hy]
      exact congrArg z.1.2 (Subtype.ext (hyσ.1 y.2).symm)
    have h2 : β z.1 (π z.2) = π y := h1 ▸ hab hz hyb
    rw [h2, h1]
  · intro hzH
    refine (hzS.2.ge ⟨⟨⟨_, hzβ⟩, ?_⟩, hzK⟩).1
    exact (dif_pos hzβ).symm.trans hzH.symm

end Published2.ManifoldSpace
