/-
Dual systems of circles span the loops of a closed surface.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.SURG.CutPotentialExists
import Canon.Lemmas.HeegaardFloer.Reversal.ReflectedTriple
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates.Basic

/-!
# Dual systems of circles

Let each circle of one family on a closed surface meet one circle of a second family, once and
transversally.  The map to the circle of a collar of a circle of the second family has degree one
up to sign along its partner and degree zero along all the other circles of both families.  So
when the families have as many circles as the genus, the winding functional of every loop is an
integral combination of those of the circles.

## Main definitions

* `FloerTheory.GradingAgreement.IsDualPair b c`: the two families are dual.

## Main results

* `FloerTheory.GradingAgreement.natAbs_degree_collarMap`: the degree along a curve crossing once.
* `FloerTheory.GradingAgreement.IsDualPair.exists_degree_eq_sum`: the span.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Bruschlinsky Module HeegaardFloer HeegaardFloer.CurveFamily
  FloerAnalysis FloerAnalysis.Surgery

noncomputable section

namespace FloerTheory.GradingAgreement

open FloerAnalysis.Isotopy (IsBand)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Each circle of `b` meets only its partner in `c`, in one point, transversally. -/
structure IsDualPair {d : ℕ} (b c : Fin d → Circle → S) : Prop where
  /-- Circles with different numbers are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (range (b i)) (range (c j))
  /-- Partners meet once. -/
  meet_once : ∀ i, ∃ p, range (b i) ∩ range (c i) = {p}
  /-- They cross transversally. -/
  transverse : IsTransversePair b c

/-- Duality is symmetric. -/
theorem IsDualPair.symm {d : ℕ} {b c : Fin d → Circle → S} (h : IsDualPair b c) :
    IsDualPair c b where
  disjoint i j hij := (h.disjoint j i hij.symm).symm
  meet_once i := (h.meet_once i).imp fun p hp => by rw [inter_comm, hp]
  transverse i j s t e := by
    have h' := h.transverse j i t s e.symm
    rw [Reflection.crossingSign_swap]
    simpa using h'

variable [RiemannSurface S]

/-- **A curve that crosses the core of a collar once** has degree one up to sign for its map. -/
theorem natAbs_degree_collarMap {G : ℝ × ℝ → S} (hG : IsBand G) {a c : C(Circle, S)}
    (hcore : ∀ s, G (s, 0) = a (Circle.exp s))
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => c (Circle.exp φ))
    (htr : ∀ θ s, a (Circle.exp s) = c (Circle.exp θ) →
      ((starRingEnd ℂ) (velocity a (Circle.exp s)) * velocity c (Circle.exp θ)).im ≠ 0)
    {θ₀ : ℝ} (h₀ : c (Circle.exp θ₀) ∈ range a)
    (honce : ∀ u, c u ∈ range a → u = Circle.exp θ₀) :
    (Circle.degree ((collarMap hG).comp c)).natAbs = 1 := by
  set Φ : S → ℝ := fun x => 2 * π * collarStep G x with hΦdef
  have hΦ : IsCutPotential (collarMap hG) (fun _ : Fin 1 => ⇑a) Φ :=
    { continuousOn := continuousOn_const.mul fun x hx =>
        (continuousAt_collarStep hG fun s hs =>
          hx (mem_iUnion.2 ⟨0, _, (hcore s).symm.trans hs⟩)).continuousWithinAt
      exp_eq := fun x _ => rfl }
  have hs : HasBandSides (fun _ : Fin 1 => G) Φ 0 1 := by
    intro _ s
    have hnear : ∀ᶠ p in 𝓝 ((s, 0) : ℝ × ℝ), |p.2| < 1 / 2 :=
      (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simp))
    refine ⟨?_, ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with p hp hp0
      simp [hΦdef, collarStep_apply hG (by linarith : |p.2| < 1), not_lt.2 (le_of_lt hp0)]
    · have hlim : Tendsto (fun p : ℝ × ℝ => 2 * π * (1 - 2 * p.2)) (𝓝[{p | 0 < p.2}] (s, 0))
          (𝓝 ((((0 : Fin 1 → ℤ) 0 + (1 : Fin 1 → ℤ) 0 : ℤ) : ℝ) * (2 * π))) := by
        refine ((by fun_prop : Continuous fun p : ℝ × ℝ => 2 * π * (1 - 2 * p.2)).tendsto'
          (s, 0) _ ?_).mono_left nhdsWithin_le_nhds
        simp
      refine hlim.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with p hp (hp0 : 0 < p.2)
      simp [hΦdef, collarStep_apply hG (by linarith : |p.2| < 1), hp0,
        max_eq_right (by linarith [(abs_lt.1 hp).2] : (0 : ℝ) ≤ 1 - 2 * p.2)]
  have hx := crossesCut_of_transverse (a := fun _ : Fin 1 => a) (fun _ => hG) (fun _ => hcore) hs hc
    fun _ => htr
  obtain ⟨H, hH⟩ := Circle.exists_lift ((collarMap hG).comp c)
  have hend := Circle.lift_add_two_pi H.continuous hH θ₀
  have hlift : IsCircleLift (collarMap hG) c H := ⟨H.continuous, hH⟩
  obtain ⟨k, hk⟩ := hΦ.exists_sub_eq c.continuous hlift
    (isPreconnected_Ioo (a := θ₀) (b := θ₀ + 2 * π)) fun t ht hmem => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (honce _ ((mem_iUnion.1 hmem).elim fun _ h => h))
      have h1 : (0 : ℝ) < m := by nlinarith [ht.1, Real.two_pi_pos]
      have h2 : (m : ℝ) < 1 := by nlinarith [ht.2, Real.two_pi_pos]
      have h1' : (0 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < 1 := by exact_mod_cast h2
      omega
  -- the lift less the potential at the two ends of the turn
  have hr : ∀ {r : ℝ}, Tendsto (fun t => Φ (c (Circle.exp t))) (𝓝[>] θ₀) (𝓝 r) →
      H θ₀ - r = k * (2 * π) := fun hlim =>
    tendsto_nhds_unique (((H.continuous.tendsto θ₀).mono_left nhdsWithin_le_nhds).sub hlim)
      (tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.two_pi_pos] : θ₀ < θ₀ + 2 * π)] with t ht
        exact (hk t ht).symm))
  have hl : ∀ {r : ℝ}, Tendsto (fun t => Φ (c (Circle.exp t))) (𝓝[<] θ₀) (𝓝 r) →
      H (θ₀ + 2 * π) - r = k * (2 * π) := fun {r} hlim => by
    have hshift : Tendsto (fun t : ℝ => t + 2 * π) (𝓝[<] θ₀) (𝓝 (θ₀ + 2 * π)) :=
      ((continuous_add_const _).tendsto θ₀).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (((H.continuous.tendsto _).comp hshift).sub hlim)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.two_pi_pos] : θ₀ - 2 * π < θ₀)] with t ht
    have := hk (t + 2 * π) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [Circle.exp_add_two_pi] at this
    exact this.symm
  have key : ∀ {n r r' : ℤ}, H (θ₀ + 2 * π) = H θ₀ + n * (2 * π) →
      H θ₀ - r * (2 * π) = k * (2 * π) → H (θ₀ + 2 * π) - r' * (2 * π) = k * (2 * π) →
      n = r' - r := fun {n r r'} e₀ e₁ e₂ => by
    have : (n : ℝ) * (2 * π) = ((r' - r : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' this
  rcases hx 0 θ₀ h₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [key hend (hr h2) (hl h1)] <;> simp

variable [CompactSpace S] {d : ℕ} {b c : Fin d → Circle → S}

/-- **Dual classes.**  For each circle of `b` a class of maps to the circle has degree one along
it and zero along the other circles of the two families. -/
theorem IsDualPair.exists_dual_classes {z : S} (h : IsDualPair b c)
    (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z) :
    ∃ v : Fin d → H1 S,
      (∀ i j, degree ⟨b i, (hb.1 i).isEmbedding.continuous⟩ (v j) = if i = j then 1 else 0) ∧
      ∀ i j, degree ⟨c i, (hc.1 i).isEmbedding.continuous⟩ (v j) = 0 := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have hbf := hb.isCurveFamily
  have hcf := hc.isCurveFamily
  suffices ∀ j, ∃ v : H1 S,
      (∀ i, degree ⟨b i, (hb.1 i).isEmbedding.continuous⟩ v = if i = j then 1 else 0) ∧
      ∀ i, degree ⟨c i, (hc.1 i).isEmbedding.continuous⟩ v = 0 by
    choose v hv hv' using this
    exact ⟨v, fun i j => hv j i, fun i j => hv' j i⟩
  intro j
  set γ : ℝ → S := fun θ => c j (Circle.exp θ) with hγ
  set K : Set S := (⋃ i ∈ {i | i ≠ j}, range (b i)) ∪ ⋃ i ∈ {i | i ≠ j}, range (c i)
  have hK : IsClosed K :=
    ((Set.toFinite _).isClosed_biUnion fun i _ =>
      (isCompact_range (hbf.continuous i)).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun i _ =>
        (isCompact_range (hcf.continuous i)).isClosed)
  have hdis : Disjoint (range γ) K := by
    rw [show range γ = range (c j) from Circle.exp_surjective.range_comp (c j)]
    simp only [K, disjoint_union_right, disjoint_iUnion_right]
    exact ⟨fun i hi => (h.disjoint i j hi).symm, fun i hi => hcf.disjoint (Ne.symm hi)⟩
  obtain ⟨G, hG, hG0, hGK, -⟩ := Isotopy.exists_isBand (n := Unit) (γ := fun _ => γ)
    (fun _ => (hc.1 j).contMDiff.comp contMDiff_circleExp)
    (fun _ θ => by simp only [hγ, Circle.periodic_exp θ])
    (fun _ s => by
      rw [RegionIndex.curveVelocity_comp_exp (hcf.contMDiff j)]
      exact hcf.velocity_ne_zero j _)
    (fun _ s t e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hcf.injective j e)
      exact ⟨m, by linarith⟩)
    (fun x y e => absurd (Subsingleton.elim x y) e) hK (fun _ => hdis)
  set f := collarMap (hG ())
  -- off the band and on the core the map is one
  have hone : ∀ γ' : C(Circle, S), (∀ u, γ' u ∈ K ∪ range (c j)) →
      Circle.degree (f.comp γ') = 0 := fun γ' hγ' => by
    refine isNull_iff_degree_eq_zero.1 ?_
    rw [show f.comp γ' = 1 from ContinuousMap.ext fun u => ?_]
    · exact isNull_one
    show Circle.exp (2 * π * collarStep (G ()) (γ' u)) = 1
    rcases hγ' u with hm | ⟨t, ht⟩
    · have h0 : collarStep (G ()) (γ' u) = 0 := collarStep_eq_zero fun p h1 h2 e =>
        hGK () p (abs_lt.2 ⟨by linarith, by linarith⟩) (by rw [e]; exact hm)
      rw [h0, mul_zero, Circle.exp_zero]
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective t
      rw [← ht, show c j (Circle.exp s) = G () (s, 0) from (hG0 () s).symm,
        collarStep_apply (hG ()) (by simp), if_neg (lt_irrefl _), mul_zero, Circle.exp_zero]
  obtain ⟨p, hp⟩ := h.meet_once j
  obtain ⟨⟨u₀, hu₀⟩, hpc⟩ : p ∈ range (b j) ∩ range (c j) := hp ▸ rfl
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u₀
  set n := Circle.degree (f.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩)
  have hn : n.natAbs = 1 := natAbs_degree_collarMap (hG ())
    (a := ⟨c j, (hc.1 j).isEmbedding.continuous⟩) (c := ⟨b j, (hb.1 j).isEmbedding.continuous⟩)
    (hG0 ()) (hbf.contMDiff j) (fun θ s e => h.symm.transverse.crosses j j _ _ e)
    (θ₀ := θ₀) (show b j _ ∈ range (c j) from hu₀ ▸ hpc)
    fun u hu => hbf.injective j (show b j u = b j (Circle.exp θ₀) by
      have : b j u ∈ ({p} : Set S) := hp ▸ ⟨mem_range_self u, hu⟩
      rw [hu₀]; exact this)
  refine ⟨n • cls f, fun i => ?_, fun i => ?_⟩
  · rw [map_zsmul, degree_cls, smul_eq_mul]
    split_ifs with hij
    · subst hij
      show n * n = 1
      rcases Int.natAbs_eq n with e | e <;> rw [e, hn] <;> rfl
    · rw [hone _ fun u => Or.inl (Or.inl (mem_biUnion hij (mem_range_self u))), mul_zero]
  · rw [map_zsmul, degree_cls, smul_eq_mul, hone _ fun u => ?_, mul_zero]
    by_cases hij : i = j
    · exact Or.inr (hij ▸ mem_range_self u)
    · exact Or.inl (Or.inr (mem_biUnion hij (mem_range_self u)))

set_option maxHeartbeats 400000 in
/-- **Dual systems span.**  As many dual circles as the genus span the winding functionals. -/
theorem IsDualPair.exists_degree_eq_sum {z : S} (hS : Surface.IsOfType S d 0 0)
    (h : IsDualPair b c) (hb : IsAttachingFamily b z) (hc : IsAttachingFamily c z)
    (γ : C(Circle, S)) :
    ∃ n m : Fin d → ℤ, ∀ u : C(S, Circle), Circle.degree (u.comp γ) =
      ∑ k, n k * Circle.degree (u.comp ⟨b k, (hb.1 k).isEmbedding.continuous⟩) +
        ∑ k, m k * Circle.degree (u.comp ⟨c k, (hc.1 k).isEmbedding.continuous⟩) := by
  classical
  obtain ⟨v, hvb, hvc⟩ := h.exists_dual_classes hb hc
  obtain ⟨w, hwc, hwb⟩ := h.symm.exists_dual_classes hc hb
  obtain ⟨hfin, -, hrk⟩ := hS.finrank_H1
  set q : Fin d ⊕ Fin d → C(Circle, S) :=
    Sum.elim (fun k => ⟨b k, (hb.1 k).isEmbedding.continuous⟩)
      fun k => ⟨c k, (hc.1 k).isEmbedding.continuous⟩
  set E : H1 S →ₗ[ℤ] Fin d ⊕ Fin d → ℤ := LinearMap.pi fun k => degree (q k) with hE
  set R : (Fin d ⊕ Fin d → ℤ) →ₗ[ℤ] H1 S := Fintype.linearCombination ℤ (Sum.elim v w)
  have hER : ∀ x, E (R x) = x := fun x => funext fun k => by
    rcases k with k | k <;>
      simp [E, R, q, Fintype.linearCombination_apply, Fintype.sum_sum_type, map_sum, hvb, hvc,
        hwb, hwc]
  have hker : finrank ℤ (LinearMap.ker E) = 0 := by
    have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker E)
    rw [(E.quotKerEquivOfSurjective fun x => ⟨R x, hER x⟩).finrank_eq, hrk rfl,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at h
    omega
  refine ⟨fun k => degree γ (v k), fun k => degree γ (w k), fun u => ?_⟩
  have hy : cls u - R (E (cls u)) ∈ LinearMap.ker E := by simp [hER]
  obtain ⟨m, hm, hmy⟩ := finrank_eq_zero_iff.1 hker ⟨_, hy⟩
  have h0 : degree γ (cls u - R (E (cls u))) = 0 := by
    have h1 : m • (cls u - R (E (cls u))) = 0 := congrArg Subtype.val hmy
    exact (smul_eq_zero.1 ((map_zsmul (degree γ) m _).symm.trans (by rw [h1, map_zero]))).resolve_left
      hm
  rw [map_sub, sub_eq_zero] at h0
  simpa [E, R, q, Fintype.linearCombination_apply, Fintype.sum_sum_type, map_sum, mul_comm]
    using h0

end FloerTheory.GradingAgreement

end
