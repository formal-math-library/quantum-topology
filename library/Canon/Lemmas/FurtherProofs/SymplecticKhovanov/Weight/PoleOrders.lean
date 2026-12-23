/-
The poles of volume forms along holomorphic discs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleIndex

/-!
# The poles along a holomorphic disc

A holomorphic disc whose boundary does not meet the zeros of a holomorphic function meets them in
finitely many points, each with a finite order.  So volume forms with a simple pole there have
finitely many poles along the disc.

## Main results

* `SeidelSmith.IsPoleFunction.analyticAt_planeForm`: the orders are finite.
* `SeidelSmith.IsPoleFunction.exists_hasPoles`: the poles of the volume forms along the disc.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X}
  {f : X → ℂ} {u : C(closedBall (0 : ℂ) 1, X)}

/-- The points of the strip at which a disc meets a closed subset off its boundary are a compact
subset. -/
theorem isCompact_preimage_stripForm {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsClosed D)
    {u : C(closedBall (0 : ℂ) 1, X)} (hb : u StripPath.bottomPoint ∉ D)
    (ht : u StripPath.topPoint ∉ D) : IsCompact {q | q ∈ strip ∧ stripForm u q ∈ D} := by
  obtain ⟨R, hR⟩ := StripPath.exists_forall_mem_bottom
    (u.continuous.continuousAt.preimage_mem_nhds (hD.isOpen_compl.mem_nhds hb))
  obtain ⟨R', hR'⟩ := StripPath.exists_forall_mem_top
    (u.continuous.continuousAt.preimage_mem_nhds (hD.isOpen_compl.mem_nhds ht))
  refine ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := R) (b := R'))).of_isClosed_subset
    ((StripDisc.continuousOn_stripForm u).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_univ) hD) fun q hq => ?_
  have hval : u (StripPath.stripPoint (q.2, ⟨q.1, hq.1.1⟩)) = stripForm u q :=
    StripPath.stripArc_eq_stripForm u q.2 ⟨q.1, hq.1.1⟩
  refine ⟨hq.1.1, le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩
  · exact hR _ h.le (hval ▸ hq.2)
  · exact hR' _ h.le (hval ▸ hq.2)

/-- The edges of the strip do not meet a subset that the boundary of the disc does not meet. -/
theorem re_mem_Ioo_of_stripForm_mem {X : Type*} [TopologicalSpace X] {D : Set X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z ∉ D)
    {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (hzD : stripForm u (Complex.equivRealProdCLM z) ∈ D) :
    z.re ∈ Ioo (0 : ℝ) 1 := by
  have hn : ‖stripMap z‖ = 1 → False := fun h => by
    have hm : stripMap z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 h.le
    have h1 : stripForm u (Complex.equivRealProdCLM z) = u ⟨stripMap z, hm⟩ := by
      rw [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply,
        StripDisc.diskExtension_apply hm]
    exact hb ⟨stripMap z, hm⟩ h (h1 ▸ hzD)
  exact ⟨lt_of_le_of_ne hz.1 fun h => hn (norm_stripMap_of_re_eq_zero h.symm),
    lt_of_le_of_ne hz.2 fun h => hn (norm_stripMap_of_re_eq_one h)⟩

variable (hf : IsPoleFunction J O f) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
  (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
  (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z ∉ {x | x ∈ O ∧ f x = 0})
include hf hJ hu hb

/-- Where the disc meets the zeros, the function is analytic along it and not zero nearby. -/
theorem IsPoleFunction.analyticAt_planeForm {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1)
    (hzO : stripForm u (Complex.equivRealProdCLM z) ∈ O ∧ planeForm f (stripForm u) z = 0) :
    AnalyticAt ℂ (planeForm f (stripForm u)) z ∧
      analyticOrderAt (planeForm f (stripForm u)) z ≠ ⊤ := by
  -- the part of the strip over `O` is open
  have hcont : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 →
      ContinuousAt (fun z => stripForm u (Complex.equivRealProdCLM z)) z := fun z hz =>
    ((StripDisc.continuousOn_stripForm u).continuousAt (prod_mem_nhds (Icc_mem_nhds hz.1 hz.2)
      univ_mem)).comp (f := Complex.equivRealProdCLM)
        Complex.equivRealProdCLM.continuous.continuousAt
  have hnear : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → stripForm u (Complex.equivRealProdCLM z) ∈ O →
      ∀ᶠ w in 𝓝 z, w.re ∈ Ioo (0 : ℝ) 1 ∧ stripForm u (Complex.equivRealProdCLM w) ∈ O :=
    fun z hz hzO => ((isOpen_Ioo.preimage Complex.continuous_re).eventually_mem hz).and
      ((hcont z hz).eventually_mem (hf.isOpen.mem_nhds hzO))
  have han : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → stripForm u (Complex.equivRealProdCLM z) ∈ O →
      AnalyticAt ℂ (planeForm f (stripForm u)) z := fun z hz hzO =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 ((hnear z hz hzO).mono fun w hw =>
      hf.differentiableAt_planeForm hJ hu hw.1 hw.2)
  have hre := re_mem_Ioo_of_stripForm_mem hb hz hzO
  refine ⟨han z hre hzO.1, fun htop => ?_⟩
  -- otherwise the disc would stay in the zeros
  set B : Set ℂ := {z | ∀ᶠ w in 𝓝 z, w.re ∈ Ioo (0 : ℝ) 1 ∧
    stripForm u (Complex.equivRealProdCLM w) ∈ O ∧ planeForm f (stripForm u) w = 0} with hB
  have hBo : IsOpen B := isOpen_setOfPred_eventually_nhds
  have hconn : IsPreconnected (Complex.re ⁻¹' Ioo (0 : ℝ) 1) :=
    ((convex_Ioo 0 1).linear_preimage Complex.reLm).isPreconnected
  have hsub : Complex.re ⁻¹' Ioo (0 : ℝ) 1 ⊆ B := by
    refine hconn.subset_of_closure_inter_subset hBo ⟨z, hre, ?_⟩ fun w hw => ?_
    · filter_upwards [hnear z hre hzO.1, analyticOrderAt_eq_top.1 htop] with w hw hw'
      exact ⟨hw.1, hw.2, hw'⟩
    · have hwD : stripForm u (Complex.equivRealProdCLM w) ∈ {x | x ∈ O ∧ f x = 0} :=
        hf.isClosed.closure_eq ▸ (hcont w hw.2).continuousWithinAt.mem_closure hw.1
          fun z hz => hz.self_of_nhds.2
      rcases (han w hw.2 hwD.1).eventually_eq_zero_or_eventually_ne_zero with h | h
      · filter_upwards [hnear w hw.2 hwD.1, h] with z hz hz'
        exact ⟨hz.1, hz.2, hz'⟩
      · obtain ⟨z, hzB, hz⟩ := ((mem_closure_iff_frequently.1 hw.1).and_eventually
          (eventually_nhdsWithin_iff.1 h)).exists
        by_cases hzw : z = w
        · exact hzw ▸ hzB
        · exact absurd hzB.self_of_nhds.2.2 (hz hzw)
  have hcpt := isCompact_preimage_stripForm hf.isClosed (u := u)
    (hb _ (by simp [StripPath.bottomPoint])) (hb _ (by simp [StripPath.topPoint]))
  obtain ⟨C, hC⟩ := (hcpt.image continuous_snd).bddAbove
  have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h2 : C + 1 ≤ C := hC ⟨((1 / 2 : ℝ), C + 1), ⟨⟨Ioo_subset_Icc_self h1, mem_univ _⟩,
    (hsub (show (⟨1 / 2, C + 1⟩ : ℂ) ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1 from h1)).self_of_nhds.2⟩, rfl⟩
  exact (lt_add_one C).not_ge h2

/-- **The poles along a holomorphic disc.**  If its boundary does not meet the zeros of `f`, then
volume forms with a simple pole there have finitely many poles along the disc. -/
theorem IsPoleFunction.exists_hasPoles {ν ν' : X → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ}
    (hν' : ∀ x ∈ O, f x = 0 → StripIndex.IsContinuousVolumeAt ν' x ∧ ν' x ≠ 0)
    (hν : ∀ x ∈ O, f x ≠ 0 → ν x = (f x)⁻¹ • ν' x) :
    ∃ P, StripIndex.HasPoles {x | x ∈ O ∧ f x = 0} ν (stripForm u) P := by
  classical
  set A := {q | q ∈ strip ∧ stripForm u q ∈ {x | x ∈ O ∧ f x = 0}} with hA
  set h := planeForm f (stripForm u) with hh
  have hz (q : ℝ × ℝ) : Complex.equivRealProdCLM (q.1 + q.2 * Complex.I) = q := by
    ext <;> simp
  have hcz : Continuous fun q : ℝ × ℝ => (q.1 + q.2 * Complex.I : ℂ) := by fun_prop
  have hval (q : ℝ × ℝ) : h (q.1 + q.2 * Complex.I) = f (stripForm u q) := by
    rw [hh, planeForm, Function.comp_apply, Function.comp_apply, hz]
  set m : ℝ × ℝ → ℕ := fun q => analyticOrderNatAt h (q.1 + q.2 * Complex.I) with hm
  have hre (q : ℝ × ℝ) (hq : q ∈ A) : q.1 ∈ Ioo (0 : ℝ) 1 := by
    simpa using re_mem_Ioo_of_stripForm_mem hb (z := q.1 + q.2 * Complex.I) (by simpa using hq.1.1)
      (by rw [hz]; exact hq.2)
  -- the orders
  have hord (p : ℝ × ℝ) (hp : p ∈ A) : m p ≠ 0 ∧ ∃ (g : ℝ × ℝ → ℂ) (l : ℂ), l ≠ 0 ∧
      Tendsto g (𝓝[≠] p) (𝓝 l) ∧ ∀ᶠ q in 𝓝[≠] p, stripForm u q ∈ O ∧ f (stripForm u q) ≠ 0 ∧
        ((q.1 + q.2 * Complex.I) - (p.1 + p.2 * Complex.I) : ℂ) ^ m p * (f (stripForm u q))⁻¹ =
          g q := by
    obtain ⟨h1, h2⟩ := hf.analyticAt_planeForm hJ hu hb (z := p.1 + p.2 * Complex.I)
      (by simpa using hp.1.1) ⟨(hz p).symm ▸ hp.2.1, (hval p).trans hp.2.2⟩
    obtain ⟨g, hg, hg0, hgh'⟩ := h1.analyticOrderAt_ne_top.1 h2
    have hgh : ∀ᶠ z in 𝓝 (p.1 + p.2 * Complex.I : ℂ),
      h z = (z - (p.1 + p.2 * Complex.I)) ^ m p * g z := hgh'
    refine ⟨fun h0 => ?_, fun q => (g (q.1 + q.2 * Complex.I))⁻¹, _, inv_ne_zero hg0,
      ((hg.continuousAt.comp (f := fun q : ℝ × ℝ => (q.1 + q.2 * Complex.I : ℂ))
        hcz.continuousAt).inv₀ hg0).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    · have h3 := hgh.self_of_nhds
      rw [hval, hp.2.2, h0, pow_zero, one_mul] at h3
      exact hg0 h3.symm
    have hO : ∀ᶠ q in 𝓝 p, stripForm u q ∈ O :=
      ((StripDisc.continuousOn_stripForm u).continuousAt (prod_mem_nhds
        (Icc_mem_nhds (hre p hp).1 (hre p hp).2) univ_mem)).eventually_mem
          (hf.isOpen.mem_nhds hp.2.1)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO, mem_nhdsWithin_of_mem_nhds
      (hcz.continuousAt.eventually hgh), mem_nhdsWithin_of_mem_nhds (hcz.continuousAt.eventually
        (hg.continuousAt.eventually_ne hg0))] with q hq hqO hqh hqg
    have hne : ((q.1 + q.2 * Complex.I) - (p.1 + p.2 * Complex.I) : ℂ) ^ m p ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.2 fun h => hq (by rw [mem_singleton_iff, ← hz q, h, hz]))
    rw [hval] at hqh
    refine ⟨hqO, hqh ▸ mul_ne_zero hne hqg, ?_⟩
    rw [hqh, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨p, hp, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
      (isCompact_preimage_stripForm hf.isClosed (u := u) (hb _ (by simp [StripPath.bottomPoint]))
        (hb _ (by simp [StripPath.topPoint]))) Subset.rfl
    obtain ⟨-, g, l, -, -, hev⟩ := hord p hp
    obtain ⟨q, hq, hq'⟩ := ((accPt_iff_frequently_nhdsNE.1 hacc).and_eventually hev).exists
    exact hq'.2.1 hq.2.2
  have hcount (q : ℝ × ℝ) (hq : q ∈ A) :
      Multiset.count q (∑ p ∈ hfin.toFinset, m p • ({p} : Multiset (ℝ × ℝ))) = m q := by
    rw [Multiset.count_sum', Finset.sum_eq_single q]
    · simp
    · intro p _ hp
      simp [hp.symm]
    · exact fun h => absurd (hfin.mem_toFinset.2 hq) h
  have hmem (q : ℝ × ℝ) : q ∈ ∑ p ∈ hfin.toFinset, m p • ({p} : Multiset (ℝ × ℝ)) ↔ q ∈ A := by
    refine ⟨fun hq => ?_, fun hq => Multiset.count_pos.1 ((hcount q hq).symm ▸
      Nat.pos_of_ne_zero (hord q hq).1)⟩
    obtain ⟨p, hp, hqp⟩ := Multiset.mem_sum.1 hq
    obtain rfl := Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hqp)
    exact hfin.mem_toFinset.1 hp
  refine ⟨∑ p ∈ hfin.toFinset, m p • {p}, fun q hq => hre q ((hmem q).1 hq),
    fun q hq hD => (hmem q).2 ⟨hq, hD⟩, fun p hp => ?_⟩
  have hpA := (hmem p).1 hp
  obtain ⟨-, g, l, hl, hg, hev⟩ := hord p hpA
  obtain ⟨h1, h2⟩ := hν' _ hpA.2.1 hpA.2.2
  refine ⟨ν', g, l, h1, h2, hl, hg, ?_⟩
  filter_upwards [hev] with q hq
  rw [hν _ hq.1 hq.2.1, smul_smul, hcount p hpA, hq.2.2]

end SeidelSmith
