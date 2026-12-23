/-
Limits of holomorphic discs with one pole.
-/
import Canon.Lemmas.Analysis.Complex.NonvanishingLimit
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Breaking
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleLimit
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# Limits of discs with one pole

Let holomorphic discs converge on bounded parts of the strip to a disc whose edges avoid the zeros
of the function `f`.  If the discs have no pole near a point, then the limit has none there.  If
they have one pole each, and these points converge inside the strip, then the limit has one pole,
and its residue is the limit of theirs.

## Main results

* `SeidelSmith.TendstoOnParts.notMem_zeros`: the limit has no pole where the discs have none.
* `SeidelSmith.TendstoOnParts.exists_hasResidue`: **the pole of the limit**.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis SymplecticKhovanov
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

section Topological

variable {X W : Type*} [TopologicalSpace X] [MetricSpace W] {e : X → W}
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {v : C(closedBall (0 : ℂ) 1, X)}

theorem TendstoOnParts.comp (h : TendstoOnParts e u v) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    TendstoOnParts e (u ∘ k) v := fun R ε hε => hk.eventually (h R ε hε)

/-- Convergence on bounded parts of the strip is continuous convergence. -/
theorem TendstoOnParts.tendsto (h : TendstoOnParts e u v) (he : Topology.IsInducing e) {q : ℝ × ℝ}
    (hq : q ∈ HeegaardFloer.strip) : Tendsto (fun a : ℕ × (ℝ × ℝ) => stripForm (u a.1) a.2)
      (atTop ×ˢ 𝓝[HeegaardFloer.strip] q) (𝓝 (stripForm v q)) := by
  refine he.tendsto_nhds_iff.2 (Metric.tendsto_nhds.2 fun ε hε => ?_)
  have h1 := h (|q.2| + 1) (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ b in 𝓝[HeegaardFloer.strip] q, b ∈ stripBox (-(|q.2| + 1)) (|q.2| + 1) ∧
      dist (e (stripForm v b)) (e (stripForm v q)) < ε / 2 := by
    refine Eventually.and ?_ (Metric.tendsto_nhds.1 ((he.continuous.comp_continuousOn
      (StripDisc.continuousOn_stripForm v)).continuousWithinAt hq) _ (half_pos hε))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_snd.tendsto q).eventually (Icc_mem_nhds
        (by linarith [neg_abs_le q.2] : -(|q.2| + 1) < q.2)
          (by linarith [le_abs_self q.2] : q.2 < |q.2| + 1)))] with b hb hb'
    exact ⟨hb.1, hb'⟩
  filter_upwards [h1.prod_mk h2] with a ha
  exact (dist_triangle _ (e (stripForm v a.2)) _).trans_lt
    ((add_lt_add (ha.1 a.2 ha.2.1) ha.2.2).trans_eq (add_halves ε))

end Topological

variable {d : ℕ} {X W : Type*} [TopologicalSpace X] [MetricSpace W] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X}
  {f : X → ℂ} {Tα Tβ : Set X} {x y : X} {e : X → W} {u : ℕ → C(closedBall (0 : ℂ) 1, X)}
  {v : C(closedBall (0 : ℂ) 1, X)} {a r : ℕ → ℂ} {c : ℂ}

/-- **Unique continuation.**  A disc with its edges off the zeros of `f` is not contained in them
near any point. -/
theorem IsPoleFunction.frequently_notMem (hf : IsPoleFunction J O f)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hv : IsDiscBetween Tα Tβ J x y v)
    (hx : ¬(x ∈ O ∧ f x = 0)) (hc : c.re ∈ Ioo (0 : ℝ) 1) :
    ∃ᶠ z in 𝓝 c, ¬(stripForm v (Complex.equivRealProdCLM z) ∈ O ∧
      planeForm f (stripForm v) z = 0) := by
  intro hc0
  simp only [not_not] at hc0
  set S : Set ℂ := Complex.re ⁻¹' Ioo 0 1 with hS
  have hSo : IsOpen S := isOpen_Ioo.preimage Complex.continuous_re
  set U : Set ℂ := {c | ∀ᶠ z in 𝓝 c, stripForm v (Complex.equivRealProdCLM z) ∈ O ∧
    planeForm f (stripForm v) z = 0} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun c hc => eventually_eventually_nhds.2 hc
  have hcont : ∀ z ∈ S, ContinuousAt (fun z => stripForm v (Complex.equivRealProdCLM z)) z :=
    fun z hz => ContinuousAt.comp (g := stripForm v)
      ((StripDisc.continuousOn_stripForm v).continuousAt (prod_mem_nhds (Icc_mem_nhds hz.1 hz.2)
        univ_mem)) Complex.equivRealProdCLM.continuous.continuousAt
  have hsub : S ⊆ U := by
    refine ((convex_Ioo (0 : ℝ) 1).is_linear_preimage
      Complex.reLm.isLinear).isPreconnected.subset_of_closure_inter_subset hUo ⟨c, hc, hc0⟩ ?_
    rintro z ⟨hzU, hz⟩
    have hfreq := mem_closure_iff_frequently.1 hzU
    have hzD : stripForm v (Complex.equivRealProdCLM z) ∈ {x | x ∈ O ∧ f x = 0} :=
      hf.isClosed.mem_of_frequently_of_tendsto (hfreq.mono fun w hw => hw.self_of_nhds) (hcont z hz)
    have hO : ∀ᶠ w in 𝓝 z, stripForm v (Complex.equivRealProdCLM w) ∈ O :=
      (hcont z hz).eventually_mem (hf.isOpen.mem_nhds hzD.1)
    have han : AnalyticAt ℂ (planeForm f (stripForm v)) z := by
      refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
      filter_upwards [hO, hSo.mem_nhds hz] with w hw hwS
      exact hf.differentiableAt_planeForm hJ hv.isHolomorphicDisk hwS hw
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exact hO.and h0
    · obtain ⟨w, hw, hw'⟩ := (hfreq.and_eventually
        (eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 h0))).exists
      have h1 : ∀ᶠ w' in 𝓝 w, w' = z := by
        filter_upwards [hw, hw'] with w' h1 h2
        by_contra h3
        exact h2 h3 h1.2
      obtain rfl := h1.self_of_nhds
      obtain ⟨w', h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : {w}ᶜ ∈ 𝓝[≠] w)).exists
      exact absurd h2 h3
  have hlim : Tendsto (fun t : ℝ => stripForm v (1 / 2, t)) atBot (𝓝 x) :=
    (GLUB.tendsto_stripForm_atBot hv.isWhitneyDisk).comp (tendsto_inf.2
      ⟨tendsto_comap_iff.2 tendsto_id, tendsto_principal.2 (.of_forall fun t =>
        ⟨by norm_num, mem_univ _⟩)⟩)
  refine hx (hf.isClosed.mem_of_tendsto hlim (.of_forall fun t => ?_))
  have h1 := (hsub (show (⟨1 / 2, t⟩ : ℂ) ∈ S by norm_num [hS])).self_of_nhds
  exact h1

namespace TendstoOnParts

variable (h : TendstoOnParts e u v) (he : Topology.IsInducing e)
include h he

omit [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
theorem tendsto_stripForm (hc : c.re ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun p : ℕ × ℂ => stripForm (u p.1) (Complex.equivRealProdCLM p.2)) (atTop ×ˢ 𝓝 c)
      (𝓝 (stripForm v (Complex.equivRealProdCLM c))) := by
  have h1 := h.tendsto he (q := Complex.equivRealProdCLM c) ⟨Ioo_subset_Icc_self hc, mem_univ _⟩
  have hs : HeegaardFloer.strip ∈ 𝓝 (Complex.equivRealProdCLM c) :=
    Icc_prod_univ_mem_nhds ⟨hc, mem_univ _⟩
  rw [nhdsWithin_eq_nhds.2 hs] at h1
  have h2 : Tendsto (Prod.map id Complex.equivRealProdCLM) ((atTop : Filter ℕ) ×ˢ 𝓝 c)
      (atTop ×ˢ 𝓝 (Complex.equivRealProdCLM c)) :=
    tendsto_id.prodMap (Complex.equivRealProdCLM.continuous.tendsto c)
  simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq] using h1.comp h2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Where the limit is in the domain of `f`, the discs are, and `f` converges. -/
theorem eventually_mem (hf : IsPoleFunction J O f) (hc : c.re ∈ Ioo (0 : ℝ) 1)
    (hcO : stripForm v (Complex.equivRealProdCLM c) ∈ O) : ∃ R > 0,
      (∀ z ∈ ball c R, z.re ∈ Ioo (0 : ℝ) 1 ∧ stripForm v (Complex.equivRealProdCLM z) ∈ O) ∧
      (∀ᶠ n in atTop, ∀ z ∈ ball c R, stripForm (u n) (Complex.equivRealProdCLM z) ∈ O) ∧
      ∀ z ∈ ball c R, Tendsto (fun p : ℕ × ℂ => planeForm f (stripForm (u p.1)) p.2)
        (atTop ×ˢ 𝓝 z) (𝓝 (planeForm f (stripForm v) z)) := by
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
    ((h.tendsto_stripForm he hc).eventually_mem (hf.isOpen.mem_nhds hcO))
  have hv : ∀ᶠ z in 𝓝 c, stripForm v (Complex.equivRealProdCLM z) ∈ O := by
    refine ContinuousAt.eventually_mem (f := fun z => stripForm v (Complex.equivRealProdCLM z)) ?_
      (hf.isOpen.mem_nhds hcO)
    exact ContinuousAt.comp (g := stripForm v) ((StripDisc.continuousOn_stripForm v).continuousAt
      (prod_mem_nhds (Icc_mem_nhds hc.1 hc.2) univ_mem))
        Complex.equivRealProdCLM.continuous.continuousAt
  obtain ⟨R, hR, hRc⟩ := Metric.eventually_nhds_iff_ball.1 (hQ.and (hv.and
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hc)))
  refine ⟨R, hR, fun z hz => ⟨(hRc z hz).2.2, (hRc z hz).2.1⟩,
    hP.mono fun n hn z hz => hPQ hn (hRc z hz).1, fun z hz => ?_⟩
  exact (hf.contMDiffOn.continuousOn.continuousAt (hf.isOpen.mem_nhds (hRc z hz).2.1)).tendsto.comp
    (h.tendsto_stripForm he (hRc z hz).2.2)

/-- **The limit has no pole where the discs have none.** -/
theorem notMem_zeros (hf : IsPoleFunction J O f) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J (u n)) (hv : IsDiscBetween Tα Tβ J x y v)
    (hx : ¬(x ∈ O ∧ f x = 0)) (hc : c.re ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 c, ¬(stripForm (u p.1) (Complex.equivRealProdCLM p.2) ∈ O ∧
      planeForm f (stripForm (u p.1)) p.2 = 0)) :
    ¬(stripForm v (Complex.equivRealProdCLM c) ∈ O ∧ planeForm f (stripForm v) c = 0) := by
  rintro ⟨hcO, hc0⟩
  obtain ⟨R, hR, hv1, hu1, hlim⟩ := h.eventually_mem he hf hc hcO
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hne
  obtain ⟨R', hR', hQ'⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  have hsub : ball c (min R R') ⊆ ball c R := ball_subset_ball (min_le_left _ _)
  have h0 := Complex.eventually_eq_zero_of_tendsto_ne_zero (lt_min hR hR')
    (F := fun n => planeForm f (stripForm (u n))) (l := atTop) (by
      filter_upwards [hu1, hP] with n hn hnP
      refine ⟨fun z hz => (hf.differentiableAt_planeForm hJ (hu n) (hv1 z (hsub hz)).1
        (hn z (hsub hz))).differentiableWithinAt, fun z hz h0 => hPQ hnP
          (hQ' z (ball_subset_ball (min_le_right _ _) hz)) ⟨hn z (hsub hz), h0⟩⟩)
      (fun z hz => hlim z (hsub hz)) hc0
  obtain ⟨z, hz, hz0, hzR⟩ := ((hf.frequently_notMem hJ hv hx hc).and_eventually
    (h0.and (ball_mem_nhds c hR))).exists
  exact hz ⟨(hv1 z hzR).2, hz0⟩

/-- The same for the points of the closed strip, if the edges have no pole. -/
theorem notMem_zeros_of_mem_strip (hf : IsPoleFunction J O f)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J (u n)) (hv : IsDiscBetween Tα Tβ J x y v)
    (hT : ∀ x ∈ Tα ∪ Tβ, ¬(x ∈ O ∧ f x = 0)) (hc : c.re ∈ Icc (0 : ℝ) 1)
    (hne : c.re ∈ Ioo (0 : ℝ) 1 → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 c,
      ¬(stripForm (u p.1) (Complex.equivRealProdCLM p.2) ∈ O ∧
        planeForm f (stripForm (u p.1)) p.2 = 0)) :
    ¬(stripForm v (Complex.equivRealProdCLM c) ∈ O ∧ planeForm f (stripForm v) c = 0) := by
  rcases eq_or_ne c.re 0 with h0 | h0
  · have h1 := hT _ (.inr (StripDisc.stripForm_mem_of_zero hv.isWhitneyDisk c.im))
    rwa [← h0] at h1
  rcases eq_or_ne c.re 1 with h1 | h1
  · have h2 := hT _ (.inl (StripDisc.stripForm_mem_of_one hv.isWhitneyDisk c.im))
    rwa [← h1] at h2
  have hc' := And.intro (hc.1.lt_of_ne' h0) (hc.2.lt_of_ne h1)
  exact h.notMem_zeros he hf hJ hu hv (hT x (.inl hv.left_mem.1)) hc' (hne hc')

/-- **The limit has no pole** if the discs have none near each point of the strip. -/
theorem forall_notMem_zeros (hf : IsPoleFunction J O f)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J (u n)) (hv : IsDiscBetween Tα Tβ J x y v)
    (hT : ∀ x ∈ Tα ∪ Tβ, ¬(x ∈ O ∧ f x = 0))
    (hne : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 c,
      ¬(stripForm (u p.1) (Complex.equivRealProdCLM p.2) ∈ O ∧
        planeForm f (stripForm (u p.1)) p.2 = 0)) (z : closedBall (0 : ℂ) 1) :
    ¬(v z ∈ O ∧ f (v z) = 0) := by
  rcases StripPath.eq_or_mem_range z with rfl | rfl | ⟨⟨t, q⟩, rfl⟩
  · rw [hv.isWhitneyDisk.1 _ rfl]
    exact hT x (.inl hv.left_mem.1)
  · rw [hv.isWhitneyDisk.2.1 _ rfl]
    exact hT y (.inl hv.right_mem.1)
  · rw [show v (StripPath.stripPoint (t, q)) = _ from StripPath.stripArc_eq_stripForm v t q]
    exact h.notMem_zeros_of_mem_strip he hf hJ hu hv hT (c := ⟨q, t⟩) q.2 (hne _)

/-- **The pole of the limit.** -/
theorem exists_hasResidue (hf : IsPoleFunction J O f) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J (u n)) (hv : IsDiscBetween Tα Tβ J x y v)
    (hT : ∀ x ∈ Tα ∪ Tβ, ¬(x ∈ O ∧ f x = 0)) (hc : c.re ∈ Ioo (0 : ℝ) 1)
    (ha : Tendsto a atTop (𝓝 c)) (hr : ∀ n, HasResidue O f (stripForm (u n)) (a n) (r n)) :
    ∃ r', HasResidue O f (stripForm v) c r' ∧ Tendsto r atTop (𝓝 r') := by
  have hcD : stripForm v (Complex.equivRealProdCLM c) ∈ {x | x ∈ O ∧ f x = 0} :=
    hf.isClosed.mem_of_tendsto ((h.tendsto_stripForm he hc).comp (tendsto_id.prodMk ha))
      (.of_forall fun n => ((hr n).eq_zero_iff _ (Ioo_subset_Icc_self (hr n).re_mem)).2 rfl)
  have hzero : ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
      (stripForm v (Complex.equivRealProdCLM z) ∈ O ∧ planeForm f (stripForm v) z = 0 ↔ z = c) := by
    refine fun z hz => ⟨fun hz0 => by_contra fun hzc => ?_, fun h0 => h0 ▸ hcD⟩
    refine h.notMem_zeros_of_mem_strip he hf hJ hu hv hT hz (fun hz => ?_) hz0
    have h2 : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 z, p.2 ≠ a p.1 ∧ p.2.re ∈ Icc (0 : ℝ) 1 := by
      refine ((tendsto_snd.prodMk_nhds (ha.comp tendsto_fst)).eventually
        ((isClosed_diagonal.isOpen_compl).mem_nhds hzc)).and ?_
      exact tendsto_snd.eventually ((Complex.continuous_re.tendsto z).eventually
        (Icc_mem_nhds hz.1 hz.2))
    exact h2.mono fun p hp h3 => hp.1 (((hr p.1).eq_zero_iff _ hp.2).1 h3)
  obtain ⟨R, hR, hv1, hu1, hlim⟩ := h.eventually_mem he hf hc hcD.1
  have hFc : planeForm f (stripForm v) c = 0 := hcD.2
  have hF0 : ∀ z ∈ ball c R \ {c}, planeForm f (stripForm v) z ≠ 0 := fun z hz h0 =>
    hz.2 ((hzero z (Ioo_subset_Icc_self (hv1 z hz.1).1)).1 ⟨(hv1 z hz.1).2, h0⟩)
  have hFd : ∀ z ∈ ball c R, DifferentiableAt ℂ (planeForm f (stripForm v)) z := fun z hz =>
    hf.differentiableAt_planeForm hJ hv.isHolomorphicDisk (hv1 z hz).1 (hv1 z hz).2
  -- the inverses, without their poles
  have h1 : ∀ᶠ n in atTop, DifferentiableOn ℂ
      (fun z => (z - a n) * (planeForm f (stripForm (u n)) z)⁻¹) (ball c R \ {a n}) := by
    filter_upwards [hu1] with n hn
    refine (by fun_prop : DifferentiableOn ℂ (fun z => z - a n) _).mul (DifferentiableOn.inv
      (fun z hz => (hf.differentiableAt_planeForm hJ (hu n) (hv1 z hz.1).1
        (hn z hz.1)).differentiableWithinAt) fun z hz h0 => hz.2 ?_)
    exact ((hr n).eq_zero_iff z (Ioo_subset_Icc_self (hv1 z hz.1).1)).1 ⟨hn z hz.1, h0⟩
  have h2 : ∀ {F : ℂ → ℂ} {a s : ℂ}, HasDerivAt F s a → F a = 0 → s ≠ 0 →
      Tendsto (fun z => (z - a) * (F z)⁻¹) (𝓝[≠] a) (𝓝 s⁻¹) := fun {F a s} hF h0 hs => by
    refine ((hasDerivAt_iff_tendsto_slope.1 hF).inv₀ hs).congr fun z => ?_
    rw [slope_def_field, h0, sub_zero, inv_div, div_eq_mul_inv]
  have h3 : TendstoLocallyUniformlyOn (fun n z => (z - a n) * (planeForm f (stripForm (u n)) z)⁻¹)
      (fun z => (z - c) * (planeForm f (stripForm v) z)⁻¹) atTop (ball c R \ {c}) := by
    refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun z hz => ?_
    have h4 : Tendsto (fun p : ℕ × ℂ => (p.2 - a p.1) * (planeForm f (stripForm (u p.1)) p.2)⁻¹)
        (atTop ×ˢ 𝓝 z) (𝓝 ((z - c) * (planeForm f (stripForm v) z)⁻¹)) :=
      (tendsto_snd.sub (ha.comp tendsto_fst)).mul ((hlim z hz.1).inv₀ (hF0 z hz))
    have h5 : Tendsto (fun p : ℕ × ℂ => (p.2 - c) * (planeForm f (stripForm v) p.2)⁻¹)
        (atTop ×ˢ 𝓝 z) (𝓝 ((z - c) * (planeForm f (stripForm v) z)⁻¹)) :=
      (tendsto_snd.sub_const c).mul (((hFd z hz.1).continuousAt.tendsto.comp
        tendsto_snd).inv₀ (hF0 z hz))
    exact ((h5.prodMk_nhds h4).mono_left (prod_mono le_rfl nhdsWithin_le_nhds)).mono_right
      (nhds_le_uniformity _)
  obtain ⟨b, hb, hrb⟩ := exists_tendsto_of_tendsto hR ha h1 (r := r) (fun n => by
    simpa using h2 (hr n).hasDerivAt (((hr n).eq_zero_iff _
      (Ioo_subset_Icc_self (hr n).re_mem)).2 rfl).2 (inv_ne_zero (hr n).ne_zero)) h3
  have h4 : deriv (planeForm f (stripForm v)) c * b = 1 := by
    refine tendsto_nhds_unique ((hasDerivAt_iff_tendsto_slope.1
      (hFd c (mem_ball_self hR)).hasDerivAt).mul hb) (tendsto_const_nhds.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c hR), self_mem_nhdsWithin] with z hz
      hzc
    have h5 := hF0 z ⟨hz, hzc⟩
    have h6 : z - c ≠ 0 := sub_ne_zero.2 hzc
    rw [slope_def_field, hFc, sub_zero]
    field_simp
  exact ⟨b, ⟨hc, hzero, right_ne_zero_of_mul_eq_one h4,
    eq_inv_of_mul_eq_one_left h4 ▸ (hFd c (mem_ball_self hR)).hasDerivAt⟩, hrb⟩

end TendstoOnParts

end SeidelSmith
