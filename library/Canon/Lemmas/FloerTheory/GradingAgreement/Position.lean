/-
A system dual to given systems moved to general position.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.FloerAnalysis.MOV.GeneralPosition

/-!
# General position for dual systems

A small translate in bands of a system of circles keeps its complement connected and the winding
functionals of its circles, and it stays dual to finitely many systems to which it was dual: a
circle crossing the core of a band once meets every parallel near the core once.  Almost every
such translate is transverse to finitely many given circles and misses a given finite set.

## Main results

* `FloerTheory.GradingAgreement.eventually_meet_once`: single crossings are stable.
* `FloerTheory.GradingAgreement.exists_generalPosition`: the translate.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter MeasureTheory HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FloerTheory.GradingAgreement

open FloerAnalysis.Isotopy (IsBand shiftThrough)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The parallel at height `σ` of the core of a band has the range of one period. -/
theorem range_height_eq_image {G : ℝ × ℝ → S} (hG : IsBand G) (σ : ℝ) :
    range (fun θ => G (θ, σ)) = (fun θ => G (θ, σ)) '' Icc 0 (2 * π) := by
  simpa using (show Periodic (fun θ => G (θ, σ)) (2 * π) from fun θ => hG.periodic θ σ).image_Icc
    Real.two_pi_pos 0 |>.symm

/-- A compact set off the core of a band is off the parallels near the core. -/
theorem eventually_disjoint_height [T2Space S] {G : ℝ × ℝ → S} (hG : IsBand G) {C : Set S}
    (hC : IsCompact C) (h : Disjoint (range fun θ => G (θ, 0)) C) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), Disjoint (range fun θ => G (θ, σ)) C := by
  have hev : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) (2 * π) ×ˢ C, G (q.1, σ) ≠ q.2 := by
    refine (isCompact_Icc.prod hC).eventually_forall_of_forall_eventually fun q hq => ?_
    have hc : Continuous fun z : ℝ × ℝ × S => G (z.2.1, z.1) := hG.contMDiff.continuous.comp
      (continuous_snd.fst.prodMk continuous_fst)
    exact (isOpen_ne_fun hc continuous_snd.snd).mem_nhds (x := ((0 : ℝ), q))
      fun (e : G (q.1, 0) = q.2) => disjoint_left.1 h ⟨q.1, e⟩ hq.2
  filter_upwards [hev] with σ hσ
  rw [range_height_eq_image hG, disjoint_left]
  rintro _ ⟨θ, hθ, rfl⟩ hx
  exact hσ (θ, _) ⟨hθ, hx⟩ rfl

variable [RiemannSurface S]

/-- **Single crossings are stable.**  An embedded circle that meets the core of a band in one
point, transversally, meets the parallels near the core in one point. -/
theorem eventually_meet_once {G : ℝ × ℝ → S} (hG : IsBand G) {α : Circle → S}
    (hα : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ α)
    (honce : ∃ p, range (fun θ => G (θ, 0)) ∩ range α = {p})
    (htr : ∀ θ t, G (θ, 0) = α (Circle.exp t) →
      signedArea (curveVelocity (fun u => α (Circle.exp u)) t)
        (curveVelocity (fun u => G (u, 0)) θ) ≠ 0) :
    ∀ᶠ σ in 𝓝 (0 : ℝ), ∃ p, range (fun θ => G (θ, σ)) ∩ range α = {p} := by
  obtain ⟨p, hp⟩ := honce
  obtain ⟨⟨θ₀, hθ₀⟩, u₀, hu₀⟩ : p ∈ range (fun θ => G (θ, 0)) ∩ range α := hp ▸ rfl
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective u₀
  have he : G (θ₀, 0) = α (Circle.exp t₀) := hθ₀.trans hu₀.symm
  set a : ℝ → S := fun u => α (Circle.exp u)
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ a := hα.contMDiff.comp contMDiff_circleExp
  have hp0 : Periodic (fun _ : ℝ => (0 : ℝ)) (2 * π) := fun _ => rfl
  obtain ⟨Q, hQ, hQ0, hev, -⟩ :=
    hG.exists_lift hp0 hsm (q := (θ₀, 0)) (σ := t₀) (by simp) he
  -- the height along the circle is strictly monotone at the crossing
  set ψ : ℝ → ℝ := fun t => (Q t).2
  have hψ' : ContDiffAt ℝ ∞ ψ t₀ := contDiffAt_snd.comp t₀ hQ
  have hd : HasStrictDerivAt ψ (deriv ψ t₀) t₀ := hψ'.hasStrictDerivAt (by simp)
  have hne : deriv ψ t₀ ≠ 0 := by
    intro h0
    have hQd : HasDerivAt Q (deriv Q t₀) t₀ := (hQ.differentiableAt (by simp)).hasDerivAt
    have h2 : (deriv Q t₀).2 = 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hQd).deriv.symm.trans h0
    refine htr θ₀ t₀ he ?_
    rw [hG.curveVelocity_eq hQd hev,
      hG.curveVelocity_eq (γ := fun u => G (u, 0))
        ((hasDerivAt_id θ₀).prodMk (hasDerivAt_const θ₀ (0 : ℝ))) EventuallyEq.rfl, hQ0]
    rw [id_eq, Isotopy.signedArea_map]
    simp [h2]
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > (0 : ℝ), (∀ t ∈ Metric.ball t₀ δ,
      a t = G (Q t) ∧ |ψ t| < 1) ∧ InjOn ψ (Metric.ball t₀ δ) := by
    have hψt : |ψ t₀| < 1 := by simp [ψ, hQ0]
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 ((hev.and
      ((hψ'.continuousAt.abs).eventually_lt continuousAt_const hψt)).and
      (hd.eventually_left_inverse hne))
    exact ⟨δ, hδ, fun t ht => (hsub ht).1,
      fun s hs t ht e => by rw [← (hsub hs).2, ← (hsub ht).2, e]⟩
  -- away from the crossing the circle stays off the parallels
  set C : Set S := a '' (Icc (t₀ - π) (t₀ + π) \ Metric.ball t₀ (min δ π))
  have hC : IsCompact C := (isCompact_Icc.diff Metric.isOpen_ball).image hsm.continuous
  have hCd : Disjoint (range fun θ => G (θ, 0)) C := by
    rw [disjoint_left]
    rintro _ hx ⟨t, ⟨ht, htb⟩, e⟩
    have hmem : a t ∈ range (fun θ => G (θ, 0)) ∩ range α := ⟨e ▸ hx, mem_range_self _⟩
    have hat : α (Circle.exp t) = p := by rwa [hp, mem_singleton_iff] at hmem
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hα.isEmbedding.injective (hat.trans hu₀.symm))
    have hb : min δ π ≤ |m * (2 * π)| := by
      rw [show (m : ℝ) * (2 * π) = t - t₀ by linarith, ← Real.dist_eq]
      exact not_lt.1 htb
    have hm0 : m ≠ 0 := fun h => by
      simp only [h, Int.cast_zero, zero_mul, abs_zero] at hb
      linarith [lt_min hδ Real.pi_pos]
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have h2 : |(m : ℝ)| * (2 * π) ≤ π := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul]
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    nlinarith [Real.pi_pos]
  have hsurj : ∀ᶠ σ in 𝓝 (0 : ℝ), σ ∈ ψ '' Metric.ball t₀ δ := by
    have h0 : ψ t₀ = 0 := by simp [ψ, hQ0]
    rw [← h0, ← hd.map_nhds_eq hne]
    exact image_mem_map (Metric.ball_mem_nhds t₀ hδ)
  filter_upwards [eventually_disjoint_height hG hC hCd, hsurj,
    Metric.ball_mem_nhds (0 : ℝ) one_pos] with σ hσC hσt hσ1
  obtain ⟨t₁, ht₁, rfl⟩ := hσt
  refine ⟨a t₁, eq_singleton_iff_unique_mem.2 ⟨⟨⟨(Q t₁).1, (hδ1 t₁ ht₁).1.symm⟩,
    mem_range_self _⟩, ?_⟩⟩
  rintro _ ⟨⟨θ, hθ⟩, u, rfl⟩
  -- a parameter of the second point in the period about the crossing
  obtain ⟨t', ht', htu⟩ : ∃ t' ∈ Icc (t₀ - π) (t₀ + π), Circle.exp t' = u := by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    obtain ⟨s', hs', e⟩ := (show Periodic Circle.exp (2 * π) from Circle.periodic_exp).exists_mem_Ico
      Real.two_pi_pos s (t₀ - π)
    exact ⟨s', ⟨hs'.1, by linarith [hs'.2]⟩, e.symm⟩
  subst htu
  have hb : t' ∈ Metric.ball t₀ δ := by
    by_contra hb
    exact disjoint_left.1 hσC ⟨θ, hθ⟩
      ⟨t', ⟨ht', fun h => hb (Metric.ball_subset_ball (min_le_left _ _) h)⟩, rfl⟩
  have h2 := (hG.injective (θ, ψ t₁) (Q t') (hδ1 t₁ ht₁).2 (hδ1 t' hb).2
    (hθ.trans (hδ1 t' hb).1)).1
  rw [hδ2 ht₁ hb h2]

/-- **General position.**  A system of attaching circles dual to finitely many systems has a
translate which is still dual to them, is transverse to finitely many given circles, misses a
given finite set and the basepoint, and has the same winding functionals. -/
theorem exists_generalPosition [CompactSpace S] {d : ℕ} {K L : Type*} [Finite K]
    [Finite L] {c : Fin d → Circle → S} {w : S} (hc : IsAttachingFamily c w) (z : S)
    {F : K → Fin d → Circle → S}
    (hF : ∀ k i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F k i)) {P : Set S}
    (hP : P.Finite) {x : L → Fin d → Circle → S}
    (hx : ∀ l i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (x l i))
    (hdual : ∀ l, IsDualPair c (x l)) :
    ∃ c', ∃ hc' : IsAttachingFamily c' z, (∀ k, IsTransversePair (F k) c') ∧
      Disjoint P (Manifold3.circleSet c') ∧ (∀ l, IsDualPair c' (x l)) ∧
      ∀ i (u : C(S, Circle)),
        Circle.degree (u.comp ⟨c' i, (hc'.1 i).isEmbedding.continuous⟩) =
          Circle.degree (u.comp ⟨c i, (hc.1 i).isEmbedding.continuous⟩) := by
  have hfam := hc.isCurveFamily
  set γ : Fin d → ℝ → S := fun i θ => c i (Circle.exp θ) with hγ
  have hvel : ∀ i θ, curveVelocity (γ i) θ = velocity (c i) (Circle.exp θ) := fun i =>
    RegionIndex.curveVelocity_comp_exp (hfam.contMDiff i)
  obtain ⟨G, hG, hG0, -, hGsame⟩ := Isotopy.exists_isBand (γ := γ)
    (fun i => (hc.1 i).contMDiff.comp contMDiff_circleExp)
    (fun i θ => by simp only [hγ, Circle.periodic_exp θ])
    (fun i s => hvel i s ▸ hfam.velocity_ne_zero i _)
    (fun i s t e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective i e)
      exact ⟨m, by linarith⟩)
    (fun i j hij => by
      simp only [hγ, ← comp_def (c _), Circle.exp_surjective.range_comp]
      exact hc.2.1 hij)
    (K := (∅ : Set S)) isClosed_empty fun _ => disjoint_empty _
  have hcore : ∀ i, (fun θ => G i (θ, 0)) = γ i := fun i => funext (hG0 i)
  have hrange : ∀ i, range (fun θ => G i (θ, 0)) = range (c i) := fun i => by
    rw [hcore]; exact Circle.exp_surjective.range_comp (c i)
  -- the circles to cross
  set b : (K ⊕ L) × Fin d → Circle → S := fun q => Sum.elim F x q.1 q.2
  have hb : ∀ q, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b q) := fun q => by
    rcases q with ⟨k | l, j⟩
    exacts [hF k j, hx l j]
  -- near the core the translates are dual, almost all of them in general position
  have hdis : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ (l : L) (i j : Fin d), i ≠ j →
      Disjoint (range fun θ => G i (θ, σ)) (range (x l j)) :=
    eventually_all.2 fun l => eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_imp_distrib_left.2 fun hij => eventually_disjoint_height (hG i)
        (isCompact_range (hx l j).isEmbedding.continuous) (hrange i ▸ (hdual l).disjoint i j hij)
  have honce : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ (l : L) (i : Fin d),
      ∃ p, range (fun θ => G i (θ, σ)) ∩ range (x l i) = {p} :=
    eventually_all.2 fun l => eventually_all.2 fun i =>
      eventually_meet_once (hG i) (hx l i) (hrange i ▸ (hdual l).meet_once i) fun θ t e h0 => by
        have e' : c i (Circle.exp θ) = x l i (Circle.exp t) := (hG0 i θ).symm.trans e
        rw [hcore, hvel, RegionIndex.curveVelocity_comp_exp
          ((((hx l i).contMDiff.comp contMDiff_circleExp)).of_le (by simp)) t] at h0
        refine (hdual l).transverse.crosses i i _ _ e' ?_
        simp [signedArea, Complex.mul_im] at h0 ⊢
        linarith
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 ((hdis.and honce).and
    (Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)))
  obtain ⟨σ, hσU, hσt, hσP⟩ := (Measure.dense_of_ae (μ := (volume : Measure ℝ))
    (p := fun σ => (∀ i q t θ, |(0 : ℝ) + σ| < 1 → b q (Circle.exp t) = G i (θ, 0 + σ) →
      signedArea (curveVelocity (b q ∘ Circle.exp) t)
        (curveVelocity (fun u => G i (u, 0 + σ)) θ) ≠ 0) ∧
      ∀ i θ, |(0 : ℝ) + σ| < 1 → G i (θ, 0 + σ) ∉ insert z P)
    ((eventually_countable_forall.2 fun i => eventually_countable_forall.2 fun q =>
      (hG i).ae_transverse_graph_add (g := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl)
        ((hb q).contMDiff.comp contMDiff_circleExp)).and
      (eventually_countable_forall.2 fun i => (hG i).ae_graph_add_notMem (g := fun _ => (0 : ℝ))
        (fun _ => rfl) (hP.insert z).countable))).inter_open_nonempty U hUo ⟨0, hU0⟩
  obtain ⟨⟨hσdis, hσonce⟩, hσ4⟩ := hU σ hσU
  simp only [dist_zero_right, Real.norm_eq_abs] at hσ4
  simp only [zero_add] at hσt hσP
  have hσ1 : |σ| < 1 := hσ4.trans (by norm_num)
  -- the translate
  set δ : Fin d → ℝ → S := fun i θ => G i (θ, σ)
  have hper : ∀ i, Periodic (δ i) (2 * π) := fun i θ => (hG i).periodic θ σ
  set c' : Fin d → Circle → S := fun i => Manifold.circleDescent (δ i)
  have hrd : ∀ i, range (c' i) = range (δ i) := fun i => Manifold.range_circleDescent (hper i)
  have hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' i) := fun i => by
    obtain ⟨h1, h2, h3, h4⟩ := graphCurve_spec (hG i).contMDiff (hG i).periodic
      (hG i).isLocalDiffeomorphAt (hG i).injective (contDiff_const (c := σ)) (fun _ => rfl)
      fun _ => hσ1
    exact Manifold.isSmoothEmbedding_circleDescent (by simp) h1 h2
      (fun θ h0 => h3 θ (by rw [curveVelocity]; exact h0 ▸ rfl)) h4
  have hoff : ∀ y ∈ insert z P, y ∉ Manifold3.circleSet c' := fun y hy hm => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    obtain ⟨θ, rfl⟩ := hrd i ▸ hi
    exact hσP i θ hσ1 hy
  have hdisj : Pairwise (Function.onFun Disjoint (range ∘ c')) := fun i j hij => by
    simp only [Function.onFun, comp_apply, hrd, disjoint_left]
    rintro _ ⟨θ, rfl⟩ ⟨θ', e⟩
    exact hij (hGsame _ _ _ _ hσ1 hσ1 e.symm)
  have hpre : IsPreconnected (Manifold3.circleSet c')ᶜ := by
    obtain ⟨e, -, -, -, he1⟩ := MOV.exists_bandShear hG hGsame hσ4
    have himg : e 1 '' Manifold3.circleSet c = Manifold3.circleSet c' := by
      simp only [Manifold3.circleSet, image_iUnion, hrd]
      exact iUnion_congr fun i => hrange i ▸ he1 i
    rw [← himg, ← (e 1).image_compl]
    exact hc.2.2.1.image _ (e 1).continuous.continuousOn
  have hcross : ∀ i q s t, b q s = c' i t → crossingSign (b q) (c' i) s t ≠ 0 := by
    intro i q s t e
    obtain ⟨τ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective t
    have h1 := hσt i q τ θ hσ1 (e.trans (Manifold.circleDescent_exp (hper i) θ))
    simp only [comp_def] at h1
    have e0 : (fun u : ℝ => c' i (Circle.exp u)) = fun u => G i (u, σ) :=
      funext fun u => Manifold.circleDescent_exp (hper i) u
    rw [← e0, RegionIndex.curveVelocity_comp_exp
        (((hemb i).contMDiff.comp contMDiff_circleExp).of_le (by simp)) θ,
      RegionIndex.curveVelocity_comp_exp
        ((((hb q).contMDiff.comp contMDiff_circleExp)).of_le (by simp)) τ] at h1
    intro h0
    rcases lt_or_gt_of_ne h1 with h | h
    · rw [crossingSign, sign_neg (by simpa [signedArea, sub_eq_add_neg, add_comm] using h)] at h0
      simp at h0
    · rw [crossingSign, sign_pos (by simpa [signedArea, sub_eq_add_neg, add_comm] using h)] at h0
      simp at h0
  refine ⟨c', ⟨hemb, hdisj, hpre, hoff z (mem_insert z P)⟩,
    fun k i j s t e => hcross j (Sum.inl k, i) s t e,
    disjoint_left.2 fun y hy => hoff y (mem_insert_of_mem z hy),
    fun l => ⟨fun i j hij => hrd i ▸ hσdis l i j hij, fun i => hrd i ▸ hσonce l i, ?_⟩,
    fun i u => ?_⟩
  · intro i j s t e
    have : crossingSign (x l j) (c' i) t s ≠ 0 := hcross i (Sum.inr l, j) t s e.symm
    rw [Reflection.crossingSign_swap]
    simpa using this
  · let H : unitInterval × Circle → S := fun q =>
      Manifold.circleDescent (fun θ => G i (θ, σ * (1 - (q.1 : ℝ)))) q.2
    have hH : ∀ (t : unitInterval) θ, H (t, Circle.exp θ) = G i (θ, σ * (1 - (t : ℝ))) :=
      fun t θ => Manifold.circleDescent_exp (fun θ => (hG i).periodic θ _) θ
    have hHc : Continuous H := by
      refine (IsOpenQuotientMap.id.prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).isQuotientMap.continuous_iff.2 ?_
      rw [show H ∘ Prod.map id Circle.exp = fun q => G i (q.2, σ * (1 - (q.1 : ℝ))) from
        funext fun q => hH q.1 q.2]
      exact (hG i).contMDiff.continuous.comp (by fun_prop)
    refine Circle.degree_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl u).comp ⟨⟨⟨H, hHc⟩, fun v => ?_, fun v => ?_⟩⟩)
    all_goals obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
    · simp only [hH, ContinuousMap.coe_mk]
      simpa [c', δ] using (Manifold.circleDescent_exp (hper i) θ).symm
    · simp [hH, hG0, hγ]

end FloerTheory.GradingAgreement

end
