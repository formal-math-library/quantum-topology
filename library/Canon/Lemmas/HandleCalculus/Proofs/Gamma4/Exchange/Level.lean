/-
Passing a level with two tangencies of opposite signs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.BandEnds
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.NormalForm
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Levels.Crossing

/-!
# One bad level

A path splitting the one bad pair of a ball, non-degenerate, has corresponding values at small
times of opposite signs. If the pair is in one component of the section the ball is brought to
the normal form, whose band ball is split by the exchange of its saddles.

## Main results

* `HandleCalculus.Gamma4.IsSplitting.exists_sameValue_flip`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

namespace IsSplitting

variable {Ω : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {G : Finset ℝ} {η c : ℝ} {x y : ℂ × ℝ}

/-- The pairs of opposite signs on one height are the two points. -/
theorem pair (h : IsSplitting Ω G η c x y) (i : ℂ × ℝ) (τ : ℝ) (j : ℂ × ℝ) (υ : ℝ)
    (hi : IsTangency (Ω 0 '' unitBall) i τ) (hj : IsTangency (Ω 0 '' unitBall) j υ)
    (hij : i.2 = j.2) (hneg : τ * υ < 0) : i = x ∧ j = y ∨ i = y ∧ j = x := by
  have hic := h.same i τ j υ hi hj hij hneg
  rcases h.sign i τ hi hic with ⟨hτ, rfl⟩ | ⟨hτ, rfl⟩ <;>
    rcases h.sign j υ hj (hij ▸ hic) with ⟨hυ, rfl⟩ | ⟨hυ, rfl⟩
  · exact absurd hneg (_root_.mul_pos hτ hυ).not_gt
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact absurd hneg (mul_pos_of_neg_of_neg hτ hυ).not_gt

/-- **Small times of opposite signs correspond.** -/
theorem exists_sameValue_flip
    (h : IsSplitting Ω G η c x y) (hxc : x.2 = c) (hyc : y.2 = c)
    (hxt : ∃ τ > 0, IsTangency (Ω 0 '' unitBall) x τ)
    (hyt : ∃ τ < 0, IsTangency (Ω 0 '' unitBall) y τ)
    (hnd : ∀ z, z = x ∨ z = y → ∀ w : ℂ × ℝ, fderiv ℝ (ballFun (Ω 0)) z w = 0 →
      (∀ v : ℂ, fderiv ℝ (fderiv ℝ (ballFun (Ω 0))) z w (v, 0) = 0) → w = 0) :
    ∃ ε > 0, ∀ u ∈ Ioo 0 ε, SameValue (Ω u) (Ω (-u)) := by
  classical
  obtain ⟨τx, hτx, hx⟩ := id hxt
  obtain ⟨τy, hτy, hy⟩ := id hyt
  have hfr : ∀ {z τ}, IsTangency (Ω 0 '' unitBall) z τ → z ∈ frontier (Ω 0 '' unitBall) :=
    fun hz => by rw [frontier_image_unitBall]; exact (isTangency_image_iff.1 hz).1
  by_cases hconn : y ∈ connectedComponentIn (frontier (Ω 0 '' unitBall) ∩ Prod.snd ⁻¹' {c}) x
  swap
  · -- in different components levels stay valid
    obtain ⟨A, hA⟩ := h.margin.exists_isValid_of_separated_pair
      (isCompact_frontier_image_unitBall _) (hfr hx) hxc (hfr hy) hyc h.pair h.two_mul_le_mid hconn
    obtain ⟨ε, hε, hev⟩ := exists_sameValue_of_isValid h.isDiffeoPath h.isPositive hA
    exact ⟨ε, hε, fun u hu => hev u (-u) (by simpa [abs_of_pos hu.1] using hu.2)
      (by simpa [abs_of_pos hu.1] using hu.2)⟩
  have hη := h.margin.pos
  -- the normal form
  obtain ⟨X, Θ, P, hlev, hside, hu, hu4, hΘ, hΘ0, hΘz, hΘfix, hP, hP0, hPpos, hP1, hPs⟩ :=
    exists_bandBall (h.isPositive 0) (δ := η / 3) (by linarith) hx hτx hy hτy hxc hyc
      (fun z ρ hz hzc => by
        have hzc' : z.2 = c := by
          by_contra hne
          linarith [h.two_mul_le_mid z ρ hz hne]
        exact (h.sign z ρ hz hzc').imp And.right And.right) hnd hconn
  have hΘpos : Gamma4.IsPositive (Θ 1) := isPositive_of_path_refl hΘ hΘ0 1
  have h' := h.image (hΘz 1) hΘpos
  set Ω' : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t => (Ω t).trans (Θ 1)
  have hΩ0 : Ω' 0 = P 0 := hP0.symm
  have hup : ∀ {z τ}, IsTangency (Ω 0 '' unitBall) z τ →
      IsTangency (Ω' 0 '' unitBall) (Θ 1 z) τ := fun hz => by
    rw [image_trans]
    exact isTangency_image_of_height (hΘz 1) hz
  have hcentre : Θ 1 x = (X.chart 0 0, c) ∧ Θ 1 y = (X.chart 1 0, c) := by
    have key : ∀ {z τ}, IsTangency (Ω 0 '' unitBall) z τ → z.2 = c →
        Θ 1 z = (X.chart 0 0, c) ∧ 0 < τ ∨ Θ 1 z = (X.chart 1 0, c) ∧ τ < 0 :=
      fun {z τ} hz hzc => by
      rcases (hPs 0 (left_mem_Icc.2 zero_le_one)).2 _ τ (hΩ0 ▸ hup hz) with h1 | h1 | ⟨-, h1⟩
      · exact .inl h1
      · exact .inr h1
      · rw [hΘz, hzc, sub_self, abs_zero] at h1
        linarith
    exact ⟨((key hx hxc).resolve_right fun e => e.2.not_gt hτx).1,
      ((key hy hyc).resolve_left fun e => e.2.not_gt hτy).1⟩
  rw [hcentre.1, hcentre.2] at h'
  subst hlev
  have hxt' : ∃ τ > 0, IsTangency (Ω' 0 '' unitBall) (X.chart 0 0, X.level) τ :=
    ⟨τx, hτx, hcentre.1 ▸ hup hx⟩
  have hyt' : ∃ τ < 0, IsTangency (Ω' 0 '' unitBall) (X.chart 1 0, X.level) τ :=
    ⟨τy, hτy, hcentre.2 ▸ hup hy⟩
  have hstill : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z τ, IsTangency (P s '' unitBall) z τ →
      ∃ τ', IsTangency (Ω' 0 '' unitBall) z τ' ∧ 0 < τ' * τ := fun s hs z τ hz => by
    rcases (hPs s hs).2 z τ hz with ⟨rfl, hτ⟩ | ⟨rfl, hτ⟩ | ⟨h1, hfar⟩
    · obtain ⟨τ', hτ', h'⟩ := hxt'
      exact ⟨τ', h', _root_.mul_pos hτ' hτ⟩
    · obtain ⟨τ', hτ', h'⟩ := hyt'
      exact ⟨τ', h', mul_pos_of_neg_of_neg hτ' hτ⟩
    · exact ⟨τ, hΘfix 1 z hfar.le ▸ hup h1, h1.mul_pos h1⟩
  have hstill1 := hstill 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨T, r₀, σ₀, V, hTiff, hr₀, hσ₀, -, -, hV, hVi, hV0, -, -, -, hshift₀, -⟩ :=
    exists_shifts h'.isDiffeoPath h'.finite isOpen_univ fun _ _ _ => mem_univ _
  have hT : ∀ i τ, IsTangency (Ω' 0 '' unitBall) i τ → i ∈ T := fun i τ hi =>
    (hTiff i).2 ⟨τ, hi⟩
  set r := min σ₀ (r₀ / 2)
  have hr : 0 < r := lt_min hσ₀ (half_pos hr₀)
  have hshift : ∀ s : T → ℝ, ‖s‖ ≤ r → ∀ i : T, ∀ p, dist p (i : ℂ × ℝ) ≤ r →
      V s p = (p.1, p.2 + s i) := fun s hs i p hp => hshift₀ s (hs.trans (min_le_left _ _)) i p
    ((hp.trans (min_le_right _ _)).trans_lt (half_lt_self hr₀))
  set v : T → ℝ := fun i => if (i : ℂ × ℝ) = (X.chart 0 0, X.level) then 1 else -1
  have hne : X.chart 1 0 ≠ X.chart 0 0 := fun e => disjoint_left.1 X.disjoint_chart
    (mem_image_of_mem _ (mem_closedBall_self two_pos.le))
    (e ▸ mem_image_of_mem _ (mem_closedBall_self two_pos.le))
  have hv : ∀ i : T, ((i : ℂ × ℝ) = (X.chart 0 0, X.level) → v i = 1) ∧
      ((i : ℂ × ℝ) = (X.chart 1 0, X.level) → v i = -1) := fun i =>
    ⟨fun e => if_pos e, fun e => if_neg (by rw [e]; exact fun e' => hne (congrArg Prod.fst e'))⟩
  have hVpos := fun s => isPositive_shift hV hVi hV0 s
  obtain ⟨ε₁, hε₁, h₁⟩ := h'.sameValue_shift hT hV hVi hV0 hr hshift hv
  obtain ⟨ε₂, hε₂, h₂⟩ := h'.sameValue_of_still hP hPpos hstill hT hV hVi hV0 hr hshift hv
  obtain ⟨ε₃, hε₃, h₃⟩ := Metric.eventually_nhds_iff.1
    (h.eventually_isValid.and h'.eventually_isValid)
  -- both sides against the shifts at the band ball
  have side : ∀ σ : ℝ, σ ≠ 0 → |σ| < ε₁ → |σ| < ε₂ → |σ| < ε₃ →
      SameValue (Ω σ) ((P 1).trans (V (σ • v))) ∧
        IsValid (insert X.level G) ((P 1).trans (V (σ • v)) '' unitBall) :=
    fun σ hσ hσ1 hσ2 hσ3 => by
    obtain ⟨a, a'⟩ := h₁ σ σ hσ1 hσ1 (mul_self_pos.2 hσ)
    obtain ⟨b, b'⟩ := h₂ σ hσ hσ2
    obtain ⟨c1, c2⟩ := h₃ (y := σ) (by rwa [dist_zero_right])
    rw [hΩ0] at a a'
    exact ⟨((SameValue.of_height (h.isPositive σ) hΘ hΘ0 hΘz (c1 hσ)).trans a (h'.isPositive σ)
      (c2 hσ)).trans b ((hPpos 0).trans (hVpos _)) a', b'⟩
  -- the band ball
  obtain ⟨ε₄, hε₄, h₄⟩ : ∃ ε > (0 : ℝ), ∀ u ∈ Ioo (0 : ℝ) ε,
      SameValue ((P 1).trans (V (u • v))) ((P 1).trans (V ((-u) • v))) := by
    by_cases hX : X.chart 1 0 ∈ connectedComponentIn {a | X.planeFun a = 0} (X.chart 0 0)
    · obtain ⟨Q, hQ, hQ1, w, hw, hQw⟩ := h'.exists_band_splitting hxt' hyt' hside hu
        (by linarith) hX (hPpos 1) hP1 hstill1
      obtain ⟨ε, hε, hsh⟩ := hQ.sameValue_shift (T := T)
        (fun i τ hi => by
          rw [← hQ1.image_eq] at hi
          obtain ⟨τ', hi', -⟩ := hstill1 i τ hi
          exact hT i τ' hi') hV hVi hV0 hr hshift hv
      obtain ⟨ε', hε', hval⟩ := Metric.eventually_nhds_iff.1 hQ.eventually_isValid
      refine ⟨min (min ε ε') w, lt_min (lt_min hε hε') hw, fun u hu' => ?_⟩
      obtain ⟨⟨hu1, hu2⟩, hu3⟩ : (u < ε ∧ u < ε') ∧ u < w := by
        simpa [lt_min_iff] using hu'.2
      have go : ∀ σ : ℝ, |σ| = u → SameValue ((P 1).trans (V (σ • v))) (Q σ) ∧
          IsValid (insert X.level G) (Q σ '' unitBall) := fun σ hσ => by
        have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ; linarith [hu'.1]
        obtain ⟨a, a'⟩ := hsh σ σ (hσ ▸ hu1) (hσ ▸ hu1) (mul_self_pos.2 hσ0)
        exact ⟨(SameValue.of_markingEquiv ((hPpos 1).trans (hVpos _))
          (hQ1.comp_left (V (σ • v)))).trans a.symm ((hQ.isPositive 0).trans (hVpos _)) a',
          hval (by rw [dist_zero_right, Real.norm_eq_abs, hσ]; exact hu2) hσ0⟩
      obtain ⟨a, a'⟩ := go u (abs_of_pos hu'.1)
      obtain ⟨b, b'⟩ := go (-u) (by rw [abs_neg, abs_of_pos hu'.1])
      exact (a.trans (hQw u ⟨hu'.1, hu3⟩) (hQ.isPositive _) a').trans b.symm (hQ.isPositive _) b'
    · set c' := X.level
      have hslab : ∀ {p : ℂ × ℝ}, p.2 = c' →
          (p ∈ frontier (P 1 '' unitBall) ↔ X.planeFun p.1 = 0) := fun {p} hp => by
        have h0 : X.relHeight p = 0 := by simp [SaddlePair.relHeight, hp, c']
        rw [hP1.mem_frontier_iff (by rw [h0]; norm_num)]
        simp [SaddlePair.slabFun, SaddlePair.sectionFun, h0, saddleWeight_zero, X.side_ne_zero]
      have hcmem : (X.chart 0 0, c') ∈ frontier (P 1 '' unitBall) ∩ Prod.snd ⁻¹' {c'} :=
        ⟨(hslab (p := (X.chart 0 0, c')) rfl).2 (X.planeFun_centre 0), rfl⟩
      have hnot : ∀ {q}, q ∈ connectedComponentIn
          (frontier (P 1 '' unitBall) ∩ Prod.snd ⁻¹' {c'}) (X.chart 0 0, c') →
          q.1 ∈ connectedComponentIn {a | X.planeFun a = 0} (X.chart 0 0) := fun {q} hq =>
        (isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn)
          |>.subset_connectedComponentIn ⟨_, mem_connectedComponentIn hcmem, rfl⟩
            (by
              rintro _ ⟨p, hp, rfl⟩
              obtain ⟨hp1, hp2⟩ := connectedComponentIn_subset _ _ hp
              exact (hslab hp2).1 hp1) ⟨q, hq, rfl⟩
      obtain ⟨A, hA⟩ :=
        (h'.margin.mono fun z τ hz =>
          let ⟨τ', hz', _⟩ := hstill1 z τ hz; ⟨τ', hz'⟩).exists_isValid_of_separated_pair
        (isCompact_frontier_image_unitBall _)
        ((hslab (p := (X.chart 0 0, c')) rfl).2 (X.planeFun_centre 0)) rfl
        ((hslab (p := (X.chart 1 0, c')) rfl).2 (X.planeFun_centre 1)) rfl
        (fun i τ j υ hi hj hij hneg => by
          obtain ⟨τ', hi', hτ⟩ := hstill1 i τ hi
          obtain ⟨υ', hj', hυ⟩ := hstill1 j υ hj
          exact h'.pair i τ' j υ' hi' hj' hij (by nlinarith [_root_.mul_pos hτ hυ]))
        (fun i τ hi hic => let ⟨τ', hi', _⟩ := hstill1 i τ hi; h'.two_mul_le_mid i τ' hi' hic)
        (fun hm => hX (hnot hm))
      have hpath : IsDiffeoPath fun σ : ℝ => (P 1).trans (V (σ • v)) := by
        have hs : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.1 • v := contDiff_fst.smul contDiff_const
        exact IsDiffeoPath.const_trans _ (Φ := fun σ : ℝ => V (σ • v))
          ⟨hV.comp (hs.prodMk contDiff_snd), hVi.comp (hs.prodMk contDiff_snd)⟩
      have e : (P 1).trans (V ((0 : ℝ) • v)) = P 1 :=
        Diffeomorph.ext fun p => by rw [zero_smul]; exact hV0 _
      obtain ⟨ε, hε, hev⟩ := exists_sameValue_of_isValid hpath
        (fun _ => (hPpos 1).trans (hVpos _)) (t₀ := 0) (A := A)
        (show IsValid A ((P 1).trans (V ((0 : ℝ) • v)) '' unitBall) by rwa [e])
      exact ⟨ε, hε, fun u hu' => hev u (-u) (by simpa [abs_of_pos hu'.1] using hu'.2)
        (by simpa [abs_of_pos hu'.1] using hu'.2)⟩
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄),
    fun u hu' => ?_⟩
  obtain ⟨⟨hu1, hu2⟩, hu3, hu5⟩ : (u < ε₁ ∧ u < ε₂) ∧ u < ε₃ ∧ u < ε₄ := by
    simpa [lt_min_iff] using hu'.2
  have e := abs_of_pos hu'.1
  obtain ⟨a, a'⟩ := side u hu'.1.ne' (e.symm ▸ hu1) (e.symm ▸ hu2) (e.symm ▸ hu3)
  obtain ⟨b, b'⟩ := side (-u) (neg_ne_zero.2 hu'.1.ne') (by rwa [abs_neg, e])
    (by rwa [abs_neg, e]) (by rwa [abs_neg, e])
  exact (a.trans (h₄ u ⟨hu'.1, hu5⟩) ((hPpos 1).trans (hVpos _)) a').trans b.symm
    ((hPpos 1).trans (hVpos _)) b'

end IsSplitting

end HandleCalculus.Gamma4

end
