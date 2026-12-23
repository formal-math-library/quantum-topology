/-
Frames of the tangent lines at the places of the last marked points.
-/
import Canon.Lemmas.GromovWitten.RelativeTangent.GenericPoint
import Canon.Lemmas.GromovWitten.RelativeTangent.LiftFrame
import Canon.Lemmas.GromovWitten.RelativeTangent.TestPoint
import Canon.Lemmas.GromovWitten.RelativeTangent.VerticalFrame

/-!
# Vertical frames of the model families

The tangent lines at the places of the last marked points of the curves of a model family have
continuous frames near the centre.  Away from the sections the place is the last marked point, whose
disc gives a frame.  On a section the stabilised curves lie in a chart of curves, and the discs
round the mark there give frames.

## Main results

* `GromovWitten.exists_isVerticalFrame`: every model family has a frame.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- A property of the parameters holds near a parameter when it holds for some curve of every
converging sequence. -/
theorem eventually_of_isModelLimit {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C}
    {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ} (ha : ‖F.paramEquiv a‖ < 1 / 8)
    {S : (Fin F.paramDim → ℂ) → Prop} (hS : ∀ p h, IsModelLimit F hN a p h → ∃ k, S (p k)) :
    ∀ᶠ b in 𝓝 a, S b := by
  refine eventually_iff_seq_eventually.2 fun p hp => ?_
  by_contra hn
  obtain ⟨φ, hφ, hn⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
  obtain ⟨h, H⟩ := exists_isModelLimit hN ha (hp.comp hφ.tendsto_atTop)
  obtain ⟨k, hk⟩ := hS _ _ H
  exact hn k hk

variable {g n : ℕ} {C' : StableNodalCurve g (n + 1)}

/-- **Frames away from the sections**: the discs round the last marked point. -/
theorem exists_isVerticalFrame_of_forall (hg : 2 < 2 * g + n) (hC : ∀ p, ¬IsTailPoint C' p)
    (F : CoverDiscs C') (hN : ∃ f P r, F.Normalises f P r) : ∃ U c, IsVerticalFrame F hN U c := by
  have hd : ∀ b, curveDeriv (familyPatch F hN (Fin.last n) b) 0 1 ≠ 0 := fun b =>
    IsDisc.curveDeriv_ne_zero (ρ := 1) ⟨isOpenEmbedding_familyPatch le_rfl, fun z hz =>
      mdifferentiableAt_familyPatch hz⟩ one_pos
  refine ⟨{a | ‖F.paramEquiv a‖ < 1 / 8 ∧ ∀ p, ¬IsTailPoint (F.curveFamily hN a) p},
    fun a => (curveDeriv (familyPatch F hN (Fin.last n) a) 0 1)⁻¹,
    isOpen_iff_mem_nhds.2 fun a ha => ?_, ⟨by simp, fun p hp => ?_⟩, fun a => inv_ne_zero (hd a),
    fun a ha p h H ρ P Q HP hP hQ => ?_⟩
  · exact (F.paramEquiv.continuous.norm.continuousAt.eventually_lt continuousAt_const ha.1).and
      (eventually_of_isModelLimit (hN := hN) ha.1 fun p h H =>
        (eventually_not_isTailPoint hg H.isNearLimit ha.2).exists)
  · obtain ⟨φ, hφ, -⟩ := F.exists_iso_curveFamily_zero hN
    exact hC _ (hp.map hφ.symm)
  · have hpatch : ∃ r, IsDiscLimit h r (fun k => familyPatch F hN (Fin.last n) (p k))
        (familyPatch F hN (Fin.last n) a) := by
      -- the patch in the coordinate round the mark
      obtain ⟨ψ, hψ, hadd, hψc, hψ0⟩ : ∃ ψ : (Fin F.paramDim → ℂ) → ℂ → ℂ,
          (∀ b z, familyPatch F hN (Fin.last n) b z = F.corePoint (F.familyParam b)
            (F.norm_familyParam_lt b) ((F.coord (Sum.inr (Fin.last n))).symm (ψ b z))) ∧
          (∀ b b' z, ψ b' z = ψ b z + ((F.familyParam b').2.2 (Fin.last n) -
            (F.familyParam b).2.2 (Fin.last n))) ∧
          (∀ b, Continuous (ψ b)) ∧ ∀ b, ψ b 0 = (F.familyParam b).2.2 (Fin.last n) :=
        ⟨_, fun _ _ => rfl, fun _ _ _ => by ring, fun _ => by fun_prop, fun _ => by simp⟩
      have hpar : ‖F.familyParam a‖ < 1 / 4 := by
        first
          | exact (F.norm_familyParam_lt a).trans_le (by norm_num)
          | (have he : F.familyParam a = F.paramEquiv a := if_pos ha.1
             rw [he]
             exact ha.1.trans (by norm_num))
      have h0 : ‖ψ a 0‖ < 1 / 4 := by
        rw [hψ0]
        exact (norm_le_pi_norm (F.familyParam a).2.2 (Fin.last n)).trans_lt
          ((norm_snd_le _).trans_lt ((norm_snd_le _).trans_lt hpar))
      have hsmall : ∀ᶠ z in 𝓝 (0 : ℂ), ‖ψ a z‖ < 1 / 4 :=
        (hψc a).norm.continuousAt.eventually_lt continuousAt_const h0
      have hopen : IsOpenEmbedding
          ((ball (0 : ℂ) 1).restrict (familyPatch F hN (Fin.last n) a)) :=
        isOpenEmbedding_familyPatch le_rfl
      have hcont : ContinuousOn (familyPatch F hN (Fin.last n) a) (ball 0 1) :=
        continuousOn_iff_continuous_restrict.2 hopen.continuous
      have hinj : InjOn (familyPatch F hN (Fin.last n) a) (ball 0 1) :=
        injOn_iff_injective.2 hopen.injective
      -- the other disc has no further special points
      have hQ0 : Q 0 = familyPatch F hN (Fin.last n) a 0 := by
        rw [hQ, verticalPoint_eq_mark ha.2, familyPatch_zero]
      have hQo : IsOpenEmbedding ((ball (0 : ℂ) ρ).restrict Q) := HP.isDisc_limit.1
      have hrange : range ((ball (0 : ℂ) ρ).restrict Q) = Q '' ball 0 ρ := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨z.1, z.2, rfl⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨⟨z, hz⟩, rfl⟩
      have ho : IsOpen (Q '' ball 0 ρ) :=
        Eq.subst (motive := fun s => IsOpen s) hrange hQo.isOpen_range
      have hQr : Q '' ball 0 ρ ∈ 𝓝 (familyPatch F hN (Fin.last n) a 0) :=
        ho.mem_nhds ⟨0, mem_ball_self HP.pos, hQ0⟩
      have hsub : ∀ᶠ z in 𝓝 (0 : ℂ), familyPatch F hN (Fin.last n) a z ∈ Q '' ball 0 ρ :=
        (hcont.continuousAt (ball_mem_nhds 0 one_pos)).preimage_mem_nhds hQr
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hsub.and hsmall)
      have hr1 : min ε 1 ≤ 1 := min_le_right _ _
      refine ⟨min ε 1, lt_min hε one_pos,
        Eventually.of_forall fun k => ⟨isOpenEmbedding_familyPatch hr1, fun z hz =>
          mdifferentiableAt_familyPatch (lt_of_lt_of_le hz hr1)⟩,
        ⟨isOpenEmbedding_familyPatch hr1, fun z hz =>
          mdifferentiableAt_familyPatch (lt_of_lt_of_le hz hr1)⟩,
        fun z hz hzr => ?_, fun z hz hzr V hV => ?_⟩
      · obtain ⟨w, hw, hwz⟩ :=
          (hball z (mem_ball_zero_iff.2 (hzr.trans_le (min_le_left _ _)))).1
        rw [← hwz]
        refine HP.notMem_special w (fun hw0 => hz ?_) (mem_ball_zero_iff.1 hw)
        exact hinj (mem_ball_zero_iff.2 (hzr.trans_le hr1)) (mem_ball_self one_pos)
          (by rw [← hwz, hw0, hQ0])
      · have hcz : ContinuousAt (familyPatch F hN (Fin.last n) a) z :=
          hcont.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hzr.trans_le hr1)))
        refine ⟨familyPatch F hN (Fin.last n) a ⁻¹' V ∩ ball 0 ε,
          inter_mem (hcz.preimage_mem_nhds hV) (isOpen_ball.mem_nhds
            (mem_ball_zero_iff.2 (hzr.trans_le (min_le_left _ _)))),
          H.apply_mark.mono fun k hk v hv =>
            ⟨familyPatch F hN (Fin.last n) a v, hv.1, ?_⟩⟩
        have e := hψ (p k) v
        rw [hadd a (p k) v] at e
        exact (congrArg (h k) (hψ a v)).trans
          ((hk (Fin.last n) (ψ a v) (hball v hv.2).2.le).trans e.symm)
    obtain ⟨r, hr⟩ := hpatch
    have := HP.tendsto_div H.isNearLimit hr
      ((hP.and (eventually_not_isTailPoint hg H.isNearLimit ha.2)).mono fun k hk => by
        rw [hk.1, verticalPoint_eq_mark hk.2, familyPatch_zero])
      (by rw [hQ, verticalPoint_eq_mark ha.2, familyPatch_zero])
    simpa only [div_eq_inv_mul] using this

/-- **Frames on the sections**: sums over the lifts of the stabilised curves to a chart. -/
theorem exists_isVerticalFrame_of_isTailPoint (hg : 2 < 2 * g + n) {q : C'.carrier}
    (hq : IsTailPoint C' q) (F : CoverDiscs C') (hN : ∃ f P r, F.Normalises f P r) :
    ∃ U c, IsVerticalFrame F hN U c := by
  have hst : ∀ C' : StableNodalCurve g (n + 1), ∃ C i₀, IsStabilisationMap C' C i₀ :=
    exists_isStabilisation hg
  choose S j hj using fun a => hst (F.curveFamily hN a)
  obtain ⟨e₀, he₀, -⟩ := F.exists_iso_curveFamily_zero hN
  obtain ⟨hl, i, hi, hqi⟩ := (hj 0).exists_of_isTailPoint (hq.map he₀)
  have hy₀ : j 0 ((S 0).mark i) = verticalPoint (F.curveFamily hN 0) :=
    hqi.symm.trans (hq.map he₀).verticalPoint_eq.symm
  -- a chart of curves and the weights
  obtain ⟨Z, hZ, hchart⟩ := exists_curveChart_mem_testSet hg (S 0)
  obtain ⟨x, hx, u₀, hu₀, hju₀, hfix⟩ := exists_generic_testPoint F hN hg (hj 0) i hZ
  obtain ⟨c, K, e, h0, he, heu⟩ := hchart u₀ hu₀
  obtain ⟨b, hb, hbs, hne⟩ := exists_liftFrame_ne_zero h0 (hj 0) he heu hfix
  have : ∀ a, Nonempty (S a).carrier := fun a => ⟨(S a).mark i⟩
  set X : ∀ a, (F.curveFamily hN a).carrier := fun a =>
    F.corePoint (F.familyParam a) (F.norm_familyParam_lt a) x
  have hXs : ∀ a, X a ∉ (F.curveFamily hN a).branchSet ∪ range (F.curveFamily hN a).mark :=
    fun a => corePoint_notMem_special F hN a hx
  set y : ∀ a, (S a).carrier := fun a => invFun (j a) (verticalPoint (F.curveFamily hN a))
  set u : ∀ a, (S a).carrier := fun a => invFun (j a) (X a)
  have hyv : ∀ a v, j a v = verticalPoint (F.curveFamily hN a) → y a = v := fun a v h =>
    (congrArg (invFun (j a)) h).symm.trans (leftInverse_invFun (hj a).2.1.injective v)
  have huv : ∀ a v, j a v = X a → u a = v := fun a v h =>
    (congrArg (invFun (j a)) h).symm.trans (leftInverse_invFun (hj a).2.1.injective v)
  set s : (Fin F.paramDim → ℂ) → ℂ := fun a => liftFrame K b i (j a) (y a) (u a)
  set G : Set (Fin F.paramDim → ℂ) := {a | ‖F.paramEquiv a‖ < 1 / 8 ∧
    j a (y a) = verticalPoint (F.curveFamily hN a) ∧
    (y a ∉ (S a).branchSet ∪ range (S a).mark ∨ y a = (S a).mark i) ∧ j a (u a) = X a ∧
    Nonempty (ChartLift K (S a)) ∧ (∀ r : ChartLift K (S a), r.InDisc i (y a)) ∧ s a ≠ 0}
  have hX0 : ∀ {a p h}, IsModelLimit F hN a p h → ∀ᶠ k in atTop, h k (X a) = X (p k) := fun H =>
    H.apply_corePoint.mono fun k hk => hk x hx
  replace hju₀ : j 0 u₀ = X 0 := hju₀
  have hG0 : G ∈ 𝓝 0 := by
    refine eventually_of_isModelLimit (hN := hN) (by simp) fun p h H => ?_
    obtain ⟨N, hcomp⟩ := eventually_atTop.1 (H.isNearLimit.tendsto_mk.eventually
      ((isOpen_sameComponentSet (g := g) (Fin.last n) i.castSucc).mem_nhds
        ((mk_mem_sameComponentSet_iff (isPresented_self _)).2 hi)))
    have hsh : StrictMono fun k => k + N := fun _ _ h => Nat.add_lt_add_right h N
    have hyk : ∀ k, j (p (k + N)) (y (p (k + N))) = verticalPoint (F.curveFamily hN (p (k + N))) ∧
        (y (p (k + N)) ∉ (S (p (k + N))).branchSet ∪ range (S (p (k + N))).mark ∨
          y (p (k + N)) = (S (p (k + N))).mark i) := fun k => by
      obtain ⟨v, hv, hvs⟩ := (hj (p (k + N))).exists_apply_eq_verticalPoint
        ((mk_mem_sameComponentSet_iff (isPresented_self _)).1 (hcomp _ (Nat.le_add_left _ _)))
      rw [hyv _ v hv]
      exact ⟨hv, hvs⟩
    obtain ⟨φ, hφ, ρ, P, Q, HP, hP, hQ⟩ := exists_isDiscLimit hg (H.comp hsh).isNearLimit
    obtain ⟨ψ, hψ, f, hf, hfol, hpt⟩ := exists_follows hg (hj 0) ((H.comp hsh).comp hφ).isNearLimit
      (fun k => hj _) hy₀ (.inr rfl) fun k => (hyk (φ k)).1
    have hτ : StrictMono fun k => φ (ψ k) + N := hsh.comp (hφ.comp hψ)
    have hK : Nonempty (ChartLift K (S 0)) := ChartLift.nonempty_iff.2 ⟨0, c.zero_mem, h0⟩
    have hju : ∀ᶠ k in atTop, j _ (u (p (φ (ψ k) + N))) = X (p (φ (ψ k) + N)) := by
      obtain ⟨V, hV, hev⟩ := hfol.mapsTo u₀ (hju₀ ▸ hXs 0) univ univ_mem
      filter_upwards [hev, hτ.tendsto_atTop.eventually (hX0 H)] with k hk hk'
      obtain ⟨v, -, hv⟩ := hk (mem_of_mem_nhds hV)
      rw [hju₀] at hv
      rw [huv _ v (hv.trans hk')]
      exact hv.trans hk'
    have hlim := tendsto_liftFrame hg (hj 0) (H.comp hτ).isNearLimit (fun k => hj _) hy₀ (.inr rfl)
      (hju₀ ▸ hXs 0) (fun k => (hyk (φ (ψ k))).1) (by
        filter_upwards [hju, hτ.tendsto_atTop.eventually (hX0 H)] with k hk hk'
        rw [hk, hju₀, hk']) hK (fun r => r.inDisc_mark) hb hbs (HP.comp hψ)
      (hψ.tendsto_atTop.eventually hP) hQ
    have hne' := hlim.eventually_ne (mul_ne_zero hne (HP.isDisc_limit.curveDeriv_ne_zero HP.pos))
    have hlifts := eventually_forall_chartLift hf hK (P := fun k r =>
      r.InDisc i (y (p (φ (ψ k) + N)))) fun χ hχ r s G hr =>
        (hr.tendsto_coord (hf.comp hχ) (hpt.comp hχ) s.inDisc_mark).1.exists
    have hn8 := (H.comp hτ).tendsto.eventually ((isOpen_lt F.paramEquiv.continuous.norm
      continuous_const).mem_nhds (show ‖F.paramEquiv 0‖ < 1 / 8 by simp))
    obtain ⟨k, h₁, h₂, h₃, h₄, h₅⟩ := (hn8.and (hju.and (hlifts.and (hne'.and
      (hf.tendsto_mk.eventually (c.isOpen_target.mem_nhds (ChartLift.nonempty_iff.1 hK))))))).exists
    exact ⟨_, h₁, (hyk _).1, (hyk _).2, h₂, ChartLift.nonempty_iff.2 h₅, h₃, left_ne_zero_of_mul h₄⟩
  refine ⟨interior G, fun a => if s a = 0 then 1 else s a, isOpen_interior,
    mem_interior_iff_mem_nhds.2 hG0, fun a => ?_, fun a ha' p h H ρ P Q HP hP hQ => ?_⟩
  · split_ifs with h
    exacts [one_ne_zero, h]
  · obtain ⟨-, hay, hai, hau, haK, had, hs0⟩ := interior_subset ha'
    obtain ⟨N, hN'⟩ := eventually_atTop.1 (H.tendsto.eventually (isOpen_interior.mem_nhds ha'))
    replace hN' := fun k => interior_subset (hN' (k + N) (Nat.le_add_left _ _))
    have hsh : StrictMono fun k => k + N := fun _ _ h => Nat.add_lt_add_right h N
    rw [← tendsto_add_atTop_iff_nat N]
    simp only [if_neg hs0, if_neg (hN' _).2.2.2.2.2.2]
    refine tendsto_liftFrame hg (hj a) (H.comp hsh).isNearLimit (fun k => hj _) hay hai
      (hau ▸ hXs a) (fun k => (hN' k).2.1) ?_ haK had hb hbs (HP.comp hsh)
      (hsh.tendsto_atTop.eventually hP) hQ
    filter_upwards [hsh.tendsto_atTop.eventually (hX0 H)] with k hk
    rw [hau, hk, (hN' k).2.2.2.1]

/-- **Every model family has a continuous vertical frame.** -/
theorem exists_isVerticalFrame (hg : 2 < 2 * g + n) (F : CoverDiscs C')
    (hN : ∃ f P r, F.Normalises f P r) : ∃ U c, IsVerticalFrame F hN U c := by
  by_cases h : ∃ q, IsTailPoint C' q
  · exact exists_isVerticalFrame_of_isTailPoint hg h.choose_spec F hN
  · exact exists_isVerticalFrame_of_forall hg (not_exists.1 h) F hN

end GromovWitten
