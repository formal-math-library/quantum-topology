/-
A family of surfaces crossing levels transversally is made vertical near them by diffeomorphisms
keeping all heights.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.HorizontalIsotopy
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a family near levels

The horizontal field which follows the surfaces as the height changes is integrated with the
height as time. Moving each slice near a level along it towards the level gives height preserving
diffeomorphisms, depending smoothly on the parameter and the amount, which make the surfaces
vertical there.

## Main result

* `HandleCalculus.Gamma4.exists_straightening`
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace HandleCalculus.Gamma4

/-- A smooth height change which, within `r / 4` of each level, moves to the level, and elsewhere
stays within `r / 2` of a level or vanishes. -/
theorem exists_levelShift (A : Finset ℝ) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r < |a - b|) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ a ∈ A, ∀ z, |z - a| ≤ r / 4 → σ z = a - z) ∧
      ∀ z, σ z = 0 ∨ ∃ a ∈ A, |z - a| ≤ r / 2 ∧ ∀ s ∈ Icc (0 : ℝ) 1, |z + s * σ z - a| ≤ |z - a| :=
          by
  let χ : ℝ → ℝ → ℝ := fun a z =>
    Real.smoothTransition ((r ^ 2 / 4 - (z - a) ^ 2) / (r ^ 2 / 4 - r ^ 2 / 16))
  refine ⟨fun z => ∑ a ∈ A, (a - z) * χ a z, ?_, fun a ha z hz => ?_, fun z => ?_⟩
  · exact ContDiff.sum fun a _ => (contDiff_const.sub contDiff_id).mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _))
  · simp only
    rw [Finset.sum_eq_single_of_mem a ha fun b hb hba => ?_]
    · have h1 : χ a z = 1 := Real.smoothTransition.one_of_one_le <| by
        rw [le_div_iff₀ (by nlinarith), one_mul]
        nlinarith [sq_abs (z - a), abs_nonneg (z - a)]
      rw [h1, mul_one]
    · have h0 : χ b z = 0 := Real.smoothTransition.zero_of_nonpos <| by
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by nlinarith)
        have h2 := hsep b hb a ha hba
        have h3 : |b - a| ≤ |z - b| + |z - a| := by
          have := abs_sub_le b z a
          rwa [abs_sub_comm b z] at this
        nlinarith [sq_abs (z - b), abs_nonneg (z - b)]
      rw [h0, mul_zero]
  · by_cases h : ∃ a ∈ A, |z - a| < r / 2
    · obtain ⟨a, ha, hza⟩ := h
      refine .inr ⟨a, ha, hza.le, fun s hs => ?_⟩
      simp only
      rw [Finset.sum_eq_single_of_mem a ha fun b hb hba => ?_]
      · have h1 := Real.smoothTransition.nonneg
          ((r ^ 2 / 4 - (z - a) ^ 2) / (r ^ 2 / 4 - r ^ 2 / 16))
        have h2 := Real.smoothTransition.le_one
          ((r ^ 2 / 4 - (z - a) ^ 2) / (r ^ 2 / 4 - r ^ 2 / 16))
        have hp : s * χ a z ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg hs.1 h1, mul_le_one₀ hs.2 h1 h2⟩
        rw [show z + s * ((a - z) * χ a z) - a = (1 - s * χ a z) * (z - a) by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.2 hp.2)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hp.1])
      · have h0 : χ b z = 0 := Real.smoothTransition.zero_of_nonpos <| by
          refine div_nonpos_of_nonpos_of_nonneg ?_ (by nlinarith)
          have h2 := hsep b hb a ha hba
          have h3 : |b - a| ≤ |z - b| + |z - a| := by
            have := abs_sub_le b z a
            rwa [abs_sub_comm b z] at this
          nlinarith [sq_abs (z - b), abs_nonneg (z - b)]
        rw [h0, mul_zero]
    · push Not at h
      refine .inl (Finset.sum_eq_zero fun a ha => ?_)
      have h0 : χ a z = 0 := Real.smoothTransition.zero_of_nonpos <| by
        refine div_nonpos_of_nonpos_of_nonneg ?_ (by nlinarith)
        nlinarith [sq_abs (z - a), abs_nonneg (z - a), h a ha]
      rw [h0, mul_zero]

/-- **Straightening near levels.** Height preserving maps `L t s`, smooth in everything and with
smooth inverses `Li t s`, carry the zero set of `Ψ (t, ·)` and the negative side, for `t` in the
unit interval, to those of `Ψ (t, (x, z + s σ z))`, where `σ` moves all heights near the levels
onto them. -/
theorem exists_straightening {Ψ : ℝ × (ℂ × ℝ) → ℝ} (hΨ : ContDiff ℝ ∞ Ψ) (A : Finset ℝ)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, Ψ (t, p) = 0 → p ∈ K)
    (hlev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ, Ψ (t, p) = 0 → p.2 ∈ A →
      ∃ a : ℂ, fderiv ℝ Ψ (t, p) (0, (a, 0)) ≠ 0) :
    ∃ (r : ℝ) (σ : ℝ → ℝ) (L Li : ℝ → ℝ → ℂ × ℝ → ℂ × ℝ), 0 < r ∧
      (∀ a ∈ A, ∀ z, |z - a| ≤ r → σ z = a - z) ∧
      (∀ z, σ z = 0 ∨ ∃ a ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, |z + s * σ z - a| ≤ |z - a|) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℂ × ℝ) => L q.1 q.2.1 q.2.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℝ × (ℂ × ℝ) => Li q.1 q.2.1 q.2.2) ∧
      (∀ t s p, Li t s (L t s p) = p) ∧ (∀ t s p, L t s (Li t s p) = p) ∧
      (∀ t p, L t 0 p = p) ∧ (∀ t s p, (L t s p).2 = p.2) ∧
      (∃ C, IsCompact C ∧ ∀ t s, ∀ p ∉ C, L t s p = p) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℂ × ℝ,
        (Ψ (t, p) = 0 ↔ Ψ (t, ((L t s p).1, p.2 + s * σ p.2)) = 0) ∧
          (Ψ (t, p) < 0 ↔ Ψ (t, ((L t s p).1, p.2 + s * σ p.2)) < 0) := by
  set d := fderiv ℝ Ψ
  have hd : ContDiff ℝ ∞ d := hΨ.fderiv_right (by simp)
  have hd1 : ∀ v, ContDiff ℝ ∞ fun q => d q v := fun v => hd.clm_apply contDiff_const
  -- a point `(z, (t, x))` of height, parameter and plane
  let ι : ℝ × (ℝ × ℂ) → ℝ × (ℂ × ℝ) := fun q => (q.2.1, (q.2.2, q.1))
  have hι : ContDiff ℝ ∞ ι :=
    (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).prodMk contDiff_fst)
  let P : ℝ × (ℝ × ℂ) → ℝ := fun q => horizPartial Ψ (ι q)
  let P' : ℝ × (ℝ × ℂ) → ℝ := fun q => horizPartial' Ψ (ι q)
  let Pz : ℝ × (ℝ × ℂ) → ℝ := fun q => d (ι q) (0, (0, 1))
  let R : ℝ × (ℝ × ℂ) → ℝ := fun q => horizSq Ψ (ι q)
  have hP : ContDiff ℝ ∞ P := (hd1 _).comp hι
  have hP' : ContDiff ℝ ∞ P' := (hd1 _).comp hι
  have hR : ContDiff ℝ ∞ R := (hP.pow 2).add (hP'.pow 2)
  set Z : Set (ℝ × (ℝ × ℂ)) :=
    ((A : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (Prod.fst '' K))) ∩ {q | Ψ (ι q) = 0}
  have hZ : IsCompact Z := (A.finite_toSet.isCompact.prod
    (isCompact_Icc.prod (hK.image continuous_fst))).inter_right
      (isClosed_eq (hΨ.continuous.comp hι.continuous) continuous_const)
  set W₁ : Set (ℝ × (ℝ × ℂ)) := {q | R q ≠ 0}
  have hW₁ : IsOpen W₁ := isOpen_ne_fun hR.continuous continuous_const
  have hZW : Z ⊆ W₁ := by
    rintro ⟨z, t, x⟩ ⟨⟨hz, ht, -⟩, h0⟩ hR0
    obtain ⟨a, ha⟩ := hlev t ht (x, z) h0 hz
    have h1 : d (t, (x, z)) (0, (1, 0)) = 0 ∧ d (t, (x, z)) (0, (Complex.I, 0)) = 0 := by
      have h2 : horizPartial Ψ (t, (x, z)) ^ 2 + horizPartial' Ψ (t, (x, z)) ^ 2 = 0 := hR0
      constructor
      · change horizPartial Ψ (t, (x, z)) = 0
        nlinarith [sq_nonneg (horizPartial Ψ (t, (x, z))), sq_nonneg (horizPartial' Ψ (t, (x, z)))]
      · change horizPartial' Ψ (t, (x, z)) = 0
        nlinarith [sq_nonneg (horizPartial Ψ (t, (x, z))), sq_nonneg (horizPartial' Ψ (t, (x, z)))]
    refine ha ?_
    rw [show ((0 : ℝ), ((a, 0) : ℂ × ℝ)) = a.re • ((0 : ℝ), ((1 : ℂ), (0 : ℝ))) +
      a.im • ((0 : ℝ), (Complex.I, (0 : ℝ))) by simp, map_add, map_smul, map_smul, h1.1, h1.2]
    simp
  obtain ⟨η, hη, -, hη1, C, hC, hCW, hη0⟩ := Manifold.exists_contDiff_eq_one_near hZ hW₁ hZW
  obtain ⟨N, hN, hZN, hNη⟩ := eventually_nhdsSet_iff_exists.1 hη1
  -- the levels are separated and near them the zeros lie where the cut-off is one
  obtain ⟨r₁, hr₁, hsep⟩ : ∃ r > 0, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r < |a - b| := by
    have h0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ∀ b ∈ A, a ≠ b → r < |a - b| :=
      A.eventually_all.2 fun a _ => A.eventually_all.2 fun b _ => by
        by_cases hab : a = b
        · exact .of_forall fun _ h => absurd hab h
        · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds
            (abs_pos.2 (sub_ne_zero.2 hab)))] with r hr _ using hr
    obtain ⟨r, hr, hr0⟩ := (h0.and self_mem_nhdsWithin).exists
    exact ⟨r, hr0, hr⟩
  obtain ⟨r₂, hr₂, hnear⟩ : ∃ r > 0, ∀ a ∈ A, ∀ z, |z - a| ≤ r → ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ,
      Ψ (t, (x, z)) = 0 → (z, (t, x)) ∈ N := by
    have hev : ∀ a ∈ A, ∀ᶠ z in 𝓝 a, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (Prod.fst '' K),
        Ψ (q.1, (q.2, z)) = 0 → (z, q) ∈ N := fun a ha => by
      refine (isCompact_Icc.prod (hK.image continuous_fst)).eventually_forall_of_forall_eventually
        fun q hq => ?_
      by_cases h0 : Ψ (q.1, (q.2, a)) = 0
      · exact Filter.Eventually.mono (p := fun v => v ∈ N)
          (hN.mem_nhds (hZN ⟨⟨ha, hq.1, hq.2⟩, h0⟩)) fun _ h _ => h
      · have hc : ∀ᶠ v in 𝓝 (a, q), Ψ (ι v) ≠ 0 :=
          (hΨ.continuous.comp hι.continuous).continuousAt.eventually_ne h0
        exact hc.mono fun _ h h' => absurd h' h
    obtain ⟨r, hr, hr'⟩ : ∃ r > 0, ∀ a ∈ A, ∀ z, dist z a < r →
        ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (Prod.fst '' K), Ψ (q.1, (q.2, z)) = 0 → (z, q) ∈ N := by
      have h0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ∀ z, dist z a < r →
          ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (Prod.fst '' K), Ψ (q.1, (q.2, z)) = 0 → (z, q) ∈ N :=
        A.eventually_all.2 fun a ha => by
          obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.1 (hev a ha)
          filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds he)] with r hr z hz
          exact he' (hz.trans_le hr)
      obtain ⟨r, hr, hr0⟩ := (h0.and self_mem_nhdsWithin).exists
      exact ⟨r, hr0, hr⟩
    refine ⟨r / 2, half_pos hr, fun a ha z hz t ht x h0 => ?_⟩
    exact hr' a ha z (by rw [Real.dist_eq]; linarith) (t, x) ⟨ht, _, hout t ht _ h0, rfl⟩ h0
  obtain ⟨σ, hσ, hσa, hσr⟩ := exists_levelShift A (lt_min hr₁ hr₂) fun a ha b hb hab =>
    (min_le_left _ _).trans_lt (hsep a ha b hb hab)
  -- the field
  let κ : ℝ × (ℝ × ℂ) → ℝ := fun q => -(η q * Pz q / R q)
  let w : ℝ × (ℝ × ℂ) → ℝ × ℂ := fun q => (0, (κ q * P q) • (1 : ℂ) + (κ q * P' q) • Complex.I)
  have hκ : ContDiff ℝ ∞ κ := by
    refine (contDiff_iff_contDiffAt.2 fun q => ?_).neg
    by_cases hq : R q = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hCW h hq] with r hr
      simp [hη0 r hr]
    · exact ((hη.mul ((hd1 _).comp hι)).contDiffAt).div hR.contDiffAt hq
  have hw : ContDiff ℝ ∞ w :=
    contDiff_const.prodMk (((hκ.mul hP).smul contDiff_const).add ((hκ.mul hP').smul contDiff_const))
  have hwc : HasCompactSupport w := HasCompactSupport.intro hC fun q hq => by
    simp [w, κ, hη0 q hq]
  obtain ⟨θ, θi, hθ, hθi, hl, hr, -, -, hlin, hfix, hsign⟩ := exists_isotopy_keeping_sign hw hwc
  have hθ1 : ∀ u q, (θ u q).1 = q.1 := fun u q =>
    hlin (ContinuousLinearMap.fst ℝ ℝ ℂ) (fun q => by simp [w]) u q
  have hθi1 : ∀ u q, (θi u q).1 = q.1 := fun u q => by rw [← hθ1 u (θi u q), hr]
  let move : ℝ → ℝ → ℝ → ℂ → ℂ := fun t z z' x => (θ z' (θi z (t, x))).2
  have hmove : ∀ t z z' x, θ z' (θi z (t, x)) = (t, move t z z' x) := fun t z z' x =>
    Prod.ext (by rw [hθ1, hθi1]) rfl
  have hmm : ∀ t z z' x, move t z' z (move t z z' x) = x := fun t z z' x => by
    show (θ z (θi z' (t, move t z z' x))).2 = x
    rw [← hmove, hl, hr]
  let L : ℝ → ℝ → ℂ × ℝ → ℂ × ℝ := fun t s p => (move t p.2 (p.2 + s * σ p.2) p.1, p.2)
  let Li : ℝ → ℝ → ℂ × ℝ → ℂ × ℝ := fun t s p => (move t (p.2 + s * σ p.2) p.2 p.1, p.2)
  have hmv : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ × ℂ => move q.1 q.2.1 q.2.2.1 q.2.2.2 :=
    contDiff_snd.comp (hθ.comp ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
      (hθi.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.prodMk
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))))
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ × (ℂ × ℝ) => q.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hz' : ContDiff ℝ ∞ fun q : ℝ × ℝ × (ℂ × ℝ) => q.2.2.2 + q.2.1 * σ q.2.2.2 :=
    hz.add ((contDiff_fst.comp contDiff_snd).mul (hσ.comp hz))
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ × (ℂ × ℝ) => q.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  obtain ⟨M, hM, hMσ⟩ : ∃ M, IsCompact M ∧ ∀ z ∉ M, σ z = 0 := by
    refine ⟨⋃ a ∈ A, Metric.closedBall a (min r₁ r₂ / 2), A.finite_toSet.isCompact_biUnion
      fun a _ => isCompact_closedBall _ _, fun z hz => (hσr z).resolve_right ?_⟩
    rintro ⟨a, ha, hza, -⟩
    exact hz (mem_iUnion₂.2 ⟨a, ha, hza⟩)
  have hr0 : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  refine ⟨min r₁ r₂ / 4, σ, L, Li, by positivity, hσa, fun z => (hσr z).imp_right
    fun ⟨a, ha, _, h⟩ => ⟨a, ha, h⟩, (hmv.comp (contDiff_fst.prodMk (hz.prodMk
      (hz'.prodMk hx)))).prodMk hz, (hmv.comp (contDiff_fst.prodMk (hz'.prodMk
      (hz.prodMk hx)))).prodMk hz, fun t s p => Prod.ext (hmm _ _ _ _) rfl,
    fun t s p => Prod.ext (hmm _ _ _ _) rfl, fun t p => ?_, fun t s p => rfl,
    ⟨(Prod.snd '' (Prod.snd '' C)) ×ˢ M, ((hC.image continuous_snd).image continuous_snd).prod hM,
      fun t s p hp => ?_⟩, fun t ht s hs p => ?_⟩
  · refine Prod.ext ?_ rfl
    show move t p.2 (p.2 + 0 * σ p.2) p.1 = p.1
    simp only [zero_mul, add_zero, move, hr]
  · refine Prod.ext ?_ rfl
    show move t p.2 (p.2 + s * σ p.2) p.1 = p.1
    by_cases hzM : p.2 ∈ M
    · have hfx : ∀ u, θ u (t, p.1) = (t, p.1) := fun u => hfix _ (fun v => by
        simp [w, κ, hη0 (v, (t, p.1)) fun h => hp ⟨⟨_, ⟨_, h, rfl⟩, rfl⟩, hzM⟩]) u
      have hfxi : ∀ u, θi u (t, p.1) = (t, p.1) := fun u => by
        conv_lhs => rw [← hfx u, hl]
      simp only [move, hfxi, hfx]
    · simp only [hMσ _ hzM, mul_zero, add_zero, move, hr]
  · rcases hσr p.2 with h0 | ⟨a, ha, hza, hmv'⟩
    · have e : (L t s p).1 = p.1 := by
        simp only [L, move, h0, mul_zero, add_zero, hr]
      rw [e, h0, mul_zero, add_zero]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have hI : ∀ u, |u - a| ≤ |p.2 - a| → u ∈ Icc (a - r₂) (a + r₂) := fun u hu => by
        have := abs_le.1 ((hu.trans hza).trans ((half_le_self hr0.le).trans (min_le_right _ _)))
        constructor <;> linarith [this.1, this.2]
      have hΞ : Differentiable ℝ fun q => Ψ (ι q) := (hΨ.comp hι).differentiable (by simp)
      have hzero : ∀ u ∈ Icc (a - r₂) (a + r₂), ∀ q : ℝ × ℂ, q.1 = t → Ψ (ι (u, q)) = 0 →
          ∀ᶠ v in 𝓝 (u, q), fderiv ℝ (fun v => Ψ (ι v)) v (1, w v) = 0 := by
        intro u hu q hq h0
        have hqN : (u, q) ∈ N := by
          have h := hnear a ha u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩) q.1
            (hq ▸ ht) q.2 h0
          exact h
        filter_upwards [hN.mem_nhds hqN, hW₁.mem_nhds (hCW (by
          by_contra hC'
          simpa [hη0 _ hC'] using hNη _ hqN))] with v hv hv1
        have hι' : HasFDerivAt ι ((((ContinuousLinearMap.fst ℝ ℝ ℂ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ)))).prod (((ContinuousLinearMap.snd ℝ ℝ ℂ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))).prod (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)))) v :=
          (hasFDerivAt_fst.comp v hasFDerivAt_snd).prodMk
            ((hasFDerivAt_snd.comp v hasFDerivAt_snd).prodMk hasFDerivAt_fst)
        rw [show fderiv ℝ (fun v => Ψ (ι v)) v = _ from
          ((hΨ.differentiable (by simp) (ι v)).hasFDerivAt.comp v hι').fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', w]
        rw [show ((0 : ℝ), ((κ v * P v) • (1 : ℂ) + (κ v * P' v) • Complex.I, (1 : ℝ))) =
          (κ v * P v) • ((0 : ℝ), ((1 : ℂ), (0 : ℝ))) +
            (κ v * P' v) • ((0 : ℝ), (Complex.I, (0 : ℝ))) + ((0 : ℝ), ((0 : ℂ), (1 : ℝ))) by simp,
          map_add, map_add, map_smul, map_smul]
        show κ v * P v * P v + κ v * P' v * P' v + Pz v = 0
        have hη : η v = 1 := hNη v hv
        have hRv : P v ^ 2 + P' v ^ 2 ≠ 0 := hv1
        simp only [κ, hη, one_mul, show R v = P v ^ 2 + P' v ^ 2 from rfl]
        field_simp
        ring
      have h := hsign (fun q => Ψ (ι q)) hΞ {q | q.1 = t} (fun u q hq => (hθ1 u q).trans hq)
        (a - r₂) (a + r₂) hzero p.2 (hI _ le_rfl) (p.2 + s * σ p.2) (hI _ (hmv' s hs))
        (θi p.2 (t, p.1)) (hθi1 _ _)
      rw [hmove, hmove] at h
      simpa [ι, L, move, hr] using h

end HandleCalculus.Gamma4

end
