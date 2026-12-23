/-
Lemmas only: the thin domain in one band as the value of a lift.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsThin
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision

/-!
# Lifts of the lenses of a wave

In disjoint bands let a family of cuts be the graphs of `τ sin`, let the cuts of a second family
be the cores near the zeros of the sine, and let a set make up for the part of one core that is
missing from them.  The two lenses between this core and its graph less that set are then a
domain of the two families, the value of a lift with coefficient one at this graph and zero at
the others.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_lift_lens`: the lift.
-/

open Set Filter Topology Function FloerAnalysis FloerAnalysis.Isotopy Manifold3
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {S : Type*} [TopologicalSpace S]

/-- A choice by one of two disjoint open sets is continuous on their union. -/
theorem continuousOn_ite_mem_open {V V' : Set S} (hV : IsOpen V) (hV' : IsOpen V')
    (hd : Disjoint V V') {O : Set S} (hO : O ⊆ V ∪ V') (a : ℤ) [DecidablePred (· ∈ V)] :
    ContinuousOn (fun x => if x ∈ V then a else 0) O := fun x hx => by
  refine ((continuousAt_const (y := if x ∈ V then a else 0)).congr ?_).continuousWithinAt
  rcases hO hx with h | h
  · filter_upwards [hV.mem_nhds h] with y hy
    simp [h, hy]
  · filter_upwards [hV'.mem_nhds h] with y hy
    rw [if_neg (disjoint_right.1 hd h), if_neg (disjoint_right.1 hd hy)]

variable [ChartedSpace ℂ S] {ι : Type*} {K : Set S} {G : ι → ℝ × ℝ → S}

/-- A closed strip of a band is closed. -/
theorem isClosed_bandStrip_image [T2Space S] {H : ℝ × ℝ → S} (hH : IsBand H) (r : ℝ) :
    IsClosed (H '' {p : ℝ × ℝ | |p.2| ≤ r}) := by
  have h : H '' {p : ℝ × ℝ | |p.2| ≤ r} = H '' (Icc 0 (2 * π) ×ˢ Icc (-r) r) := by
    refine Subset.antisymm ?_ (image_mono fun p hp => abs_le.2 hp.2)
    rintro _ ⟨⟨t, z⟩, hz, rfl⟩
    obtain ⟨t', ht', e⟩ := (show Periodic (fun u => H (u, z)) (2 * π) from fun u =>
      hH.periodic u z).exists_mem_Ico₀ Real.two_pi_pos t
    exact ⟨(t', z), ⟨Ico_subset_Icc_self ht', abs_le.1 hz⟩, e.symm⟩
  rw [h]
  exact ((isCompact_Icc.prod isCompact_Icc).image hH.contMDiff.continuous).isClosed

variable [Fintype ι] [DecidableEq ι] [T2Space S]

open scoped Classical in
/-- **The lift of the lenses of one band.**  The set `R` is locally constant off the second
family except on the core `k`, whose part outside that family is on it from above and under a
negative part of the graph, and near the zeros it is empty or above the core. -/
theorem exists_lift_lens (hG : IsBandFamily K G) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1 / 2)
    {W C : CutFamily S ι} (hW : ∀ i, W.curve i = range fun t => G i (t, τ * Real.sin t))
    (hC₁ : ∀ i t, G i (t, τ * Real.sin t) ∈ C.union → Real.sin t = 0)
    (hC₂ : ∀ i θ, Real.sin θ = 0 → ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), G i p ∈ C.union ↔ p.2 = 0)
    {b : Set S} (hb : b ⊆ (W.union ∪ C.union)ᶜ) (k : ι) {R : Set S}
    (hbR : ∀ y ∈ b, y ∉ R ∧ y ∉ G k '' {p | p.2 ∈ uIcc 0 (τ * Real.sin p.1)})
    (hR₁ : ∀ x ∉ C.union, (∀ t, G k (t, 0) ≠ x) → ∀ᶠ y in 𝓝 x, y ∈ R ↔ x ∈ R)
    (hR₂ : ∀ t, G k (t, 0) ∉ C.union → Real.sin t < 0 ∧
      ∀ᶠ p in 𝓝 (t, (0 : ℝ)), G k p ∈ R ↔ 0 ≤ p.2)
    (hR₃ : ∀ i θ, Real.sin θ = 0 → ∃ above : Prop,
      ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), p.2 ≠ 0 → (G i p ∈ R ↔ above ∧ 0 < p.2)) :
    ∃ (κ : ι → ℤ) (Λ : C(S, ℝ)), IsPeriodicLift W C b (Pi.single k 1) κ Λ ∧
      ∀ x ∉ W.union ∪ C.union, x ∉ R → x ∉ G k '' {p | p.2 ∈ uIcc 0 (τ * Real.sin p.1)} →
        liftValue W C (Pi.single k 1) κ Λ x = 0 := by
  have hsin : ∀ t, |τ * Real.sin t| ≤ τ := fun t => by
    rw [abs_mul, abs_of_pos hτ]
    exact mul_le_of_le_one_right hτ.le (Real.abs_sin_le_one t)
  -- equal points of a band have equal heights and sines
  have hequiv : ∀ {i j : ι} {p q : ℝ × ℝ}, |p.2| < 1 → |q.2| < 1 → G i p = G j q →
      i = j ∧ p.2 = q.2 ∧ Real.sin p.1 = Real.sin q.1 := fun {i j p q} hp hq e => by
    obtain rfl := hG.eq_of_apply_eq i j p q hp hq e
    obtain ⟨h2, m, hm⟩ := (hG.isBand i).injective p q hp hq e
    refine ⟨rfl, h2, ?_⟩
    rw [show p.1 = q.1 + m * (2 * π) by linarith, Real.sin_add_int_mul_two_pi]
  have hmem : ∀ (P : Set (ℝ × ℝ)), (∀ p ∈ P, |p.2| ≤ τ) →
      (∀ p q : ℝ × ℝ, p.2 = q.2 → Real.sin p.1 = Real.sin q.1 → (p ∈ P ↔ q ∈ P)) →
      ∀ i p, |p.2| < 1 → (G i p ∈ G k '' P ↔ i = k ∧ p ∈ P) := fun P hP hinv i p hp => by
    refine ⟨fun ⟨q, hq, e⟩ => ?_, fun ⟨h, hp⟩ => h ▸ mem_image_of_mem _ hp⟩
    obtain ⟨rfl, h1, h2⟩ := hequiv ((hP q hq).trans_lt (by linarith)) hp e
    exact ⟨rfl, (hinv q p h1 h2).1 hq⟩
  set P₁ : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < τ * Real.sin p.1}
  set P₂ : Set (ℝ × ℝ) := {p | τ * Real.sin p.1 < p.2 ∧ p.2 < 0}
  have hP₁ : ∀ p ∈ P₁, |p.2| ≤ τ := fun p hp =>
    abs_le.2 ⟨by linarith [hp.1], hp.2.le.trans ((le_abs_self _).trans (hsin p.1))⟩
  have hP₂ : ∀ p ∈ P₂, |p.2| ≤ τ := fun p hp =>
    abs_le.2 ⟨by linarith [hp.1, (abs_le.1 (hsin p.1)).1], by linarith [hp.2]⟩
  have hm₁ := hmem P₁ hP₁ fun p q h1 h2 => by simp only [P₁, mem_ofPred_eq, h1, h2]
  have hm₂ := hmem P₂ hP₂ fun p q h1 h2 => by simp only [P₂, mem_ofPred_eq, h1, h2]
  set T : S → ℤ := fun x => (if x ∈ G k '' P₁ then 1 else 0) -
    (if x ∈ G k '' P₂ then 1 else 0) - if x ∈ R then 1 else 0
  have hT : ∀ i p, |p.2| < 1 → T (G i p) = (if i = k ∧ p ∈ P₁ then 1 else 0) -
      (if i = k ∧ p ∈ P₂ then 1 else 0) - if G i p ∈ R then 1 else 0 := fun i p hp => by
    simp only [T, hm₁ i p hp, hm₂ i p hp]
  have hL₁ : P₁ ⊆ {p | p.2 ∈ uIcc 0 (τ * Real.sin p.1)} := fun p hp =>
    mem_uIcc.2 (Or.inl ⟨hp.1.le, hp.2.le⟩)
  have hL₂ : P₂ ⊆ {p | p.2 ∈ uIcc 0 (τ * Real.sin p.1)} := fun p hp =>
    mem_uIcc.2 (Or.inr ⟨hp.1.le, hp.2.le⟩)
  have hT0 : ∀ x ∉ R, x ∉ G k '' {p | p.2 ∈ uIcc 0 (τ * Real.sin p.1)} → T x = 0 :=
    fun x hxR hx => by
      simp only [T, if_neg hxR, if_neg fun h => hx (image_mono hL₁ h),
        if_neg fun h => hx (image_mono hL₂ h), sub_self]
  -- what happens near a point of a band is seen in the coordinates
  have hpush : ∀ i (p₀ : ℝ × ℝ), |p₀.2| < 1 → ∀ {Φ : S → Prop},
      (∀ᶠ p in 𝓝 p₀, Φ (G i p)) → ∀ᶠ y in 𝓝 (G i p₀), Φ y := fun i p₀ hp₀ Φ h => by
    obtain ⟨O, hO, hOo, hpO⟩ := _root_.mem_nhds_iff.1
      (h.and ((isOpen_lt continuous_snd.abs continuous_const).mem_nhds hp₀))
    filter_upwards [((hG.isBand i).isOpen_image hOo fun p hp => (hO hp).2).mem_nhds
      (mem_image_of_mem _ hpO)]
    rintro _ ⟨p, hp, rfl⟩
    exact (hO hp).1
  have hsame : ∀ {u v : ℝ × ℝ → ℝ}, Continuous u → Continuous v → ∀ {p₀}, u p₀ ≠ v p₀ →
      ∀ᶠ p in 𝓝 p₀, (u p < v p ↔ u p₀ < v p₀) ∧ (v p < u p ↔ v p₀ < u p₀) :=
    fun {u v} hu hv {p₀} hne => by
      rcases lt_or_gt_of_ne hne with h | h
      · filter_upwards [(isOpen_lt hu hv).mem_nhds h] with p hp
        exact ⟨iff_of_true hp h, iff_of_false hp.not_gt h.not_gt⟩
      · filter_upwards [(isOpen_lt hv hu).mem_nhds h] with p hp
        exact ⟨iff_of_false hp.not_gt h.not_gt, iff_of_true hp h⟩
  have hh : Continuous fun p : ℝ × ℝ => τ * Real.sin p.1 :=
    continuous_const.mul (Real.continuous_sin.comp continuous_fst)
  have hWmem : ∀ i (p : ℝ × ℝ), |p.2| < 1 → (G i p ∈ W.union ↔ p.2 = τ * Real.sin p.1) := by
    refine fun i p hp => ⟨fun h => ?_, fun h => W.mem_union.2 ⟨i, (hW i).symm ▸
      ⟨p.1, show G i (p.1, τ * Real.sin p.1) = G i p by rw [← h]⟩⟩⟩
    obtain ⟨j, hj⟩ := W.mem_union.1 h
    obtain ⟨t, ht⟩ := (hW j).subset hj
    obtain ⟨rfl, h1, h2⟩ :=
      hequiv (q := p) ((hsin t).trans_lt (by linarith)) hp (p := (t, τ * Real.sin t)) ht
    simpa [h2] using h1.symm
  have hcore : ∀ {x : S} {i p}, x = G i p → |p.2| < 1 → p.2 ≠ 0 → ∀ t, G k (t, 0) ≠ x :=
    fun hx hp hp0 t e =>
      hp0 (hequiv (q := _) (show |((t, (0 : ℝ))).2| < 1 by simp) hp (e.trans hx)).2.1.symm
  -- constant off both families
  have hloc : ∀ x ∉ W.union ∪ C.union, ∀ᶠ y in 𝓝 x, T y = T x := by
    intro x hx
    by_cases hk : x ∈ G k '' {p | |p.2| < 1}
    · obtain ⟨p₀, hp₀, rfl⟩ := hk
      have hne : p₀.2 ≠ τ * Real.sin p₀.1 := fun e =>
        hx (Or.inl ((hWmem k p₀ hp₀).2 e))
      have hlt : ∀ᶠ p in 𝓝 p₀, |p.2| < 1 :=
        (isOpen_lt continuous_snd.abs continuous_const).mem_nhds hp₀
      rcases eq_or_ne p₀.2 0 with h0 | h0
      · have e0 : (p₀.1, (0 : ℝ)) = p₀ := Prod.ext rfl h0.symm
        obtain ⟨hs, hR⟩ := hR₂ p₀.1 fun h => hx (Or.inr (by rwa [e0] at h))
        rw [e0] at hR
        have h1 : ∀ᶠ p in 𝓝 p₀, τ * Real.sin p.1 < p.2 :=
          (isOpen_lt hh continuous_snd).mem_nhds (by
            show τ * Real.sin p₀.1 < p₀.2
            rw [h0]; exact mul_neg_of_pos_of_neg hτ hs)
        have h2 : ∀ᶠ p in 𝓝 p₀, Real.sin p.1 < 0 :=
          (isOpen_lt (Real.continuous_sin.comp continuous_fst) continuous_const).mem_nhds hs
        have key : ∀ᶠ p in 𝓝 p₀, T (G k p) = -1 := by
          filter_upwards [hlt, hR, h1, h2] with p hp hpR h1 h2
          have hn : p ∉ P₁ := fun h => by
            linarith [h.1, h.2, mul_neg_of_pos_of_neg hτ h2]
          rw [hT k p hp]
          rcases lt_or_ge p.2 0 with hz | hz
          · simp [hn, show p ∈ P₂ from ⟨h1, hz⟩, hpR, hz.not_ge]
          · simp [hn, show p ∉ P₂ from fun h => h.2.not_ge hz, hpR, hz]
        exact hpush k p₀ hp₀ (key.mono fun p hp => hp.trans key.self_of_nhds.symm)
      · have hR := hR₁ _ (fun h => hx (Or.inr h)) (hcore rfl hp₀ h0)
        refine hpush k p₀ hp₀ ?_
        filter_upwards [hlt, ((hG.isBand k).contMDiff.continuous.tendsto p₀).eventually hR,
          hsame continuous_snd continuous_const h0, hsame continuous_snd hh hne] with p hp hpR a b
        rw [hT k p hp, hT k p₀ hp₀]
        simp only [P₁, P₂, mem_ofPred_eq, hpR, a.1, a.2, b.1, b.2]
    · have hout : x ∉ G k '' {p | |p.2| ≤ τ} := fun ⟨p, hp, e⟩ =>
        hk ⟨p, (show |p.2| ≤ τ from hp).trans_lt (by linarith), e⟩
      have hR := hR₁ x (fun h => hx (Or.inr h)) fun t e => hk ⟨(t, 0), by simp, e⟩
      filter_upwards [hR, (isClosed_bandStrip_image (hG.isBand k) τ).isOpen_compl.mem_nhds hout]
        with y hyR hy
      simp only [T, hyR, if_neg fun h => hy (image_mono hP₁ h),
        if_neg fun h => hy (image_mono hP₂ h), if_neg fun h => hout (image_mono hP₁ h),
        if_neg fun h => hout (image_mono hP₂ h)]
  have hcont : ContinuousOn T (W.union ∪ C.union)ᶜ := fun x hx =>
    ((continuousAt_const (y := T x)).congr
      ((hloc x hx).mono fun y hy => hy.symm)).continuousWithinAt
  -- the crossings
  have hsplit : IsSplit W.union C.union T := by
    intro x
    by_cases hxW : x ∈ W.union
    swap
    · exact ⟨W.unionᶜ, W.isClosed_union.isOpen_compl, hxW, 0, T, continuousOn_const,
        hcont.mono fun y hy h => h.elim hy.1 hy.2, fun y _ => (zero_add (T y)).symm⟩
    by_cases hxC : x ∈ C.union
    swap
    · exact ⟨C.unionᶜ, C.isClosed_union.isOpen_compl, hxC, T, 0,
        hcont.mono fun y hy h => h.elim hy.2 hy.1, continuousOn_const,
        fun y _ => (add_zero (T y)).symm⟩
    obtain ⟨i, hi⟩ := W.mem_union.1 hxW
    obtain ⟨θ, rfl⟩ := (hW i).subset hi
    have hθ := hC₁ i θ hxC
    obtain ⟨above, hR⟩ := hR₃ i θ hθ
    obtain ⟨O, hO, hOo, hθO⟩ := _root_.mem_nhds_iff.1 (((hC₂ i θ hθ).and hR).and
      ((isOpen_lt continuous_snd.abs continuous_const).mem_nhds
        (show |((θ, (0 : ℝ))).2| < 1 by simp)))
    have hO1 : ∀ p ∈ O, |p.2| < 1 := fun p hp => (hO hp).2
    have hopen : ∀ {u v : ℝ × ℝ → ℝ}, Continuous u → Continuous v →
        IsOpen (G i '' {p ∈ O | u p < v p}) := fun hu hv =>
      (hG.isBand i).isOpen_image (hOo.inter (isOpen_lt hu hv)) fun p hp => hO1 p hp.1
    set A₁ := G i '' {p ∈ O | τ * Real.sin p.1 < p.2}
    set B₁ := G i '' {p ∈ O | (0 : ℝ) < p.2}
    have hA₁ : ∀ p ∈ O, (G i p ∈ A₁ ↔ τ * Real.sin p.1 < p.2) := fun p hp => by
      refine ⟨fun ⟨q, ⟨hq, hlt⟩, e⟩ => ?_, fun h => ⟨p, ⟨hp, h⟩, rfl⟩⟩
      obtain ⟨-, h1, h2⟩ := hequiv (hO1 q hq) (hO1 p hp) e
      rwa [← h1, ← h2]
    have hB₁ : ∀ p ∈ O, (G i p ∈ B₁ ↔ 0 < p.2) := fun p hp => by
      refine ⟨fun ⟨q, ⟨hq, hlt⟩, e⟩ => ?_, fun h => ⟨p, ⟨hp, h⟩, rfl⟩⟩
      rwa [← (hequiv (hO1 q hq) (hO1 p hp) e).2.1]
    refine ⟨G i '' O, (hG.isBand i).isOpen_image hOo hO1,
      ⟨(θ, 0), hθO, show G i (θ, 0) = G i (θ, τ * Real.sin θ) by rw [hθ, mul_zero]⟩,
      fun y => if y ∈ A₁ then if i = k then -1 else 0 else 0,
      fun y => if y ∈ B₁ then (if i = k then 1 else 0) - (if above then 1 else 0) else 0,
      ?_, ?_, ?_⟩
    · refine continuousOn_ite_mem_open (hopen hh continuous_snd) (hopen continuous_snd hh) ?_ ?_ _
      · rw [disjoint_left]
        rintro _ h ⟨p, ⟨hp, hlt⟩, rfl⟩
        exact hlt.not_gt ((hA₁ p hp).1 h)
      · rintro _ ⟨⟨p, hp, rfl⟩, hy⟩
        rcases lt_or_gt_of_ne fun e => hy ((hWmem i p (hO1 p hp)).2 e) with h | h
        exacts [Or.inr ⟨p, ⟨hp, h⟩, rfl⟩, Or.inl ⟨p, ⟨hp, h⟩, rfl⟩]
    · refine continuousOn_ite_mem_open (hopen continuous_const continuous_snd)
        (hopen (v := fun _ => (0 : ℝ)) continuous_snd continuous_const) ?_ ?_ _
      · rw [disjoint_left]
        rintro _ h ⟨p, ⟨hp, hlt⟩, rfl⟩
        exact hlt.not_gt ((hB₁ p hp).1 h)
      · rintro _ ⟨⟨p, hp, rfl⟩, hy⟩
        rcases lt_or_gt_of_ne fun e => hy ((hO hp).1.1.2 e) with h | h
        exacts [Or.inr ⟨p, ⟨hp, h⟩, rfl⟩, Or.inl ⟨p, ⟨hp, h⟩, rfl⟩]
    · rintro _ ⟨⟨p, hp, rfl⟩, hy⟩
      have h0 : p.2 ≠ 0 := fun e => hy (Or.inr ((hO hp).1.1.2 e))
      have hne : p.2 ≠ τ * Real.sin p.1 := fun e => hy (Or.inl ((hWmem i p (hO1 p hp)).2 e))
      simp only [hT i p (hO1 p hp), hA₁ p hp, hB₁ p hp, (hO hp).1.2 h0, P₁, P₂, mem_ofPred_eq]
      by_cases hik : i = k <;> by_cases ha : above <;> rcases lt_or_gt_of_ne h0 with hz | hz <;>
        rcases lt_or_gt_of_ne hne with hv | hv <;> simp [hik, ha, hz, hv, hz.not_gt, hv.not_gt]
  -- the cuts are dense in themselves
  have hne0 : ∀ θ : ℝ, Real.sin θ = 0 → ∀ᶠ t in 𝓝[≠] θ, Real.sin t ≠ 0 := fun θ hθ =>
    (Real.hasDerivAt_sin θ).eventually_ne fun hc => by
      simpa [hθ, hc] using Real.sin_sq_add_cos_sq θ
  have hWd : ∀ i, W.curve i ⊆ closure (W.curve i \ C.union) := by
    intro i
    rw [hW i]
    rintro _ ⟨θ, rfl⟩
    by_cases hc : G i (θ, τ * Real.sin θ) ∈ C.union
    · refine mem_closure_of_tendsto
        (((hG.isBand i).contMDiff.continuous.comp (continuous_id.prodMk
          (continuous_const.mul Real.continuous_sin))).tendsto θ |>.mono_left
          (nhdsWithin_le_nhds (s := {θ}ᶜ)))
        ((hne0 θ (hC₁ i θ hc)).mono fun t ht => ⟨⟨t, rfl⟩, fun h => ht (hC₁ i t h)⟩)
    · exact subset_closure ⟨⟨θ, rfl⟩, hc⟩
  have hCd : ∀ j, C.curve j ⊆ closure (C.curve j \ W.union) := by
    intro j x hx
    by_cases hxW : x ∈ W.union
    · obtain ⟨i, hi⟩ := W.mem_union.1 hxW
      obtain ⟨θ, rfl⟩ := (hW i).subset hi
      have hθ := hC₁ i θ (C.mem_union.2 ⟨j, hx⟩)
      have hlim : Tendsto (fun t => G i (t, 0)) (𝓝[≠] θ) (𝓝 (G i (θ, τ * Real.sin θ))) := by
        rw [hθ, mul_zero]
        exact (((hG.isBand i).contMDiff.continuous.comp
          (continuous_id.prodMk continuous_const)).tendsto θ).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto hlim ?_
      filter_upwards [hne0 θ hθ, hlim.eventually (C.others_compl_mem_nhds hx),
        (((continuous_id.prodMk continuous_const).tendsto θ).mono_left
          nhdsWithin_le_nhds).eventually (hC₂ i θ hθ)] with t ht hothers hCt
      refine ⟨?_, fun h => ht ?_⟩
      · obtain ⟨j', hj'⟩ := C.mem_union.1 (hCt.2 rfl)
        by_contra hne
        exact hothers (mem_iUnion₂.2 ⟨j', fun e => hne (e ▸ hj'), hj'⟩)
      · simpa [hτ.ne', eq_comm] using (hWmem i (t, 0) (by simp)).1 h
    · exact subset_closure ⟨hx, hxW⟩
  -- the jumps
  have hq : ∀ i, G i (π / 2, τ) ∈ W.curve i ∧ G i (π / 2, τ) ∉ C.union := fun i => by
    have e : τ * Real.sin (π / 2) = τ := by rw [Real.sin_pi_div_two, mul_one]
    refine ⟨(hW i).symm ▸ ⟨π / 2, by simp only [e]⟩, fun h => ?_⟩
    have := hC₁ i (π / 2) (by rwa [e])
    simp at this
  have hτabs : |τ| < 1 := by rw [abs_of_pos hτ]; linarith
  have hRq : ∀ i, ∀ᶠ p in 𝓝 (π / 2, τ), G i p ∈ R ↔ G i (π / 2, τ) ∈ R := fun i =>
    ((hG.isBand i).contMDiff.continuous.tendsto _).eventually
      (hR₁ _ (hq i).2 (hcore rfl hτabs hτ.ne'))
  have hnear : ∀ᶠ p in 𝓝 ((π / 2 : ℝ), τ), |p.2| < 1 ∧ 0 < p.2 :=
    inter_mem ((isOpen_lt (f := fun p : ℝ × ℝ => |p.2|) continuous_snd.abs
      continuous_const).mem_nhds hτabs)
      ((isOpen_lt continuous_const (g := fun p : ℝ × ℝ => p.2) continuous_snd).mem_nhds hτ)
  set z : ℝ → ℝ × ℝ := fun u => ((π / 2 : ℝ), u)
  have hz : Continuous z := continuous_const.prodMk continuous_id
  have hside : ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝 τ → (∀ᶠ u in l, u ≠ τ) → ∀ a : ℤ,
      (∀ᶠ u in l, |u| < 1 → (G k (z u) ∈ R ↔ G k (π / 2, τ) ∈ R) → 0 < u →
        T (G k (z u)) = a) → G k (π / 2, τ) ∈ closure {x | x ∉ W.union ∧ T x = a} := by
    intro l _ hl hne a ha
    refine mem_closure_of_tendsto
      ((((hG.isBand k).contMDiff.continuous.comp hz).tendsto τ).mono_left hl) ?_
    filter_upwards [hne, ha, ((hz.tendsto τ).mono_left hl).eventually ((hRq k).and hnear)]
      with u hu ha ⟨hpR, hp, hp0⟩
    exact ⟨fun h => hu (by simpa [z] using (hWmem k (z u) hp).1 h), ha hp hpR hp0⟩
  obtain ⟨κ, Λ, hΛ, hΛ0⟩ := exists_lift_single hWd hCd hsplit hb
    (fun y hy => hT0 y (hbR y hy).1 (hbR y hy).2) (k := k)
    (fun i hik => ⟨_, (hq i).1, (hq i).2, -(if G i (π / 2, τ) ∈ R then 1 else 0),
      hpush i _ hτabs (by
        filter_upwards [hRq i, hnear] with p hpR hp _
        rw [hT i p hp.1]
        simp [hik, hpR])⟩)
    ⟨_, (hq k).1, (hq k).2, -(if G k (π / 2, τ) ∈ R then 1 else 0), hpush k _ hτabs (by
      filter_upwards [hRq k, hnear] with p hpR hp _
      rw [hT k p hp.1]
      simp only [P₁, P₂, mem_ofPred_eq, hpR, true_and, hp.2.not_gt, and_false, if_false, sub_zero]
      split_ifs <;> simp),
      hside (𝓝[>] τ) nhdsWithin_le_nhds
        (eventually_mem_nhdsWithin.mono fun u hu => ne_of_gt hu) _ (by
        filter_upwards [self_mem_nhdsWithin] with u hu h1 hR h0
        rw [hT k _ h1]
        simp [P₁, P₂, hR, z, (show τ < u from hu).not_gt, h0.not_gt]),
      hside (𝓝[<] τ) nhdsWithin_le_nhds
        (eventually_mem_nhdsWithin.mono fun u hu => ne_of_lt hu) _ (by
        filter_upwards [self_mem_nhdsWithin] with u hu h1 hR h0
        rw [hT k _ h1]
        simp [P₁, P₂, hR, z, show u < τ from hu, h0, h0.not_gt]
        ring)⟩
  exact ⟨κ, Λ, hΛ, fun x hx hxR hxk => hΛ0 x hx (hT0 x hxR hxk)⟩

end FloerTheory.BorderedUniqueness.Lower

end
