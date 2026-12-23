/-
A field which pushes the level of a slab surface off itself.
-/
import Canon.Lemmas.LevineTristram.LevelTube
import Canon.Lemmas.LevineTristram.SpaceTime
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Pushing the level off itself

Let `w` be a complex function on `ℝ³ × ℝ`, constant `1` far away and independent of the height
outside the slab, whose imaginary part is regular where `w` is real and not positive.  A field
that agrees with given horizontal fields outside the slab, along which `-im w` increases on the
level `{im w = 0, re w < 0}`, carries compact parts of the level off the level.

## Main results

* `Knot.exists_levelPushField`: the field.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Knot

/-- A function increasing along a continuous field on a compact set carries it off the zero
level by small pushes. -/
theorem eventually_pos_apply_add_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → ℝ} (hf : ContDiff ℝ ∞ f) {V : G → G} (hV : Continuous V) {K : Set G}
    (hK : IsCompact K) (hf0 : ∀ p ∈ K, f p = 0) (hpos : ∀ p ∈ K, 0 < fderiv ℝ f p (V p)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ K, 0 < f (p + ε • V p) := by
  have hd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hD : Continuous fun q : ℝ × G => fderiv ℝ f (q.2 + q.1 • V q.2) (V q.2) :=
    (hd.comp (by fun_prop)).clm_apply (hV.comp continuous_snd)
  have h : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ p ∈ K, 0 < fderiv ℝ f (p + s • V p) (V p) :=
    hK.eventually_forall_of_forall_eventually fun p hp =>
      hD.continuousAt.eventually_const_lt (by simpa using hpos p hp)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε p hp
  have hderiv : ∀ s, HasDerivAt (fun s : ℝ => f (p + s • V p))
      (fderiv ℝ f (p + s • V p) (V p)) s := fun s => by
    have hl : HasDerivAt (fun s : ℝ => p + s • V p) (V p) s := by
      simpa using ((hasDerivAt_id s).smul_const (V p)).const_add p
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hl
  have hmono := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) ε)
    (f := fun s : ℝ => f (p + s • V p)) (fun s _ => (hderiv s).continuousAt.continuousWithinAt)
    fun s hs => by
      rw [interior_Icc] at hs
      rw [(hderiv s).deriv]
      refine hδ' ?_ p hp
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs.2.trans hε.2
  have := hmono (left_mem_Icc.2 hε.1.le) (right_mem_Icc.2 hε.1.le) hε.1
  simpa [hf0 p hp] using this

/-- The field `∑ dg(e) e` of a function. -/
theorem exists_increasingField {g : SpaceTime → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ N : SpaceTime → SpaceTime, Continuous N ∧ ∀ p, fderiv ℝ g p ≠ 0 → 0 < fderiv ℝ g p (N p) := by
  have hd : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  refine ⟨fun p => ∑ i, fderiv ℝ g p (slabFrame i) • slabFrame i,
    continuous_finsetSum _ fun i _ => (hd.clm_apply continuous_const).smul continuous_const,
    fun p hp => ?_⟩
  simp only [map_sum, map_smul, smul_eq_mul]
  refine (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne fun h => hp ?_
  have h0 : ∀ i, fderiv ℝ g p (slabFrame i) = 0 := fun i => mul_self_eq_zero.1 <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg _).1 h.symm i (Finset.mem_univ i)
  refine ContinuousLinearMap.ext fun v => ?_
  rw [← sum_smul_slabFrame v]
  simp [map_sum, h0]

/-- **The push.**  A field along which `-im w` increases on the level `{im w = 0, re w < 0}`,
given by `μ₀` and `μ₁` outside the slab; small pushes carry compact parts of the level off it. -/
theorem exists_levelPushField {w : SpaceTime → ℂ} (hw : ContDiff ℝ ∞ w)
    (hlo : ∀ x t, t ≤ 0 → w (x, t) = w (x, 0)) (hhi : ∀ x t, 1 ≤ t → w (x, t) = w (x, 1))
    (hfar : ∃ R, ∀ x t, R ≤ ‖x‖ → w (x, t) = 1)
    (hreg : ∀ p, (w p).im = 0 → (w p).re ≤ 0 → fderiv ℝ (fun q => (w q).im) p ≠ 0)
    {F₀ F₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hF₀ : {x | (w (x, 0)).im = 0 ∧ (w (x, 0)).re ≤ 0} = F₀)
    (hF₁ : {x | (w (x, 1)).im = 0 ∧ (w (x, 1)).re ≤ 0} = F₁)
    {μ₀ μ₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hμ₀c : ContinuousOn μ₀ F₀) (hμ₁c : ContinuousOn μ₁ F₁)
    (hμ₀ : ∀ x ∈ F₀, 0 < fderiv ℝ (fun y => -(w (y, 0)).im) x (μ₀ x))
    (hμ₁ : ∀ x ∈ F₁, 0 < fderiv ℝ (fun y => -(w (y, 1)).im) x (μ₁ x)) :
    ∃ push : SpaceTime → SpaceTime, Continuous push ∧
      (∀ x t, t ≤ 0 → x ∈ F₀ → push (x, t) = (μ₀ x, 0)) ∧
      (∀ x t, 1 ≤ t → x ∈ F₁ → push (x, t) = (μ₁ x, 0)) ∧
      ∀ K, IsCompact K → K ⊆ {p | (w p).im = 0 ∧ (w p).re < 0} →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ K,
          p + ε • push p ∉ {p | (w p).im = 0 ∧ (w p).re < 0} := by
  obtain ⟨R, hR⟩ := hfar
  obtain ⟨g, hgdef⟩ : ∃ g : SpaceTime → ℝ, g = fun p => -(w p).im := ⟨_, rfl⟩
  have hg : ContDiff ℝ ∞ g := hgdef ▸ (Complex.imCLM.contDiff.comp hw).neg
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  obtain ⟨N, hN, hNpos⟩ := exists_increasingField hg
  -- the weak level is bounded in the space direction
  have hlev : ∀ p : SpaceTime, (w p).im = 0 → (w p).re ≤ 0 → ‖p.1‖ ≤ R := fun p _ h2 =>
    le_of_not_ge fun h => by rw [hR p.1 p.2 h, Complex.one_re] at h2; linarith
  have hcl : IsClosed {p : SpaceTime | (w p).im = 0 ∧ (w p).re ≤ 0} :=
    (isClosed_eq (Complex.continuous_im.comp hw.continuous) continuous_const).inter
      (isClosed_le (Complex.continuous_re.comp hw.continuous) continuous_const)
  have hFc₀ : IsClosed F₀ := hF₀ ▸ hcl.preimage (Continuous.prodMk_left 0)
  have hFc₁ : IsClosed F₁ := hF₁ ▸ hcl.preimage (Continuous.prodMk_left 1)
  have : TietzeExtension (EuclideanSpace ℝ (Fin 3)) := TietzeExtension.of_tvs ℝ
  obtain ⟨e₀, he₀⟩ := ContinuousMap.exists_restrict_eq hFc₀ ⟨F₀.domRestrict μ₀, hμ₀c.domRestrict⟩
  obtain ⟨e₁, he₁⟩ := ContinuousMap.exists_restrict_eq hFc₁ ⟨F₁.domRestrict μ₁, hμ₁c.domRestrict⟩
  have he₀' : ∀ x ∈ F₀, e₀ x = μ₀ x := fun x hx => DFunLike.congr_fun he₀ ⟨x, hx⟩
  have he₁' : ∀ x ∈ F₁, e₁ x = μ₁ x := fun x hx => DFunLike.congr_fun he₁ ⟨x, hx⟩
  -- the horizontal derivative outside the slab
  have hslice : ∀ (c t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)), (∀ y, g (y, t) = g (y, c)) →
      fderiv ℝ g (x, t) (v, 0) = fderiv ℝ (fun y => -(w (y, c)).im) x v := by
    intro c t x v heq
    have h := ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)).fderiv
    rw [show (fun y => -(w (y, c)).im) = g ∘ fun y => (y, t) from
      funext fun y => ((heq y).trans (congrFun hgdef _)).symm, h]
    rfl
  have hg₀ : ∀ t ≤ 0, ∀ y, g (y, t) = g (y, 0) := fun t ht y => by simp only [hgdef, hlo y t ht]
  have hg₁ : ∀ t, 1 ≤ t → ∀ y, g (y, t) = g (y, 1) := fun t ht y => by
    simp only [hgdef, hhi y t ht]
  -- near the ends the extended fields increase `g`
  let W : Set SpaceTime := {p | (w p).im = 0 ∧ (w p).re ≤ 0 ∧ p.2 ∈ Icc (0 : ℝ) 1}
  have hW : IsCompact W := by
    refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset ?_ fun p hp =>
        ⟨mem_closedBall_zero_iff.2 (hlev p hp.1 hp.2.1), hp.2.2⟩
    exact (isClosed_eq (Complex.continuous_im.comp hw.continuous) continuous_const).inter
      ((isClosed_le (Complex.continuous_re.comp hw.continuous) continuous_const).inter
        (isClosed_Icc.preimage continuous_snd))
  obtain ⟨δ, hδ, hδ1, hnear⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ p ∈ W,
      (p.2 < δ → 0 < fderiv ℝ g p (e₀ p.1, 0)) ∧
      (1 - δ < p.2 → 0 < fderiv ℝ g p (e₁ p.1, 0)) := by
    have hc : ∀ e : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)), IsClosed
        {p : SpaceTime | fderiv ℝ g p (e p.1, 0) ≤ 0} := fun e =>
      isClosed_le (hdg.clm_apply (by fun_prop)) continuous_const
    obtain ⟨a, ha, ha'⟩ : ∃ a > 0, ∀ p ∈ W, fderiv ℝ g p (e₀ p.1, 0) ≤ 0 → a ≤ p.2 := by
      rcases (W ∩ {p : SpaceTime | fderiv ℝ g p (e₀ p.1, 0) ≤ 0}).eq_empty_or_nonempty with h | h
      · exact ⟨1, one_pos, fun p hp hp' => (Set.eq_empty_iff_forall_notMem.1 h p ⟨hp, hp'⟩).elim⟩
      obtain ⟨q, ⟨hqW, hq⟩, hmin⟩ := (hW.inter_right (hc e₀)).exists_isMinOn h
        continuous_snd.continuousOn
      refine ⟨q.2, hqW.2.2.1.lt_of_ne fun h0 => ?_, fun p hp hp' => hmin ⟨hp, hp'⟩⟩
      have hqF : q.1 ∈ F₀ := hF₀ ▸ by
        rw [mem_ofPred_eq, show (q.1, (0 : ℝ)) = q from Prod.ext rfl h0]
        exact ⟨hqW.1, hqW.2.1⟩
      have := hμ₀ _ hqF
      rw [← he₀' _ hqF, ← hslice 0 q.2 _ _ (hg₀ q.2 h0.ge)] at this
      exact (not_lt.2 (show fderiv ℝ g q (e₀ q.1, 0) ≤ 0 from hq)) this
    obtain ⟨b, hb, hb'⟩ : ∃ b < 1, ∀ p ∈ W, fderiv ℝ g p (e₁ p.1, 0) ≤ 0 → p.2 ≤ b := by
      rcases (W ∩ {p : SpaceTime | fderiv ℝ g p (e₁ p.1, 0) ≤ 0}).eq_empty_or_nonempty with h | h
      · exact ⟨0, one_pos, fun p hp hp' => (Set.eq_empty_iff_forall_notMem.1 h p ⟨hp, hp'⟩).elim⟩
      obtain ⟨q, ⟨hqW, hq⟩, hmax⟩ := (hW.inter_right (hc e₁)).exists_isMaxOn h
        continuous_snd.continuousOn
      refine ⟨q.2, hqW.2.2.2.lt_of_ne fun h1 => ?_, fun p hp hp' => hmax ⟨hp, hp'⟩⟩
      have hqF : q.1 ∈ F₁ := hF₁ ▸ by
        rw [mem_ofPred_eq, show (q.1, (1 : ℝ)) = q from Prod.ext rfl h1.symm]
        exact ⟨hqW.1, hqW.2.1⟩
      have := hμ₁ _ hqF
      rw [← he₁' _ hqF, ← hslice 1 q.2 _ _ (hg₁ q.2 h1.ge)] at this
      exact (not_lt.2 (show fderiv ℝ g q (e₁ q.1, 0) ≤ 0 from hq)) this
    refine ⟨min (1 / 2) (min a (1 - b)), lt_min (by norm_num) (lt_min ha (by linarith)),
      min_le_left _ _, fun p hp => ⟨fun h => lt_of_not_ge fun h' => ?_,
        fun h => lt_of_not_ge fun h' => ?_⟩⟩
    · linarith [ha' p hp h', min_le_right (1 / 2 : ℝ) (min a (1 - b)), min_le_left a (1 - b)]
    · linarith [hb' p hp h', min_le_right (1 / 2 : ℝ) (min a (1 - b)), min_le_right a (1 - b)]
  -- the field
  let α : ℝ → ℝ := fun t => max 0 (min 1 (1 - t / δ))
  let β : ℝ → ℝ := fun t => α (1 - t)
  have hα : Continuous α := by fun_prop
  have hα0 : ∀ t, δ ≤ t → α t = 0 := fun t ht => max_eq_left <|
    (min_le_right _ _).trans (by rw [sub_nonpos, one_le_div hδ]; exact ht)
  have hα1 : ∀ t, t ≤ 0 → α t = 1 := fun t ht => by
    have : 1 ≤ 1 - t / δ := by linarith [div_nonpos_of_nonpos_of_nonneg ht hδ.le]
    simp [α, min_eq_left this]
  let push : SpaceTime → SpaceTime := fun p =>
    α p.2 • (e₀ p.1, (0 : ℝ)) + β p.2 • (e₁ p.1, (0 : ℝ)) +
    ((1 - α p.2) * (1 - β p.2)) • N p
  have hpush : Continuous push := by fun_prop
  have hend₀ : ∀ x t, t ≤ 0 → push (x, t) = (e₀ x, 0) := fun x t ht => by
    simp [push, β, hα1 t ht, hα0 (1 - t) (by linarith)]
  have hend₁ : ∀ x t, 1 ≤ t → push (x, t) = (e₁ x, 0) := fun x t ht => by
    simp [push, β, hα0 t (by linarith), hα1 (1 - t) (by linarith)]
  have hincr : ∀ p : SpaceTime, (w p).im = 0 → (w p).re < 0 → 0 < fderiv ℝ g p (push p) := by
    intro p h1 h2
    obtain ⟨x, t⟩ := p
    rcases le_or_gt t 0 with ht | ht
    · have hxF : x ∈ F₀ := hF₀ ▸ by rw [mem_ofPred_eq, ← hlo x t ht]; exact ⟨h1, h2.le⟩
      rw [hend₀ x t ht, hslice 0 t _ _ (hg₀ t ht), he₀' x hxF]
      exact hμ₀ x hxF
    rcases le_or_gt 1 t with ht' | ht'
    · have hxF : x ∈ F₁ := hF₁ ▸ by rw [mem_ofPred_eq, ← hhi x t ht']; exact ⟨h1, h2.le⟩
      rw [hend₁ x t ht', hslice 1 t _ _ (hg₁ t ht'), he₁' x hxF]
      exact hμ₁ x hxF
    have hpW : ((x, t) : SpaceTime) ∈ W := ⟨h1, h2.le, ht.le, ht'.le⟩
    have hreg' : fderiv ℝ g (x, t) ≠ 0 := fun h => hreg _ h1 h2.le <| by
      rw [hgdef, fderiv_fun_neg, neg_eq_zero] at h
      exact h
    have hn := hNpos _ hreg'
    obtain ⟨ha, ha', hb, hb'⟩ : 0 ≤ α t ∧ α t ≤ 1 ∧ 0 ≤ β t ∧ β t ≤ 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _), le_max_left _ _,
        max_le zero_le_one (min_le_left _ _)⟩
    simp only [push, map_add, map_smul, smul_eq_mul]
    rcases eq_or_lt_of_le ha with h0 | h0
    · rcases eq_or_lt_of_le hb with h0' | h0'
      · rw [← h0, ← h0']; simpa using hn
      · have hs : 1 - δ < t := lt_of_not_ge fun h => h0'.ne' (hα0 _ (by linarith))
        rw [← h0, zero_mul, zero_add, sub_zero, one_mul]
        exact add_pos_of_pos_of_nonneg (mul_pos h0' ((hnear _ hpW).2 hs))
          (mul_nonneg (sub_nonneg.2 hb') hn.le)
    · have hs : t < δ := lt_of_not_ge fun h => h0.ne' (hα0 _ h)
      have hβ : β t = 0 := hα0 _ (by linarith)
      rw [hβ, zero_mul, add_zero, sub_zero, mul_one]
      exact add_pos_of_pos_of_nonneg (mul_pos h0 ((hnear _ hpW).1 hs))
        (mul_nonneg (sub_nonneg.2 ha') hn.le)
  refine ⟨push, hpush, fun x t ht hx => by rw [hend₀ x t ht, he₀' x hx],
    fun x t ht hx => by rw [hend₁ x t ht, he₁' x hx], fun K hK hKL => ?_⟩
  filter_upwards [eventually_pos_apply_add_smul hg hpush hK
    (fun p hp => by simp [hgdef, (hKL hp).1]) fun p hp => hincr p (hKL hp).1 (hKL hp).2]
    with ε hε p hp h
  have := hε p hp
  simp [hgdef, h.1] at this

end Knot
