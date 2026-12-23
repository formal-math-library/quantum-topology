/-
A ball with part of the boundary of a slab ball is given by the model of a smaller plane function.
-/
import Canon.Lemmas.HandleCalculus.Gamma4.SlabForm
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Core
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Signs
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Admissible
import Canon.Lemmas.Manifold.GermExtension

/-!
# Restricting the model to a piece

In a slab let the boundary of a ball be part of that of a slab ball, holding the core, the rest
being compact. Then the ball is given by the model with a plane function which agrees with the old
one on the base of the core and on any given connected set joined to it, with the same charts.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.exists_restrict`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4.SaddlePair

variable {X : SaddlePair}

/-- Off the open boxes the slab function does not depend on the height. -/
theorem slabFun_eq_planeFun (X : SaddlePair) {v : ℂ} (hv : ∀ i, v ∉ X.chart i '' ball 0 1)
    (r r' z : ℝ) : X.slabFun r r' (v, z) = X.side * X.planeFun v := by
  have hb : ∀ i, saddleBump ((X.chart i).symm v) = 0 := fun i =>
    saddleBump_eq_zero (not_lt.1 fun h => hv i
      ⟨_, mem_ball_zero_iff.2 h, (X.chart i).apply_symm_apply v⟩)
  simp [slabFun, sectionFun, hb]

/-- The heights of a band form a connected set. -/
theorem isPreconnected_band (X : SaddlePair) {O : Set ℂ} (hO : IsPreconnected O) (m : ℝ) :
    IsPreconnected (O ×ˢ {z : ℝ | |(z - X.level) / X.unit| < m}) := by
  refine hO.prod (Set.OrdConnected.isPreconnected ⟨fun a ha b hb c hc => ?_⟩)
  simp only [mem_ofPred_eq, abs_div, div_lt_iff₀ (abs_pos.2 X.unit_ne_zero)] at ha hb ⊢
  rw [abs_lt] at ha hb ⊢
  exact ⟨by linarith [hc.1], by linarith [hc.2]⟩

/-- **Restriction of the model.** -/
theorem exists_restrict (hconn : X.chart 1 0 ∈ X.nodeComponent) {m : ℝ} (hm : 5 / 2 < m)
    {B' T : Set (ℂ × ℝ)} (hB' : IsBall B') (hT : IsCompact T)
    (hz : ∀ p, |X.relHeight p| ≤ m →
      (X.slabFun (3 / 2) (-(3 / 2)) p = 0 ↔ p ∈ frontier B' ∨ p ∈ T))
    (hdisj : ∀ p, |X.relHeight p| ≤ m → p ∈ T → p ∉ frontier B')
    (hcore : X.core ⊆ frontier B') {D : Set ℂ} (hDc : IsCompact D) (hD : IsPreconnected D)
    (hmeet : (D ∩ X.coreBase).Nonempty)
    (hDT : ∀ p, |X.relHeight p| ≤ m → p.1 ∈ D → p ∈ T → False) :
    ∃ Y : SaddlePair, Y.level = X.level ∧ Y.unit = X.unit ∧ Y.chart = X.chart ∧
      Y.factor = X.factor ∧ Y.chart 1 0 ∈ Y.nodeComponent ∧
      (∀ v ∈ D ∪ X.coreBase, Y.planeFun v = X.planeFun v) ∧
      ∀ p, |X.relHeight p| < m → (p ∈ B' ↔ Y.slabFun (3 / 2) (-(3 / 2)) p ≤ 0) := by
  obtain ⟨φ, hpos, rfl⟩ := id hB'
  set g := ballFun φ
  have hg : ContDiff ℝ ∞ g := contDiff_ballFun φ
  have hfr : ∀ p, p ∈ frontier (φ '' unitBall) ↔ g p = 0 := fun p => by
    rw [frontier_image_unitBall]; rfl
  have hrel : ∀ (v : ℂ) (t : ℝ), X.relHeight (v, X.level + X.unit * t) = t := fun v t => by
    simp [relHeight, X.unit_ne_zero]
  -- over a point off the open boxes the boundary is vertical
  have hseg : ∀ v, (∀ i, v ∉ X.chart i '' ball 0 1) → X.planeFun v = 0 →
      (∀ z, |X.relHeight (v, z)| ≤ m → (v, z) ∈ frontier (φ '' unitBall)) ∨
      ∀ z, |X.relHeight (v, z)| ≤ m → (v, z) ∈ T := by
    intro v hv h0
    set S : Set (ℂ × ℝ) := (fun t => (v, X.level + X.unit * t)) '' Icc (-m) m
    have hSmem : ∀ z, |X.relHeight (v, z)| ≤ m → (v, z) ∈ S := fun z h =>
      ⟨X.relHeight (v, z), abs_le.1 h, by simp [relHeight, mul_div_cancel₀ _ X.unit_ne_zero]⟩
    have hS : IsPreconnected S := isPreconnected_Icc.image _ (by fun_prop)
    have hSm : ∀ p ∈ S, |X.relHeight p| ≤ m := by
      rintro _ ⟨t, ht, rfl⟩
      rw [hrel]
      exact abs_le.2 ht
    have hsub : S ⊆ frontier (φ '' unitBall) ∪ T := by
      rintro p hp
      refine (hz p (hSm p hp)).1 ?_
      obtain ⟨t, -, rfl⟩ := hp
      rw [X.slabFun_eq_planeFun hv, h0, mul_zero]
    by_cases hm' : (S ∩ T).Nonempty
    · refine .inr fun z h => ?_
      rcases hsub (hSmem z h) with hF | hT'
      · obtain ⟨q, hqS, hqF, hqT⟩ := isPreconnected_closed_iff.1 hS _ _ isClosed_frontier
          hT.isClosed hsub ⟨_, hSmem z h, hF⟩ hm'
        exact absurd hqF (hdisj q (hSm q hqS) hqT)
      · exact hT'
    · exact .inl fun z h => (hsub (hSmem z h)).resolve_right fun hT' => hm' ⟨_, hSmem z h, hT'⟩
  -- membership is vertical there as well
  have hvert : ∀ v, (∀ i, v ∉ X.chart i '' ball 0 1) → ∀ z, |X.relHeight (v, z)| ≤ m →
      ((v, z) ∈ φ '' unitBall ↔ (v, X.level) ∈ φ '' unitBall) := by
    intro v hv z hz'
    have hlev : |X.relHeight (v, X.level)| ≤ m := by simp [relHeight]; linarith
    set S : Set (ℂ × ℝ) := (fun t => (v, X.level + X.unit * t)) '' Icc (-m) m
    have hmemS : ∀ y, |X.relHeight (v, y)| ≤ m → (v, y) ∈ S := fun y h =>
      ⟨X.relHeight (v, y), abs_le.1 h, by simp [relHeight, mul_div_cancel₀ _ X.unit_ne_zero]⟩
    have hall : ∀ y, |X.relHeight (v, y)| ≤ m → (v, y) ∈ frontier (φ '' unitBall) →
        ∀ y', |X.relHeight (v, y')| ≤ m → (v, y') ∈ φ '' unitBall := fun y hy hyf y' hy' => by
      have h0 : X.planeFun v = 0 := by
        have := (hz _ hy).2 (.inl hyf)
        rw [X.slabFun_eq_planeFun hv] at this
        exact (mul_eq_zero.1 this).resolve_left X.side_ne_zero
      refine hB'.frontier_subset ?_
      rcases hseg v hv h0 with h | h
      · exact h y' hy'
      · exact absurd hyf (hdisj _ hy (h y hy))
    by_cases hex : ∃ y, |X.relHeight (v, y)| ≤ m ∧ (v, y) ∈ frontier (φ '' unitBall)
    · obtain ⟨y, hy, hyf⟩ := hex
      exact iff_of_true (hall y hy hyf z hz') (hall y hy hyf _ hlev)
    · push Not at hex
      rcases hB'.subset_interior_or_compl (Y := S) (isPreconnected_Icc.image _ (by fun_prop))
        (disjoint_left.2 fun p hp hpf => by
          obtain ⟨t, ht, rfl⟩ := hp
          exact hex _ (by rw [hrel]; exact abs_le.2 ht) hpf) with h | h
      · exact iff_of_true (interior_subset (h (hmemS z hz'))) (interior_subset (h (hmemS _ hlev)))
      · exact iff_of_false (h (hmemS z hz')) (h (hmemS _ hlev))
  -- the base of the core and `D` carry nothing else
  set K := D ∪ X.coreBase
  have hKc : IsCompact K := hDc.union X.isCompact_coreBase
  have hKT : ∀ p, |X.relHeight p| ≤ m → p.1 ∈ K → p ∉ T := by
    rintro ⟨v, z⟩ hp (hv | hv) hpT
    · exact hDT _ hp hv hpT
    have h0 := (hz _ hp).2 (.inr hpT)
    rcases le_or_gt |X.relHeight (v, z)| (5 / 2) with hle | hlt
    · exact hdisj _ hp hpT (hcore ⟨hle, h0, hv⟩)
    -- beyond the inner heights the boundary is vertical
    set t := X.relHeight (v, z) with htdef
    set t₀ : ℝ := if 0 ≤ t then 5 / 2 else -(5 / 2) with ht₀
    have habs : |t₀| = 5 / 2 := by rw [ht₀]; split_ifs <;> norm_num
    set S : Set (ℂ × ℝ) := (fun s => (v, X.level + X.unit * s)) '' uIcc t₀ t
    have hsame : ∀ s ∈ uIcc t₀ t, X.slabFun (3 / 2) (-(3 / 2)) (v, X.level + X.unit * s) = 0 := by
      intro s hs
      rw [← h0]
      refine X.slabFun_eq_of_weights ?_ ?_ <;>
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ X.unit_ne_zero] <;>
        rw [ht₀] at hs <;> split_ifs at hs with h0t
      · rw [uIcc_of_le (by rw [abs_of_nonneg h0t] at hlt; linarith)] at hs
        rw [saddleWeight_of_ge (by linarith [hs.1]), saddleWeight_of_ge (by
          rw [abs_of_nonneg h0t] at hlt; simp only [htdef, relHeight] at hlt ⊢; linarith)]
      · rw [abs_of_neg (not_le.1 h0t)] at hlt
        rw [uIcc_of_ge (by linarith)] at hs
        rw [saddleWeight_of_le (by linarith [hs.2]),
          saddleWeight_of_le (by simp only [htdef, relHeight] at hlt ⊢; linarith)]
      · rw [uIcc_of_le (by rw [abs_of_nonneg h0t] at hlt; linarith)] at hs
        rw [saddleWeight_of_ge (by linarith [hs.1]), saddleWeight_of_ge (by
          rw [abs_of_nonneg h0t] at hlt; simp only [htdef, relHeight] at hlt ⊢; linarith)]
      · rw [abs_of_neg (not_le.1 h0t)] at hlt
        rw [uIcc_of_ge (by linarith)] at hs
        rw [saddleWeight_of_le (by linarith [hs.2]),
          saddleWeight_of_le (by simp only [htdef, relHeight] at hlt ⊢; linarith)]
    have hbound : ∀ s ∈ uIcc t₀ t, |s| ≤ m := fun s hs => by
      have h1 := abs_le.1 hp
      have h2 := abs_le.1 (habs.le.trans hm.le)
      rw [mem_uIcc] at hs
      rcases hs with hs | hs <;> exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsub : S ⊆ frontier (φ '' unitBall) ∪ T := by
      rintro _ ⟨s, hs, rfl⟩
      exact (hz _ (by rw [hrel]; exact hbound s hs)).1 (hsame s hs)
    have hzt : X.level + X.unit * t = z := by
      simp [htdef, relHeight, mul_div_cancel₀ _ X.unit_ne_zero]
    obtain ⟨q, ⟨s, hs, rfl⟩, hqF, hqT⟩ := isPreconnected_closed_iff.1
      (isPreconnected_uIcc.image (fun s : ℝ => (v, X.level + X.unit * s)) (by fun_prop))
      _ _ isClosed_frontier hT.isClosed hsub
      ⟨_, ⟨t₀, left_mem_uIcc, rfl⟩, hcore ⟨by rw [hrel, habs], hsame t₀ left_mem_uIcc, hv⟩⟩
      ⟨_, ⟨t, right_mem_uIcc, show (v, X.level + X.unit * t) = (v, z) by rw [hzt]⟩, hpT⟩
    exact hdisj _ (by rw [hrel]; exact hbound s hs) hqT hqF
  -- a connected neighbourhood
  set TS : Set ℂ := Prod.fst '' (T ∩ {p | |X.relHeight p| ≤ m})
  have hTS : IsCompact TS := (hT.inter_right
    (isClosed_le X.contDiff_relHeight.continuous.abs continuous_const)).image continuous_fst
  have hcen : X.chart 0 0 ∈ X.nodeComponent := mem_connectedComponentIn (X.planeFun_centre 0)
  have hbase : IsPreconnected X.coreBase := by
    rw [coreBase, union_iUnion]
    refine isPreconnected_iUnion ⟨X.chart 0 0, mem_iInter.2 fun i => .inl hcen⟩ fun i => ?_
    exact IsPreconnected.union (X.chart i 0)
      (X.mem_nodeComponent_of_box hconn (by simp) (by simp [saddleForm]))
      ⟨0, by simp, rfl⟩ isPreconnected_connectedComponentIn
      ((convex_closedBall _ _).isPreconnected.image _ (X.chart i).continuous.continuousOn)
  obtain ⟨d, hdD, hdB⟩ := hmeet
  set O := connectedComponentIn TSᶜ d
  have hKO : K ⊆ O := (hD.union d hdD hdB hbase).subset_connectedComponentIn (Or.inl hdD)
    fun v hv hvT => by
      obtain ⟨p, ⟨hpT, hpm⟩, rfl⟩ := hvT
      exact hKT p hpm hv hpT
  have hOopen : IsOpen O := hTS.isClosed.isOpen_compl.connectedComponentIn
  -- one sign over the neighbourhood
  set W : Set (ℂ × ℝ) := O ×ˢ {z : ℝ | |(z - X.level) / X.unit| < m}
  have hWo : IsOpen W := hOopen.prod (isOpen_lt (by fun_prop) continuous_const)
  have hWz : ∀ p ∈ W, (X.slabFun (3 / 2) (-(3 / 2)) p = 0 ↔ g p = 0) := fun p hp => by
    have hpm : |X.relHeight p| ≤ m := le_of_lt hp.2
    rw [hz p hpm, hfr]
    exact ⟨fun h => h.resolve_right fun hT' =>
      connectedComponentIn_subset _ _ hp.1 ⟨p, ⟨hT', hpm⟩, rfl⟩, Or.inl⟩
  obtain ⟨ε, hε, hlt, hle, hgrad⟩ := exists_sign_of_zeros (X.contDiff_slabFun _ _) hg hWo
    (X.isPreconnected_band isPreconnected_connectedComponentIn m) hWz
    (fun p _ h => X.fderiv_slabFun_ne_zero h)
    (fun p hp h => fderiv_ballFun_ne_zero φ ((hWz p hp).1 h))
  have hε0 : ε ≠ 0 := by rcases hε with e | e <;> norm_num [e]
  -- the new plane function
  obtain ⟨χ, hχ, hχI, hχ1, C, hC, hCO, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hKc hOopen hKO
  set σ : ℝ := (ε * X.side)⁻¹
  have hs' : ε * X.side ≠ 0 := mul_ne_zero hε0 X.side_ne_zero
  set P : ℂ → ℝ := fun v => χ v * X.planeFun v + (1 - χ v) * (σ * g (v, X.level))
  have hgv : ContDiff ℝ ∞ fun v : ℂ => g (v, X.level) :=
    hg.comp (contDiff_id.prodMk contDiff_const)
  have hP : ContDiff ℝ ∞ P := (hχ.mul X.contDiff_planeFun).add
    ((contDiff_const.sub hχ).mul (contDiff_const.mul hgv))
  have hboxK : ∀ i, X.chart i '' closedBall 0 2 ⊆ K := fun i v hv =>
    .inr (.inr (mem_iUnion.2 ⟨i, hv⟩))
  have hoff : ∀ {v}, v ∉ K → ∀ i, v ∉ X.chart i '' ball 0 1 := fun hv i h => hv
    (hboxK i (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))
        h))
  have hPK : ∀ v ∈ K, P v = X.planeFun v := fun v hv => by
    simp [P, hχ1.self_of_nhdsSet v hv]
  have hlevW : ∀ {v}, v ∈ O → (v, X.level) ∈ W := fun hv =>
    ⟨hv, by simpa using lt_trans (by norm_num : (0 : ℝ) < 5 / 2) hm⟩
  -- off `K` in the neighbourhood both summands have one sign
  have hagree : ∀ v ∈ O, v ∉ K → ((σ * g (v, X.level) < 0 ↔ X.planeFun v < 0) ∧
      (σ * g (v, X.level) = 0 ↔ X.planeFun v = 0)) := fun v hv hvK => by
    have e := X.slabFun_eq_planeFun (hoff hvK) (3 / 2) (-(3 / 2)) X.level
    have h1 := hlt _ (hlevW hv)
    have h2 := hWz _ (hlevW hv)
    rw [e] at h1 h2
    constructor
    · rcases lt_or_gt_of_ne hs' with h | h
      · have hσ : σ < 0 := inv_lt_zero.2 h
        constructor <;> intro hh
        · by_contra hc
          rcases eq_or_lt_of_le (not_lt.1 hc) with hc | hc
          · rw [(h2.1 (by rw [← hc, mul_zero])), mul_zero] at hh
            exact lt_irrefl _ hh
          · nlinarith [h1.2 (by nlinarith)]
        · have : ¬ g (v, X.level) < 0 := fun hgn => by nlinarith [h1.1 hgn]
          rcases eq_or_lt_of_le (not_lt.1 this) with hg0 | hg0
          · rw [h2.2 hg0.symm |> fun h3 => (mul_eq_zero.1 h3).resolve_left X.side_ne_zero] at hh
            exact absurd hh (lt_irrefl _)
          · exact mul_neg_of_neg_of_pos hσ hg0
      · have hσ : 0 < σ := inv_pos.2 h
        constructor <;> intro hh
        · nlinarith [h1.1 (neg_of_mul_neg_right hh hσ.le)]
        · exact mul_neg_of_pos_of_neg hσ (h1.2 (by nlinarith))
    · rw [mul_eq_zero, or_iff_right (inv_ne_zero hs'), ← h2, mul_eq_zero,
        or_iff_right X.side_ne_zero]
  have hPsign : ∀ v, v ∉ K → ((P v < 0 ↔ σ * g (v, X.level) < 0) ∧
      (P v = 0 ↔ σ * g (v, X.level) = 0)) := fun v hvK => by
    by_cases hv : v ∈ O
    · obtain ⟨h1, h2⟩ := hagree v hv hvK
      have := sign_combination (hχI v) h1 h2
      rw [add_comm] at this
      exact this
    · simp [P, hχ0 v fun h => hv (hCO h)]
  -- its critical zeros
  have hcrit : ∀ v, P v = 0 → fderiv ℝ P v = 0 → v = X.chart 0 0 ∨ v = X.chart 1 0 := by
    intro v hv0 hvd
    by_cases hvK : v ∈ K
    · have he : P =ᶠ[𝓝 v] X.planeFun := (hχ1.filter_mono (nhds_le_nhdsSet hvK)).mono fun u hu => by
        simp [P, hu]
      exact X.eq_centre_of_critical v (he.eq_of_nhds.symm.trans hv0) (he.fderiv_eq.symm.trans hvd)
    have hg0 : g (v, X.level) = 0 :=
      (mul_eq_zero.1 ((hPsign v hvK).2.1 hv0)).resolve_left (inv_ne_zero hs')
    have hv' := hoff hvK
    by_cases hvO : v ∈ O
    · have hp0 : X.planeFun v = 0 := (hagree v hvO hvK).2.1 (by rw [hg0, mul_zero])
      obtain ⟨l, hl, e⟩ := hgrad _ (hlevW hvO)
        (by rw [X.slabFun_eq_planeFun hv', hp0, mul_zero])
      have hgd : fderiv ℝ (fun u : ℂ => g (u, X.level)) v = (l * X.side) • fderiv ℝ X.planeFun v :=
          by
        have h1 : HasFDerivAt (fun u : ℂ => g (u, X.level))
            ((fderiv ℝ g (v, X.level)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) v :=
          HasFDerivAt.comp (f := fun u : ℂ => (u, X.level)) v
            (hg.differentiable (by simp) _).hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) v X.level)
        ext a
        have hlv : X.relHeight (v, X.level) = 0 := by simp [relHeight]
        rw [h1.fderiv, e]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, smul_apply,
          smul_eq_mul, fderiv_slabFun_horizontal, hlv, mul_assoc]
        congr 2
        have hev : X.sectionFun (saddleWeight (0 - 3 / 2)) (-saddleWeight (0 - -(3 / 2)))
            =ᶠ[𝓝 v] X.planeFun := by
          filter_upwards [(((isCompact_closedBall (0 : ℂ) 1).image (X.chart 0).continuous).union
            ((isCompact_closedBall (0 : ℂ) 1).image (X.chart 1).continuous)).isClosed.isOpen_compl
              |>.mem_nhds (fun h => hvK (h.elim
                (fun h => hboxK 0 (image_mono (closedBall_subset_closedBall one_le_two) h))
                fun h => hboxK 1 (image_mono (closedBall_subset_closedBall one_le_two) h)))]
            with u hu
          exact X.sectionFun_of_notMem (fun h => hu (.inl h)) (fun h => hu (.inr h)) _ _
        rw [hev.fderiv_eq]
      have hd : HasFDerivAt P ((χ v + (1 - χ v) * (σ * (l * X.side))) • fderiv ℝ X.planeFun v) v :=
          by
        have d1 := (hχ.differentiable (by simp) v).hasFDerivAt
        refine ((d1.fun_mul (X.contDiff_planeFun.differentiable (by simp) v).hasFDerivAt).fun_add
          ((d1.const_sub 1).fun_mul
            ((hgv.differentiable (by simp) v).hasFDerivAt.const_mul σ))).congr_fderiv ?_
        rw [hp0, hg0, hgd]
        simp [add_smul, mul_smul]
      rw [hd.fderiv, smul_eq_zero] at hvd
      have hpos : 0 < σ * (l * X.side) := by
        rw [show σ * (l * X.side) = ε * l / (ε * ε) by
          simp only [σ]; field_simp [hε0, X.side_ne_zero]]
        exact div_pos hl (mul_self_pos.2 hε0)
      refine X.eq_centre_of_critical v hp0 (hvd.resolve_left (ne_of_gt ?_))
      rcases eq_or_lt_of_le (hχI v).2 with h | h
      · rw [h]; norm_num
      · nlinarith [(hχI v).1, mul_pos (sub_pos.2 h) hpos]
    · exfalso
      have he : P =ᶠ[𝓝 v] fun u => σ * g (u, X.level) := by
        filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hvO (hCO h)] with u hu
        simp [P, hχ0 u hu]
      rw [he.fderiv_eq, fderiv_const_mul (hgv.differentiable (by simp) v), smul_eq_zero,
        or_iff_right (inv_ne_zero hs')] at hvd
      have hh : ∀ a : ℂ, fderiv ℝ g (v, X.level) (a, 0) = 0 := fun a => by
        have h1 : HasFDerivAt (fun u : ℂ => g (u, X.level))
            ((fderiv ℝ g (v, X.level)).comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) v :=
          HasFDerivAt.comp (f := fun u : ℂ => (u, X.level)) v
            (hg.differentiable (by simp) _).hasFDerivAt (hasFDerivAt_prodMk_left (𝕜 := ℝ) v X.level)
        rw [h1.fderiv] at hvd
        simpa using DFunLike.congr_fun hvd a
      have hlev : |X.relHeight (v, X.level)| ≤ m := by simp [relHeight]; linarith
      have hp0 : X.planeFun v = 0 := by
        have := (hz _ hlev).2 (.inl ((hfr _).2 hg0))
        rw [X.slabFun_eq_planeFun hv'] at this
        exact (mul_eq_zero.1 this).resolve_left X.side_ne_zero
      refine not_isTangency_of_vertical (r := m) (d := X.unit) (by linarith) X.unit_ne_zero
        (fun t ht => ?_) (IsHalf.isTangency_of_horizontal rfl ((hfr _).2 hg0) hh)
      rcases hseg v hv' hp0 with h | h
      · refine h _ ?_
        simp [relHeight, X.unit_ne_zero, abs_of_nonneg ht.1, ht.2]
      · exact absurd ((hfr _).2 hg0) (hdisj _ hlev (h _ hlev))
  let Y : SaddlePair :=
    { side := ε * X.side, level := X.level, unit := X.unit, planeFun := P, chart := X.chart,
      factor := X.factor, side_ne_zero := hs', unit_ne_zero := X.unit_ne_zero,
      factor_pos := X.factor_pos, contDiff_planeFun := hP,
      planeFun_chart := fun i w hw =>
        (hPK _ (hboxK i ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩)).trans (X.planeFun_chart i w hw),
      disjoint_chart := X.disjoint_chart, eq_centre_of_critical := hcrit,
      exists_outside := by
        obtain ⟨R, hR⟩ := ((hB'.isCompact.image continuous_fst).union hKc).isBounded.exists_norm_le
        refine ⟨|R| + 1, fun v hv => ?_⟩
        have hnot : v ∉ Prod.fst '' (φ '' unitBall) ∪ K := fun h => by
          linarith [hR v h, le_abs_self R]
        have hgpos : 0 < g (v, X.level) := not_le.1 fun h => hnot (.inl ⟨(v, X.level), by
          rw [image_unitBall_eq]; exact h, rfl⟩)
        obtain ⟨h1, h2⟩ := hPsign v fun h => hnot (.inr h)
        rcases lt_or_gt_of_ne hs' with h | h
        · exact mul_pos_of_neg_of_neg h (h1.2 (mul_neg_of_neg_of_pos (inv_lt_zero.2 h) hgpos))
        · refine mul_pos h (lt_of_le_of_ne (not_lt.1 fun hn => ?_) fun he => ?_)
          · exact absurd (h1.1 hn) (not_lt.2 (mul_pos (inv_pos.2 h) hgpos).le)
          · exact (mul_pos (inv_pos.2 h) hgpos).ne' (h2.1 he.symm) }
  refine ⟨Y, rfl, rfl, rfl, rfl, ?_, hPK, fun p hp => ?_⟩
  · refine IsPreconnected.subset_connectedComponentIn (F := {v | P v = 0}) (s := X.nodeComponent)
      isPreconnected_connectedComponentIn hcen (fun v hv => ?_) hconn
    rw [mem_ofPred_eq, hPK v (.inr (.inl hv))]
    exact connectedComponentIn_subset {v | X.planeFun v = 0} _ hv
  obtain ⟨v, z⟩ := p
  by_cases hvK : v ∈ K
  · have hpW : (v, z) ∈ W := ⟨hKO hvK, hp⟩
    rw [image_unitBall_eq, mem_ofPred_eq, hle _ hpW]
    simp only [slabFun, sectionFun, relHeight, Y, hPK v hvK, mul_assoc]
  · rw [hvert v (hoff hvK) z hp.le, image_unitBall_eq, mem_ofPred_eq,
      Y.slabFun_eq_planeFun (hoff hvK)]
    obtain ⟨h1, h2⟩ := hPsign v hvK
    have e : g (v, X.level) = ε * X.side * (σ * g (v, X.level)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hs', one_mul]
    show g (v, X.level) ≤ 0 ↔ ε * X.side * P v ≤ 0
    rw [e]
    set a := σ * g (v, X.level)
    rcases lt_trichotomy a 0 with ha | ha | ha
    · have := h1.2 ha
      constructor <;> intro hh <;> rcases lt_or_gt_of_ne hs' with h | h <;> nlinarith
    · simp [ha, h2.2 ha]
    · have : 0 < P v := lt_of_le_of_ne (not_lt.1 fun hn => absurd (h1.1 hn) (not_lt.2 ha.le))
        fun he => ha.ne' (h2.1 he.symm)
      constructor <;> intro hh <;> rcases lt_or_gt_of_ne hs' with h | h <;> nlinarith

end HandleCalculus.Gamma4.SaddlePair

end
