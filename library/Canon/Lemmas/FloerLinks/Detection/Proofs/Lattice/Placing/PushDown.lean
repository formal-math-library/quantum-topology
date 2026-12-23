/-
Lemmas only: a flow against a field that lowers a function inside a band.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing down along a field

On an open set let a field raise a function in a compact band of its values.  A flow against the
field, fixed off the band, takes levels to levels, lowers everything below an upper level under a
lower one in a fixed time, and carries the field to its multiples.

## Main results

* `FloerLinks.Detection.exists_pushDown`
-/

open Set Filter Topology
open scoped ContDiff

namespace FloerLinks.Detection

/-- **Pushing down along a field.** -/
theorem exists_pushDown {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} {W : E → E} (hf : ContDiffOn ℝ ∞ f U)
    (hW : ContDiffOn ℝ ∞ W U) {a b c' c : ℝ} (hab : a < b) (hbc : b ≤ c') (hc : c' < c)
    (hK : IsCompact {x ∈ U | f x ∈ Icc a c})
    (hpos : ∀ x ∈ U, f x ∈ Icc a c → 0 < fderiv ℝ f x (W x)) :
    ∃ (D : ℝ → E → E) (T : ℝ), 0 ≤ T ∧ ContDiff ℝ ∞ (fun p : ℝ × E => D p.1 p.2) ∧
      (∀ x, D 0 x = x) ∧ (∀ s t x, D (s + t) x = D s (D t x)) ∧
      (∀ s x, x ∉ {x ∈ U | f x ∈ Icc a c} → D s x = x) ∧ (∀ s, ∀ x ∈ U, D s x ∈ U) ∧
      (∀ s, 0 ≤ s → ∀ x ∈ U, f (D s x) ≤ f x) ∧ (∀ x ∈ U, f x ≤ c' → f (D T x) ≤ b) ∧
      (∀ s, ∀ x ∈ U, ∀ y ∈ U, f x = f y → f (D s x) = f (D s y)) ∧
      (∀ x ∈ U, ∀ t, ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt (fun s => D s x) (-(k • W (D t x))) t) ∧
      ∀ s, ∀ x ∈ U, f x ∈ Ioo a c → ∃ k : ℝ, fderiv ℝ (D s) x (W x) = k • W (D s x) := by
  set B := {x ∈ U | f x ∈ Icc a c} with hB_def
  set g := fun x => fderiv ℝ f x (W x) with hg_def
  have hg : ContDiffOn ℝ ∞ g U := (hf.fderiv_of_isOpen hU (by simp)).clm_apply hW
  set V := {x ∈ U | 0 < g x}
  have hV : IsOpen V := hg.continuousOn.isOpen_inter_preimage hU isOpen_Ioi
  set χ : ℝ → ℝ := fun y => Real.smoothTransition (y - a) * Real.smoothTransition (c - y)
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  have hχ0 : ∀ y, y ∉ Ioo a c → χ y = 0 := fun y hy => by
    rcases not_and_or.1 hy with h | h
    · simp [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h))]
    · simp [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 (not_lt.1 h))]
  have hχpos : ∀ y ∈ Ioo a c, 0 < χ y := fun y hy => mul_pos
    (Real.smoothTransition.pos_of_pos (sub_pos.2 hy.1))
    (Real.smoothTransition.pos_of_pos (sub_pos.2 hy.2))
  have hχn : ∀ y, 0 ≤ χ y := fun y =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hχsupp : HasCompactSupport χ :=
    HasCompactSupport.intro isCompact_Icc fun y hy => hχ0 y fun h => hy ⟨h.1.le, h.2.le⟩
  classical
  set v : E → E := fun x => if x ∈ B then -((χ (f x) / g x) • W x) else 0 with hv_def
  have hv : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ B
    · have hxV : x ∈ V := ⟨hx.1, hpos x hx.1 hx.2⟩
      refine ((((hχ.comp_contDiffOn hf).contDiffAt (hU.mem_nhds hx.1)).div
        (hg.contDiffAt (hU.mem_nhds hx.1)) hxV.2.ne').smul
          (hW.contDiffAt (hU.mem_nhds hx.1))).neg.congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds hxV] with y hy
      simp only [v]
      split_ifs with hyB
      · rfl
      · have : χ (f y) = 0 := hχ0 _ fun h => hyB ⟨hy.1, h.1.le, h.2.le⟩
        simp [this]
    · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y (hy : y ∉ B) => if_neg hy)
  have hsupp : HasCompactSupport v :=
    HasCompactSupport.intro hK fun x hx => if_neg hx
  obtain ⟨D, hD, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hv hsupp
  -- a moving point stays in the band
  have hoff : ∀ s x, x ∉ B → D s x = x := fun s x hx => hfix s x (if_neg hx)
  have hstay : ∀ s x, x ∈ B → D s x ∈ B := fun s x hx => by
    by_contra h
    have h1 := hoff (-s) _ h
    rw [← hadd, neg_add_cancel, h0] at h1
    exact h (h1 ▸ hx)
  have hmemU : ∀ s, ∀ x ∈ U, D s x ∈ U := fun s x hx => by
    by_cases h : x ∈ B
    · exact (hstay s x h).1
    · rwa [hoff s x h]
  have hvel : ∀ z ∈ U, v z = -((χ (f z) / g z) • W z) := fun z hz => by
    simp only [v]
    split_ifs with h
    · rfl
    · have : χ (f z) = 0 := hχ0 _ fun h' => h ⟨hz, h'.1.le, h'.2.le⟩
      simp [this]
  have hk0 : ∀ z ∈ U, 0 ≤ χ (f z) / g z := fun z hz => by
    by_cases h : f z ∈ Icc a c
    · exact div_nonneg (hχn _) (hpos z hz h).le
    · simp [hχ0 (f z) fun h' => h ⟨h'.1.le, h'.2.le⟩]
  -- the values of the function along an orbit solve one equation of the line
  have hlev : ∀ x ∈ U, ∀ t, HasDerivAt (fun s => f (D s x)) (-χ (f (D t x))) t := fun x hx t => by
    have hz := hmemU t x hx
    have h := ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t x)
    refine h.congr_deriv ?_
    rw [hvel _ hz, map_neg, map_smul, smul_eq_mul]
    by_cases hb : f (D t x) ∈ Icc a c
    · rw [div_mul_cancel₀ _ (hpos _ hz hb).ne']
    · simp [hχ0 (f (D t x)) fun h' => hb ⟨h'.1.le, h'.2.le⟩]
  obtain ⟨L, hL⟩ : ∃ L, LipschitzWith L χ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hχsupp hχ (by simp)
  have huniq : ∀ x ∈ U, ∀ y ∈ U, f x = f y → ∀ s, f (D s x) = f (D s y) := fun x hx y hy he s =>
    congrFun (ODE_solution_unique_univ (v := fun _ z => -χ z) (s := fun _ => univ) (t₀ := 0)
      (fun _ => hL.neg.lipschitzOnWith) (fun t => ⟨hlev x hx t, trivial⟩)
      (fun t => ⟨hlev y hy t, trivial⟩) (by simpa [h0] using he)) s
  have hanti : ∀ x ∈ U, Antitone fun s => f (D s x) := fun x hx =>
    antitone_of_hasDerivAt_nonpos (fun t => hlev x hx t) fun t => neg_nonpos.2 (hχn _)
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hbc)
    hχ.continuous.continuousOn
  have hm : 0 < χ y₀ := hχpos _ ⟨hab.trans_le hy₀.1, hy₀.2.trans_lt hc⟩
  refine ⟨D, (c' - b) / χ y₀, div_nonneg (sub_nonneg.2 hbc) hm.le, hD, h0, hadd, hoff, hmemU,
    fun s hs x hx => by simpa [h0] using hanti x hx hs, fun x hx hle => ?_,
    fun s x hx y hy he => huniq x hx y hy he s, fun x hx t => ?_, fun s x hx hfx => ?_⟩
  · set T := (c' - b) / χ y₀
    have hT : 0 ≤ T := div_nonneg (sub_nonneg.2 hbc) hm.le
    by_contra! hgt
    have hin : ∀ t ∈ Icc 0 T, f (D t x) ∈ Icc b c' := fun t ht =>
      ⟨hgt.le.trans (hanti x hx ht.2), ((hanti x hx ht.1).trans_eq (by simp [h0])).trans hle⟩
    have hm' := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f := fun t => f (D t x) + χ y₀ * t) (f' := fun t => -χ (f (D t x)) + χ y₀)
      (fun t _ => ((hlev x hx t).add (by
        simpa using (hasDerivAt_id t).const_mul (χ y₀))).continuousAt.continuousWithinAt)
      (fun t _ => ((hlev x hx t).add (by
        simpa using (hasDerivAt_id t).const_mul (χ y₀))).hasDerivWithinAt)
      fun t ht => by linarith [show χ y₀ ≤ χ (f (D t x)) from hmin (hin t (interior_subset ht))]
    have h1 := hm' (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
    simp only [h0, mul_zero, add_zero] at h1
    have h2 : χ y₀ * T = c' - b := by simp only [T]; field_simp
    linarith
  · exact ⟨_, hk0 _ (hmemU t x hx), (hd t x).congr_deriv (hvel _ (hmemU t x hx))⟩
  · have hB' : x ∈ B := ⟨hx, hfx.1.le, hfx.2.le⟩
    have hg0 : 0 < g x := hpos x hx hB'.2
    have hDd : DifferentiableAt ℝ (D s) x :=
      (hD.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x
    have h1 : HasDerivAt (fun t => D s (D t x)) (fderiv ℝ (D s) x (v x)) 0 := by
      have := hDd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hd 0 x) (h0 x).symm
      rwa [h0] at this
    have h2 : HasDerivAt (fun t => D s (D t x)) (v (D s x)) 0 := by
      have := hd 0 (D s x)
      rw [h0] at this
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      show D s (D t x) = D t (D s x)
      rw [← hadd, ← hadd, add_comm]
    have h3 := h1.unique h2
    rw [hvel x hx, hvel _ (hmemU s x hx), map_neg, map_smul, neg_inj] at h3
    have hc0 : χ (f x) / g x ≠ 0 := (div_pos (hχpos _ hfx) hg0).ne'
    refine ⟨(χ (f x) / g x)⁻¹ * (χ (f (D s x)) / g (D s x)), ?_⟩
    rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ hc0, one_smul]

end FloerLinks.Detection
