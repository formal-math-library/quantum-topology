/-
A loop at one of two saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Loops.Sheet
import Canon.Other.Proofs.Lemmas.Knot.Alexander.PlaneDiscs

/-!
# Loops at two saddles of opposite signs

Some branch is alone on its circle, and then one at each saddle.  Since the saddles are joined by
the zeros of the plane function, the other branch and the other box lie on one side of such a
circle; both circles cannot have them inside, so one is a loop.

## Main results

* `HandleCalculus.Gamma4.SaddlePair.exists_loop`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace HandleCalculus.Gamma4.SaddlePair

variable (X : SaddlePair)

/-- The right branch and the box of the second saddle are on one side of a lone circle. -/
theorem mul_sides_pos (h : X.IsAlone)
    (hconn : X.chart 1 0 ∈ connectedComponentIn {v | X.planeFun v = 0} (X.chart 0 0))
    {ψ : ℂ ≃ₘ[ℝ] ℂ} (hψ : ψ '' sphere 0 1 = X.circleAt topWeight (X.vertex 0 (-1))) {v : ℂ}
    (hv : v ∈ X.box 1) :
    0 < (‖ψ.symm (X.vertex 0 1)‖ - 1) * (‖ψ.symm v‖ - 1) := by
  have hp0 := X.vertex_mem_sectionZeros (i := 0) (c := topWeight)
    ((norm_neg _).trans norm_one) sq_neg_one_topWeight
  have hq0 := X.vertex_mem_sectionZeros (i := 0) (c := topWeight) norm_one sq_one_topWeight
  set C := X.circleAt topWeight (X.vertex 0 (-1))
  set n : ℂ → ℝ := fun v => ‖ψ.symm v‖ - 1
  have hn : Continuous n := (ψ.symm.continuous.norm).sub continuous_const
  have hn0 : ∀ v, n v = 0 ↔ v ∈ C := fun v => by
    rw [← hψ]
    refine ⟨fun e => ⟨ψ.symm v, mem_sphere_zero_iff_norm.2 (sub_eq_zero.1 e),
      ψ.apply_symm_apply v⟩, fun ⟨w, hw, e⟩ => ?_⟩
    simp only [n, ← e, ψ.symm_apply_apply, mem_sphere_zero_iff_norm.1 hw, sub_self]
  have hR : n (X.vertex 0 1) ≠ 0 := fun e => h.1 ((hn0 _).1 e)
  have hsign : ∀ {T : Set ℂ}, IsPreconnected T → (∀ v ∈ T, n v ≠ 0) →
      ∀ v ∈ T, ∀ w ∈ T, 0 < n v * n w := fun {T} hT hne v hv w hw => by
    by_contra hcon
    rcases (mul_nonpos_iff.1 (not_lt.1 hcon)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨x, hx, e⟩ := hT.intermediate_value hw hv hn.continuousOn ⟨hb, ha⟩
      exact hne x hx e
    · obtain ⟨x, hx, e⟩ := hT.intermediate_value hv hw hn.continuousOn ⟨ha, hb⟩
      exact hne x hx e
  have hbox : ∀ v ∈ X.box 1, n v ≠ 0 := fun v hv e => h.notMem_box v ((hn0 v).1 e) hv
  by_contra hcon
  set σ := n (X.vertex 0 1)
  have hout : ∀ w ∈ X.box 1, σ * n w < 0 := fun w hw => by
    have h1 : σ * n v < 0 := lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero hR (hbox v hv))
    have h2 := hsign (X.isPreconnected_box 1) hbox w hw v hv
    by_contra h3
    nlinarith [mul_self_pos.2 hR]
  -- the zeros on the side of the right branch, on the circle and in the first box
  obtain ⟨-, -, N, hN, hNe⟩ := X.exists_circleAt isWeight_topWeight hp0
  set W := {w | 0 ≤ σ * n w} ∪ X.box 0
  set u := {w | 0 < σ * n w} ∪ X.chart 0 '' ball 0 1 ∪ (N \ X.box 1)
  have hWc : IsClosed W :=
    (isClosed_le continuous_const (continuous_const.mul hn)).union (X.isCompact_box 0).isClosed
  have huo : IsOpen u := ((isOpen_lt continuous_const (continuous_const.mul hn)).union
    ((X.chart 0).toHomeomorph.isOpenMap _ isOpen_ball)).union
      (hN.sdiff (X.isCompact_box 1).isClosed)
  have hmem : ∀ w ∈ C, w ∈ N \ X.box 1 := fun w hw => ⟨(hNe.symm.subset hw).1, h.notMem_box w hw⟩
  have h1W : X.chart 1 0 ∉ W := fun hW => hW.elim
    (fun h0 => absurd (show 0 ≤ σ * n _ from h0) (not_le.2 (hout _ (X.chart_mem_box 1 (by simp)))))
    (X.chart_notMem (by decide) (by simp))
  obtain ⟨w, hwZ, hwu, hwv⟩ := isPreconnected_connectedComponentIn u Wᶜ huo hWc.isOpen_compl
    (fun w hw => by
      by_cases hwW : w ∈ W
      swap
      · exact Or.inr hwW
      left
      have hw0 : X.planeFun w = 0 := connectedComponentIn_subset {v | X.planeFun v = 0} _ hw
      have htopw : w ∉ X.chart 0 '' ball 0 1 → w ∉ X.box 1 → w ∈ X.sectionZeros topWeight :=
        fun hb hb1 => by
        show X.sectionFun _ _ w = 0
        rw [show X.sectionFun (topWeight 0) (topWeight 1) w = X.planeFun w from ?_, hw0]
        have hz : ∀ i, w ∉ X.chart i '' ball 0 1 → saddleBump ((X.chart i).symm w) = 0 :=
          fun i hi => saddleBump_eq_zero (not_lt.1 fun hlt => hi
            ⟨_, mem_ball_zero_iff.2 hlt, (X.chart i).apply_symm_apply w⟩)
        simp [sectionFun, hz 0 hb,
          hz 1 fun hh => hb1 (image_mono ball_subset_closedBall hh)]
      rcases hwW with hwn | hwb
      · rcases (show 0 ≤ σ * n w from hwn).eq_or_lt with e | e
        · exact Or.inr (hmem w ((hn0 w).1 ((mul_eq_zero.1 e.symm).resolve_left hR)))
        · exact Or.inl (Or.inl e)
      · by_cases hball : w ∈ X.chart 0 '' ball 0 1
        · exact Or.inl (Or.inr hball)
        have hw1 : w ∉ X.box 1 := by
          obtain ⟨z, hz, rfl⟩ := hwb
          exact X.chart_notMem (by decide) (by rw [mem_closedBall_zero_iff] at hz; linarith)
        rcases X.mem_branch norm_one sq_one_topWeight (isWeight_topWeight 0) (htopw hball hw1) hwb
          with ⟨z, hz, e⟩ | ⟨z, hz, e⟩
        · refine Or.inl (Or.inl (?_ : 0 < σ * n w))
          have hmemR : w ∈ X.circleAt topWeight (X.vertex 0 1) :=
            e ▸ X.chart_mem_circleAt norm_one sq_one_topWeight hz
          refine hsign isPreconnected_connectedComponentIn (fun x hx e0 => h.1 ?_) _
            (mem_connectedComponentIn hq0) w hmemR
          exact X.mem_circleAt_trans ((hn0 x).1 e0) (X.circleAt_symm hq0 hx)
        · exact Or.inr (hmem w (e ▸ X.chart_mem_circleAt (by simp) sq_neg_one_topWeight hz)))
    ⟨X.chart 0 0, mem_connectedComponentIn (by
      show X.planeFun (X.chart 0 0) = 0
      rw [X.planeFun_chart 0 0 (by simp)]
      simp [saddleForm]), Or.inl (Or.inr ⟨0, by simp, rfl⟩)⟩ ⟨_, hconn, h1W⟩
  rcases hwu with (h0 | h0) | ⟨hwN, hwb⟩
  · exact hwv (Or.inl (show 0 < σ * n w from h0).le)
  · exact hwv (Or.inr (image_mono ball_subset_closedBall h0))
  · have hw0 : X.planeFun w = 0 := connectedComponentIn_subset {v | X.planeFun v = 0} _ hwZ
    have hwC : w ∈ C := hNe.subset ⟨hwN, by
      show X.sectionFun _ _ w = 0
      rw [X.sectionFun_of_notMem (fun hh => hwv (Or.inr hh)) hwb, hw0]⟩
    exact hwv (Or.inl (by simp [(hn0 w).2 hwC]))

/-- A lone circle is a loop, or its disc holds the box of the second saddle. -/
theorem isLoop_or_box_subset (h : X.IsAlone)
    (hconn : X.chart 1 0 ∈ connectedComponentIn {v | X.planeFun v = 0} (X.chart 0 0)) :
    ∃ ψ : ℂ ≃ₘ[ℝ] ℂ, ψ '' sphere 0 1 = X.circleAt topWeight (X.vertex 0 (-1)) ∧
      (X.IsLoop ψ ∨ X.box 1 ⊆ ψ '' ball 0 1) := by
  have hp0 := X.vertex_mem_sectionZeros (i := 0) (c := topWeight)
    ((norm_neg _).trans norm_one) sq_neg_one_topWeight
  obtain ⟨ψ, hψ, -⟩ := X.exists_circleAt isWeight_topWeight hp0
  refine ⟨ψ, hψ, ?_⟩
  have hpos := fun v (hv : v ∈ X.box 1) => X.mul_sides_pos h hconn hψ hv
  by_cases hR : 0 < ‖ψ.symm (X.vertex 0 1)‖ - 1
  · refine Or.inl ⟨fun v hv => ?_, ?_, ?_, ?_⟩
    · simpa [sectionZeros, topWeight] using
        connectedComponentIn_subset (X.sectionZeros topWeight) _ (hψ.subset hv)
    · rw [hψ, show X.chart 0 ((-(1 / 10) : ℝ) : ℂ) = X.vertex 0 (-1) by simp [vertex, neg_div]]
      exact mem_connectedComponentIn hp0
    · rintro ⟨w, hw, e⟩
      rw [show X.chart 0 ((1 / 10 : ℝ) : ℂ) = X.vertex 0 1 by simp [vertex]] at e
      rw [← e, ψ.symm_apply_apply] at hR
      linarith [mem_closedBall_zero_iff.1 hw]
    · refine disjoint_left.2 fun v ⟨w, hw, e⟩ hv => ?_
      have := hpos v hv
      rw [← e, ψ.symm_apply_apply] at this
      nlinarith [mem_closedBall_zero_iff.1 hw]
  · refine Or.inr fun v hv => ⟨ψ.symm v, mem_ball_zero_iff.2 ?_, ψ.apply_symm_apply v⟩
    nlinarith [hpos v hv]

/-- **Some renaming of two saddles on one component has a loop.** -/
theorem exists_loop {B : Set (ℂ × ℝ)} (hB : X.IsBandBall (3 / 2) (-(3 / 2)) B)
    (hconn : X.chart 1 0 ∈ connectedComponentIn {v | X.planeFun v = 0} (X.chart 0 0)) :
    ∃ (Y : SaddlePair) (ψ : ℂ ≃ₘ[ℝ] ℂ) (e : ℝ), Y.IsLoop ψ ∧
      Y.chart 1 0 ∈ connectedComponentIn {v | Y.planeFun v = 0} (Y.chart 0 0) ∧
      Y.level = X.level ∧
      (Y.unit = X.unit ∨ Y.unit = -X.unit) ∧ (e = 1 ∨ e = -1) ∧
      ∀ a B', X.IsBandBall a (-a) B' ↔ Y.IsBandBall (e * a) (-(e * a)) B' := by
  suffices ∃ Y ψ, X.IsRenaming Y ∧ Y.IsLoop ψ by
    obtain ⟨Y, ψ, ⟨hl, hu, -, hj, e, he, hB'⟩, hψ⟩ := this
    exact ⟨Y, ψ, e, hψ, hj hconn, hl, hu, he, hB'⟩
  obtain ⟨Y, hY, hal⟩ := X.exists_isAlone hB
  obtain ⟨ψ, hψ, hor⟩ := Y.isLoop_or_box_subset hal (hY.2.2.2.1 hconn)
  rcases hor with hloop | hin
  · exact ⟨Y, ψ, hY, hloop⟩
  obtain ⟨Z, hZ, halZ, hbox⟩ := Y.exists_isAlone_other hal
  obtain ⟨χ, hχ, hor'⟩ := Z.isLoop_or_box_subset halZ ((hY.trans hZ).2.2.2.1 hconn)
  rcases hor' with hloop | hin'
  · exact ⟨Z, χ, hY.trans hZ, hloop⟩
  exfalso
  have hp0 := Y.vertex_mem_sectionZeros (i := 0) (c := topWeight)
    ((norm_neg _).trans norm_one) sq_neg_one_topWeight
  have hz0 := Z.vertex_mem_sectionZeros (i := 0) (c := topWeight)
    ((norm_neg _).trans norm_one) sq_neg_one_topWeight
  -- the two circles are disjoint
  have hZin : Z.vertex 0 (-1) ∈ Y.box 1 := by
    have := Z.vertex_mem_box 0 (show ‖(-1 : ℂ)‖ = 1 by simp)
    rwa [hbox 0] at this
  have hYin : Y.vertex 0 (-1) ∈ Z.box 1 := by
    rw [hbox 1]; exact Y.vertex_mem_box 0 (by simp)
  have hd : Disjoint (ψ '' sphere 0 1) (χ '' sphere 0 1) := by
    rw [hψ, hχ]
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨ρ, hρ, N, hN, hNe⟩ := Y.exists_circleAt isWeight_topWeight hp0
    have hcl : IsClosed (Y.circleAt topWeight (Y.vertex 0 (-1))) :=
      hρ ▸ ((isCompact_sphere _ _).image ρ.continuous).isClosed
    have hb0 : ∀ q ∈ Z.circleAt topWeight (Z.vertex 0 (-1)), q ∉ Y.box 0 := fun q hq hb =>
      halZ.notMem_box q hq (by rw [hbox 1]; exact hb)
    obtain ⟨q, hq, ⟨hqN, hqb⟩, hqc⟩ := isPreconnected_connectedComponentIn
      (N \ (Y.box 0 ∪ Y.box 1)) (Y.circleAt topWeight (Y.vertex 0 (-1)))ᶜ
      (hN.sdiff ((Y.isCompact_box 0).union (Y.isCompact_box 1)).isClosed) hcl.isOpen_compl
      (fun x hx => (em (x ∈ Y.circleAt topWeight (Y.vertex 0 (-1)))).imp
        (fun hx' => ⟨(hNe.symm.subset hx').1, fun hb => hb.elim (hb0 x hx) (hal.notMem_box x hx')⟩)
        id)
      ⟨p, hp', (hNe.symm.subset hp).1, fun hb => hb.elim (hb0 p hp') (hal.notMem_box p hp)⟩
      ⟨_, mem_connectedComponentIn hz0, fun hh => hal.notMem_box _ hh hZin⟩
    refine hqc (hNe.subset ⟨hqN, ?_⟩)
    have hqz := connectedComponentIn_subset (Z.sectionZeros topWeight) _ hq
    show Y.sectionFun _ _ q = 0
    rw [Y.sectionFun_of_notMem (fun hh => hqb (Or.inl hh)) fun hh => hqb (Or.inr hh)]
    have hz : Z.sectionFun (topWeight 0) (topWeight 1) q = Z.planeFun q :=
      Z.sectionFun_of_notMem (fun hh => hqb (Or.inr (show q ∈ Y.box 1 by
        have h2 := hbox 0; exact h2.subset hh))) (fun hh => hqb (Or.inl (show q ∈ Y.box 0 by
        have h2 := hbox 1; exact h2.subset hh))) _ _
    exact (hZ.2.2.1 q).1 (hz.symm.trans hqz)
  have hsub : χ '' sphere 0 1 ⊆ ψ '' ball 0 1 := by
    have hcl : IsPreconnected (χ '' sphere (0 : ℂ) 1) := (isPreconnected_sphere
      (by rw [Complex.rank_real_complex]; norm_num) 0 1).image _ χ.continuous.continuousOn
    rcases Canon.Alexander.subset_disc_or_compl (φ := ψ) hcl hd.symm with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨w, hw, e⟩ := hin hZin
      obtain ⟨w', hw', e'⟩ : Z.vertex 0 (-1) ∈ ψ '' (closedBall (0 : ℂ) 1)ᶜ :=
        h1 (hχ ▸ mem_connectedComponentIn hz0)
      obtain rfl := ψ.injective (e'.trans e.symm)
      exact hw' (ball_subset_closedBall hw)
  obtain ⟨w, hw, e⟩ : Y.vertex 0 (-1) ∈ ψ '' ball 0 1 :=
    Canon.Alexander.closedDisc_subset_disc hsub
      (image_mono ball_subset_closedBall (hin' hYin))
  obtain ⟨w', hw', e'⟩ : Y.vertex 0 (-1) ∈ ψ '' sphere 0 1 := hψ ▸ mem_connectedComponentIn hp0
  obtain rfl := ψ.injective (e.trans e'.symm)
  linarith [mem_ball_zero_iff.1 hw, mem_sphere_zero_iff_norm.1 hw']

end HandleCalculus.Gamma4.SaddlePair

end
