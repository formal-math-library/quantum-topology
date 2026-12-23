/-
A disc region with one sector at the puncture is a rectangle at the puncture.
-/
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Sectors
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.EndCoordinates

/-!
# Rectangles at the puncture

A region that is a disc and meets the chart at the puncture in one sector between consecutive
ends only is a rectangle at the puncture, as the polar coordinates of the sector extend to the
disc.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.isEndRectangle_of_endSector`.
-/

open Set Filter Metric BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedMoves
open scoped Real Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

variable {k : ℕ} [NeZero k] {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {x : H.Surface}

omit [NeZero k] in
/-- Between two consecutive ends lie the angles of their proportions. -/
theorem angle_mem_gap (H : AnalyticBorderedDiagram Z) {q q' : Fin (4 * k)}
    (hq : q'.val = q.val + 1) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (1 - s) * H.angle q + s * H.angle q' ∈ Ioo (H.angle q') (H.angle q) := by
  have := H.angle_spec.1 (Fin.lt_def.2 (show q.val < q'.val by omega))
  constructor <;> nlinarith [hs.1, hs.2]

/-- **A disc region with one sector is a rectangle at the puncture.** -/
theorem isEndRectangle_of_endSector
    (hdisc : Nonempty (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x ≃ₜ ball (0 : ℂ) 1))
    {q q' : Fin (4 * k)} (hq : q'.val = q.val + 1)
    (hin : endSector H (H.angle q') (H.angle q) ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x)
    (honly : ∀ {p p' a b}, IsGap H p p' a b →
      endSector H a b ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x → p = q' ∧ p' = q) :
    IsEndRectangle H q q' (connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) := by
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x
  set S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hgap : IsGap H q' q (H.angle q') (H.angle q) := Or.inl ⟨hq, rfl, rfl⟩
  set j : ℝ × ℝ → H.Surface := fun v => endPoint H q q' v.1 v.2
  have hjc : ContinuousOn j (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (3 / 4) ∪ S) := by
    refine H.endChart.continuousOn_symm.comp (by fun_prop) fun v hv => ?_
    rcases hv with hv | hv
    · exact mem_endChart_target H ((norm_polar hv.2.1).trans_lt (hv.2.2.trans_lt (by norm_num)))
    · exact mem_endChart_target H ((norm_polar hv.2.1.le).trans_lt hv.2.2)
  have hji : InjOn j S := by
    intro v hv w hw he
    obtain ⟨ht, hexp⟩ := (chartPolar_eq_iff H hv.2 hw.2).1 he
    have hs := hgap.exp_injOn (angle_mem_gap H hq hv.1) (angle_mem_gap H hq hw.1)
      (circleExp_eq_iff.2 hexp)
    have hlt := H.angle_spec.1 (Fin.lt_def.2 (show q.val < q'.val by omega))
    exact Prod.ext (mul_right_cancel₀ (sub_ne_zero.2 hlt.ne) (by linarith)) ht
  have hjR : MapsTo j S R := fun v hv => hin ⟨(v.2, _), ⟨hv.2, angle_mem_gap H hq hv.1⟩, rfl⟩
  have hcl : closure (j '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4)) ∩ R ⊆
      j '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4) := by
    have hK : IsClosed (j '' Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (3 / 4)) :=
      ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (hjc.mono subset_union_left)).isClosed
    intro z hz
    obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩ := closure_minimal
      (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self)) hK hz.1
    have hoff := connectedComponentIn_subset _ _ hz.2
    change s ∈ Icc (0 : ℝ) 1 at hs
    change t ∈ Icc (0 : ℝ) (3 / 4) at ht
    have ht0 : 0 < t := ht.1.lt_of_ne fun h0 => hoff (Or.inl (Or.inl (Or.inl (by
      show endPoint H q q' s t = H.puncture
      rw [endPoint, ← h0, Complex.ofReal_zero, zero_mul, ← H.endChart_spec.2.1,
        H.endChart.left_inv H.endChart_spec.1]))))
    have hend : ∀ s₀ q₀, (1 - s₀) * H.angle q + s₀ * H.angle q' = H.angle q₀ → s ≠ s₀ := by
      intro s₀ q₀ h₀ hs₀
      refine hoff ((chartPolar_mem_curves_iff ⟨ht0, ht.2.trans_lt (by norm_num)⟩).2 ⟨q₀, ?_⟩)
      simp only [hs₀, h₀]
    exact mem_image_of_mem j ⟨⟨hs.1.lt_of_ne (hend 0 q (by ring)).symm,
      hs.2.lt_of_ne (hend 1 q' (by ring))⟩, ht0, ht.2⟩
  obtain ⟨F, hFc, hFi, hFR, hFj⟩ :=
    exists_endCoordinates hdisc.some (hjc.mono subset_union_right) hji hjR hcl
  refine ⟨F, hFc, hFi, hFR, fun s hs t ht =>
    ⟨fun hle => hFj ⟨hs, ht.1, hle⟩, fun hlt => ?_⟩⟩
  rintro ⟨z, hz, hze⟩
  rw [mem_closedBall_zero_iff] at hz
  have hzR : H.endChart.symm z ∈ R := hze ▸ hFR.subset ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  obtain ⟨p, p', a, b, hgap', θ, hθ, hr, heq⟩ := exists_endSector
    (mem_ball_zero_iff.2 (hz.trans_lt (by norm_num))) (connectedComponentIn_subset _ _ hzR)
  obtain ⟨rfl, rfl⟩ := honly hgap' (hgap'.endSector_subset_region
    (x := x) ⟨(‖z‖, θ), ⟨hr, hθ⟩, rfl⟩ (show chartPolar H ‖z‖ θ ∈ R from heq ▸ hzR))
  obtain ⟨-, rfl, rfl⟩ : p.val = p'.val + 1 ∧ a = H.angle p ∧ b = H.angle p' :=
    hgap'.resolve_right fun h => by omega
  have hd : 0 < H.angle p' - H.angle p := by
    linarith [H.angle_spec.1 (Fin.lt_def.2 (show p'.val < p.val by omega))]
  set s₁ := (H.angle p' - θ) / (H.angle p' - H.angle p)
  have hs₁ : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith [hθ.2]) hd,
    (div_lt_one hd).2 (by linarith [hθ.1])⟩
  have hang₁ : (1 - s₁) * H.angle p' + s₁ * H.angle p = θ := by
    have := div_mul_cancel₀ (H.angle p' - θ) hd.ne'
    simp only [s₁]
    linarith
  have hval : F (s₁, ‖z‖) = F (s, t) := by
    rw [hFj ⟨hs₁, hr.1, hz⟩, ← hze, heq]
    show chartPolar H ‖z‖ _ = _
    rw [hang₁]
  have := congrArg Prod.snd (hFi ⟨hs₁, hr⟩ ⟨hs, ht⟩ hval)
  simp only at this
  linarith

end FloerTheory.BorderedUniqueness.Nice
