/-
Niceness of identified bordered diagrams.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Nice
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedSectors

/-!
# Niceness under identifications

An identification that is smooth off the punctures carries the regions to the regions and the
sectors at the puncture to those with the same ends.  So a rectangle at the puncture goes to a disc
that contains one sector, whose polar coordinates extend to the disc, and niceness is kept, whatever
the angles of the ends and the chart at the puncture.

## Main results

* `FurtherProofs.BorderedInvariance.EndMatch.endSector_subset_iff`: sectors in regions.
* `FurtherProofs.BorderedInvariance.EndMatch.isNiceBordered`: niceness is kept.
-/

open scoped Topology Real
open Set Metric Function HeegaardFloer Manifold3 BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.BorderedInvariance.EndMatch

variable {k : ℕ} [NeZero k] {Z : PointedMatchedCircle k} {H T : AnalyticBorderedDiagram Z}
  (e : EndMatch H T) {p p' : Fin (4 * k)} {a b a' b' : ℝ}

/-- A region contains a sector when the region it comes from contains the sector with the same
ends. -/
theorem endSector_subset_iff {x : H.Surface} (hx : x ∉ H.alphaSet ∪ H.betaSet)
    (h : IsGap H p p' a b) (h' : IsGap T p p' a' b') :
    endSector T a' b' ⊆ connectedComponentIn (T.alphaSet ∪ T.betaSet)ᶜ (e.map x) ↔
      endSector H a b ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x := by
  obtain ⟨y, hy, hy'⟩ := e.exists_mem_endSector h h'
  rw [← e.image_region hx]
  constructor
  · exact fun hs => h.endSector_subset_region hy (e.map.injective.mem_set_image.1 (hs hy'))
  · intro hs
    rw [e.image_region hx]
    exact h'.endSector_subset_region hy' (e.image_region hx ▸ mem_image_of_mem _ (hs hy))

include e in
/-- **Niceness is kept.** -/
theorem isNiceBordered (hH : IsNiceBordered H) : IsNiceBordered T := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  set h : H.Surface ≃ₜ T.Surface := e.map
  have hA : h '' H.alphaSet = T.alphaSet := e.image_alphaSet
  have hB : h '' H.betaSet = T.betaSet := e.image_betaSet
  refine ⟨fun y hy => ?_, fun y hy hbase => ?_⟩
  · rw [← hA, ← hB, ← image_inter h.injective] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨c, ht, h0, hz⟩ := hH.1 x hx
    let u : (univ : Set T.Surface) ≃ₜ (univ : Set H.Surface) :=
      (Homeomorph.Set.univ _).trans (h.symm.trans (Homeomorph.Set.univ _).symm)
    refine ⟨u.transOpenPartialHomeomorph c, by simp [ht], congrArg h h0, fun z hzb => ?_⟩
    obtain ⟨h1, h2⟩ := hz z hzb
    rw [← hA, ← hB]
    exact ⟨h.injective.mem_set_image.trans h1, h.injective.mem_set_image.trans h2⟩
  obtain ⟨x, rfl⟩ := h.surjective y
  change e.map x ∉ T.alphaSet ∪ T.betaSet at hy
  rw [e.map_mem_curves_iff] at hy
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x
  set R' := connectedComponentIn (T.alphaSet ∪ T.betaSet)ᶜ (e.map x)
  have himage : h '' R = R' := e.image_region hy
  -- the region misses the direction of the basepoint
  have hbase' : Disjoint R H.baseRay := by
    refine disjoint_left.2 ?_
    rintro _ hR ⟨u, hu, rfl⟩
    let first : Fin (4 * k) := ⟨0, by omega⟩
    let last : Fin (4 * k) := ⟨4 * k - 1, by omega⟩
    have hlast : last.val + 1 = 4 * k := by simp only [last]; omega
    have hgap : IsGap H first last (H.angle first) (H.angle last + 2 * π) :=
      Or.inr ⟨rfl, hlast, rfl, rfl⟩
    have hgap' : IsGap T first last (T.angle first) (T.angle last + 2 * π) :=
      Or.inr ⟨rfl, hlast, rfl, rfl⟩
    have hzero : ∀ (D : AnalyticBorderedDiagram Z) {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 →
        D.endChart.symm (r : ℂ) ∈ endSector D (D.angle first) (D.angle last + 2 * π) := by
      intro D r hr
      refine ⟨(r, 0), ⟨hr, (D.angle_spec.2 first).2, by linarith [(D.angle_spec.2 last).1]⟩, ?_⟩
      simp [chartPolar]
    have hsub := (e.endSector_subset_iff hy hgap hgap').2
      (hgap.endSector_subset_region (hzero H hu) hR)
    exact disjoint_left.1 hbase (hsub (hzero T (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)))
      ⟨1 / 2, by norm_num, rfl⟩
  -- a point of the chart in the region shows a sector of the first diagram in its region
  have hsec : ∀ {z : ℂ}, z ∈ ball (0 : ℂ) 1 → T.endChart.symm z ∈ R' →
      ∃ p p' a b a' b', IsGap H p p' a b ∧ IsGap T p p' a' b' ∧ endSector H a b ⊆ R ∧
        ‖z‖ ∈ Ioo (0 : ℝ) 1 ∧ ∃ θ ∈ Ioo a' b', T.endChart.symm z = chartPolar T ‖z‖ θ := by
    intro z hz hzR
    obtain ⟨p, p', a', b', hgap', θ, hθ, hr, heq⟩ :=
      exists_endSector hz fun hm => connectedComponentIn_subset _ _ hzR hm
    obtain ⟨a, b, hgap⟩ := hgap'.exists_same H
    refine ⟨p, p', a, b, a', b', hgap, hgap', ?_, hr, θ, hθ, heq⟩
    exact (e.endSector_subset_iff hy hgap hgap').1
      (hgap'.endSector_subset_region ⟨(‖z‖, θ), ⟨hr, hθ⟩, rfl⟩
        (show chartPolar T ‖z‖ θ ∈ R' from heq ▸ hzR))
  have hcor : ∀ {n}, HasCorners H.alphaSet H.betaSet n R →
      HasCorners T.alphaSet T.betaSet n R' := fun {n} hn => by
    rw [← hA, ← hB, ← himage]
    exact hasCorners_image_homeomorph h hn
  rcases hH.2 x hy hbase' with ⟨hsrc, ⟨ψ⟩, hcount⟩ | ⟨q, q', hq, ⟨f, hfc, hfi, hfR, hf⟩, hcount⟩
  · refine Or.inl ⟨disjoint_left.2 fun z hzR hzs => ?_,
      ⟨(Homeomorph.setCongr himage.symm).trans ((h.image R).symm.trans ψ)⟩, hcount.imp hcor hcor⟩
    have hz1 : T.endChart z ∈ ball (0 : ℂ) 1 :=
      T.endChart_spec.2.2.1 ▸ T.endChart.map_source hzs
    obtain ⟨p, p', a, b, a', b', hgap, -, hsub, -, -⟩ :=
      hsec hz1 (by rwa [T.endChart.left_inv hzs])
    have hθ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [hgap.lt], by linarith [hgap.lt]⟩
    exact disjoint_left.1 hsrc
      (hsub ⟨(1 / 2, (a + b) / 2), ⟨⟨by norm_num, by norm_num⟩, hθ⟩, rfl⟩)
      (H.endChart.map_target (mem_endChart_target H ((norm_polar (by norm_num)).trans_lt
        (by norm_num : (1 / 2 : ℝ) < 1))))
  · refine Or.inr ⟨q, q', hq, ?_, hcor hcount⟩
    set S : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    have hgapH : IsGap H q' q (H.angle q') (H.angle q) := Or.inl ⟨hq, rfl, rfl⟩
    have hgapT : IsGap T q' q (T.angle q') (T.angle q) := Or.inl ⟨hq, rfl, rfl⟩
    have hang : ∀ (D : AnalyticBorderedDiagram Z) {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
        (1 - s) * D.angle q + s * D.angle q' ∈ Ioo (D.angle q') (D.angle q) := fun D {s} hs => by
      have := D.angle_spec.1 (Fin.lt_def.2 (show q.val < q'.val by omega))
      constructor <;> nlinarith [hs.1, hs.2]
    -- the sector between the ends is the only one in either region
    have honly : ∀ {p p' : Fin (4 * k)} {a b : ℝ}, IsGap H p p' a b → endSector H a b ⊆ R →
        p = q' ∧ p' = q := by
      intro p p' a b hgap hsub
      have hθ : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [hgap.lt], by linarith [hgap.lt]⟩
      have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
      obtain ⟨⟨s, t⟩, ⟨hs, ht⟩, hst⟩ :=
        hfR.ge (hsub ⟨(1 / 2, (a + b) / 2), ⟨hhalf, hθ⟩, rfl⟩)
      have ht34 : t ≤ 3 / 4 := not_lt.1 fun hlt => (hf s hs t ht).2 hlt (hst.symm ▸
        ⟨_, mem_closedBall_zero_iff.2 ((norm_polar hhalf.1.le).trans_le (by norm_num)), rfl⟩)
      rw [(hf s hs t ht).1 ht34] at hst
      obtain ⟨-, he⟩ := (chartPolar_eq_iff H ht hhalf).1 hst
      obtain ⟨h1, h2, -, -⟩ :=
        hgap.unique hgapH hθ (hang H hs) (circleExp_eq_iff.2 he).symm
      exact ⟨h1, h2⟩
    have hone : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    have hinR : endSector H (H.angle q') (H.angle q) ⊆ R := by
      refine hgapH.endSector_subset_region
        ⟨(1 / 2, _), ⟨hone, hang H hone⟩, rfl⟩ (hfR.subset ⟨(1 / 2, 1 / 2), ⟨hone, hone⟩, ?_⟩)
      exact (hf _ hone _ hone).1 (by norm_num)
    have hinT := (e.endSector_subset_iff hy hgapH hgapT).2 hinR
    set j : ℝ × ℝ → T.Surface := fun v => endPoint T q q' v.1 v.2
    have hjc : ContinuousOn j (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (3 / 4) ∪ S) := by
      refine T.endChart.continuousOn_symm.comp (by fun_prop) fun v hv => ?_
      rcases hv with hv | hv
      · exact mem_endChart_target T ((norm_polar hv.2.1).trans_lt (hv.2.2.trans_lt (by norm_num)))
      · exact mem_endChart_target T ((norm_polar hv.2.1.le).trans_lt hv.2.2)
    have hji : InjOn j S := by
      intro v hv w hw he
      obtain ⟨ht, hexp⟩ := (chartPolar_eq_iff T hv.2 hw.2).1 he
      have hs := hgapT.exp_injOn (hang T hv.1) (hang T hw.1) (circleExp_eq_iff.2 hexp)
      have hlt := T.angle_spec.1 (Fin.lt_def.2 (show q.val < q'.val by omega))
      exact Prod.ext (mul_right_cancel₀ (sub_ne_zero.2 hlt.ne) (by linarith)) ht
    have hjR : MapsTo j S R' := fun v hv => hinT ⟨(v.2, _), ⟨hv.2, hang T hv.1⟩, rfl⟩
    have hcl : closure (j '' Ioo (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) (3 / 4)) ∩ R' ⊆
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
        show endPoint T q q' s t = T.puncture
        rw [endPoint, ← h0, Complex.ofReal_zero, zero_mul, ← T.endChart_spec.2.1,
          T.endChart.left_inv T.endChart_spec.1]))))
      have hend : ∀ s₀ q₀, (1 - s₀) * T.angle q + s₀ * T.angle q' = T.angle q₀ → s ≠ s₀ := by
        intro s₀ q₀ h₀ hs₀
        refine hoff ((chartPolar_mem_curves_iff ⟨ht0, ht.2.trans_lt (by norm_num)⟩).2 ⟨q₀, ?_⟩)
        simp only [hs₀, h₀]
      exact mem_image_of_mem j ⟨⟨hs.1.lt_of_ne (hend 0 q (by ring)).symm,
        hs.2.lt_of_ne (hend 1 q' (by ring))⟩, ht0, ht.2⟩
    obtain ⟨-, ⟨φ⟩⟩ := nonempty_homeomorph_rectangle zero_lt_one zero_lt_one hfc hfi
    obtain ⟨F, hFc, hFi, hFR, hFj⟩ := exists_endCoordinates
      ((Homeomorph.setCongr himage.symm).trans ((h.image R).symm.trans
        ((Homeomorph.setCongr hfR.symm).trans φ))) (hjc.mono subset_union_right) hji hjR hcl
    refine ⟨F, hFc, hFi, hFR, fun s hs t ht =>
      ⟨fun hle => hFj ⟨hs, ht.1, hle⟩, fun hlt => ?_⟩⟩
    rintro ⟨z, hz, hze⟩
    rw [mem_closedBall_zero_iff] at hz
    have hzR : T.endChart.symm z ∈ R' := hze ▸ hFR.subset ⟨(s, t), ⟨hs, ht⟩, rfl⟩
    obtain ⟨p, p', a, b, a', b', hgap, hgap', hsub, hr, θ, hθ, heq⟩ :=
      hsec (mem_ball_zero_iff.2 (hz.trans_lt (by norm_num))) hzR
    obtain ⟨rfl, rfl⟩ := honly hgap hsub
    rcases hgap' with ⟨-, rfl, rfl⟩ | ⟨hp, -, -, -⟩
    swap
    · omega
    have hd : 0 < T.angle p' - T.angle p := by
      linarith [T.angle_spec.1 (Fin.lt_def.2 (show p'.val < p.val by omega))]
    set s₁ := (T.angle p' - θ) / (T.angle p' - T.angle p)
    have hs₁ : s₁ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos (by linarith [hθ.2]) hd,
      (div_lt_one hd).2 (by linarith [hθ.1])⟩
    have hang₁ : (1 - s₁) * T.angle p' + s₁ * T.angle p = θ := by
      have := div_mul_cancel₀ (T.angle p' - θ) hd.ne'
      simp only [s₁]
      linarith
    have hval : F (s₁, ‖z‖) = F (s, t) := by
      rw [hFj ⟨hs₁, hr.1, hz⟩, ← hze, heq]
      show chartPolar T ‖z‖ _ = _
      rw [hang₁]
    have := congrArg Prod.snd (hFi ⟨hs₁, hr⟩ ⟨hs, ht⟩ hval)
    simp only at this
    linarith

end FurtherProofs.BorderedInvariance.EndMatch

end
