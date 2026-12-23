import Canon.Lemmas.HigherFusion.Ribbon.CurveProduct
import Canon.Lemmas.Tangle.FramedProductIsotopy

/-!
# Framing fields of presentations

A curve that is vertical with the standard framing near both faces is presented by framed tangles
of the same form, and the framing of such a tangle is a normal field on the whole curve that is
joined to that of the curve by normal fields.

## Main definitions

* `HigherFusion.Ribbon.IsUprightNearFaces`: curves that are vertical near the faces.

## Main results

* `HigherFusion.Ribbon.IsPresentation.exists_straight`: presentations with such ends, with their
  framings as normal fields.
-/

open Set Filter Topology Function Metric
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {S : Set EuclideanThree} {v ν : EuclideanThree → EuclideanThree} {a c : ℕ}
  {T : FramedTangleB a c}

/-- A framed curve that is vertical with the standard framing near and beyond both faces. -/
structure IsUprightNearFaces (S : Set EuclideanThree) (v ν : EuclideanThree → EuclideanThree) :
    Prop where
  tangent : IsTangentField S v
  continuous : ContinuousOn ν S
  normal : ∀ x ∈ S, ∀ t : ℝ, ν x ≠ t • v x
  ends : ∀ x ∈ S, height x ∉ Icc (1 / 4 : ℝ) (3 / 4) →
    ν x = endVector ∧ ∃ r : ℝ, r ≠ 0 ∧ v x = r • toBox.symm (0, 0, 1)

/-- Such a curve is a framed curve in the box. -/
theorem IsUprightNearFaces.isFramedCurve (hS : IsUprightNearFaces S v ν) :
    IsFramedCurve S 1 v ν where
  tangent := hS.tangent
  continuous := hS.continuous
  normal x hx _ := hS.normal x hx
  at_faces x hx hh := by
    obtain ⟨h, r, hr, e⟩ := hS.ends x hx (by rcases hh with hh | hh <;> norm_num [hh])
    refine ⟨h, ?_⟩
    rw [e, map_smul, smul_eq_mul]
    exact mul_ne_zero hr (by simp [← toBox_snd_snd])

namespace IsPresentation

variable (h : IsPresentation T S 1 1 v ν) (hS : IsUprightNearFaces S v ν)
include h hS

omit hS in
/-- Near their end points the arcs are outside the middle. -/
theorem exists_arc_margin : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    (t ≤ 2 * ε ∨ 1 - 2 * ε ≤ t) → height (toBox.symm (T.arc i t)) ∉ Icc (1 / 4 : ℝ) (3 / 4) := by
  have key : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t, (|t| ≤ 2 * ε ∨ |t - 1| ≤ 2 * ε) →
      height (toBox.symm (T.arc i t)) ∉ Icc (1 / 4 : ℝ) (3 / 4) := by
    intro i
    set U := {t : ℝ | height (toBox.symm (T.arc i t)) ∉ Icc (1 / 4 : ℝ) (3 / 4)}
    have hU : IsOpen U := isClosed_Icc.isOpen_compl.preimage
      (height.continuous.comp (toBox.symm.continuous.comp (T.arc_contDiff i).continuous))
    have hend : ∀ t : ℝ, (T.arc i t).2.2 = 0 ∨ (T.arc i t).2.2 = T.height → U ∈ 𝓝 t :=
      fun t ht => hU.mem_nhds (by
        show height (toBox.symm (T.arc i t)) ∉ _
        rw [← toBox_snd_snd, toBox.apply_symm_apply]
        rcases ht with ht | ht <;> norm_num [ht, h.height_eq])
    obtain ⟨ε₀, hε₀, h0⟩ := Metric.mem_nhds_iff.1 (hend 0 (T.arc_zero_mem i).2.2.2)
    obtain ⟨ε₁, hε₁, h1⟩ := Metric.mem_nhds_iff.1 (hend 1 (T.arc_one_mem i).2.2.2)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min ε₀ ε₁ / 2 from half_pos (lt_min hε₀ hε₁))]
      with ε hε t ht
    rcases ht with ht | ht
    · exact h0 (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith [hε.2, min_le_left ε₀ ε₁])
    · exact h1 (by rw [Metric.mem_ball, Real.dist_eq]; linarith [hε.2, min_le_right ε₀ ε₁])
  obtain ⟨ε, hε, hpos⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  refine ⟨ε, hpos, fun i t ht hte => hε i t ?_⟩
  rcases hte with hte | hte
  · exact .inl (by rwa [abs_of_nonneg ht.1])
  · exact .inr (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith)

/-- The arcs leave the faces vertically. -/
theorem hasVerticalEnds : T.toTangleB.HasVerticalEnds := by
  obtain ⟨ε, hε, hm⟩ := h.exists_arc_margin
  refine fun i => ⟨min ε (1 / 2), lt_min hε (by norm_num), fun t ht => ?_⟩
  have h1 := min_le_left ε (1 / 2)
  have h2 := min_le_right ε (1 / 2)
  have ht' : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with ht | ht <;> exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  obtain ⟨-, r, -, e⟩ := hS.ends _ (h.arc_mem i ht').1 (hm i t ht' (by
    rcases ht with ht | ht
    exacts [.inl (by linarith [ht.2]), .inr (by linarith [ht.1])]))
  obtain ⟨s, -, hd⟩ := h.arc_velocity hS.tangent i ht'
  rw [hd, e]
  simp

/-- **Presentations with straight ends.**  A member of the class has the standard framing near
the end points of its arcs, and its framing extends to a normal field on the whole curve that is
joined to that of the curve by normal fields. -/
theorem exists_straight {p q : List Bool} {f : FramedHom p q} (hf : f.IsClassOf T) :
    ∃ (T' : FramedTangleB a c) (μ : EuclideanThree → EuclideanThree),
      IsPresentation T' S 1 1 v ν ∧ f.IsClassOf T' ∧ T'.toTangleB.HasVerticalEnds ∧
      T'.HasBlackboardEnds ∧ ContinuousOn μ S ∧
      (∀ x ∈ S, ∀ b ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, (1 - b) • ν x + b • μ x ≠ t • v x) ∧
      (∀ q ∈ T'.framing, toBox (μ (toBox.symm q.1)) = q.2) ∧
      ∀ x ∈ S, height x ∉ Ioo (0 : ℝ) 1 → μ x = ν x := by
  classical
  set B : Set EuclideanThree := {x | height x ∈ Iic (1 / 8 : ℝ) ∪ Ici (7 / 8)}
  have hend : ∀ x ∈ S, x ∈ B → ν x = endVector := fun x hx hB => (hS.ends x hx fun hI => by
    rcases hB with hB | hB
    · linarith [hI.1, mem_Iic.1 hB]
    · linarith [hI.2, mem_Ici.1 hB]).1
  obtain ⟨η, δ, hη, hηe, hηb⟩ := hS.isFramedCurve.exists_field h.isCompact
    ((isClosed_Iic.union isClosed_Ici).preimage height.continuous : IsClosed B)
    fun x hx _ hB => hend x hx hB
  have hfaceB : ∀ x, height x = 0 ∨ height x = 1 → x ∈ B ∧ height x ∈ Icc (0 : ℝ) 1 := fun x hx =>
      by
    rcases hx with hx | hx <;> refine ⟨?_, by simp [hx]⟩
    · exact .inl (show height x ≤ 1 / 8 by rw [hx]; norm_num)
    · exact .inr (show 7 / 8 ≤ height x by rw [hx]; norm_num)
  obtain ⟨T', h', hframe⟩ := h.exists_reframe hS.tangent hη
    (fun x hx hh => hηe x hx (hfaceB x hh).2 (hfaceB x hh).1) hηb
  let μ : EuclideanThree → EuclideanThree := fun x => if height x ∈ Ioo (0 : ℝ) 1 then η x else ν x
  have hμη : ∀ x ∈ S, height x ∈ Icc (0 : ℝ) 1 → μ x = η x := fun x hx hI => by
    simp only [μ]
    split_ifs with hh
    · rfl
    · have hx' : height x = 0 ∨ height x = 1 :=
        (not_and_or.1 hh).imp (fun hh => le_antisymm (not_lt.1 hh) hI.1)
          fun hh => le_antisymm hI.2 (not_lt.1 hh)
      rw [hηe x hx hI (hfaceB x hx').1, hend x hx (hfaceB x hx').1]
  refine ⟨T', μ, h', hf.of_freeEndIsotopic
    (h.fixedEndIsotopic h' hS.tangent hS.continuous
      fun x hx hh => (hS.isFramedCurve.at_faces x hx hh).1).isotopic.freeEndIsotopic,
    h'.hasVerticalEnds hS,
    FramedTangleB.hasBlackboardEnds_of_forall_mem_framing (ρ := 1 / 8) (by norm_num)
      fun q hq hz => ?_,
    fun x hx => ?_, fun x hx b hb t => ?_, fun q hq => ?_, fun x _ hh => if_neg hh⟩
  · rw [hframe] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    simp only [h'.height_eq, toBox_snd_snd] at hz
    simp only
    rw [hηe x hx.1 hx.2 (hz.imp (fun hz => hz.le) fun hz => mem_Ici.2 (by linarith)),
      toBox_endVector]
  · by_cases hI : height x ∈ Ioo (0 : ℝ) 1
    · have hU : height ⁻¹' Ioo (0 : ℝ) 1 ∈ 𝓝 x :=
        height.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hI)
      exact (continuousWithinAt_inter hU).1 ((hη.continuous.continuousWithinAt).congr
        (fun y hy => if_pos hy.2) (if_pos hI))
    · have hU : {y | height y < 1 / 8 ∨ 7 / 8 < height y} ∈ 𝓝 x := by
        refine ((isOpen_lt height.continuous continuous_const).union
          (isOpen_lt continuous_const height.continuous)).mem_nhds ?_
        rcases not_and_or.1 hI with hh | hh
        exacts [.inl (show height x < _ by linarith [not_lt.1 hh]),
          .inr (show _ < height x by linarith [not_lt.1 hh])]
      have hν : ∀ y ∈ S ∩ {y | height y < 1 / 8 ∨ 7 / 8 < height y}, μ y = ν y := fun y hy => by
        by_cases hh : height y ∈ Icc (0 : ℝ) 1
        · have hB : y ∈ B := hy.2.imp (fun h => h.le) fun h => h.le
          rw [hμη y hy.1 hh, hηe y hy.1 hh hB, hend y hy.1 hB]
        · exact if_neg fun h => hh (Ioo_subset_Icc_self h)
      exact (continuousWithinAt_inter hU).1 (((hS.continuous x hx).mono inter_subset_left).congr
        hν (hν x ⟨hx, mem_of_mem_nhds hU⟩))
  · simp only [μ]
    split_ifs with hh
    · obtain ⟨hd, hball⟩ := hηb x ⟨hx, Ioo_subset_Icc_self hh⟩
      refine hball _ ((convex_ball (ν x) δ) (mem_ball_self (dist_nonneg.trans_lt (mem_ball.1 hd)))
        hd (by linarith [hb.2]) hb.1 (by ring)) t
    · rw [← add_smul, sub_add_cancel, one_smul]
      exact hS.normal x hx t
  · rw [hframe] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    simp only [toBox.symm_apply_apply, hμη x hx.1 hx.2]

omit hS in
/-- The points of the carrier are the points of the curve in the box. -/
theorem mem_carrier_iff {x : EuclideanThree} :
    toBox x ∈ T.carrier ↔ x ∈ S ∧ height x ∈ Icc (0 : ℝ) 1 := by
  rw [h.carrier_eq, toBox.injective.mem_set_image]
  rfl

end IsPresentation

end HigherFusion.Ribbon

end
