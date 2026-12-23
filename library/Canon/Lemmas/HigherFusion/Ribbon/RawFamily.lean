import Canon.Lemmas.HigherFusion.Ribbon.EndCollar

/-!
# Families of framed curves in the box and their gluing along slabs

A family of curves in the box with a tangent field and a normal field, with free ends.  The graphs
of moving points form one, and two of them that agree over a slab of heights glue to one: the first
below the slab and the second above it.

## Main definitions

* `HigherFusion.Ribbon.IsRawFamily`: the families.
* `HigherFusion.Ribbon.glueSet`, `HigherFusion.Ribbon.glueField`: the gluing.

## Main results

* `HigherFusion.Ribbon.EndMoves.isRawFamily`, `HigherFusion.Ribbon.IsRawFamily.glue`,
  `HigherFusion.Ribbon.IsRawFamily.isCollared`.
-/

open Set Filter Topology Function Module
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

variable {M N : Set (EuclideanThree × ℝ)} {v w ν μ : EuclideanThree × ℝ → EuclideanThree}

/-- A family of curves in the box with a tangent field and a normal field. -/
structure IsRawFamily (M : Set (EuclideanThree × ℝ))
    (v ν : EuclideanThree × ℝ → EuclideanThree) : Prop where
  family : IsCurveFamily M height 0 1 (-1) 2
  inside : ∀ y ∈ M, (toBox y.1).1 ∈ Ioo (0 : ℝ) 1 ∧ (toBox y.1).2.1 ∈ Ioo (-1 : ℝ) 1
  tangent : IsFibreField M v
  continuous : ContinuousOn ν M
  normal : ∀ y ∈ M, ∀ t : ℝ, ν y ≠ t • v y

/-- The heights in an interval make an open set. -/
theorem isOpen_height (J : Set ℝ) (hJ : IsOpen J) :
    IsOpen {z : EuclideanThree × ℝ | height z.1 ∈ J} :=
  hJ.preimage (height.continuous.comp continuous_fst)

/-- A submersion onto heights and parameters is one onto parameters. -/
theorem isSubmersiveOnAt_snd {M : Set (EuclideanThree × ℝ)} {y : EuclideanThree × ℝ}
    (h : HigherBord.IsSubmersiveOnAt 2 M (levelProj height).toLinearMap ⊤ y) :
    HigherBord.IsSubmersiveOnAt 2 M
      (ContinuousLinearMap.snd ℝ EuclideanThree ℝ).toLinearMap ⊤ y :=
  h.mono (LinearMap.snd ℝ ℝ ℝ) (fun w _ => ⟨(0, w), trivial, rfl⟩) fun _ _ => trivial

/-- The graphs of moving points are a family in the box. -/
theorem EndMoves.isRawFamily {m : ℕ} (Γ : EndMoves m) :
    IsRawFamily (Γ.graphSet (Ioo (-1) 2)) (Γ.field Γ.velocity) (Γ.field Γ.normalVector) where
  family :=
    ⟨by norm_num, zero_lt_one, by norm_num, fun _ hy => hy.1,
      fun _ hy => isSubmersiveOnAt_snd (Γ.isSubmersiveOnAt isOpen_Ioo hy),
      fun c' d' p q hc hd => Γ.isCompact_graphSet (J := Ioo (-1) 2) fun x hx =>
        ⟨hc.trans_le hx.1, hx.2.trans_lt hd⟩,
      fun _ hy _ => Γ.isSubmersiveOnAt isOpen_Ioo hy⟩
  inside y hy := by
    obtain ⟨-, i, hi⟩ := hy
    rw [hi]
    simpa [EndMoves.lift] using Γ.point_mem i _
  tangent := by
    refine ⟨Γ.continuousOn_field (f := Γ.velocity) (fun i => ?_) _, fun y hy => ⟨fun h => ?_,
      Γ.isTangent_velocity isOpen_Ioo hy⟩⟩
    · have h := ((Γ.point_contDiff i).continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := ((1, 0) : ℝ × ℝ)))
      exact ((Γ.speed_continuous i).comp continuous_snd).smul (toBox.symm.continuous.comp
        ((continuous_fst.comp h).prodMk ((continuous_snd.comp h).prodMk continuous_const)))
    · obtain ⟨-, i, hi⟩ := hy
      rw [hi, Γ.field_lift] at h
      have h3 := congrArg height h
      simp [EndMoves.velocity, ← toBox_snd_snd] at h3
      exact Γ.speed_ne i _ h3
  continuous := Γ.continuousOn_field (f := Γ.normalVector) (fun i => toBox.symm.continuous.comp
    ((continuous_fst.comp (Γ.frame_continuous i)).prodMk
      ((continuous_snd.comp (Γ.frame_continuous i)).prodMk continuous_const))) _
  normal y hy t := by
    obtain ⟨-, i, hi⟩ := hy
    rw [hi, Γ.field_lift, Γ.field_lift]
    exact Γ.normalVector_ne i _ t

/-- The part of `M` below `b` and of `N` above `a`. -/
def glueSet (M N : Set (EuclideanThree × ℝ)) (a b : ℝ) : Set (EuclideanThree × ℝ) :=
  M ∩ {y | height y.1 < b} ∪ N ∩ {y | a < height y.1}

/-- The field `v` up to the middle of the slab and `w` above. -/
def glueField (v w : EuclideanThree × ℝ → EuclideanThree) (a b : ℝ) (y : EuclideanThree × ℝ) :
    EuclideanThree :=
  if height y.1 ≤ (a + b) / 2 then v y else w y

section Glue

variable {a b : ℝ} (hab : a < b)
  (hMN : M ∩ {y | height y.1 ∈ Ioo a b} = N ∩ {y | height y.1 ∈ Ioo a b})
include hMN

/-- Below the slab the gluing is the first family. -/
theorem glueSet_inter_lt :
    glueSet M N a b ∩ {y | height y.1 < b} = M ∩ {y | height y.1 < b} := by
  refine Subset.antisymm ?_ fun y hy => ⟨.inl hy, hy.2⟩
  rintro y ⟨⟨hy, -⟩ | ⟨hy, ha⟩, hb⟩
  · exact ⟨hy, hb⟩
  · exact ⟨(hMN.symm.subset ⟨hy, ha, hb⟩).1, hb⟩

/-- Above the slab the gluing is the second family. -/
theorem glueSet_inter_gt :
    glueSet M N a b ∩ {y | a < height y.1} = N ∩ {y | a < height y.1} := by
  refine Subset.antisymm ?_ fun y hy => ⟨.inr hy, hy.2⟩
  rintro y ⟨⟨hy, hb⟩ | ⟨hy, -⟩, ha⟩
  · exact ⟨(hMN.subset ⟨hy, ha, hb⟩).1, ha⟩
  · exact ⟨hy, ha⟩

include hab

/-- A point of the gluing is in the part below or in the part above. -/
theorem mem_glueSet_cases {y : EuclideanThree × ℝ} (hy : y ∈ glueSet M N a b) :
    (y ∈ M ∧ height y.1 < b) ∨ (y ∈ N ∧ a < height y.1 ∧ (a + b) / 2 < height y.1) := by
  rcases lt_or_ge ((a + b) / 2) (height y.1) with h | h
  · exact .inr ⟨((glueSet_inter_gt hMN).subset ⟨hy, show a < _ by linarith⟩).1, by linarith, h⟩
  · exact .inl ⟨((glueSet_inter_lt hMN).subset ⟨hy, show _ < b by linarith⟩).1, by linarith⟩

/-- Two families that agree over a slab of heights glue. -/
theorem IsRawFamily.glue (hM : IsRawFamily M v ν) (hN : IsRawFamily N w μ)
    (hv : ∀ y ∈ M, height y.1 ∈ Ioo a b → v y = w y)
    (hν : ∀ y ∈ M, height y.1 ∈ Ioo a b → ν y = μ y) :
    IsRawFamily (glueSet M N a b) (glueField v w a b) (glueField ν μ a b) := by
  have oM : IsOpen {z : EuclideanThree × ℝ | height z.1 < b} := isOpen_height (Iio b) isOpen_Iio
  have oN : IsOpen {z : EuclideanThree × ℝ | a < height z.1} := isOpen_height (Ioi a) isOpen_Ioi
  have eM := glueSet_inter_lt hMN
  have eN := glueSet_inter_gt hMN
  have hcont : ∀ {f g : EuclideanThree × ℝ → EuclideanThree}, ContinuousOn f M → ContinuousOn g N →
      (∀ y ∈ M, height y.1 ∈ Ioo a b → f y = g y) →
      ContinuousOn (glueField f g a b) (glueSet M N a b) := by
    intro f g hf hg hfg y hy
    rcases mem_glueSet_cases hab hMN hy with ⟨hy', hb⟩ | ⟨hy', ha, -⟩
    · refine (continuousWithinAt_inter (oM.mem_nhds hb)).1 (((hf y hy').mono
        (eM.subset.trans inter_subset_left)).congr (fun z hz => ?_) ?_)
      all_goals simp only [glueField]; split_ifs with h
      · rfl
      · exact (hfg z (eM.subset hz).1 ⟨by linarith [not_le.1 h], hz.2⟩).symm
      · rfl
      · exact (hfg y hy' ⟨by linarith [not_le.1 h], hb⟩).symm
    · refine (continuousWithinAt_inter (oN.mem_nhds ha)).1 (((hg y hy').mono
        (eN.subset.trans inter_subset_left)).congr (fun z hz => ?_) ?_)
      all_goals simp only [glueField]; split_ifs with h
      · exact hfg z ((glueSet_inter_lt hMN).subset ⟨hz.1, show _ < b by linarith⟩).1
          ⟨hz.2, by linarith⟩
      · rfl
      · exact hfg y (hMN.symm.subset ⟨hy', ha, by linarith⟩).1 ⟨ha, by linarith⟩
      · rfl
  refine ⟨⟨hM.family.lt_left, hM.family.lt, hM.family.lt_right, fun y hy => ?_, fun y hy => ?_,
    fun c' d' p q hc hd => ?_, fun y hy h => ?_⟩, fun y hy => ?_,
    ⟨hcont hM.tangent.1 hN.tangent.1 hv, fun y hy => ?_⟩, hcont hM.continuous hN.continuous hν,
    fun y hy t => ?_⟩
  · exact hy.elim (fun h => hM.family.mem_range y h.1) fun h => hN.family.mem_range y h.1
  · rcases mem_glueSet_cases hab hMN hy with ⟨hy', hb⟩ | ⟨hy', ha, -⟩
    · exact (hM.family.submersion y hy').congr_inter oM hb eM.symm
    · exact (hN.family.submersion y hy').congr_inter oN ha eN.symm
  · rcases lt_or_ge ((a + b) / 2) (-1) with hm | hm
    · -- the slab lies below the range
      have e : glueSet M N a b ∩ (height ⁻¹' Icc c' d') ×ˢ Icc p q =
          N ∩ (height ⁻¹' Icc c' d') ×ˢ Icc p q := by
        ext y
        constructor
        · exact fun h => ⟨(eN.subset ⟨h.1, show a < _ by linarith [h.2.1.1]⟩).1, h.2⟩
        · exact fun h => ⟨.inr ⟨h.1, show a < _ by linarith [h.2.1.1]⟩, h.2⟩
      exact e ▸ hN.family.proper c' d' p q hc hd
    rcases le_or_gt 2 ((a + b) / 2) with hm' | hm'
    · have e : glueSet M N a b ∩ (height ⁻¹' Icc c' d') ×ˢ Icc p q =
          M ∩ (height ⁻¹' Icc c' d') ×ˢ Icc p q := by
        ext y
        constructor
        · exact fun h => ⟨(eM.subset ⟨h.1, show _ < b by linarith [h.2.1.2]⟩).1, h.2⟩
        · exact fun h => ⟨.inl ⟨h.1, show _ < b by linarith [h.2.1.2]⟩, h.2⟩
      exact e ▸ hM.family.proper c' d' p q hc hd
    have e : glueSet M N a b ∩ (height ⁻¹' Icc c' d') ×ˢ Icc p q =
        M ∩ (height ⁻¹' Icc c' (min d' ((a + b) / 2))) ×ˢ Icc p q ∪
          N ∩ (height ⁻¹' Icc (max c' ((a + b) / 2)) d') ×ˢ Icc p q := by
      ext y
      constructor
      · rintro ⟨hy, hh, hu⟩
        rcases le_or_gt (height y.1) ((a + b) / 2) with h | h
        · exact .inl ⟨(eM.subset ⟨hy, show _ < b by linarith⟩).1, ⟨hh.1, le_min hh.2 h⟩, hu⟩
        · exact .inr ⟨(eN.subset ⟨hy, show a < _ by linarith⟩).1, ⟨max_le hh.1 h.le, hh.2⟩, hu⟩
      · rintro (⟨hy, hh, hu⟩ | ⟨hy, hh, hu⟩)
        · exact ⟨.inl ⟨hy, show _ < b by linarith [hh.2.trans (min_le_right _ _)]⟩,
            ⟨hh.1, hh.2.trans (min_le_left _ _)⟩, hu⟩
        · exact ⟨.inr ⟨hy, show a < _ by linarith [(le_max_right _ _).trans hh.1]⟩,
            ⟨(le_max_left _ _).trans hh.1, hh.2⟩, hu⟩
    rw [e]
    exact (hM.family.proper _ _ p q hc ((min_le_left _ _).trans_lt hd)).union
      (hN.family.proper _ _ p q (hc.trans_le (le_max_left _ _)) hd)
  · rcases mem_glueSet_cases hab hMN hy with ⟨hy', hb⟩ | ⟨hy', ha, -⟩
    · exact (hM.family.regular y hy' h).congr_inter oM hb eM.symm
    · exact (hN.family.regular y hy' h).congr_inter oN ha eN.symm
  · exact hy.elim (fun h => hM.inside y h.1) fun h => hN.inside y h.1
  · simp only [glueField]
    split_ifs with h
    · have hb : height y.1 < b := by linarith
      have hy' := (eM.subset ⟨hy, hb⟩).1
      exact ⟨(hM.tangent.2 y hy').1, fun c F hF =>
        (hM.tangent.2 y hy').2 c F (hF.congr_inter oM hb eM)⟩
    · have ha : a < height y.1 := by linarith [not_le.1 h]
      have hy' := (eN.subset ⟨hy, ha⟩).1
      exact ⟨(hN.tangent.2 y hy').1, fun c F hF =>
        (hN.tangent.2 y hy').2 c F (hF.congr_inter oN ha eN)⟩
  · simp only [glueField]
    split_ifs with h
    · exact hM.normal y ((eM.subset ⟨hy, show _ < b by linarith⟩).1) t
    · exact hN.normal y ((eN.subset ⟨hy, show a < _ by linarith [not_le.1 h]⟩).1) t

end Glue

/-- A family that is near both faces the graph of moving points, which reach the middle lines
with the standard framing at the faces, has collars. -/
theorem IsRawFamily.isCollared {m n : ℕ} {Γ₀ : EndMoves m} {Γ₁ : EndMoves n}
    (hM : IsRawFamily M v ν)
    (h₀ : M ∩ {y | height y.1 ∈ Ioo (1 / 9 : ℝ) (1 / 4)} = Γ₀.graphSet (Ioo (1 / 9 : ℝ) (1 / 4)))
    (h₁ : M ∩ {y | height y.1 ∈ Ioo (3 / 4 : ℝ) (8 / 9)} = Γ₁.graphSet (Ioo (3 / 4 : ℝ) (8 / 9)))
    (f₀ : ∀ y ∈ M, height y.1 ∈ Ioo (1 / 9 : ℝ) (1 / 4) →
      Γ₀.field Γ₀.velocity y = v y ∧ Γ₀.field Γ₀.normalVector y = ν y)
    (f₁ : ∀ y ∈ M, height y.1 ∈ Ioo (3 / 4 : ℝ) (8 / 9) →
      Γ₁.field Γ₁.velocity y = v y ∧ Γ₁.field Γ₁.normalVector y = ν y)
    (g₀ : ∀ i u, (Γ₀.point i (0, u)).2 = 0 ∧ Γ₀.frame i (0, u) = (0, -1))
    (g₁ : ∀ i u, (Γ₁.point i (1, u)).2 = 0 ∧ Γ₁.frame i (1, u) = (0, -1)) :
    IsCollared M v ν Γ₀ Γ₁ :=
  ⟨hM.family, hM.inside, hM.tangent, hM.continuous, hM.normal, h₀, h₁, f₀, f₁, g₀, g₁⟩

end HigherFusion.Ribbon
