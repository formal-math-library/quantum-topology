/-
The radii of closed discs in a surface, and curves made of them.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.Theta

/-!
# Spokes

The radii of a closed disc in a surface are arcs that start at the centre and have no other point in
common.  So two of them make an arc across the disc.  If two closed discs share points of their
circles only, the radii to the same points make theta curves.

## Main definitions

* `FurtherTheory.TameDisc.spoke`: the radius to a point of the circle.

## Main results

* `FurtherTheory.TameDisc.isArc_spoke`, `FurtherTheory.TameDisc.isArc_spoke_union`: one radius, and
  two of them.
-/

open Jordan Set Metric Topology

namespace FurtherTheory.TameDisc

variable {S : Type*} [TopologicalSpace S] {χ : closedBall (0 : ℂ) 1 → S}
  {z z' : closedBall (0 : ℂ) 1}

/-- The centre of the closed disc. -/
def centre : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩

/-- The radius of the closed disc `χ` that ends at the point `z` of the circle. -/
def spoke (χ : closedBall (0 : ℂ) 1 → S) (z : closedBall (0 : ℂ) 1) : Set S :=
  χ '' {w | ∃ t ∈ Icc (0 : ℝ) 1, w.1 = t • z.1}

/-- A radius is an arc from the centre to the circle. -/
theorem isArc_spoke (hχ : IsEmbedding χ) (hz : ‖z.1‖ = 1) :
    IsArc (spoke χ z) (χ centre) (χ z) := by
  have hz0 : z.1 ≠ 0 := fun h => by simp [h] at hz
  let γ : ℝ → closedBall (0 : ℂ) 1 := fun t => ⟨(projIcc (0 : ℝ) 1 zero_le_one t : ℝ) • z.1, by
    rw [mem_closedBall_zero_iff, norm_smul, hz, mul_one, Real.norm_of_nonneg (projIcc _ _ _ t).2.1]
    exact (projIcc _ _ _ t).2.2⟩
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1 = t • z.1 := fun t ht => by
    simp only [γ, projIcc_of_mem _ ht]
  have hc : Continuous γ :=
    ((continuous_subtype_val.comp continuous_projIcc).smul continuous_const).subtype_mk _
  refine ⟨χ ∘ γ, (hχ.continuous.comp hc).continuousOn, fun s hs t ht h => ?_, ?_, ?_, ?_⟩
  · have h' := congrArg Subtype.val (hχ.injective h)
    rw [hγ s hs, hγ t ht] at h'
    exact smul_left_injective ℝ hz0 h'
  · rw [image_comp]
    refine congrArg (χ '' ·) (Set.ext fun w => ⟨?_, ?_⟩)
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, hγ t ht⟩
    · rintro ⟨t, ht, hw⟩
      exact ⟨t, ht, Subtype.ext ((hγ t ht).trans hw.symm)⟩
  · exact congrArg χ (Subtype.ext ((hγ 0 (by simp)).trans (zero_smul _ _)))
  · exact congrArg χ (Subtype.ext ((hγ 1 (by simp)).trans (one_smul _ _)))

omit [TopologicalSpace S] in
/-- A radius lies inside the disc apart from its end. -/
theorem spoke_subset (hz : ‖z.1‖ = 1) : spoke χ z ⊆ insert (χ z) (χ '' {w | ‖w.1‖ < 1}) := by
  rintro _ ⟨w, ⟨t, ht, hw⟩, rfl⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · exact Or.inl (congrArg χ (Subtype.ext (hw.trans (one_smul _ _))))
  · refine Or.inr ⟨w, ?_, rfl⟩
    show ‖w.1‖ < 1
    rwa [hw, norm_smul, hz, mul_one, Real.norm_of_nonneg ht.1]

/-- Two radii meet in the centre only. -/
theorem spoke_inter_spoke (hχ : IsEmbedding χ) (hz : ‖z.1‖ = 1) (hz' : ‖z'.1‖ = 1) (hne : z ≠ z') :
    spoke χ z ∩ spoke χ z' = {χ centre} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2
    ⟨(isArc_spoke hχ hz).left_mem, (isArc_spoke hχ hz').left_mem⟩)
  rintro _ ⟨⟨w, ⟨t, ht, hw⟩, rfl⟩, w', ⟨t', ht', hw'⟩, h⟩
  obtain rfl := hχ.injective h
  have htt : t = t' := by
    have h1 := congrArg norm (hw.symm.trans hw')
    rwa [norm_smul, norm_smul, hz, hz', mul_one, mul_one, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg ht'.1] at h1
  subst htt
  rcases eq_or_ne t 0 with rfl | h0
  · exact congrArg χ (Subtype.ext (hw.trans (zero_smul _ _)))
  · exact (hne (Subtype.ext (smul_right_injective ℂ h0 (hw.symm.trans hw')))).elim

/-- Two radii make an arc across the disc. -/
theorem isArc_spoke_union (hχ : IsEmbedding χ) (hz : ‖z.1‖ = 1) (hz' : ‖z'.1‖ = 1) (hne : z ≠ z') :
    IsArc (spoke χ z ∪ spoke χ z') (χ z) (χ z') :=
  (isArc_spoke hχ hz).symm.union (isArc_spoke hχ hz') (spoke_inter_spoke hχ hz hz' hne)

variable {ψ : closedBall (0 : ℂ) 1 → S} {w w' : closedBall (0 : ℂ) 1} {x : S}

omit [TopologicalSpace S] in
/-- If the inside of a disc is off another one, a radius meets those of the other disc in its end
only. -/
theorem eq_of_mem_spoke (hd : Disjoint (χ '' {w | ‖w.1‖ < 1}) (range ψ)) (hz : ‖z.1‖ = 1)
    (hx : x ∈ spoke χ z) (hx' : x ∈ spoke ψ w) : x = χ z :=
  (spoke_subset hz hx).resolve_right fun h =>
    Set.disjoint_left.1 hd h (image_subset_range _ _ hx')

/-- The radii of two discs to a common point of their circles make an arc between the centres. -/
theorem isArc_spoke_union_spoke (hχ : IsEmbedding χ) (hψ : IsEmbedding ψ)
    (hd : Disjoint (χ '' {w | ‖w.1‖ < 1}) (range ψ)) (hz : ‖z.1‖ = 1) (hw : ‖w.1‖ = 1)
    (h : χ z = ψ w) : IsArc (spoke χ z ∪ spoke ψ w) (χ centre) (ψ centre) :=
  (isArc_spoke hχ hz).union (h ▸ (isArc_spoke hψ hw).symm) (Subset.antisymm
    (fun _ hx => eq_of_mem_spoke hd hz hx.1 hx.2) (singleton_subset_iff.2
      ⟨(isArc_spoke hχ hz).right_mem, h ▸ (isArc_spoke hψ hw).right_mem⟩))

/-- Such arcs through different points make a theta curve. -/
theorem spoke_union_spoke_inter (hχ : IsEmbedding χ) (hψ : IsEmbedding ψ)
    (hd : Disjoint (χ '' {w | ‖w.1‖ < 1}) (range ψ))
    (hd' : Disjoint (ψ '' {w | ‖w.1‖ < 1}) (range χ)) (hz : ‖z.1‖ = 1) (hw : ‖w.1‖ = 1)
    (hz' : ‖z'.1‖ = 1) (hw' : ‖w'.1‖ = 1) (h : χ z = ψ w) (h' : χ z' = ψ w') (hne : z ≠ z') :
    (spoke χ z ∪ spoke ψ w) ∩ (spoke χ z' ∪ spoke ψ w') = {χ centre, ψ centre} := by
  have hne' : w ≠ w' := fun e => hne (hχ.injective (h.trans (e ▸ h'.symm)))
  have hoff : ∀ {z₁ z₂ w₂ : closedBall (0 : ℂ) 1}, ‖z₁.1‖ = 1 → ‖w₂.1‖ = 1 → χ z₂ = ψ w₂ →
      z₁ ≠ z₂ → ∀ x, x ∈ spoke χ z₁ → x ∉ spoke ψ w₂ := fun h₁ h₂ h₃ h₄ x hx hx' =>
    h₄ (hχ.injective ((eq_of_mem_spoke hd h₁ hx hx').symm.trans
      ((eq_of_mem_spoke hd' h₂ hx' hx).trans h₃.symm)))
  rw [← singleton_union, ← spoke_inter_spoke hχ hz hz' hne, ← spoke_inter_spoke hψ hw hw' hne']
  ext x
  constructor
  · rintro ⟨hx | hx, hx' | hx'⟩
    exacts [Or.inl ⟨hx, hx'⟩, (hoff hz hw' h' hne x hx hx').elim,
      (hoff hz' hw h hne.symm x hx' hx).elim, Or.inr ⟨hx, hx'⟩]
  · rintro (hx | hx)
    exacts [⟨Or.inl hx.1, Or.inl hx.2⟩, ⟨Or.inr hx.1, Or.inr hx.2⟩]

end FurtherTheory.TameDisc
