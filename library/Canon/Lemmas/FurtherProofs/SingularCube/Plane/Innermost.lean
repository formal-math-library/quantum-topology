/-
Innermost circles of plane curves.
-/
import Canon.Lemmas.Jordan.CirclePartition
import Canon.Lemmas.Jordan.SmoothDisc
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Groups

/-!
# Innermost circles

The zeros of a smooth function which lie inside one of their circles are a compact smooth curve, so
they consist of circles.  As the zeros have finitely many circles, one of them has nothing inside.

## Main results

* `FurtherProofs.SingularCube.IsPicture.exists_isCircleOf_subset_inside`
* `FurtherProofs.SingularCube.IsPicture.exists_innermost`
-/

open Set Jordan

namespace FurtherProofs.SingularCube

variable {o f : ℂ → ℝ} {C : Set ℂ} {z : ℂ}

/-- **What lies inside a circle** lies on circles inside it. -/
theorem IsPicture.exists_isCircleOf_subset_inside (hf : IsPicture o f)
    (hC : IsCircleOf (f ⁻¹' {0}) C) (hz : z ∈ inside C) (hfz : f z = 0) :
    ∃ D, IsCircleOf (f ⁻¹' {0}) D ∧ z ∈ D ∧ cell D ⊆ inside C := by
  set Q := f ⁻¹' {0} ∩ inside C
  have hi : Disjoint (inside C) C := disjoint_inside C
  have hQ : Q = (f ⁻¹' {0} \ C) ∩ cell C := by
    ext y
    exact ⟨fun h => ⟨⟨h.1, disjoint_left.1 hi h.2⟩, .inl h.2⟩,
      fun h => ⟨h.1.1, h.2.resolve_right h.1.2⟩⟩
  obtain ⟨𝒞, h𝒞, hQ𝒞, hd, h⟩ := PlaneCurve.exists_circles
    (hQ ▸ hC.isJordanCurve.isCompact_cell.inter_left hC.isClosed : IsCompact Q) fun p hp =>
      ⟨inside C, f, hC.isJordanCurve.isOpen_inside, hp.2, hf.contDiff.contDiffOn,
        hf.fderiv_ne_zero hp.1, by rw [inter_assoc, inter_self]; rfl⟩
  obtain ⟨D, hD, hzD⟩ := hQ𝒞.superset ⟨hfz, hz⟩
  have hDQ : D ⊆ Q := hQ𝒞 ▸ subset_sUnion_of_mem hD
  have hDJ : IsJordanCurve D := (h D hD).1
  refine ⟨D, ⟨hDJ, hDQ.trans inter_subset_left, ?_⟩, hzD, hC.isJordanCurve.cell_subset_inside_of_mem
    hDJ (hi.mono_left (hDQ.trans inter_subset_right)) hzD (.inl hz)⟩
  have h1 : f ⁻¹' {0} \ D = f ⁻¹' {0} ∩ (inside C)ᶜ ∪ ⋃ D' ∈ 𝒞 \ {D}, D' := by
    ext y
    constructor
    · rintro ⟨hy, hyD⟩
      by_cases hyC : y ∈ inside C
      · obtain ⟨D', hD', hy'⟩ := hQ𝒞.superset ⟨hy, hyC⟩
        exact .inr (mem_biUnion ⟨hD', fun h => hyD (h ▸ hy')⟩ hy')
      · exact .inl ⟨hy, hyC⟩
    · rintro (⟨hy, hyC⟩ | hy)
      · exact ⟨hy, fun h => hyC (hDQ h).2⟩
      · obtain ⟨D', ⟨hD', hne⟩, hy'⟩ := mem_iUnion₂.1 hy
        exact ⟨(hQ𝒞.subset ⟨D', hD', hy'⟩).1, disjoint_left.1 (hd hD' hD hne) hy'⟩
  rw [h1]
  exact ((isClosed_singleton.preimage hf.contDiff.continuous).inter
    hC.isJordanCurve.isOpen_inside.isClosed_compl).union ((h𝒞.subset sdiff_subset).isClosed_biUnion
      fun D' hD' => (IsJordanCurve.isCompact (h D' hD'.1).1).isClosed)

/-- **Innermost circles.**  In the cell of a circle there is a circle with nothing inside. -/
theorem IsPicture.exists_innermost (hf : IsPicture o f) (hC : IsCircleOf (f ⁻¹' {0}) C) :
    ∃ D, IsCircleOf (f ⁻¹' {0}) D ∧ cell D ⊆ cell C ∧ Disjoint (inside D) (f ⁻¹' {0}) := by
  obtain ⟨D, ⟨hD, hDC⟩, hm⟩ := Set.Finite.exists_minimalFor cell
    {D | IsCircleOf (f ⁻¹' {0}) D ∧ cell D ⊆ cell C} (hf.finite.subset fun D hD => hD.1)
      ⟨C, hC, subset_rfl⟩
  refine ⟨D, hD, hDC, disjoint_left.2 fun z hz hfz => ?_⟩
  obtain ⟨D', hD', -, h⟩ := hf.exists_isCircleOf_subset_inside hD hz hfz
  have h1 := h.trans (inside_subset_cell D)
  obtain ⟨y, hy⟩ := hD.isJordanCurve.nonempty
  exact (disjoint_inside D).le_bot ⟨h (hm ⟨hD', h1.trans hDC⟩ h1 (subset_cell D hy)), hy⟩

end FurtherProofs.SingularCube
