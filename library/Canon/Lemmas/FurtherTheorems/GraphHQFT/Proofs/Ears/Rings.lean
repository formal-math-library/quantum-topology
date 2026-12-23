/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Meet
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Cells
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Page
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.Ring

/-!
# The annuli of a cut graph

The triangles of a slot on a sheet of a coupon make an annulus.  Its inner circle is about the
middle of the arc there, and the outer circle is on the edge of the rectangle of the coupon.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.isRing_cellFace`: the triangles make an annulus.
* `FurtherTheorems.GraphHQFT.CutGraph.cellFace_cases`: where annuli meet.
* `FurtherTheorems.GraphHQFT.CutGraph.cellFace_eq_iff_of_arc`, `cellFace_eq_iff_of_size`: they meet in
  their inner circles along an arc, and in their outer circles on a coupon with one slot.
* `FurtherTheorems.GraphHQFT.CutGraph.iUnion_range_cellFace`: the annuli cover the boundary of the
  body.
-/

open Set
open FieldTheoryResults.CutExterior

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {c c' : Fin Γ.coupons} {b b' : Bool}
  {j : Fin (Γ.size c)} {j' : Fin (Γ.size c')} {m m' : Fin 4} {q q' : stdSimplex ℝ (Fin 3)}

/-- The triangles of a slot on a sheet make an annulus. -/
theorem isRing_cellFace : IsRing fun m => Γ.cellFace ⟨c, b, j, m⟩ := fun m m' q q' => by
  rw [← stdFace_eq_stdFace_iff (hr := Γ.size_pos c) (j := j)]
  constructor
  · intro h
    rcases Γ.sheet_eq_sheet h with ⟨-, h, -⟩ | ⟨_, _, _, _, h, _⟩
    · exact Subtype.ext h
    · cases b <;> simp at h
  · exact fun h => congrArg (Γ.sheet c b) h

/-- Two annuli at the ends of an arc that is not cut meet in their inner circles. -/
theorem cellFace_eq_iff_of_arc (hc : c ≠ c') (h : Γ.sideArc c b j = Γ.sideArc c' (!b) j')
    (ha : Γ.sideArc c b j ∉ Γ.cut) : Γ.cellFace ⟨c, b, j, m⟩ q = Γ.cellFace ⟨c', !b, j', m'⟩ q' ↔
      ring m q = ring m' q' ∧ ringHeight m q = 0 := by
  constructor
  · intro e
    rcases Γ.sheet_eq_sheet e with ⟨e, -⟩ | ⟨i, i', hn, ho, -⟩
    · exact absurd e hc
    have hn' := (congrArg norm ho).symm.trans hn
    obtain rfl := (near_slot _ (hn.trans_lt (by norm_num))).1
    obtain rfl := (near_slot _ (hn'.trans_lt (by norm_num))).1
    have hq := norm_stdFace_sub_eq_iff.1 hn
    refine ⟨(stdFace_eq_stdFace_iff (hr := Γ.size_pos c') (j := j')).1 (Subtype.ext ?_), hq⟩
    exact sub_left_injective ((stdFace_sub_eq hq).symm.trans ho)
  · rintro ⟨e, hq⟩
    refine Γ.sheet_eq_of_notMem h ha (norm_stdFace_sub_eq_iff.2 hq) ?_
    rw [← stdFace_eq_stdFace_iff.2 e]
    exact stdFace_sub_eq hq

/-- The annuli of the two sheets of a coupon with one slot meet in their outer circles. -/
theorem cellFace_eq_iff_of_size (hc : Γ.size c = 1) {j j' : Fin (Γ.size c)}
    (h : Γ.sideArc c b j ≠ Γ.sideArc c (!b) j') :
    Γ.cellFace ⟨c, b, j, m⟩ q = Γ.cellFace ⟨c, !b, j', m'⟩ q' ↔
      ring m q = ring m' q' ∧ ringHeight m q = 1 := by
  have : Subsingleton (Fin (Γ.size c)) := by
    rw [hc]
    infer_instance
  obtain rfl := Subsingleton.elim j j'
  constructor
  · intro e
    rcases Γ.sheet_eq_sheet e with ⟨-, e, hb⟩ | ⟨i, i', -, -, -, hs, -⟩
    · exact ⟨stdFace_eq_stdFace_iff.1 (Subtype.ext e),
        ringHeight_eq_one (hb.resolve_left (by cases b <;> simp))⟩
    · rw [Subsingleton.elim i j, Subsingleton.elim i' j] at hs
      exact absurd hs h
  · rintro ⟨e, hq⟩
    refine (Γ.sheet_eq_of_ramp c b (!b) ((couponRamp_stdFace_eq_zero_iff hc).2 hq)).trans ?_
    exact congrArg (Γ.sheet c !b) (stdFace_eq_stdFace_iff.2 e)

/-- Annuli of different coupons towards the same side are disjoint. -/
theorem cellFace_ne_of_ne (hc : c ≠ c') :
    Γ.cellFace ⟨c, b, j, m⟩ q ≠ Γ.cellFace ⟨c', b, j', m'⟩ q' := fun h => by
  rcases Γ.sheet_eq_sheet h with ⟨h, -⟩ | ⟨_, _, _, _, h, _⟩
  · exact hc h
  · cases b <;> simp at h

/-- **Where the annuli of two slots meet**: in the outer circle, if they are on one coupon, or in
the inner circle, if there is an arc between them. -/
theorem cellFace_cases (e : Γ.cellFace ⟨c, b, j, m⟩ q = Γ.cellFace ⟨c', b', j', m'⟩ q') :
    (⟨c, j⟩ : Γ.Arc) = ⟨c', j'⟩ ∧ b = b' ∨ c = c' ∧ ringHeight m q = 1 ∨
      ringHeight m q = 0 ∧ b' = !b ∧ Γ.sideArc c b j = Γ.sideArc c' b' j' := by
  rcases Γ.sheet_eq_sheet e with ⟨rfl, e, hb⟩ | ⟨i, i', hn, ho, hb, hs, -⟩
  · rcases hb with rfl | hb
    · by_cases hj : j = j'
      · exact .inl ⟨by rw [hj], rfl⟩
      · exact .inr (.inl ⟨rfl, ringHeight_eq_one_of_ne hj (Subtype.ext e)⟩)
    · exact .inr (.inl ⟨rfl, ringHeight_eq_one hb⟩)
  · have hn' := (congrArg norm ho).symm.trans hn
    obtain rfl := (near_slot _ (hn.trans_lt (by norm_num))).1
    obtain rfl := (near_slot _ (hn'.trans_lt (by norm_num))).1
    exact .inr (.inr ⟨norm_stdFace_sub_eq_iff.1 hn, hb, hs⟩)

/-- The sheets consist of the triangles. -/
theorem iUnion_range_cellFace : ⋃ x, range (Γ.cellFace x) = Γ.body ∩ Γ.exterior := by
  rw [← iUnion_range_sheet]
  refine subset_antisymm (iUnion_subset fun x => ?_) (iUnion₂_subset fun c b => ?_)
  · rintro _ ⟨q, rfl⟩
    exact mem_iUnion₂.2 ⟨x.1, x.2.1, mem_range_self _⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨i, q, hq⟩ := exists_stdFace_eq (Γ.size_pos c) z.2
    obtain ⟨j, m, rfl⟩ := exists_cellTriangle_eq i
    exact mem_iUnion.2 ⟨⟨c, b, j, m⟩, q, congrArg (Γ.sheet c b) (Subtype.ext hq)⟩

end FurtherTheorems.GraphHQFT.CutGraph

end
