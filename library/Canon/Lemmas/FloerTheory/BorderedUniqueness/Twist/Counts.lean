/-
The counts of the fingered twisted code away from the corner `3`.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Spread

/-!
# Counts without the corner `3`

Among the generators through kept crossings the counts of the fingered code without the corner `3`
at the extra point are those of the twisted code with the face of the corner `2` marked.  None of
them lead to the near side of the finger from elsewhere, or from it to a kept generator.

## Main results

* `FloerTheory.BorderedUniqueness.labelCount_kept`: the counts between kept generators.
* `FloerTheory.BorderedUniqueness.labelCount_to_near`, `labelCount_near_kept`: the vanishing ones.
* `FloerTheory.BorderedUniqueness.labelCount_markTwo`: the counts of the old code without `ρ₂`.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)} {up : Fin m → Fin (g + 1)}
  (s : TwistSite p₀ edge low P n) (R : ℕ) {J : Finset (ZMod 4)}
  {x y : Finset (Fin (m + n + (R + R)))} {S : Finset (Fin (m + n + (R + R)) × ZMod 4)}

theorem three_notMem_of_labels (hJ : (3 : ZMod 4) ∉ J)
    (hl : pointLabels (kept R (old n p₀)) S = J) : (kept R (old n p₀), 3) ∉ S := fun h =>
  hJ (hl ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem isLocal_of_counted {z : Fin (m + n + (R + R))}
    {f : Fin (m + n + (R + R)) × ZMod 4 → Fin (m + n + (R + R)) × ZMod 4}
    (h : IsCountedPolygon z f S x y) : IsLocal z S x y :=
  ⟨fun p hp => (jump_form S p x y).1 (h.1 p hp), h.2.1, h.2.2.1,
    fun p j _ => h.2.2.2.1.2.1 p j⟩

section Near

variable (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P)

include hR hRP

/-- Without the corner `3` nothing leads to the near side of the finger from elsewhere. -/
theorem labelCount_to_near (hJ : (3 : ZMod 4) ∉ J) {z : Finset (Fin m)}
    (hz : IsBorderedGenerator p₀ low up z) (hzr : Reached s R z)
    (hx : ∀ k, 1 ≤ k → k ≤ R → near s R k ∉ x) :
    labelCount (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) J x
      (z.image (sideCrossing s R (near s R))) = 0 := by
  rw [labelCount, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun S _ hS => ?_),
    Nat.cast_zero]
  obtain ⟨hu, hc, hl⟩ := hS
  obtain ⟨hd, hL, -⟩ := levels_near s R hR hRP hu (isLocal_of_counted R hc)
    (three_notMem_of_labels R hJ hl)
  obtain ⟨i, hi, hi', hiz⟩ := exists_pt_of_reached s R hzr
  have := hd R le_rfl
  rw [hL, Finset.sum_sub_distrib, sum_side_self s R (isSide_near s R) hR hz hi hi' hiz le_rfl,
    if_pos hi', Finset.sum_eq_zero fun j hj => if_neg (hx j (Finset.mem_Icc.1 hj).1
      (Finset.mem_Icc.1 hj).2), multiplicity] at this
  split_ifs at this <;> omega

/-- Without the corner `3` nothing leads from the near side of the finger to a kept generator. -/
theorem labelCount_near_kept (hJ : (3 : ZMod 4) ∉ J) {z : Finset (Fin m)}
    (hz : IsBorderedGenerator p₀ low up z) (hzr : Reached s R z) (w : Finset (Fin (m + n))) :
    labelCount (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) J
      (z.image (sideCrossing s R (near s R))) (w.image (kept R)) = 0 := by
  rw [labelCount, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun S _ hS => ?_),
    Nat.cast_zero]
  obtain ⟨hu, hc, hl⟩ := hS
  have hloc := isLocal_of_counted R hc
  obtain ⟨hd, hL, -⟩ := levels_near s R hR hRP hu hloc (three_notMem_of_labels R hJ hl)
  obtain ⟨he, hM⟩ := levels_far s R hR hRP hu hloc
  obtain ⟨i, hi, hi', hiz⟩ := exists_pt_of_reached s R hzr
  have h1 := hd R le_rfl
  rw [hL, Finset.sum_sub_distrib, sum_side_kept s R (isSide_near s R) w le_rfl,
    sum_side_self s R (isSide_near s R) hR hz hi hi' hiz le_rfl, if_pos hi'] at h1
  have h2 := he R le_rfl
  rw [hM, Finset.sum_sub_distrib, sum_side_kept s R (isSide_far s R) w le_rfl,
    sum_side_other s R (isSide_far s R)
      (fun k j a b c d => far_ne_near s R a b c d) z le_rfl] at h2
  simp only [multiplicity] at h1 h2
  split_ifs at h1 h2 <;> omega

/-- **The counts without the corner `3` between kept generators** are those of the twisted code
with the face of the corner `2` marked. -/
theorem labelCount_kept (hsmall : HasSmallFaces p₀ edge P) (hJ : (3 : ZMod 4) ∉ J)
    (z w : Finset (Fin (m + n))) :
    labelCount (kept R (old n p₀)) (fingerEdge s R) (fingerMarked s R) J (z.image (kept R))
        (w.image (kept R)) =
      labelCount (old n p₀) s.twistEdge (twistMarkTwo s) J z w := by
  have hlab : ∀ T, pointLabels (kept R (old n p₀)) (spread s R T) = pointLabels (old n p₀) T :=
    fun T => Finset.ext fun j => by simp [pointLabels, mem_spread_kept]
  rw [labelCount, labelCount]
  congr 1
  refine (Finset.card_bij (fun T _ => spread s R T) (fun T hT => ?_)
    (fun T _ T' _ e => spread_injective s R e) fun S hS => ?_).symm
  · obtain ⟨-, hu, hc, hl⟩ := Finset.mem_filter.1 hT
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, isFaceUnion_spread s R hR hu,
      (isCountedPolygon_spread_iff s R hR hRP hu hsmall z w).2 hc, by rw [hlab, hl]⟩
  · obtain ⟨-, hu, hc, hl⟩ := Finset.mem_filter.1 hS
    have hloc := isLocal_of_counted R hc
    have h3 := three_notMem_of_labels R hJ hl
    obtain ⟨hd, hL, -⟩ := levels_near s R hR hRP hu hloc h3
    obtain ⟨he, hM⟩ := levels_far s R hR hRP hu hloc
    have hd' : ∀ k ≤ R,
        multiplicity S (besideCopy s R k) - multiplicity S (inFinger s R k) = 0 := fun k hk => by
      rw [hd k hk, Finset.sum_sub_distrib, sum_side_kept s R (isSide_near s R) w hk,
        sum_side_kept s R (isSide_near s R) z hk, sub_self]
    have he' : ∀ k ≤ R, multiplicity S (beyondFinger s R k) - multiplicity S (inFinger s R k) =
        multiplicity S (beyondFinger s R 0) := fun k hk => by
      rw [he k hk, Finset.sum_sub_distrib, sum_side_kept s R (isSide_far s R) w hk,
        sum_side_kept s R (isSide_far s R) z hk, sub_self, sub_zero]
    have hrows : RowsAgree s R S := by
      intro k hk
      have a := hd' R le_rfl
      have b := he' R le_rfl
      have c := hd' k hk
      have d := he' k hk
      rw [hL] at a
      rw [hM] at b
      simp only [multiplicity] at a b c d
      constructor <;> split_ifs at a b c d <;> first | omega | tauto
    obtain ⟨T, hT, rfl⟩ := exists_eq_spread s R hR hu hrows h3
    exact ⟨T, Finset.mem_filter.2 ⟨Finset.mem_univ _, hT,
      (isCountedPolygon_spread_iff s R hR hRP hT hsmall z w).1 hc, by rw [← hlab, hl]⟩, rfl⟩

end Near

include s in
/-- Marking the face of the corner `2` keeps the counts without that corner. -/
theorem labelCount_markTwo (hJ : (2 : ZMod 4) ∉ J) (u v : Finset (Fin m)) :
    labelCount p₀ edge (P ∪ faceOf edge (p₀, 2)) J u v = labelCount p₀ edge P J u v := by
  rw [labelCount, labelCount]
  congr 2
  refine Finset.filter_congr fun S _ => ⟨fun h => ⟨⟨h.1.1, fun d hd hP => h.1.2 d hd
    (Finset.mem_union_left _ hP)⟩, h.2⟩, fun h => ⟨⟨h.1.1, fun d hd hP => ?_⟩, h.2⟩⟩
  rcases Finset.mem_union.1 hP with hP | hP
  · exact h.1.2 d hd hP
  · refine hJ (h.2.2 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    exact GeometricTwist.faceOf_subset s.edge_edge h.1.1 hd
      ((mem_faceOf_comm s.edge_edge).1 hP)

end FloerTheory.BorderedUniqueness
