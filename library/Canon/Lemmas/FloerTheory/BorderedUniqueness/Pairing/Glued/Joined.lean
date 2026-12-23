/-
The curves of a glued diagram as the pair of its cells.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.NeckRays

/-!
# Arcs joined in the neck

The two families of the cell pair of a glued diagram are the circles of the glued surface.  Two
sets on them off the crossings, reaching the half points of mirror rays in the two pieces, are
joined by the curve of the neck between these rays.

## Main results

* `FloerTheory.BorderedUniqueness.union_gluedPair`: the families.
* `FloerTheory.BorderedUniqueness.exists_joined`: the join.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
  FloerTheory.BorderedPairing

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {W : PointedMatchedCircle k} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (hd : 0 < L.genus + H.genus)

/-- The families of the cell pair are the lower and the upper circles. -/
theorem union_gluedPair :
    (gluedPair L H hd).union false = circleSet (lowerCircle L H) ∧
      (gluedPair L H hd).union true = circleSet (upperCircle L H) :=
  ⟨(show (gluedPair L H hd).union false = circleSet (lowerCircle L H ∘ lowerIndex L H) from rfl).trans
      (circleSet_comp _ (lowerIndex L H)),
    (show (gluedPair L H hd).union true = circleSet (upperCircle L H ∘ upperIndex L H) from rfl).trans
      (circleSet_comp _ (upperIndex L H))⟩

/-- The points off both families are the complement of the circles of the glued surface. -/
theorem off_gluedPair :
    (gluedPair L H hd).off =
      (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ := by
  ext y
  rw [(gluedPair L H hd).mem_off_iff, Bool.forall_bool, (union_gluedPair L H hd).1,
    (union_gluedPair L H hd).2]
  exact not_or.symm

/-- **Arcs joined in the neck.** -/
theorem exists_joined (q : Fin (4 * k)) {A B : Set (GluedSurface L H)}
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAs : A ⊆ ((gluedPair L H hd).union false ∪ (gluedPair L H hd).union true) \
      (gluedPair L H hd).crossings)
    (hBs : B ⊆ ((gluedPair L H hd).union false ∪ (gluedPair L H hd).union true) \
      (gluedPair L H hd).crossings)
    (ha : left L H (rayPoint L q (1 / 2)) ∈ A) (hb : right L H (rayPoint H q.rev (1 / 2)) ∈ B) :
    ∃ C : Set (GluedSurface L H), IsPreconnected C ∧
      C ⊆ ((gluedPair L H hd).union false ∪ (gluedPair L H hd).union true) \
        (gluedPair L H hd).crossings ∧ A ⊆ C ∧ B ⊆ C := by
  set N := (fun r => neckPoint L H q r) '' Icc (1 / 8 : ℝ) (1 / 2)
  have hN : IsPreconnected N := isPreconnected_Icc.image _
    ((continuousOn_neckAt L H (contDiff_neckAngle L H q).continuous).mono fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hNs : N ⊆ ((gluedPair L H hd).union false ∪ (gluedPair L H hd).union true) \
      (gluedPair L H hd).crossings := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨.inl ((union_gluedPair L H hd).1 ▸ neckPoint_mem_lower (H₁ := L) (H₂ := H) q hr), fun h => ?_⟩
    exact neckPoint_notMem_upper L H q ⟨by linarith [hr.1], by linarith [hr.2]⟩
      ((union_gluedPair L H hd).2 ▸ h.2)
  have hl : left L H (rayPoint L q (1 / 2)) ∈ N :=
    ⟨1 / 2, right_mem_Icc.2 (by norm_num), neckPoint_eq_left L H q (by norm_num)⟩
  have hr : right L H (rayPoint H q.rev (1 / 2)) ∈ N :=
    ⟨1 / 8, left_mem_Icc.2 (by norm_num), by
      show neckPoint L H q (1 / 8) = _
      rw [neckPoint_eq_right L H q ⟨by norm_num, by norm_num⟩]
      norm_num⟩
  exact ⟨A ∪ N ∪ B, (hA.union _ ha hl hN).union _ (.inr hr) hb hB,
    union_subset (union_subset hAs hNs) hBs, fun y hy => .inl (.inl hy), subset_union_right⟩

end FloerTheory.BorderedUniqueness

end
