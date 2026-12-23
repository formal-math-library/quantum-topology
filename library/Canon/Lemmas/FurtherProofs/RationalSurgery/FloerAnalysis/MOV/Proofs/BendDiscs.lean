/-
Discs in the two closed sides are pushed to the two closed sides of a bend.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.BendPush

/-!
# Discs beside a bend

The closed sides are pushed continuously into those of a bend, with nothing moved off its chart.
So a disc in a closed side, off a set which the chart misses and with boundary off the chart,
gives a disc with the same boundary in that closed side of the bend.  The two ovals of the bend
bound discs in its two closed sides.

## Main results

* `FloerAnalysis.MOV.exists_disc_lower`, `FloerAnalysis.MOV.exists_disc_upper`: pushed discs;
* `FloerAnalysis.MOV.exists_disc_oval_lower`, `FloerAnalysis.MOV.exists_disc_oval_upper`: the
  discs of the ovals.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery
open Canon Canon.BirthModel _root_.Bridge.Stable FurtherProofs.RationalSurgery.Bridge.Stable

variable {M : ClosedOrientedManifold 3} {K U V : Set M.carrier}
  {ψ : OpenPartialHomeomorph M.carrier Space} {σ : ℝ}

/-- A disc in the closure of a side off `K`, with boundary off the chart of a bend, is pushed
into the closure of the bend with the same boundary. -/
theorem exists_disc_lower (h : IsBendChart K U V ψ) (c : Circle → M.carrier)
    (hc : Disjoint ψ.source (range c))
    (hF : ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure U \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u) :
    ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure V \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u := by
  obtain ⟨F, hFr, hFc⟩ := hF
  obtain ⟨r, hr, hmap, hid, hrK⟩ := h.exists_pushDown
  refine ⟨⟨fun ζ => r (F ζ),
      hr.comp_continuous F.continuous fun ζ => (hFr (mem_range_self ζ)).1⟩,
    range_subset_iff.2 fun ζ => ?_, fun ζ u hu => ?_⟩
  · exact ⟨hmap (hFr (mem_range_self ζ)).1,
      fun hm => (hFr (mem_range_self ζ)).2 (hrK _ (hFr (mem_range_self ζ)).1 hm)⟩
  · show r (F ζ) = c u
    rw [hFc ζ u hu, hid _ (disjoint_right.1 hc (mem_range_self u))]

/-- A disc in the complement of a side off `K`, with boundary off the chart of a bend, is pushed
into the complement of the bend with the same boundary. -/
theorem exists_disc_upper (h : IsBendChart K U V ψ) (c : Circle → M.carrier)
    (hc : Disjoint ψ.source (range c))
    (hF : ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Uᶜ \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u) :
    ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Vᶜ \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = c u := by
  obtain ⟨F, hFr, hFc⟩ := hF
  obtain ⟨r, hr, hmap, hid, hrK⟩ := h.exists_pushUp
  refine ⟨⟨fun ζ => r (F ζ),
      hr.comp_continuous F.continuous fun ζ => (hFr (mem_range_self ζ)).1⟩,
    range_subset_iff.2 fun ζ => ?_, fun ζ u hu => ?_⟩
  · exact ⟨hmap (hFr (mem_range_self ζ)).1,
      fun hm => (hFr (mem_range_self ζ)).2 (hrK _ (hFr (mem_range_self ζ)).1 hm)⟩
  · show r (F ζ) = c u
    rw [hFc ζ u hu, hid _ (disjoint_right.1 hc (mem_range_self u))]

/-- An oval bounds the image of its disc, which lies in the chart on the side of its sign. -/
theorem exists_disc_oval (hb : closedBall 0 128 ⊆ ψ.target) {i : Fin 3}
    (hi : i = 1 ∧ σ = 1 ∨ i = 2 ∧ σ = -1) :
    ∃ F : C(closedBall (0 : ℂ) 1, M.carrier),
      (∀ ζ, F ζ ∈ ψ.source ∧ σ * height 1 (-1) 0 (ψ (F ζ)) ≤ 0) ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = ψ.symm (BendLevel.ovalLoop σ i u) := by
  have hσ : σ ^ 2 = 1 := by rcases hi with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have ht : ∀ z, ovalDisc σ i z ∈ ψ.target := fun z =>
    hb (mem_closedBall_zero_iff.2 ((norm_ovalDisc_le hσ i z).trans (by norm_num)))
  refine ⟨⟨fun ζ => ψ.symm (ovalDisc σ i ζ), ψ.continuousOn_symm.comp_continuous
      ((contDiff_ovalDisc σ i).continuous.comp continuous_subtype_val) fun ζ => ht ζ⟩,
    fun ζ => ⟨ψ.map_target (ht ζ), ?_⟩, fun ζ u hu => ?_⟩
  · show σ * height 1 (-1) 0 (ψ (ψ.symm (ovalDisc σ i ζ))) ≤ 0
    rw [ψ.right_inv (ht ζ)]
    exact (BendLevel.mul_height_ovalDisc_nonpos hi (mem_closedBall_zero_iff.1 ζ.2)).1
  · show ψ.symm (ovalDisc σ i ζ) = ψ.symm (ovalDisc σ i u)
    rw [hu]

/-- The first oval bounds a disc in the closure of the bend off `K`. -/
theorem exists_disc_oval_lower (h : IsBendChart K U V ψ) :
    ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ closure V \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = ψ.symm (BendLevel.ovalLoop 1 1 u) := by
  obtain ⟨F, hF, hFc⟩ := exists_disc_oval h.2.1 (σ := 1) (i := 1) (.inl ⟨rfl, rfl⟩)
  refine ⟨F, range_subset_iff.2 fun ζ => ⟨?_, disjoint_left.1 h.2.2.2.2 (hF ζ).1⟩, hFc⟩
  rw [mem_closure_iff_nonpos h.1 (contDiff_height 1 (-1) 0)
    (fun p hp => fderiv_height_ne_zero hp) (fun z hz => (h.2.2.1 z hz).2) (hF ζ).1]
  simpa using (hF ζ).2

/-- The second oval bounds a disc in the complement of the bend off `K`. -/
theorem exists_disc_oval_upper (h : IsBendChart K U V ψ) :
    ∃ F : C(closedBall (0 : ℂ) 1, M.carrier), range F ⊆ Vᶜ \ K ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = ψ.symm (BendLevel.ovalLoop (-1) 2 u) := by
  obtain ⟨F, hF, hFc⟩ := exists_disc_oval h.2.1 (σ := -1) (i := 2) (.inr ⟨rfl, rfl⟩)
  refine ⟨F, range_subset_iff.2 fun ζ => ⟨?_, disjoint_left.1 h.2.2.2.2 (hF ζ).1⟩, hFc⟩
  rw [mem_compl_iff, (h.2.2.1 _ (hF ζ).1).2, not_lt]
  simpa using (hF ζ).2

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
