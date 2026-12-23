/-
Exchanging two stars in the lower half plane.
-/
import Canon.Lemmas.Jordan.ConvexCell
import Canon.Lemmas.Jordan.StarExchange

/-!
# Exchanging two stars in the lower half plane

## Main results

* `Jordan.exists_homeomorph_star_halfPlane`
-/

open Set Metric

namespace Jordan

/-- **Exchanging two stars in the lower half plane.** Two stars in the lower half plane with the
same feet on the real axis are carried onto each other by a homeomorphism of the plane which fixes
the upper half plane. -/
theorem exists_homeomorph_star_halfPlane {ι : Type*} [Finite ι] {c c' : ℂ} {q : ι → ℂ}
    {a a' : ι → Set ℂ} (hq : ∀ j, (q j).im = 0) (hinj : Function.Injective q) (hc : c.im < 0)
    (ha : ∀ j, IsArc (a j) c (q j)) (hsub : ∀ j, ∀ z ∈ a j, z ≠ q j → z.im < 0)
    (hd : ∀ i j, i ≠ j → a i ∩ a j = {c}) (hc' : c'.im < 0) (ha' : ∀ j, IsArc (a' j) c' (q j))
    (hsub' : ∀ j, ∀ z ∈ a' j, z ≠ q j → z.im < 0) (hd' : ∀ i j, i ≠ j → a' i ∩ a' j = {c'}) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ z, 0 ≤ z.im → H z = z) ∧ H c = c' ∧ ∀ j, H '' a j = a' j := by
  have hcpt : IsCompact ({c, c'} ∪ ⋃ j, (a j ∪ a' j)) :=
    ((finite_singleton c').insert c).isCompact.union
      (isCompact_iUnion fun j => (ha j).isCompact.union (ha' j).isCompact)
  obtain ⟨R, hR⟩ := hcpt.isBounded.subset_ball (0 : ℂ)
  have hR0 : 0 < R := dist_nonneg.trans_lt (mem_ball.1 (hR (Or.inl (Or.inl rfl))))
  set C : Set ℂ := closedBall 0 R ∩ {z | z.im ≤ 0} with hC
  have hint : interior C = ball 0 R ∩ {z | z.im < 0} := by
    rw [hC, interior_inter, interior_closedBall _ hR0.ne', Complex.interior_setOfPred_im_le]
  have hconv : Convex ℝ C := (convex_closedBall 0 R).inter (convex_halfSpace_im_le 0)
  have hCc : IsCompact C := (isCompact_closedBall 0 R).inter_right
    (isClosed_le Complex.continuous_im continuous_const)
  have hne : (interior C).Nonempty := hint ▸ ⟨c, hR (Or.inl (Or.inl rfl)), hc⟩
  have hin : inside (frontier C) = ball 0 R ∩ {z | z.im < 0} :=
    (inside_frontier_of_convex hconv hCc hne).trans hint
  have hball : ∀ j, a j ∪ a' j ⊆ ball 0 R := fun j =>
    (subset_iUnion (fun j => a j ∪ a' j) j).trans (subset_union_right.trans hR)
  have hqJ : ∀ j, q j ∈ frontier C := fun j => by
    rw [hCc.isClosed.frontier_eq, hint]
    have h1 := hball j (Or.inl (ha j).right_mem)
    exact ⟨⟨ball_subset_closedBall h1, (hq j).le⟩, fun h2 => (hq j).not_lt h2.2⟩
  have hsubJ : ∀ (b : ι → Set ℂ) j, b j ⊆ a j ∪ a' j → (∀ z ∈ b j, z ≠ q j → z.im < 0) →
      b j ⊆ inside (frontier C) ∪ {q j} := fun b j h1 h2 z hz => by
    by_cases hzq : z = q j
    · exact Or.inr hzq
    · exact Or.inl (hin ▸ ⟨hball j (h1 hz), h2 z hz hzq⟩)
  obtain ⟨H, hH, hHc, hHa⟩ :=
    (isJordanCurve_frontier_of_convex hconv hCc hne).exists_homeomorph_star hqJ hinj
      (hin ▸ ⟨hR (Or.inl (Or.inl rfl)), hc⟩) ha
      (fun j => hsubJ a j subset_union_left (hsub j)) hd
      (hin ▸ ⟨hR (Or.inl (Or.inr rfl)), hc'⟩) ha'
      (fun j => hsubJ a' j subset_union_right (hsub' j)) hd'
  exact ⟨H, fun z hz => hH z fun h => (hin ▸ h).2.not_ge hz, hHc, hHa⟩

end Jordan
