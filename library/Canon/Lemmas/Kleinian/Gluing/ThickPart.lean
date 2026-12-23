/-
Packing on a surface of bounded area.
-/
import Canon.Lemmas.Kleinian.Gluing.Cusp
import Canon.Lemmas.Kleinian.Gluing.ShortLoop

/-!
# Packing on a surface of bounded area

Balls about points that are moved at least `δ` and whose orbits keep the distance `δ` are disjoint
in the quotient, so on a surface of bounded area there are boundedly many such points.

## Main results

* `Kleinian.Gluing.volume_ball_pos`: balls have positive area.
* `Kleinian.Gluing.exists_card_le`: packing.
-/

open Metric Set MeasureTheory UpperHalfPlane
open scoped Pointwise ENNReal MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- Balls of the plane have positive area. -/
theorem volume_ball_pos (z : ℍ) {r : ℝ} (hr : 0 < r) : 0 < volume (ball z r) := by
  refine pos_iff_ne_zero.2 fun h => ?_
  obtain ⟨s, hs, hs'⟩ := TopologicalSpace.isOpen_iUnion_countable (fun w : ℍ => ball w r)
    fun w => isOpen_ball
  have hcov : (univ : Set ℍ) ⊆ ⋃ w ∈ s, ball w r := by
    rw [hs']
    exact fun w _ => mem_iUnion.2 ⟨w, mem_ball_self hr⟩
  have h0 : volume (univ : Set ℍ) = 0 := measure_mono_null hcov
    ((measure_biUnion_null_iff hs).2 fun w _ => by
      rw [volume_ball_eq w, ← volume_ball_eq z]; exact h)
  rw [volume_univ_upperHalfPlane] at h0
  exact ENNReal.top_ne_zero h0

/-- The action of a discrete group by isometries preserves the area. -/
instance smulInvariantMeasure_subgroup (Γ : Subgroup SL(2, ℝ)) :
    SMulInvariantMeasure Γ ℍ (volume : Measure ℍ) :=
  ⟨fun g _ hs => (SMulInvariantMeasure.measure_preimage_smul (μ := (volume : Measure ℍ))
    ((g : SL(2, ℝ)) : GL (Fin 2) ℝ) hs :)⟩

/-- A discrete group of isometries of the plane is countable. -/
theorem countable_subgroup_of_discrete (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] : Countable Γ := by
  refine Set.countable_coe_iff.2 ((countable_iUnion fun n : ℕ =>
    (finite_setOf_dist_le Γ UpperHalfPlane.I n).countable).mono fun g hg => ?_)
  exact mem_iUnion.2 ⟨_, hg, Nat.le_ceil _⟩

/-- Points moved at least `δ`, with orbits at mutual distance `δ`, are boundedly many. -/
theorem card_mul_volume_ball_le {G : Type*} [Group G] [Countable G] [MulAction G ℍ]
    [IsIsometricSMul G ℍ] [SMulInvariantMeasure G ℍ (volume : Measure ℍ)] {δ : ℝ} {F : Set ℍ}
    (hF : IsFundamentalDomain G F (volume : Measure ℍ)) {S : Finset ℍ}
    (hS : ∀ a ∈ S, ∀ g : G, g ≠ 1 → δ ≤ dist a (g • a))
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ g : G, δ ≤ dist a (g • b)) (z : ℍ) :
    S.card * volume (ball z (δ / 2)) ≤ volume F := by
  classical
  have hall : ∀ a ∈ S, ∀ b ∈ S, ∀ g : G, (a ≠ b ∨ g ≠ 1) →
      Disjoint (ball a (δ / 2)) (ball (g • b) (δ / 2)) := by
    intro a ha b hb g h
    refine ball_disjoint_ball ((add_halves δ).le.trans ?_)
    rcases eq_or_ne a b with rfl | hab
    · exact hS a ha g (h.resolve_left fun h' => h' rfl)
    · exact hsep a ha b hb hab g
  have hsum : volume (⋃ a ∈ S, ball a (δ / 2)) = S.card * volume (ball z (δ / 2)) := by
    rw [measure_biUnion_finset (fun a ha b hb hab => by
      simpa using hall a ha b hb 1 (Or.inl hab)) fun a _ => measurableSet_ball]
    simp [volume_ball_eq _ (δ / 2)]
  rw [← hsum]
  by_contra hlt
  obtain ⟨g, hg1, hd⟩ := hF.exists_ne_one_not_disjoint
    (S.measurableSet_biUnion fun a _ => measurableSet_ball).nullMeasurableSet (not_le.1 hlt)
  refine hd ?_
  rw [Set.disjoint_left]
  rintro _ ⟨u, hu, rfl⟩ hu'
  obtain ⟨b, hb, hub⟩ := mem_iUnion₂.1 hu
  obtain ⟨a, ha, hua⟩ := mem_iUnion₂.1 hu'
  exact Set.disjoint_left.1 (hall a ha b hb g (Or.inr hg1)) hua
    (show dist (g • u) (g • b) < δ / 2 by rw [dist_smul]; exact hub)

/-- **Packing**: on a surface of area at most `A`, points moved at least `δ` with orbits at mutual
distance `δ` are at most `N` in number, `N` depending on `A` and `δ` only. -/
theorem exists_card_le {A : ℝ≥0∞} (hA : A ≠ ∞) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (G : Type*) [Group G] [Countable G] [MulAction G ℍ] [IsIsometricSMul G ℍ]
      [SMulInvariantMeasure G ℍ (volume : Measure ℍ)] (F : Set ℍ),
      IsFundamentalDomain G F (volume : Measure ℍ) → volume F ≤ A → ∀ S : Finset ℍ,
      (∀ a ∈ S, ∀ g : G, g ≠ 1 → δ ≤ dist a (g • a)) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ g : G, δ ≤ dist a (g • b)) → S.card ≤ N := by
  set v := volume (ball UpperHalfPlane.I (δ / 2))
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (volume_ball_pos UpperHalfPlane.I (half_pos hδ)).ne' hA
  refine ⟨N, fun G _ _ _ _ _ F hF hFA S hS hsep => ?_⟩
  by_contra hlt
  have hle : (N : ℝ≥0∞) ≤ S.card := by exact_mod_cast (not_le.1 hlt).le
  exact absurd (hN.trans_le ((mul_le_mul_left hle v).trans
    ((card_mul_volume_ball_le hF hS hsep UpperHalfPlane.I).trans hFA))) (lt_irrefl A)

end Kleinian.Gluing

end
