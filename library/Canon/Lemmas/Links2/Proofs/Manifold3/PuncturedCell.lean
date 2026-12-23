/-
Round balls with smaller round balls removed, and the official punctured 3-cells.
-/
import Canon.Manifold3.PuncturedCell
import Canon.Other.Proofs.Lemmas.Manifold.RoundRegion

/-!
# Punctured 3-cells

The proofs use `Canon.RoundRegion`, a round ball of `ℝ³` with finitely many smaller balls in it
whose closures are disjoint, and the closed region `Canon.RoundRegion.closed` that is left when the
small balls are removed.  The closed regions of the unit ball are exactly the models of the official
`Manifold3.IsPuncturedCell`, and the spaces homeomorphic to a closed region are exactly the official
punctured 3-cells.

## Main results

* `Published2.Links.PuncturedCell.exists_closed_eq_iff`: which subsets of `ℝ³` are closed regions of
  the unit ball.
* `Published2.Links.PuncturedCell.isPuncturedCell_iff`: punctured 3-cells are the spaces
  homeomorphic to closed regions.
-/

open Metric

namespace Published2.Links.PuncturedCell

/-- A closed ball inside the open unit ball has its radius and the distance of its centre from the
origin adding up to less than one. -/
private theorem add_dist_lt_one {a : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 ≤ r)
    (h : closedBall a r ⊆ ball 0 1) : r + dist a 0 < 1 := by
  obtain ⟨u, hu, ha⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧ a = ‖a‖ • u := by
    rcases eq_or_ne a 0 with rfl | ha
    · obtain ⟨u, hu⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 3)) zero_le_one
      exact ⟨u, hu, by simp⟩
    · exact ⟨‖a‖⁻¹ • a, norm_smul_inv_norm (𝕜 := ℝ) ha,
        (smul_inv_smul₀ (norm_ne_zero_iff.2 ha) a).symm⟩
  have hx : a + r • u ∈ closedBall a r := by
    rw [mem_closedBall, dist_self_add_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hr]
  have := h hx
  rw [mem_ball_zero_iff, ha, ← add_smul, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (by positivity)] at this
  rwa [dist_zero_right, add_comm]

/-- A subset of `ℝ³` is the closed region of a system of round balls whose large ball is the unit
ball exactly when it is one of the models of the official punctured 3-cells: the closed unit ball
without finitely many open balls whose closures are disjoint closed balls in the open unit ball. -/
theorem exists_closed_eq_iff (S : Set (EuclideanSpace ℝ (Fin 3))) :
    (∃ R : Canon.RoundRegion, R.centre = 0 ∧ R.radius = 1 ∧ R.closed = S) ↔
      ∃ (n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) (r : Fin n → ℝ),
        (∀ j, 0 < r j) ∧ (∀ j, closedBall (a j) (r j) ⊆ ball 0 1) ∧
          Pairwise (fun i j => Disjoint (closedBall (a i) (r i)) (closedBall (a j) (r j))) ∧
          S = closedBall 0 1 \ ⋃ j, ball (a j) (r j) := by
  constructor
  · rintro ⟨⟨n, c, ρ, a, r, hρ, hr, hin, hap⟩, rfl, rfl, rfl⟩
    exact ⟨n, a, r, hr, fun j => closedBall_subset_ball' (hin j), fun i j hij =>
      (disjoint_closedBall_closedBall_iff (hr i).le (hr j).le).2 (hap i j hij), rfl⟩
  · rintro ⟨n, a, r, hr, hin, hd, rfl⟩
    exact ⟨⟨n, 0, 1, a, r, one_pos, hr, fun j => add_dist_lt_one (hr j).le (hin j), fun i j hij =>
      (disjoint_closedBall_closedBall_iff (hr i).le (hr j).le).1 (hd hij)⟩, rfl, rfl, rfl⟩

/-- Every closed region is homeomorphic to one of the unit ball. -/
private theorem exists_homeomorph_unit (R : Canon.RoundRegion) :
    ∃ R' : Canon.RoundRegion, R'.centre = 0 ∧ R'.radius = 1 ∧ Nonempty (R.closed ≃ₜ R'.closed) := by
  have hρ := R.radius_pos
  let h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (Homeomorph.subRight R.centre).trans (Homeomorph.smulOfNeZero R.radius⁻¹ (inv_ne_zero hρ.ne'))
  have hh : ∀ x y, dist (h x) (h y) = dist x y / R.radius := fun x y => by
    show dist (R.radius⁻¹ • (x - R.centre)) (R.radius⁻¹ • (y - R.centre)) = _
    rw [dist_smul₀, dist_sub_right, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_eq_div]
  have h0 : h R.centre = 0 := by
    show R.radius⁻¹ • (R.centre - R.centre) = 0
    rw [sub_self, smul_zero]
  have hc : ∀ x, dist (h x) 0 = dist x R.centre / R.radius := fun x => by rw [← h0, hh]
  let R' : Canon.RoundRegion :=
    { numHoles := R.numHoles
      centre := 0
      radius := 1
      holeCentre := fun i => h (R.holeCentre i)
      holeRadius := fun i => R.holeRadius i / R.radius
      radius_pos := one_pos
      holeRadius_pos := fun i => div_pos (R.holeRadius_pos i) hρ
      inside := fun i => by rw [hc, ← add_div, div_lt_one hρ]; exact R.inside i
      apart := fun i j hij => by rw [hh, ← add_div]; gcongr; exact R.apart i j hij }
  refine ⟨R', rfl, rfl, ⟨h.sets ?_⟩⟩
  ext x
  rw [Set.mem_preimage, R.mem_closed, R'.mem_closed]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · show _ ↔ dist (h x) 0 ≤ 1
    rw [hc, div_le_one hρ]
  · show _ ↔ R.holeRadius i / R.radius ≤ dist (h x) (h (R.holeCentre i))
    rw [hh, div_le_div_iff_of_pos_right hρ]

/-- The official punctured 3-cells are exactly the spaces that are homeomorphic to the closed region
of a system of round balls, in every universe. -/
theorem isPuncturedCell_iff (X : Type*) [TopologicalSpace X] :
    Manifold3.IsPuncturedCell X ↔ ∃ R : Canon.RoundRegion, Nonempty (X ≃ₜ R.closed) := by
  constructor
  · rintro ⟨n, a, r, hr, hin, hd, ⟨e⟩⟩
    obtain ⟨R, -, -, hR⟩ := (exists_closed_eq_iff _).2 ⟨n, a, r, hr, hin, hd, rfl⟩
    exact ⟨R, ⟨e.trans (Homeomorph.setCongr hR.symm)⟩⟩
  · rintro ⟨R, ⟨e⟩⟩
    obtain ⟨R', h0, h1, ⟨f⟩⟩ := exists_homeomorph_unit R
    obtain ⟨n, a, r, hr, hin, hd, hS⟩ := (exists_closed_eq_iff R'.closed).1 ⟨R', h0, h1, rfl⟩
    exact ⟨n, a, r, hr, hin, hd, ⟨(e.trans f).trans (Homeomorph.setCongr hS)⟩⟩

end Published2.Links.PuncturedCell
