import Canon.Lemmas.FurtherNotions.SingularManifold.Body
import Canon.Lemmas.FurtherNotions.SingularManifold.Double

/-!
# The coordinates of a stratum

The coordinates of a point of a stratum are the distances from the deeper strata, its own body
coordinates and, near a deeper stratum, the body coordinates of the point beneath.
-/

open Bundle HigherBord Set Function Real

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

/-- `1` below `a`, `0` above `2 a` -/
noncomputable def cutOff (a r : ℝ) : ℝ := 1 - smoothTransition ((r - a) / a)

/-- The cut-off function is smooth. -/
theorem contDiff_cutOff {a : ℝ} : ContDiff ℝ ∞ (cutOff a) :=
  contDiff_const.sub (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const a))

/-- The cut-off function is `1` up to `a`. -/
theorem cutOff_of_le {a r : ℝ} (ha : 0 < a) (h : r ≤ a) : cutOff a r = 1 := by
  rw [cutOff, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le), sub_zero]

/-- The cut-off function is `0` from `2 a` on. -/
theorem cutOff_of_two_mul_le {a r : ℝ} (ha : 0 < a) (h : 2 * a ≤ r) : cutOff a r = 0 := by
  rw [cutOff, smoothTransition.one_of_one_le ((one_le_div ha).2 (by linarith)), sub_self]

/-- The cut-off function is bounded by `1`. -/
theorem abs_cutOff_le {a r : ℝ} : |cutOff a r| ≤ 1 := by
  unfold cutOff
  rw [abs_of_nonneg (sub_nonneg.2 (smoothTransition.le_one _))]
  linarith [smoothTransition.nonneg ((r - a) / a)]

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable (C : S.CollarSystem) (β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ)

open Classical in
/-- The body coordinates of the stratum `j` that come from the deeper stratum of codimension
`i + 1`. -/
noncomputable def part (i : Fin k) (j : Fin (k + 1)) (y : S.Stratum j) : ℕ → ℝ :=
  if hne : Nonempty (S.Stratum i.succ) then
    cutOff C.a (C.height i j y) • β i.succ (C.foot i j hne y) else 0

/-- The coordinates of a point of the stratum `j`. -/
noncomputable def profile (j : Fin (k + 1)) (y : S.Stratum j) : ℕ → ℝ :=
  β j y + ∑ i : Fin k, if (j : ℕ) ≤ i then
    Pi.single (radialCoord k i) (levelOff C.a (C.height i j y)) + C.part β i j y else 0

variable {C β} {r : ℕ} (B : C.IsBody r β) {i : Fin k} {j : Fin (k + 1)} {y : S.Stratum j} {q : ℕ}

include B

/-- The body coordinates of a stratum are in its block. -/
theorem IsBody.eq_zero {c : Fin (k + 1)} {x : S.Stratum c} (h : ¬ IsBlock k c q) : β c x q = 0 := by
  by_contra h0
  exact h (B.block c x q h0).1

/-- The coordinates that come from a deeper stratum are in its block. -/
theorem IsBody.part_eq_zero (h : ¬ IsBlock k ((i : ℕ) + 1) q) : C.part β i j y q = 0 := by
  unfold part
  split_ifs with hne
  · rw [Pi.smul_apply, B.eq_zero h, smul_zero]
  · rfl

/-- The radial coordinates are the levelled distances. -/
theorem IsBody.profile_radial (h : (j : ℕ) ≤ i) :
    C.profile β j y (radialCoord k i) = levelOff C.a (C.height i j y) := by
  have h0 : ∀ c, ¬ IsBlock k c (radialCoord k i) := fun c hc => hc.ne_radialCoord i rfl
  rw [profile, Pi.add_apply, B.eq_zero (h0 _), zero_add, Finset.sum_apply,
    Finset.sum_eq_single i, if_pos h, Pi.add_apply, Pi.single_eq_same, B.part_eq_zero (h0 _),
    add_zero]
  · intro i' _ hne
    split_ifs
    · rw [Pi.add_apply, Pi.single_eq_of_ne fun e => hne (eq_of_radialCoord_eq e).symm,
        B.part_eq_zero (h0 _), add_zero]
    · rfl
  · exact fun h => absurd (Finset.mem_univ i) h

/-- In the block of the stratum the coordinates are its body coordinates. -/
theorem IsBody.profile_self (h : IsBlock k j q) : C.profile β j y q = β j y q := by
  rw [profile, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
  intro i _
  split_ifs with hi
  · rw [Pi.add_apply, Pi.single_eq_of_ne (h.ne_radialCoord i), zero_add]
    exact B.part_eq_zero fun h' => by
      have := h.unique h'
      omega
  · rfl

/-- In the block of a deeper stratum the coordinates are those that come from it. -/
theorem IsBody.profile_block (h : (j : ℕ) ≤ i) (hq : IsBlock k ((i : ℕ) + 1) q) :
    C.profile β j y q = C.part β i j y q := by
  rw [profile, Pi.add_apply, B.eq_zero, zero_add, Finset.sum_apply, Finset.sum_eq_single i,
    if_pos h, Pi.add_apply, Pi.single_eq_of_ne (hq.ne_radialCoord i), zero_add]
  · intro i' _ hne
    split_ifs
    · rw [Pi.add_apply, Pi.single_eq_of_ne (hq.ne_radialCoord i'), zero_add]
      exact B.part_eq_zero fun h' => hne (Fin.ext (by have := hq.unique h'; omega))
    · rfl
  · exact fun h => absurd (Finset.mem_univ i) h
  · intro h'
    have := hq.unique h'
    omega

/-- The coordinates are those of the stratum. -/
theorem IsBody.profile_eq_zero (h : q ∉ stratumCoords k j) : C.profile β j y q = 0 := by
  have h0 : ∀ c, (j : ℕ) ≤ c → ¬ IsBlock k c q := fun c hc hb =>
    h (hb.mem_stratumCoords_iff.2 hc)
  rw [profile, Pi.add_apply, B.eq_zero (h0 _ le_rfl), zero_add, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · rw [Pi.add_apply, B.part_eq_zero (h0 _ (by omega)), add_zero, Pi.single_eq_of_ne]
    rintro rfl
    exact h ((ConeSpace.radialCoord_mem_stratumCoords_iff i j).2 hi)
  · rfl

/-- The coordinates are finitely many. -/
theorem IsBody.profile_eq_zero_of_le (h : r ≤ q) : C.profile β j y q = 0 := by
  have h0 : ∀ c (x : S.Stratum c), β c x q = 0 := fun c x => by
    by_contra h1
    exact absurd (B.block c x q h1).2 (not_lt.2 h)
  rw [profile, Pi.add_apply, h0, zero_add, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · rw [Pi.add_apply, Pi.single_eq_of_ne, zero_add]
    · unfold part
      split_ifs
      · rw [Pi.smul_apply, h0, smul_zero]
      · rfl
    · have := (radialCoord_lt (i := i)).trans_le (B.le.trans h)
      exact this.ne'
  · rfl

end ConeMaps.CollarSystem

end CobordismSingularities
