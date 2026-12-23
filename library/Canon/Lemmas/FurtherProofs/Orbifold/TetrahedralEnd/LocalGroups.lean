/-
The local groups of the link of a tetrahedral point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.NearlyDouble
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Stabilisers
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.RoundFrame

/-!
# Local groups of the quotient by even sign changes

The even sign changes which keep a point of the three-sphere are one, two or four, and there are
four only at the eight points on the axes.

## Main result

* `FurtherProofs.Orbifold.TetrahedralEnd.isNearlyDouble`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

namespace TetrahedralEnd

open StatementNotions.Berger (S3)

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one action

/-- The four coordinates of a unit quaternion. -/
private def coord (x : S3) : EuclideanSpace ℝ (Fin 4) := Quaternion.linearIsometryEquivTuple x

/-- The sign of a coordinate. -/
private def coordSign (k : Fin 4) (g : ℤˣ × ℤˣ × ℤˣ) : ℤˣ :=
  g.1 * ![1, g.2.2, g.2.1, g.2.1 * g.2.2] k

private theorem coord_smul (g : ℤˣ × ℤˣ × ℤˣ) (x : S3) (k : Fin 4) :
    coord (g • x) k = (coordSign k g : ℤ) * coord x k := by
  have h1 : coord (g • x) = Quaternion.linearIsometryEquivTuple (signs g x) := rfl
  rw [h1, signs_apply, coord]
  fin_cases k <;> simp [coordSign, signTurn_apply, mul_assoc] <;> rfl

private theorem sum_sq_coord (x : S3) : ∑ k, coord x k ^ 2 = 1 := by
  have h1 : ‖coord x‖ = 1 := (LinearIsometryEquiv.norm_map _ _).trans (norm_eq_of_mem_sphere x)
  simpa [h1] using (EuclideanSpace.real_norm_sq_eq (coord x)).symm

private theorem coordSign_eq_one {g : ℤˣ × ℤˣ × ℤˣ} {x : S3} (hg : g • x = x) {k : Fin 4}
    (hk : coord x k ≠ 0) : coordSign k g = 1 := by
  have h1 := coord_smul g x k
  rw [hg] at h1
  obtain h2 | h2 := Int.units_eq_one_or (coordSign k g)
  · exact h2
  · rw [h2] at h1
    exact absurd (by simpa [self_eq_neg] using h1) hk

variable {X : Type*} [TopologicalSpace X] {p : S3 → X}
  (h : IsFiniteQuotient (𝓡 3) (ℤˣ × ℤˣ × ℤˣ) p) [MeasurableSpace S3] [BorelSpace S3]

/-- **The link of a tetrahedral point** has local groups of order four at the four vertices of the
tetrahedron, and of order two along its edges. -/
theorem isNearlyDouble : letI := h.orbifoldSpace; IsNearlyDouble (𝓡 3) X := by
  let _ := h.orbifoldSpace
  have h0 (y : S3) {S : Finset (ℤˣ × ℤˣ × ℤˣ)} (hS : ∀ g, g • y = y → g ∈ S) :
      Nat.card (MulAction.stabilizer (ℤˣ × ℤˣ × ℤˣ) y) ≤ S.card :=
    (Nat.card_coe_set_eq _).trans_le ((ncard_le_ncard (t := S) fun g hg => hS g hg).trans_eq
      (ncard_coe_finset S))
  have h1 (y : S3) {k l : Fin 4} (hkl : k ≠ l) (hk : coord y k ≠ 0) (hl : coord y l ≠ 0) :
      Nat.card (MulAction.stabilizer (ℤˣ × ℤˣ × ℤˣ) y) ∣ 2 := by
    have h2 : ∀ k l : Fin 4, k ≠ l →
        (Finset.univ.filter fun g => coordSign k g = 1 ∧ coordSign l g = 1).card = 2 := by decide
    have h3 := (h0 y fun g hg => Finset.mem_filter.2 ⟨Finset.mem_univ g, coordSign_eq_one hg hk,
      coordSign_eq_one hg hl⟩).trans_eq (h2 k l hkl)
    have h4 := Nat.card_pos (α := MulAction.stabilizer (ℤˣ × ℤˣ × ℤˣ) y)
    interval_cases Nat.card (MulAction.stabilizer (ℤˣ × ℤˣ × ℤˣ) y) <;> norm_num
  have h2 (y : S3) : ∃ k, coord y k ≠ 0 := by
    by_contra! h2
    simpa [h2] using sum_sq_coord y
  refine ⟨h.isSharp, fun (y : S3) => (h.hasOrderAt y).of_dvd ?_,
    p '' {y | ∀ k, coord y k ∈ ({-1, 0, 1} : Set ℝ)}, .image _ ?_, fun (y : S3) hy => ?_⟩
  · obtain ⟨k, hk⟩ := h2 y
    have h3 : ∀ k : Fin 4, (Finset.univ.filter fun g => coordSign k g = 1).card = 4 := by decide
    have h4 := (h0 y fun g hg => Finset.mem_filter.2 ⟨Finset.mem_univ g,
      coordSign_eq_one hg hk⟩).trans_eq (h3 k)
    have h5 := Subgroup.card_subgroup_dvd_card (MulAction.stabilizer (ℤˣ × ℤˣ × ℤˣ) y)
    rw [show Nat.card (ℤˣ × ℤˣ × ℤˣ) = 8 by rw [Nat.card_eq_fintype_card]; rfl] at h5
    interval_cases Nat.card (MulAction.stabilizer (ℤˣ × ℤˣ × ℤˣ) y) <;> omega
  · refine Finite.of_finite_image (f := fun y k => coord y k)
      ((Set.Finite.pi' fun _ : Fin 4 => toFinite ({-1, 0, 1} : Set ℝ)).subset ?_) fun y _ z _ e =>
        Subtype.ext (Quaternion.linearIsometryEquivTuple.injective (PiLp.ext fun k => congrFun e k))
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  · obtain ⟨k, hk⟩ : ∃ k, coord y k ∉ ({-1, 0, 1} : Set ℝ) := by
      by_contra! h3
      exact hy ⟨y, h3, rfl⟩
    obtain ⟨l, hlk, hl⟩ : ∃ l ≠ k, coord y l ≠ 0 := by
      by_contra! h3
      have h4 := sum_sq_coord y
      rw [Finset.sum_eq_single k (fun l _ hl => by rw [h3 l hl]; norm_num) (by simp)] at h4
      obtain h5 | h5 := sq_eq_one_iff.1 h4 <;> simp [h5] at hk
    exact hasOrderAt_two_iff.1 ((h.hasOrderAt y).of_dvd
      (h1 y hlk.symm (fun h3 => hk (by simp [h3])) hl))

end TetrahedralEnd

end FurtherProofs.Orbifold
