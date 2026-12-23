/-
The plats of two trivial tangles and the maps that extend over one of them.
-/
import Canon.Lemmas.TwoBridgeCover.Glue
import Canon.Published3.Tangle.TangleGluing

/-!
# Plats with two bridges as unions of official tangles

The proofs about two-bridge links use the trivial tangle `ballChords` of two chords of the ball, the
homeomorphisms of the sphere that extend over it, and the plat of two homeomorphisms `u` and `l` of
the ball, which place the chords in the two halves of the 3-sphere.  The official notions are
`Published3.ExtendsOverTangle` and `Published3.tangleUnion`.  The halves of the 3-sphere belong to
the two signs of the third coordinate in the proofs and of the fourth one in the official notion.

## Main results

* `Published3.Links.TwoBridgePlat.extendsOverBall_iff`: the maps that extend over the two chords.
* `Published3.Links.TwoBridgePlat.plat_eq`: the plat is the official union of the two tangles after
  the exchange of the last two coordinates.
* `Published3.Links.TwoBridgePlat.plat_eq_rotation`: a rotation takes the plat to the official union
  with the two halves exchanged.
-/

open Metric Set Knot.TwoBridgeCover

namespace Published3.Links.TwoBridgePlat

/-- **The maps of the proofs that extend over the ball with its two chords are those that extend
over the official tangle** formed by the chords. -/
theorem extendsOverBall_iff (A : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ExtendsOverBall A ↔ ExtendsOverTangle ballChords A :=
  exists_congr fun _ => and_congr_left' (forall_congr' fun _ => Subtype.ext_iff)

/-- The exchange of the last two coordinates of the 3-sphere. -/
noncomputable def swapLast : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (2 : Fin 4) 3)).toHomeomorph.subtype
    fun x => by simp

/-- A point belongs to a plat when it lies over the first tangle in the half where the third
coordinate is not negative, or over the second one in the other half. -/
theorem mem_plat_iff (u l : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ plat u l ↔ 0 ≤ x.1 2 ∧ ballProj x ∈ u '' ballChords ∨
      x.1 2 ≤ 0 ∧ ballProj x ∈ l '' ballChords := by
  refine or_congr ⟨?_, fun h => ⟨_, h.2, hemisphere_ballProj _ (by simpa using h.1)⟩⟩
    ⟨?_, fun h => ⟨_, h.2, hemisphere_ballProj _ (by simpa using h.1)⟩⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨by simp [hemisphere_apply_two], by rwa [ballProj_hemisphere]⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨by simp [hemisphere_apply_two], by rwa [ballProj_hemisphere]⟩

/-- **The plat of two homeomorphisms of the ball is the official union of the two tangles** that
they make of the chords, after the exchange of the last two coordinates. -/
theorem plat_eq (u l : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    plat u l = swapLast ⁻¹' tangleUnion (u '' ballChords) (l '' ballChords) := by
  ext x
  have h : sphereFold (swapLast x) = ballProj x := Subtype.ext (by ext i; fin_cases i <;> rfl)
  rw [mem_plat_iff, ← h]
  rfl

/-- A rotation by a quarter turn takes the plat to the official union of the two tangles in the
opposite halves of the sphere. -/
theorem plat_eq_rotation (u l : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
    closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    plat u l = lastTurn (-(Real.pi / 2)) ⁻¹' tangleUnion (l '' ballChords) (u '' ballChords) := by
  ext x
  have h : sphereFold (lastTurn (-(Real.pi / 2)) x) = ballProj x := Subtype.ext (by
    ext i
    fin_cases i <;> simp [sphereFold, lastTurn, ballProj])
  have h3 : (lastTurn (-(Real.pi / 2)) x).1 (Fin.last 3) = -x.1 2 := by
    simp [lastTurn, Fin.last]
  rw [mem_plat_iff, ← h, mem_preimage, tangleUnion, mem_ofPred_eq, h3, neg_nonneg, neg_nonpos,
    or_comm]

end Published3.Links.TwoBridgePlat
