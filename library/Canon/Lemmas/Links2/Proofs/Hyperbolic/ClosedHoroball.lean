/-
The closed horoballs of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.HoroballNest
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Margin
import Canon.Published2.Horoball

/-!
# Closed horoballs: the proofs' version and the official one

The proofs describe a closed horoball `Canon.closedHoroball g h i` by the matrix `g i` that carries
the regions above horizontal planes to it and by a height `h i`. The official notion is the
predicate `Published2.Horoball.IsClosedHoroball` on sets, about a given point at infinity. For
positive heights the sets of the proofs are the official closed horoballs about the images of `∞`,
and every official closed horoball is one of them. For other heights the set of the proofs is the
whole space, which is no horoball.
-/

open Hyperbolic Set
open scoped MatrixGroups OnePoint

namespace Published2.Links.ClosedHoroball

open Hyperbolic.UpperHalfSpace (toOther toOther_smul)
open Published2.Horoball (IsClosedHoroball)

variable {ι : Type*} {g : ι → SL(2, ℂ)} {h : ι → ℝ} {i : ι}

/-- In the official model the closed horoball of the proofs is the image of a closed region above a
plane. -/
theorem preimage_closedHoroball :
    toOther ⁻¹' Canon.closedHoroball g h i =
      (fun p : UpperHalfSpace => g i • p) '' {p | h i ≤ p.t} := by
  ext p
  show h i ≤ ((g i)⁻¹ • toOther p).height ↔ _
  rw [← toOther_smul]
  exact ⟨fun hp => ⟨_, hp, smul_inv_smul _ p⟩, fun ⟨q, hq, e⟩ => by
    subst e
    simpa using hq⟩

/-- The point at infinity of a closed horoball depends only on the closed horoball. -/
theorem moebiusAtInfinity_eq_of_closedHoroball_eq {a b : SL(2, ℂ)}
    (e : closedHoroball a = closedHoroball b) :
    moebiusAtInfinity a ∞ = moebiusAtInfinity b ∞ := by
  have hsub : Hyperbolic.horoball a ⊆
      Hyperbolic.horoball (b * dilationMatrix (1 / 2) (by norm_num)) := by
    rw [horoball_mul_dilationMatrix]
    have h1 : Hyperbolic.horoball a ⊆ closedHoroball a :=
      image_mono fun p (hp : 1 < p.t) => hp.le
    refine (e ▸ h1).trans (image_mono fun p (hp : 1 ≤ p.t) => ?_)
    show (1 / 2 : ℝ) < p.t
    linarith
  rw [← moebiusAtInfinity_mul_dilationMatrix b (1 / 2) (by norm_num),
    moebiusAtInfinity_infty_eq_iff]
  exact lower_left_eq_zero_of_horoball_subset hsub

/-- **The closed horoballs agree**: the set `Canon.closedHoroball g h i` is an official closed
horoball about a point `x` at infinity exactly when the height is positive and `x` is the image of
`∞`. -/
theorem isClosedHoroball_preimage_closedHoroball_iff {x : OnePoint ℂ} :
    IsClosedHoroball x (toOther ⁻¹' Canon.closedHoroball g h i) ↔
      0 < h i ∧ moebiusAtInfinity (g i) ∞ = x := by
  rw [preimage_closedHoroball]
  rcases lt_or_ge 0 (h i) with hi | hi
  · rw [← closedHoroball_mul_dilationMatrix (g i) (h i) hi, and_iff_right hi,
      ← moebiusAtInfinity_mul_dilationMatrix (g i) (h i) hi]
    refine ⟨?_, fun hx => ⟨_, hx, rfl⟩⟩
    rintro ⟨k, rfl, e⟩
    exact moebiusAtInfinity_eq_of_closedHoroball_eq e
  · refine ⟨?_, fun hx => absurd hx.1 hi.not_gt⟩
    rintro ⟨k, -, e⟩
    obtain ⟨q, hq, hk⟩ : k • UpperHalfSpace.mk 0 (1 / 2) (by norm_num) ∈ closedHoroball k := by
      rw [← e]
      exact ⟨_, hi.trans (UpperHalfSpace.t_pos _).le, smul_inv_smul (g i) _⟩
    rw [smul_left_cancel k hk] at hq
    have hq' : (1 : ℝ) ≤ 1 / 2 := hq
    norm_num at hq'

/-- Every official closed horoball is a closed horoball of the proofs. -/
theorem exists_closedHoroball_eq {x : OnePoint ℂ} {B : Set UpperHalfSpace}
    (hB : IsClosedHoroball x B) :
    ∃ k : SL(2, ℂ), moebiusAtInfinity k ∞ = x ∧
      B = toOther ⁻¹' Canon.closedHoroball (fun _ : Unit => k) (fun _ => 1) () := by
  obtain ⟨k, hk, rfl⟩ := hB
  refine ⟨k, hk, ?_⟩
  rw [preimage_closedHoroball]
  rfl

end Published2.Links.ClosedHoroball
