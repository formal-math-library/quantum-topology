import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace
import Canon.Lemmas.Hyperbolic.HoroballColumn
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Stabiliser
import Canon.Published2.Horoball

/-!
# Horoballs: the proofs' version and the official one

The proofs describe a horoball `Canon.horoball g h i` by the matrix `g i` that carries the regions
above horizontal planes to it and by a height `h i`. The official notion is the predicate
`Published2.Horoball.IsHoroball` on sets, about a given point at infinity. For positive heights the
sets of the proofs are the official horoballs about the images of `∞`, and every official horoball
is one of them. For other heights the set of the proofs is the whole space, which is no horoball.
-/

open Hyperbolic Set
open scoped MatrixGroups OnePoint

namespace Published2.Links.Horoball

open Hyperbolic.UpperHalfSpace (toOther toOther_smul)
open Published2.Horoball (IsHoroball)

variable {ι : Type*} {g : ι → SL(2, ℂ)} {h : ι → ℝ} {i : ι}

/-- In the official model the horoball of the proofs is the image of a region above a plane. -/
theorem preimage_horoball :
    toOther ⁻¹' Canon.horoball g h i = (fun p : UpperHalfSpace => g i • p) '' {p | h i < p.t} := by
  ext p
  rw [mem_preimage, Canon.mem_horoball, ← toOther_smul]
  exact ⟨fun hp => ⟨_, hp, smul_inv_smul _ p⟩, fun ⟨q, hq, e⟩ => by
    subst e
    simpa using hq⟩

/-- **The horoballs agree**: the set `Canon.horoball g h i` is an official open horoball about a
point `x` at infinity exactly when the height is positive and `x` is the image of `∞`. -/
theorem isHoroball_preimage_horoball_iff {x : OnePoint ℂ} :
    IsHoroball x (toOther ⁻¹' Canon.horoball g h i) ↔ 0 < h i ∧ moebiusAtInfinity (g i) ∞ = x := by
  rw [preimage_horoball]
  rcases lt_or_ge 0 (h i) with hi | hi
  · rw [← horoball_mul_dilationMatrix (g i) (h i) hi, and_iff_right hi,
      ← moebiusAtInfinity_mul_dilationMatrix (g i) (h i) hi]
    refine ⟨?_, fun hx => ⟨_, hx, rfl⟩⟩
    rintro ⟨k, rfl, e⟩
    exact moebiusAtInfinity_infty_eq_of_horoball_eq e
  · refine ⟨?_, fun hx => absurd hx.1 hi.not_gt⟩
    rintro ⟨k, -, e⟩
    obtain ⟨q, hq, hk⟩ : k • UpperHalfSpace.basePoint ∈ horoball k := by
      rw [← e]
      exact ⟨_, hi.trans_lt (UpperHalfSpace.t_pos _), smul_inv_smul (g i) _⟩
    rw [smul_left_cancel k hk] at hq
    exact absurd hq (lt_irrefl (1 : ℝ))

/-- Every official open horoball is a horoball of the proofs. -/
theorem exists_horoball_eq {x : OnePoint ℂ} {B : Set UpperHalfSpace} (hB : IsHoroball x B) :
    ∃ k : SL(2, ℂ), moebiusAtInfinity k ∞ = x ∧
      B = toOther ⁻¹' Canon.horoball (fun _ : Unit => k) (fun _ => 1) () := by
  obtain ⟨k, hk, rfl⟩ := hB
  refine ⟨k, hk, ?_⟩
  rw [preimage_horoball]
  rfl

end Published2.Links.Horoball
