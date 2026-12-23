/-
The seeds and steps of a flip in the coordinates of the quadrilateral.
-/
import Canon.Lemmas.Links3.Proofs.Cluster.QuadCoordinates

/-!
# The seeds and steps of a flip in the coordinates of the quadrilateral

The proofs write a vertex of an `m`-triangulated quadrilateral as a pair of integers; officially it
is given by its weights at the four corners.  Both describe the same seeds of its quiver and the
same steps of the flip.

## Main results

* `Published3.Links.FlipSeeds.isQuadSeed_iff`: the seeds of the quiver agree.
* `Published3.Links.FlipSeeds.inStep_coord_iff`: the steps of the flip agree.
-/

open Cluster Cluster.FlipSeed Published3.Links.QuadCoordinates
open Published3.Cluster (QuadVertex flipStep quadExchange)

namespace Published3.Links.FlipSeeds

variable {m : ℕ}

/-- A seed of Fock and Goncharov whose frozen vectors are those of the vertices on the sides and
whose multipliers are `1` is officially a seed of the quiver if and only if its basis vectors form a
seed in the sense of the proofs, for the doubled form, and the products of the frozen vectors are the
weights of the dashed arrows. -/
theorem isQuadSeed_iff {L : Type*} [AddCommGroup L]
    {s : ClusterEnsemble.LatticeSeed (QuadVertex m) L} (hs : s.frozen = {p | ¬ p.IsInner})
    (hd : ∀ p, s.d p = 1) {ω : L →+ L →+ ℤ} (hω : ∀ x y, (ω x y : ℚ) = 2 * s.form x y)
    {e : ℤ × ℤ → L} (he : ∀ p, e (coord p) = s.basis p) :
    Published3.Cluster.IsQuadSeed s ↔ FlipSeed.IsQuadSeed ω e m ∧
      ∀ p r, ¬ p.IsInner → ¬ r.IsInner → s.form (s.basis p) (s.basis r) = quadExchange m p r := by
  have hskew : ∀ a b, ω a b = -ω b a := fun a b => by
    have : (ω a b : ℚ) = -ω b a := by rw [hω, hω, s.form_skew, mul_neg]
    exact_mod_cast this
  have hε : ∀ p r, s.toSeed.ε p r = s.form (s.basis p) (s.basis r) := fun p r => by
    simp [ClusterEnsemble.LatticeSeed.toSeed, hd]
  have key : ∀ p r, s.toSeed.ε p r = quadExchange m p r ↔
      (ω (e (coord p)) (e (coord r)) : ℚ) = 2 * quadExchange m p r := fun p r => by
    rw [he, he, hω, mul_right_inj' two_ne_zero, hε]
  constructor
  · refine fun h => ⟨fun u v hu hv => ?_, fun p r _ _ => (hε p r).symm.trans (congrFun₂ h.2.2 p r)⟩
    obtain ⟨p, hp, rfl⟩ := (isInner_iff u).1 hu
    obtain ⟨r, hr⟩ := (equiv m).surjective ⟨v, hv⟩
    obtain rfl : coord r = v := congrArg Subtype.val hr
    have h1 := (key p r).1 (congrFun₂ h.2.2 p r)
    rw [quadExchange_eq (.inl hp)] at h1
    exact_mod_cast h1
  · refine fun ⟨h, hf⟩ => ⟨hs, hd, Matrix.ext fun p r => ?_⟩
    by_cases hpr : p.IsInner ∨ r.IsInner
    · have h1 : ω (e (coord p)) (e (coord r)) = 2 * pairing (coord p) (coord r) := by
        rcases hpr with hp | hr
        · exact h _ _ ((isInner_iff _).2 ⟨p, hp, rfl⟩) (inQuad_coord r)
        · rw [hskew, h _ _ ((isInner_iff _).2 ⟨r, hr, rfl⟩) (inQuad_coord p), pairing_skew]
          ring
      rw [key, quadExchange_eq hpr, h1]
      push_cast
      rfl
    · rw [not_or] at hpr
      exact (hε p r).trans (hf p r hpr.1 hpr.2)

/-- The steps of the flip correspond. -/
theorem inStep_coord_iff (i : ℕ) (p : QuadVertex m) :
    InStep (m : ℤ) i (coord p) ↔ p ∈ flipStep m i := by
  have hm : 2 ≤ m := by
    have := p.valid
    omega
  have key : ∀ s : ℕ, s < m - 1 → (InStep (m : ℤ) (s + 1 : ℕ) (coord p) ↔
      ∃ a < s + 1, ∃ b < m - 1 - s, squarePoint m s a b = coord p) := fun s hs => by
    rw [Nat.cast_succ, ← (isFlipSequence_squareCentres m s (by omega)).2]
    simp [squareCentres]
  constructor
  · intro h
    obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by simp only [InStep] at h; omega⟩
    have hs : s < m - 1 := by simp only [InStep] at h; omega
    obtain ⟨a, ha, b, hb, h⟩ := (key s hs).1 h
    refine ⟨⟨s, hs⟩, ⟨a, ha⟩, ⟨b, hb⟩, rfl, ?_⟩
    rw [squareCentre_eq_quadVertex hm, h, quadVertex_coord]
  · rintro ⟨s, a, b, rfl, h⟩
    refine (key s s.2).2 ⟨a, a.2, b, b.2, ?_⟩
    rw [← h, squareCentre_eq_quadVertex hm, coord_quadVertex]
    have := s.2
    have := a.2
    have := b.2
    simp only [InQuad, squarePoint]
    omega

end Published3.Links.FlipSeeds
