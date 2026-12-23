/-
Coordinates along a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CovectorAngle
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OneCycle
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link

/-!
# Coordinates along a thin knot

The theorems on the turns of discs over a thin knot are about any coordinates of its conormal, with
an angle of the covectors and with frames for the chords.  There always are such coordinates, and
discs are framed discs for them, so that their boundaries have classes.

## Main results

* `KnotContact.Thin.exists_linkCoordinates`, `KnotContact.Thin.exists_coordinates`
-/

open Filter Set Braid
open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder mem_unitConormal)

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ}

/-- **There are coordinates along a thin knot** and the origin, with an angle of the covectors and
with frames for the chords. -/
theorem exists_linkCoordinates (h : IsConfLoop ρ r z) (hε : 0 < ε) {K : SpaceKnot} {i₀ : Fin n}
    (hK : ∀ a, K 0 a = point r z ε i₀ (n * a)) :
    ∃ (S : LinkCoordinates K 0) (Θ : (Fin 3 → ℝ) → ℝ) (F : LinkChord K 0 → S.FramedChord),
      Continuous Θ ∧ (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) ∧
      ∀ c, (F c).IsOver (c.cylinder false) := by
  obtain ⟨N, hN⟩ := exists_isSeifertNormal K
  obtain ⟨R, hR⟩ := hN.exists_isTorusFrame
  have hp (s : ℝ) : K 0 s ≠ 0 := fun h0 => by
    have h1 := norm_cyl_sq (1 + ε * r i₀ (n * s), ε * z i₀ (n * s)) (n * s)
    rw [hK, point] at h0
    rw [h0, norm_zero] at h1
    nlinarith [mul_pos hε (h.pos i₀ (n * s)), sq_nonneg (ε * z i₀ (n * s))]
  obtain ⟨e, w, r', z', h1, hw⟩ := h.exists_confHomotopic_readsOn (Equiv.refl (Fin n))
  obtain ⟨Θ, hΘ, hΘ', -⟩ := exists_covectorAngle h1 hw (IsKnot.sameCycle h ⟨i₀, hK⟩) hε hK hN
  let S : LinkCoordinates K 0 := ⟨N, hN, R, hR, hp⟩
  obtain ⟨coord, hcoord⟩ := exists_isEndCoordinates hN 0
  obtain ⟨F, hF⟩ := S.exists_isChordFraming hcoord
  exact ⟨S, Θ, F, hΘ, hΘ', fun c => (hF c).2.1⟩

/-- The same for the chords of the knot; discs are framed discs for these coordinates. -/
theorem exists_coordinates (h : IsConfLoop ρ r z) (hε : 0 < ε) {K : SpaceKnot} {i₀ : Fin n}
    (hK : ∀ a, K 0 a = point r z ε i₀ (n * a)) :
    ∃ (p : Space) (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ)
      (F : Chord (conormalCone K) → S.FramedChord), Continuous Θ ∧
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) ∧
      (∀ c, (F c).IsOver (stripCylinder (c, false))) ∧
      ∀ {J : Phase → Phase →L[ℝ] Phase} {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}
        {c : Chord (conormalCone K)} {e : Fin k → Chord (conormalCone K)},
        IsDisc (conormalCone K) J x u (stripCylinder (c, false))
          (fun i => stripCylinder (e i, false)) →
        S.IsFramedDisc u x (fun i => F (e i)) (F c) := by
  obtain ⟨S, Θ, F, hΘ, hΘ', hF⟩ := exists_linkCoordinates h hε hK
  have hF' (c : Chord (conormalCone K)) := hF ⟨c.start, c.length, c.length_pos,
    .inl (mem_unitConormal c.start_mem c.norm_start),
    .inl (mem_unitConormal c.finish_mem c.norm_start)⟩
  refine ⟨0, S, Θ, fun c => F ⟨c.start, c.length, c.length_pos,
    .inl (mem_unitConormal c.start_mem c.norm_start),
    .inl (mem_unitConormal c.finish_mem c.norm_start)⟩, hΘ, hΘ', hF', fun {J k x u c e} hu => ?_⟩
  have hu' : IsDisc (conormalCone K ∪ fibreCone 0) J x u (stripCylinder (c, false))
      (fun i => stripCylinder (e i, false)) :=
    { hu with boundary := fun s hs => .inl (hu.boundary s hs) }
  exact hu'.isFramedDisc (hF' c) fun i => hF' (e i)

end KnotContact.Thin

end
