import Canon.Other.Proofs.Skein.Stated.Bigon
import Canon.Skein.PuncturedBigon

/-!
# The bigon as a marked disc

In the proofs on stated skein algebras the bigon is a marked surface: the closed unit disc with the
marked points at the top and at the bottom. Its coordinates in the plane identify it, without the
marked points, with the official bigon.

## Main results

* `Published2.Links.DiscBigon.isPuncturedBigon_iff`: the bigon and its two boundary edges.
-/

open Canon SmoothDisc

namespace Published2.Links.DiscBigon

/-- The coordinates of a marked point of the bigon are those of the top or of the bottom of the unit
circle. -/
private theorem mem_marked_iff {z : SmoothDisc} :
    z ∈ Canon.Skein.bigon.marked ↔ z.val = !₂[0, 1] ∨ z.val = !₂[0, -1] := by
  classical
  have h (a : ℝ) (ha : a ^ 2 ≤ 1) : z = clamp (planePoint 0 a) ↔ z.val = !₂[0, a] := by
    rw [← val_injective.eq_iff, Canon.Skein.Bigon.val_clamp_planePoint (by simpa using ha)]
    rfl
  rw [← h 1 (by norm_num), ← h (-1) (by norm_num)]
  show z ∈ ({clamp (planePoint 0 1), clamp (planePoint 0 (-1))} : Finset SmoothDisc) ↔ _
  simp

/-- **The bigon of the proofs is the official one.** In the coordinates of the plane the official
bigon, the one without interior punctures, is the disc without its two marked points, and the left
and the right edge consist of the points of the boundary with negative and with positive first
coordinate. -/
theorem isPuncturedBigon_iff {X eL eR : Set (EuclideanSpace ℝ (Fin 2))} :
    Skein.IsPuncturedBigon 0 X eL eR ↔
      X = SmoothDisc.val '' {z | z ∉ Canon.Skein.bigon.marked} ∧
        eL = SmoothDisc.val '' {z | z ∈ Canon.Skein.bigon.boundary ∧ z.val 0 < 0} ∧
          eR = SmoothDisc.val '' {z | z ∈ Canon.Skein.bigon.boundary ∧ 0 < z.val 0} := by
  have hv (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ≤ 1) : ∃ z : SmoothDisc, z.val = p :=
    ⟨clamp p, val_clamp hp⟩
  have hX : SmoothDisc.val '' {z | z ∉ Canon.Skein.bigon.marked} =
      {p | ‖p‖ ≤ 1 ∧ p ≠ !₂[0, -1] ∧ p ≠ !₂[0, 1]} := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h := mt mem_marked_iff.2 hz
      exact ⟨z.norm_val_le, fun h' => h (.inr h'), fun h' => h (.inl h')⟩
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨z, rfl⟩ := hv p h1
      exact ⟨z, mt mem_marked_iff.1 (not_or.2 ⟨h3, h2⟩), rfl⟩
  have he (P : ℝ → Prop) :
      SmoothDisc.val '' {z | z ∈ Canon.Skein.bigon.boundary ∧ P (z.val 0)} =
        {p | ‖p‖ = 1 ∧ P (p 0)} := by
    ext p
    constructor
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨SmoothDisc.mem_boundary_iff.1 hz, h⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨z, rfl⟩ := hv p h1.le
      exact ⟨z, ⟨SmoothDisc.mem_boundary_iff.2 h1, h2⟩, rfl⟩
  rw [hX, he fun x => x < 0, he fun x => 0 < x, Skein.IsPuncturedBigon]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨P, hP, -, rfl⟩
    simp [Finset.card_eq_zero.1 hP]
  · rintro rfl
    exact ⟨∅, rfl, by simp, by simp⟩

end Published2.Links.DiscBigon
