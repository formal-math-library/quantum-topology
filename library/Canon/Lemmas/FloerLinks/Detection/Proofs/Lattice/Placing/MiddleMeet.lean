/-
Lemmas only: every suture of a model meets the middle slabs of the thrice refined lattice.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.MiddleSlab
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.StraightMeet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.Stretched

/-!
# Sutures and middle slabs

The middle slabs of the lattice refined three times are the straight intervals of half width one
twenty-fourth of the first lattice, so every component of the sutures of a model meets one; a slab
is open and out of the overlap on its axis.

## Main results

* `FloerLinks.Lattice.IsModel.connectedComponentIn_inter_middleSlab`
-/

noncomputable section

open Set Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {y : Space} {q : Plane}

/-- Middle slabs are open. -/
theorem isOpen_middleSlab (N : ℕ) (q : Plane) : IsOpen (middleSlab N q) := by
  rw [middleSlab, Set.ofPred_exists]
  refine isOpen_iUnion fun n => ?_
  rw [Set.ofPred_and]
  exact isOpen_const.inter (isOpen_lt (by fun_prop) continuous_const)

/-- A point of a middle slab is out of the overlap on its axis. -/
theorem not_isInOverlap_of_mem_middleSlab (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hy : y ∈ middleSlab N q) :
    ¬IsInOverlap N κ y q := by
  rw [isInOverlap_iff_exists hκ hκ₁]
  obtain ⟨n, -, hn⟩ := hy
  rintro ⟨m, hm⟩
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hn
  obtain ⟨h₃, h₄⟩ := abs_lt.1 hm
  have e₁ : (n : ℝ) < m := by linarith
  have e₂ : (m : ℝ) < n + 1 := by linarith
  norm_cast at e₁ e₂
  omega

/-- **Every component of the sutures of a model meets the middle slabs of the lattice refined
three times.** -/
theorem IsModel.connectedComponentIn_inter_middleSlab (h : IsModel N κ L c₀ P e) (hN : 0 < N)
    (hreg : L.IsRegular) (y₀ : Space) (hh : readHeight P e y₀ = 0) (hs : readSign P e y₀ = 0) :
    (connectedComponentIn {z | readHeight P e z = 0 ∧ readSign P e z = 0} y₀ ∩
      ⋃ q, middleSlab (N * 3) q).Nonempty := by
  obtain ⟨z, hz, q, hq⟩ := h.connectedComponentIn_inter_straightIntervals hN hreg
    (δ := 1 / 24) (by norm_num) y₀ hh hs
  refine ⟨z, hz, mem_iUnion.2 ⟨q, 3 * ⌊z (axisIndex q) * N⌋ + 1, by omega, ?_⟩⟩
  rw [pointCoord_latticeCoords, Int.fract] at hq
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hq
  push_cast
  refine abs_lt.2 ⟨?_, ?_⟩ <;> linarith

end FloerLinks.Lattice

end
