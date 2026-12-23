/-
Sampled chains with even owners give paired chains.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.MiddleChain
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.PairingComposition

/-!
# Pairing a chain with even owners

A sampled chain with even owners is refined nine times and bumped on spots chosen in its squares.
The result is in the class of the link, has the same count of the first level, and all its
vertices off the curve are paired.

## Main results

* `FloerLinks.Lattice.evenOwnersPair`
-/

noncomputable section

open Grid.Cubical
open scoped Manifold
open FloerLinks.Detection

namespace FloerLinks.Lattice

open Classical in
/-- The paired refinement of a chain with even owners, with the count of its first level. -/
theorem exists_pairedChain_of_evenOwners {ι : Type} [Fintype ι] {lo hi : Vertex}
    {sq : ι → Square} {a : TongueState ι} (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (hne : a.S.Nonempty) (heven : HasEvenOwners a.S a.next sq a.τ) :
    ∃ (X : Finset Square) (τ : Square → ℤˣ) (lev : Square → ℕ),
      IsSampledChain (scaled 9 lo) (scaled 9 hi) (refinedCurve 9 a.S a.next)
        (refinedNext 9 h.curve) (Subtype.val : X → Square) (fun t => τ t.1) (fun t => lev t.1) ∧
      firstLevelCount (refinedCurve 9 a.S a.next) (Subtype.val : X → Square)
          (fun t => lev t.1) = firstLevelCount a.S sq a.lev ∧
      Nonempty (VertexPairing (refinedCurve 9 a.S a.next) (Subtype.val : X → Square)
        fun t => τ t.1) := by
  obtain ⟨C⟩ := nonempty_middleChoice h heven
  obtain ⟨L, X, τ, lev, hL, h', hb, hcount⟩ :=
    h.exists_middleBumps (k := 9) rfl C.bumps C.bumps_inner C.bumps_apart
  obtain ⟨c, hc⟩ := hne
  obtain ⟨t, -⟩ := h'.knot (edgePoint 9 c (a.next c) 0)
    (refinedNext 9 h.curve (edgePoint 9 c (a.next c) 0))
    (by
      have hv := edgePoint_mem (k := 9) h.curve hc (by omega) (Nat.zero_le 9)
      rw [edgePoint_zero] at hv ⊢
      simp [curveChain, hv, h'.curve.not_back _ hv])
  have : Nonempty X := ⟨t⟩
  exact ⟨X, τ, lev, h', hcount, MiddleChoice.nonempty_pairing h hL hb⟩

/-- **Sampled chains with even owners give paired chains.** -/
theorem evenOwnersPair : EvenOwnersPair := by
  intro n L ι _ lo hi sq a h hS hL heven
  obtain ⟨X, τ, lev, h', hcount, hpair⟩ := exists_pairedChain_of_evenOwners h hS heven
  obtain ⟨c, hc⟩ := hS
  exact ⟨X, inferInstance, scaled 9 lo, scaled 9 hi, Subtype.val,
    ⟨refinedCurve 9 a.S a.next, refinedNext 9 h.curve, fun t => τ t.1, fun t => lev t.1⟩,
    hL.refined h.curve (by omega), h',
    ⟨_, edgePoint_mem h.curve hc (by omega) (Nat.zero_le 9)⟩, hpair, hcount⟩

end FloerLinks.Lattice

end
