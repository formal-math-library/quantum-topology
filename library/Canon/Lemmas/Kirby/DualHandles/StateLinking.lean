/-
Linking numbers in states from a run of two components in a finer unit.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.PolygonChain.Linking

/-!
# Linking numbers from a run

The normal positions have vertical edges, so their projections are not regular.  Two components of
a state are moved, alone and in a finer unit, to a regular projection, where the signed crossings
give their linking number.

## Main results

* `Kirby.DualHandles.linkingNumber_eq_crossingSum_of_run`.
-/

open Knot Knot.PolygonChain
open scoped Manifold

noncomputable section

namespace Kirby.DualHandles

/-- **The linking number from a run.**  If two components of an embedded state are moved by a
checked run in a finer unit to a regular projection, their linking number is the sum of the signs
of the crossings there at which the first passes over the second. -/
theorem linkingNumber_eq_crossingSum_of_run {n c : ℕ} (hc : 0 < c) {S : List (List IntPoint)}
    (hS : (realLink (stateLists n S)).Embedded)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : IsRoundedBy (realLink (stateLists n S)) L) {i j : Fin n} (hij : i ≠ j)
    {steps : List Step} {T : List (List Point)}
    (hrun : run steps (scaleState c [S.getD i [], S.getD j []]) = some T) (hG : IsGeneric T) :
    L.linkingNumber i j = crossingSum (T.getD 0 []) (T.getD 1 []) := by
  let f : Fin 2 ↪ Fin n := ⟨![i, j], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [hij.symm]⟩
  obtain ⟨s, hs, he⟩ := exists_realLink_eq_polyLink_scale hc
  have hsub := hL.sublink hS f
  have e : (fun k => realLink (stateLists n S) (f k)) =
      polyLink 2 s (scaleState c [S.getD i [], S.getD j []]) := by
    rw [← he]
    funext k
    fin_cases k <;> rfl
  have hE : PolyLink.Embedded fun k => realLink (stateLists n S) (f k) :=
    ⟨fun k => hS.three_le _, fun k => hS.nodup _,
      fun k l hkl => hS.disjoint _ _ (f.injective.ne hkl),
      fun a ⟨k, ha⟩ b ⟨l, hb⟩ => hS.inter a ⟨f k, ha⟩ b ⟨f l, hb⟩⟩
  rw [e] at hsub hE
  obtain ⟨hlen, hT, hclass⟩ := spec_of_run hs (n := 2)
    (length_scaleState c [S.getD i [], S.getD j []]) hE hrun
  have h := linkingNumber_eq_crossingSum (n := 2) hs hlen hT hG (hclass _ hsub) (i := 0) (j := 1)
    (by decide)
  rw [Link.linkingNumber_sublink] at h
  exact h

end Kirby.DualHandles

end
