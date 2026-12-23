import Canon.Lemmas.Khovanov.Torsion.Mirror
import Canon.Lemmas.Khovanov.Torsion.StateGraphCycle
import Mathlib.Data.ZMod.Basic

/-!
# Two-torsion from a long cycle of either state graph

A cycle of length at least three with distinct vertices in the state graph of the all-`A` state
of an `A`-adequate code, or of the all-`B` state of a `B`-adequate code, gives a pairing modulo
four.

## Main statements

* `KhovanovB.exists_hasTwoTorsionPairing_of_dartCycle`: the mod-two form, for either state.
* `KhovanovB.exists_hasTwoTorsionPairing_of_stateGraph_cycle`: a cycle of a state graph.
-/

namespace KhovanovB

open Diagram CubeCommutes

variable {D : PD}

/-- The set form of a cycle of the all-`A` state, with the parity read at darts. -/
theorem exists_hasTwoTorsionPairing_of_dartCycle_false (hD : IsMergeSplit D)
    (hA : D.IsAAdequate) (C : Finset D.Crossing) (hne : C.Nonempty)
    (hpar : ∀ a ∈ C, ∀ b ∈ C,
      s(D.dartCircle (fun _ => false) (a, 0), D.dartCircle (fun _ => false) (a, 2)) =
        s(D.dartCircle (fun _ => false) (b, 0), D.dartCircle (fun _ => false) (b, 2)) → a = b)
    (hdeg : ∀ d : D.Dart, ∑ c ∈ C,
      ((if D.dartCircle (fun _ => false) (c, 0) = D.dartCircle (fun _ => false) d
        then (1 : ZMod 2) else 0) +
      (if D.dartCircle (fun _ => false) (c, 2) = D.dartCircle (fun _ => false) d
        then 1 else 0)) = 0) :
    ∃ i j : ℤ, HasTwoTorsionPairing D i j := by
  refine exists_hasTwoTorsionPairing_of_cycle hD hA C hne hpar fun u => ?_
  rcases D.exists_eq_dartCircle_or_eq_loopCircle _ u with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact hdeg d
  · exact Finset.sum_eq_zero fun c _ => by simp [D.dartCircle_ne_loopCircle]

/-- A set of crossings that meets every circle of the all-`A` or all-`B` state an even number of
times, with no two crossings at the same pair of circles, gives a pairing modulo four when the
code is adequate on that side. -/
theorem exists_hasTwoTorsionPairing_of_dartCycle (hD : IsMergeSplit D) (b : Bool)
    (hA : ∀ c : D.Crossing,
      D.dartCircle (fun _ => b) (c, 0) ≠ D.dartCircle (fun _ => b) (c, 2))
    (C : Finset D.Crossing) (hne : C.Nonempty)
    (hpar : ∀ a ∈ C, ∀ a' ∈ C,
      s(D.dartCircle (fun _ => b) (a, 0), D.dartCircle (fun _ => b) (a, 2)) =
        s(D.dartCircle (fun _ => b) (a', 0), D.dartCircle (fun _ => b) (a', 2)) → a = a')
    (hdeg : ∀ d : D.Dart, ∑ c ∈ C,
      ((if D.dartCircle (fun _ => b) (c, 0) = D.dartCircle (fun _ => b) d
        then (1 : ZMod 2) else 0) +
      (if D.dartCircle (fun _ => b) (c, 2) = D.dartCircle (fun _ => b) d then 1 else 0)) = 0) :
    ∃ i j : ℤ, HasTwoTorsionPairing D i j := by
  cases b
  · exact exists_hasTwoTorsionPairing_of_dartCycle_false hD
      (D.isAAdequate_iff_dartCircle_ne.2 hA) C hne hpar hdeg
  · have e := dartCircle_mirror_eq_iff (D := D) (s := fun _ => false) (t := fun _ => true)
      (fun _ => rfl)
    obtain ⟨i, j, h⟩ := exists_hasTwoTorsionPairing_of_dartCycle_false (isMergeSplit_mirror hD)
      (D.isAAdequate_mirror.2 (D.isBAdequate_iff_dartCircle_ne.2 hA)) C hne
      (fun a ha a' ha' h => hpar a ha a' ha' (Sym2.eq_iff.2 ((Sym2.eq_iff.1 h).imp
        (fun h => ⟨(e _ _).1 h.1, (e _ _).1 h.2⟩) (fun h => ⟨(e _ _).1 h.1, (e _ _).1 h.2⟩))))
      (fun d => by
        refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (hdeg d)
        exact congrArg₂ _ (if_congr (e _ _) rfl rfl) (if_congr (e _ _) rfl rfl))
    exact ⟨_, _, hasTwoTorsionPairing_of_mirror hD h⟩

/-- **A cycle of length at least three.**  A cycle with distinct vertices of length at least three
in the state graph of the all-`A` or all-`B` state, on a side on which the code is adequate,
gives a pairing modulo four. -/
theorem exists_hasTwoTorsionPairing_of_stateGraph_cycle (hD : IsMergeSplit D) (b : Bool)
    (hA : ∀ c : D.Crossing,
      D.dartCircle (fun _ => b) (c, 0) ≠ D.dartCircle (fun _ => b) (c, 2))
    {m : ℕ} (v : ZMod m → D.Circle fun _ => b) (e : ZMod m → Fin D.numCrossings) (hm : 3 ≤ m)
    (hv : v.Injective) (hlink : ∀ i, (D.stateGraph fun _ => b).IsLink (e i) (v i) (v (i + 1))) :
    ∃ i j : ℤ, HasTwoTorsionPairing D i j := by
  have : NeZero m := ⟨by omega⟩
  have hl : ∀ i, s(v i, v (i + 1)) =
      s(D.dartCircle (fun _ => b) (e i, 0), D.dartCircle (fun _ => b) (e i, 2)) := hlink
  have hsmall : ∀ k : ℕ, k ≠ 0 → k < m → (k : ZMod m) ≠ 0 := fun k hk hkm h => by
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkm, ZMod.val_zero] at this
    exact hk this
  have hedge : ∀ i k, s(v i, v (i + 1)) = s(v k, v (k + 1)) → i = k := by
    intro i k h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hv h1
    · have h3 : i + 1 = k := hv h2
      have h4 : i = k + 1 := hv h1
      refine absurd ?_ (hsmall 2 (by omega) (by omega))
      have : i + 0 = i + ((2 : ℕ) : ZMod m) := by
        calc i + 0 = k + 1 := by rw [add_zero, h4]
          _ = i + ((2 : ℕ) : ZMod m) := by rw [← h3]; push_cast; ring
      exact (add_left_cancel this).symm
  have he : e.Injective := fun i k h => hedge i k (by rw [hl i, hl k, h])
  refine exists_hasTwoTorsionPairing_of_dartCycle hD b hA (Finset.univ.image e)
    (Finset.univ_nonempty.image e) ?_ fun d => ?_
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ h
    rw [hedge i k ((hl i).trans (h.trans (hl k).symm))]
  · rw [Finset.sum_image he.injOn]
    generalize D.dartCircle (fun _ => b) d = u
    have hterm : ∀ i, ((if D.dartCircle (fun _ => b) (e i, 0) = u then (1 : ZMod 2) else 0) +
        (if D.dartCircle (fun _ => b) (e i, 2) = u then 1 else 0)) =
        (if v i = u then 1 else 0) + (if v (i + 1) = u then 1 else 0) := fun i => by
      rcases Sym2.eq_iff.1 (hl i) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod m)) (fun i => if v (i + 1) = u then (1 : ZMod 2)
        else 0) (fun i => if v i = u then 1 else 0) fun i => rfl]
    exact CharTwo.add_self_eq_zero _

end KhovanovB
