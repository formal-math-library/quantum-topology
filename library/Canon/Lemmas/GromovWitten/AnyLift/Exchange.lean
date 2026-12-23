/-
The two normal weights of a fixed point may be exchanged.
-/
import Canon.Lemmas.GromovWitten.AnyLift.Marks

/-!
# Exchange of the normal weights

An amplitude with all its flags on the first axis does not change if the two other weights of the
fixed point change places.

## Main results

* `GromovWitten.AnyLift.markedAmplitude_exchange`
-/

noncomputable section

open Finset GraphSum TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The number of a vertex does not depend on the order of the weights. -/
theorem markedNumber_comp_perm (g : ℕ) (w : Fin 3 → K) (σ : Equiv.Perm (Fin 3)) {m : ℕ}
    (z : Fin m → K) (k : Multiset ℕ) : markedNumber g (w ∘ σ) z k = markedNumber g w z k := by
  have h1 : ∏ i, (w ∘ σ) i = ∏ i, w i := Equiv.prod_comp σ w
  have h2 : ∏ i, dualHodgePolynomial g ((w ∘ σ) i) = ∏ i, dualHodgePolynomial g (w i) :=
    Equiv.prod_comp σ fun i => dualHodgePolynomial g (w i)
  simp only [markedNumber, flagNumber, h1, h2]

/-- The exchange for one vertex. -/
theorem markedVertex_exchange (g : ℕ) (x y z : K) {L : Multiset (Fin 3 × ℕ)}
    (hL : ∀ p ∈ L, p.1 = 0) (k : Multiset ℕ) :
    markedVertex g ![x, y, z] L k = markedVertex g ![x, z, y] L k := by
  have hw : ![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2 = ![x, z, y] := by
    funext i
    fin_cases i <;> rfl
  have hp : (fun j : Fin L.toList.length => flagParameter ![x, z, y] L.toList[j]) =
      fun j => flagParameter ![x, y, z] L.toList[j] := funext fun j => by
    have h := hL _ (Multiset.mem_toList.1 (List.getElem_mem j.2))
    rw [flagParameter, flagParameter, Fin.getElem_fin, h]
    rfl
  rw [markedVertex, markedVertex, hp, ← hw, markedNumber_comp_perm]

/-- **The exchange of the normal weights** with all flags on the first axis. -/
theorem markedAmplitude_exchange (x y z : K) (L k : Multiset ℕ) :
    markedAmplitude ![x, y, z] (L.map (Prod.mk 0)) k =
      markedAmplitude ![x, z, y] (L.map (Prod.mk 0)) k := by
  have hL : (L.map (Prod.mk (0 : Fin 3))).map (Sum.inl : _ → (Fin 3 × ℕ) ⊕ ℕ) + k.map Sum.inr =
      (L.map (Sum.inl : ℕ → ℕ ⊕ ℕ) + k.map Sum.inr).map (Sum.map (Prod.mk 0) id) := by
    rw [Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_map]
    rfl
  rw [markedAmplitude, markedAmplitude, hL, gatheringSum_map_eq, gatheringSum_map_eq]
  refine congrArg (gatheringSum · _) (funext fun U => ?_)
  have hU : ∀ p ∈ (U.map (Sum.map (Prod.mk (0 : Fin 3)) (id : ℕ → ℕ))).filterMap Sum.getLeft?,
      p.1 = 0 := fun p hp => by
    obtain ⟨u, hu, hp⟩ := (Multiset.mem_filterMap _ _).1 hp
    obtain ⟨v | v, -, rfl⟩ := Multiset.mem_map.1 hu
    · rw [← Option.some_inj.1 hp]
    · cases hp
  rw [markedSeries, markedSeries]
  simp only [markedVertex_exchange _ x y z hU]

end GromovWitten.AnyLift
