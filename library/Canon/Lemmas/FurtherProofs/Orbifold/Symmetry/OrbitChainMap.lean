/-
Numbers of solutions modulo automorphisms commute with the differentials of the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.ChainMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FormFamilies

/-!
# Numbers of solutions modulo automorphisms as a chain map

The numbers of solutions on a bordism with given limits commute with the differentials of the ends.
The same holds for the numbers of solutions modulo automorphisms, which are indexed by the orbits of
the limits.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsOrbitCount.differentialRight_eq`: **numbers of solutions
  modulo automorphisms** commute with the differentials.
-/

open Set

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}
  {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ} [Fintype ι]
  [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Matrices of chain maps can be divided by numbers. -/
private theorem differentialRight_eq_of_mul {h : ℤ} {e : Entries N N'} (h0 : h = 0 → e = 0)
    (he : Entries.differentialRight r (fun x y => h * e x y) =
      Entries.differentialLeft r' fun x y => h * e x y) :
    e.differentialRight r = e.differentialLeft r' := by
  funext x y
  have h1 := congrFun₂ he x y
  obtain rfl | hne := eq_or_ne h 0
  · simp [h0 rfl, Entries.differentialRight, Entries.differentialLeft, signedSum]
  · simp only [Entries.differentialRight, Entries.differentialLeft, signedSum,
      mul_left_comm _ h, ← Finset.mul_sum] at h1 ⊢
    exact mul_left_cancel₀ hne h1

/-- **The numbers of solutions modulo automorphisms** commute with the differentials of the ends. -/
theorem IsOrbitCount.differentialRight_eq {a : X.OrientingForm S S'} {c : OrbitEntries S S'}
    (hc : X.IsOrbitCount r r' a c) : c.differentialRight r = c.differentialLeft r' := by
  obtain ⟨hr, hr', m, w, P, o, hm, hs, hP, hPG, -, ho, how, rfl⟩ := hc
  have h : m.IsFormFamily S S' r r' w P o univ := ⟨hP, fun _ => hm.symm ▸ hPG, ho, how⟩
  have h1 : X.IsCount r r' (entries o (P.problem fun _ _ => ()) univ) :=
    ⟨hr, hr', m, P, o, hm, hs, hP, ho, rfl⟩
  have h2 z z' (hz : m.ends.limitSetoid (groups S S') z z') :=
    congrArg (· / (m.ends.hiddenOrder : ℤ)) (h.entries_congr ⟨(), hm⟩ hz)
  rw [h.orbitNumber_eq hm, differentialRight_toOrbits h2, differentialLeft_toOrbits h2,
    differentialRight_eq_of_mul (h := m.ends.hiddenOrder)
      (fun h => funext₂ fun x y => h ▸ Int.ediv_zero _)]
  simp only [Int.mul_ediv_cancel' (h.hiddenOrder_dvd_entries ⟨(), hm⟩ _ _)]
  exact h1.differentialRight_eq

end FurtherProofs.Orbifold.Bordism
