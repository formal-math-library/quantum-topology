import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Lagrangian
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Arches
import Canon.Lemmas.SymplecticKhovanov.SymmetricPoints

/-!
# The Lagrangians of nested matchings

The nested matching of increasing real points has a Lagrangian, a compact exact Lagrangian
submanifold of the fibre over the points, which is unique up to Hamiltonian isotopy.

## Main results

* `FurtherTheory.SymplecticKhovanov.exists_isNestedMatchingLagrangian`
* `FurtherTheory.SymplecticKhovanov.isCompactExactLagrangian_of_isNested`
* `FurtherTheory.SymplecticKhovanov.areHamiltonianIsotopic_of_isNested`
-/

open Set Function EmbeddedKahler SymplecticKhovanov SeidelSmith
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The place of each endpoint of the nested arcs among the points. -/
def nestedPlace (n : ℕ) : Equiv.Perm (Fin (2 * n)) where
  toFun j := ⟨if j.val % 2 = 0 then n - 1 - j.val / 2 else n + j.val / 2, by split_ifs <;> omega⟩
  invFun i := ⟨if i.val < n then 2 * (n - 1 - i.val) else 2 * (i.val - n) + 1, by
    split_ifs <;> omega⟩
  left_inv j := Fin.ext (by
    dsimp only
    split_ifs <;> omega)
  right_inv i := Fin.ext (by
    dsimp only
    split_ifs <;> omega)

/-- The endpoints of the nested arcs are the points, in another order. -/
theorem endpoints_nestedArcs (t : Fin (2 * n) → ℝ) :
    endpoints (nestedArcs t) = (fun k => (t k : ℂ)) ∘ nestedPlace n := funext fun j => by
  rcases Nat.mod_two_eq_zero_or_one j.val with h | h
  · simp [endpoints, nestedArcs, nestedPlace, h, arch_zero]
  · simp [endpoints, nestedArcs, nestedPlace, h, arch_one]

/-- The Lagrangians of the nested matching lie in the fibre over the points. -/
theorem fibre_endpoints_nestedArcs (t : Fin (2 * n) → ℝ) :
    fibre n (endpoints (nestedArcs t)) = fibre n fun k => (t k : ℂ) := by
  rw [endpoints_nestedArcs, fibre_comp_perm]

/-- **Nested matchings have Lagrangians.** -/
theorem exists_isNestedMatchingLagrangian {t : Fin (2 * n) → ℝ} (ht : StrictMono t) :
    ∃ L, IsNestedMatchingLagrangian n t L :=
  (exists_isMatchingLagrangian (isCrossinglessMatching_nestedArcs ht)).imp fun _ hL => ⟨ht, hL⟩

variable {t : Fin (2 * n) → ℝ} {L L' : Set (Slice n)}

/-- The Lagrangians of nested matchings are exact Lagrangian submanifolds of the fibre. -/
theorem isExactPath_of_isNested (hL : IsNestedMatchingLagrangian n t L) :
    IsExactPath (2 * n) (fun _ => fibre n fun k => (t k : ℂ)) L fun _ => id :=
  (areExactIsotopic_of_isMatching hL.2).right.congr fun _ _ => fibre_endpoints_nestedArcs t

/-- **The Lagrangians of nested matchings are products of spheres.** -/
theorem isSpherePower_of_isNested (hL : IsNestedMatchingLagrangian n t L) : IsSpherePower n L :=
  isSpherePower_of_isMatching hL.2

/-- **The Lagrangians of nested matchings are compact exact Lagrangians.** -/
theorem isCompactExactLagrangian_of_isNested (hn : 1 ≤ n) (hL : IsNestedMatchingLagrangian n t L) :
    IsCompactExactLagrangian (fibre n fun k => (t k : ℂ)) L :=
  fibre_endpoints_nestedArcs t ▸ isCompactExactLagrangian_of_isMatching hn hL.2

/-- **The Lagrangians of nested matchings are unique up to isotopy.** -/
theorem areHamiltonianIsotopic_of_isNested (hn : 1 ≤ n) (hL : IsNestedMatchingLagrangian n t L)
    (hL' : IsNestedMatchingLagrangian n t L') :
    AreHamiltonianIsotopic (fibre n fun k => (t k : ℂ)) L L' :=
  fibre_endpoints_nestedArcs t ▸ areHamiltonianIsotopic_of_isMatching hn hL.2 hL'.2

end FurtherTheory.SymplecticKhovanov
