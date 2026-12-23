/-
Plumbed knot complements: official version and graphs without the distinguished leaf.
-/
import Canon.Lemmas.GukovManolescu.AttachChain
import Canon.Lemmas.GukovManolescu.PlumbingSeries
import Canon.FurtherTheorems.PlumbedSurgery
import Canon.Published2.PlumbedKnot

/-!
# Plumbed knot complements given by a graph without its distinguished leaf

In `Published2.PlumbedKnot` the distinguished vertex is a vertex of the plumbing graph.  The
proofs on the series of a plumbed knot complement take the graph `Γ` without it and the vertex `v`
that it is joined to, and count one more edge at `v`.  The official graph is then
`Γ.attachChain v ![m]`, the graph `Γ` with a leaf of some weight `m` at `v`.  The degrees, the
labels and the weights do not depend on `m`; the weights are those of the official series of the
complement.

## Main results

* `Published2.Links.PlumbedKnot.degreeVector_attachChain`: the degrees `Plumbing.Graph.knotDegree`.
* `Published2.Links.PlumbedKnot.isSpinCLabel_attachChain_iff`, `isKnotLabel_iff`: the labels
  `Plumbing.Graph.IsKnotLabel`.
* `Published2.Links.PlumbedKnot.complementCoeff_attachChain`: the weights
  `Plumbing.Graph.knotWeight` in the series of the complement.
-/

namespace Published2.Links.PlumbedKnot

open Matrix Plumbing FurtherTheorems.PlumbedSurgery Published2.PlumbedKnot

variable {s : ℕ} (Γ : Graph s) (v : Fin s) (m : ℤ)

/-- The degree of a vertex of `Γ` with one more edge at `v` is its degree in the graph `Γ` with a
distinguished leaf at `v`. -/
theorem degreeVector_attachChain (i : Fin s) :
    degreeVector (Γ.attachChain v ![m]) (Fin.castAdd 1 i) = Γ.knotDegree v i :=
  congrArg Nat.cast (Γ.degree_attachChain_castAdd v ![m] i)

/-- The distinguished leaf has degree one. -/
theorem degree_attachChain_leaf : (Γ.attachChain v ![m]).degree (Fin.natAdd s 0) = 1 :=
  (Γ.degree_attachChain_natAdd v ![m] 0).trans (if_pos rfl)

/-- The labels of a spinᶜ structure for the graph `Γ` with a distinguished leaf at `v` consist of
a label of `Γ` with one more edge at `v` and an odd number, the entry at the leaf. -/
theorem isSpinCLabel_attachChain_iff (l : Fin s → ℤ) (a : ℤ) :
    (Γ.attachChain v ![m]).IsSpinCLabel (Fin.append l ![a]) ↔ Γ.IsKnotLabel v l ∧ Odd a := by
  refine ⟨fun h => ⟨fun i => ?_, ?_⟩, fun h i => ?_⟩
  · have := h (Fin.castAdd 1 i)
    rwa [Fin.append_left, Graph.degree_attachChain_castAdd] at this
  · have := h (Fin.natAdd s 0)
    rw [Fin.append_right, degree_attachChain_leaf] at this
    exact Int.odd_iff.2 this
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Graph.degree_attachChain_castAdd]
      exact h.1 i
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [Fin.append_right, degree_attachChain_leaf]
      exact Int.odd_iff.1 h.2

/-- An integer vector is a label of `Γ` with one more edge at `v` exactly if it extends to a label
of a spinᶜ structure for the graph `Γ` with a distinguished leaf at `v`. -/
theorem isKnotLabel_iff (l : Fin s → ℤ) :
    Γ.IsKnotLabel v l ↔ ∃ a : ℤ, (Γ.attachChain v ![m]).IsSpinCLabel (Fin.append l ![a]) :=
  ⟨fun h => ⟨1, (isSpinCLabel_attachChain_iff Γ v m l 1).2 ⟨h, odd_one⟩⟩,
    fun ⟨a, h⟩ => ((isSpinCLabel_attachChain_iff Γ v m l a).1 h).1⟩

/-- **The weights are the factors of the official series.**  The coefficient of `z^k q^e` in the
series of the complement of the leaf is, up to one sign, the sum of the weights of the vectors `-l`
for the vectors `l` with the exponent `e` of `q` and the entry `k` at the leaf. -/
theorem complementCoeff_attachChain (a : Fin (s + 1) → ℤ) (n k : ℤ) (e : ℚ) :
    complementCoeff (Γ.attachChain v ![m]) (Fin.natAdd s 0) a n k e =
      (-1) ^ ((Γ.attachChain v ![m]).linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
        ∑ᶠ l ∈ {l : Fin (s + 1) → ℤ | ((∃ w : Fin (s + 1) → ℤ, w (Fin.natAdd s 0) = n ∧
            l = a + 2 • (Γ.attachChain v ![m]).linkingMatrix *ᵥ w) ∧
              IsExponent (Γ.attachChain v ![m]) l e) ∧ l (Fin.natAdd s 0) = k},
          Γ.knotWeight v fun i => -l (Fin.castAdd 1 i) := by
  have h : (Finset.univ : Finset (Fin (s + 1))).erase (Fin.natAdd s 0) =
      Finset.univ.map (Fin.castAddEmb 1) := by
    ext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa using (Graph.castAdd_ne_natAdd i 0)
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      simpa using fun i => Graph.castAdd_ne_natAdd (n := 0) i 0
  have h' (l : Fin (s + 1) → ℤ) : ∏ i ∈ Finset.univ.erase (Fin.natAdd s 0),
      vertexCoeff ((Γ.attachChain v ![m]).degree i) (-l i) =
        Γ.knotWeight v fun i => -l (Fin.castAdd 1 i) := by
    rw [h, Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.coe_castAddEmb, Graph.degree_attachChain_castAdd]
    rfl
  rw [complementCoeff]
  congr 1
  refine finsum_congr fun l => ?_
  rw [h', degree_attachChain_leaf, vertexCoeff_two]
  by_cases hk : k - l (Fin.natAdd s 0) = 0
  · rw [if_pos hk, one_mul]
    exact finsum_congr_Prop (propext (and_iff_left (sub_eq_zero.1 hk).symm).symm) fun _ => rfl
  · rw [if_neg hk, zero_mul, finsum_zero]
    exact (@finsum_of_isEmpty _ _ _ ⟨fun hl => hk (sub_eq_zero.2 hl.2.symm)⟩ _).symm

end Published2.Links.PlumbedKnot
