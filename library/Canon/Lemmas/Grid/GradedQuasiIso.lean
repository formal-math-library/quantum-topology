/-
Maps of grid complexes that are quasi-isomorphisms of the associated graded complexes.
-/
import Canon.Lemmas.Grid.FilteredEquiv

/-!
# Graded quasi-isomorphisms of grid complexes

`Grid.Diagram.GradedQuasiIso k G G' m m' e e' S S'` says that some map of the free modules on the
generators `U^m x` satisfies the hypotheses of the criterion
`Grid.Diagram.filteredEquiv_of_gradedQuasiIso`.  The commutations and the stabilizations give such
maps, from which quasi-isomorphisms are read for the multi-filtration as well as for the coarser
filtration by the sum of its degrees.

## Main definitions

* `Grid.Diagram.IsGradedQuasiIso`: such a map, with its part preserving the bidegrees.
* `Grid.Diagram.GradedQuasiIso`: such a map exists.

## Main results

* `Grid.Diagram.GradedQuasiIso.filteredEquiv`: it gives quasi-isomorphic grid complexes.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' l : ℕ} (k : Type*) [CommRing k]

/-- The map `φ` from the generators `U^m x` of `G` to those of `G'` commutes or anticommutes,
with the sign `ε`, with the counts of all empty rectangles and carries the variables of the columns
`m i` to those of the columns `m' i`; it is the sum of the part `φ₀` preserving the labelled
bidegrees, which is bijective on the homology of the associated graded complexes, and a part
preserving the Maslov grading and strictly lowering the labelled Alexander multi-grading. -/
def IsGradedQuasiIso (G : Diagram n) (G' : Diagram n') (m : Fin l → Fin n) (m' : Fin l → Fin n')
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (S : EmptyRectB n → ℤˣ) (S' : EmptyRectB n' → ℤˣ)
    (φ φ₀ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k)) (ε : ℤˣ) : Prop :=
    φ ∘ₗ G.rectOp k S ∅ = ((ε : ℤ) : k) • (G'.rectOp k S' ∅ ∘ₗ φ) ∧
    (∀ i, φ ∘ₗ mulVar k (Equiv.Perm (Fin n)) (m i) =
      mulVar k (Equiv.Perm (Fin n')) (m' i) ∘ₗ φ) ∧
    (∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), φ₀ (Finsupp.single g 1) ∈
      Finsupp.supported k k {g' | G'.labelledDegree e' g' = G.labelledDegree e g}) ∧
    (∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), (φ - φ₀) (Finsupp.single g 1) ∈
      Finsupp.supported k k {g' | (G'.labelledDegree e' g').1 = (G.labelledDegree e g).1 ∧
        (G'.labelledDegree e' g').2 < (G.labelledDegree e g).2}) ∧
    φ₀ ∘ₗ G.blockedBoundary k S ∅ = ((ε : ℤ) : k) • (G'.blockedBoundary k S' ∅ ∘ₗ φ₀) ∧
    (∀ c, G.blockedBoundary k S ∅ c = 0 →
      φ₀ c ∈ LinearMap.range (G'.blockedBoundary k S' ∅) →
        c ∈ LinearMap.range (G.blockedBoundary k S ∅)) ∧
    ∀ c', G'.blockedBoundary k S' ∅ c' = 0 →
      ∃ c, G.blockedBoundary k S ∅ c = 0 ∧
        c' - φ₀ c ∈ LinearMap.range (G'.blockedBoundary k S' ∅)

/-- Some map and some part of it form a graded quasi-isomorphism in the sense of
`Grid.Diagram.IsGradedQuasiIso`. -/
def GradedQuasiIso (G : Diagram n) (G' : Diagram n') (m : Fin l → Fin n) (m' : Fin l → Fin n')
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (S : EmptyRectB n → ℤˣ) (S' : EmptyRectB n' → ℤˣ) : Prop :=
  ∃ (φ φ₀ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n') × (Fin n' → ℕ)) →₀ k)) (ε : ℤˣ),
    G.IsGradedQuasiIso k G' m m' e e' S S' φ φ₀ ε

variable {k}

/-- A graded quasi-isomorphism gives quasi-isomorphic grid complexes. -/
theorem GradedQuasiIso.filteredEquiv {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'} {e : G.Component ≃ Fin l} {e' : G'.Component ≃ Fin l}
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ}
    (h : G.GradedQuasiIso k G' m m' e e' S S') (hme : ∀ i, e (G.comp (m i)) = i)
    (hS : IsSignFunction k S) (hS' : IsSignFunction k S') :
    G.FilteredEquiv k G' m m' e e' S S' :=
  let ⟨φ, φ₀, ε, hd, hU, h₀, hlt, hd₀, hinj, hsurj⟩ := h
  filteredEquiv_of_gradedQuasiIso e e' hme hS hS' φ φ₀ ε hd hU h₀ hlt hd₀ hinj hsurj

end Diagram

end Grid
