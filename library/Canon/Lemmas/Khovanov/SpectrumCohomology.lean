/-
The reduced cohomology of a Khovanov spectrum from the cohomology of its space.
-/
import Canon.Khovanov.Spectrum
import Canon.Lemmas.Khovanov.BurnsideCochain
import Canon.Lemmas.Topology.FormalSuspension

/-!
# The reduced cohomology of a Khovanov spectrum and Khovanov homology: the degrees

A Khovanov spectrum of an oriented diagram is the formal desuspension, `k + n₋` times, of the
space `|R|` of a `k`-dimensional spatial refinement `R` of a Khovanov functor.  So its reduced
cohomology in the degree `i` is the cohomology of `|R|` in the degree `i + k + n₋`, and zero
if this number is negative.  If the cohomology of `|R|` vanishes below the degree `k` and is,
in the degree `k + m`, the homology of the Khovanov bracket in the height `m`, or the
cohomology of the cochains of the Khovanov functor, then the reduced cohomology of the
spectrum is Khovanov homology in every degree.

## Main results

* `KhovanovB.nonempty_reducedCohomology_linearEquiv_homology`: from the homology of the
  bracket.
* `KhovanovB.nonempty_reducedCohomology_linearEquiv_homology_of_cochain`: from the cohomology
  of the cochains of a Khovanov functor, with any signs of the edges of the cube that square to
  one and anticommute around the faces.
-/

namespace KhovanovB

open CategoryTheory Burnside Topology

universe u

variable (S : Type u) [CommRing S] {D : Diagram.PD} {o : D.Orientation} {j : ℤ}

/-- **From the cohomology of the space to the reduced cohomology of the spectrum.**  Let `E` be
a formal suspension of the degree `-(k + n₋)`, for the number `n₋` of negative crossings of the
oriented diagram `(D, o)`.  If the cohomology of the space of `E` relative to its base point
vanishes below the degree `k` and is isomorphic, in every degree `k + m`, to the homology of the
Khovanov bracket of `D` in the height `m` and the degree `j - n₊ + 2 n₋`, then the reduced
cohomology of `E` is isomorphic to the Khovanov homology of `(D, o)` in the quantum grading `j`,
in every degree. -/
theorem nonempty_reducedCohomology_linearEquiv_homology (E : FormalSuspension.{0}) (k : ℕ)
    (hdeg : E.degree =
      -(k : ℤ) - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    (hlow : ∀ q : ℕ, q < k →
      Subsingleton (AlgebraicTopology.relativeCohomology S E.space.right S {E.space.pt} q))
    (hcoh : ∀ m : ℕ, Nonempty
      (AlgebraicTopology.relativeCohomology S E.space.right S {E.space.pt} (k + m) ≃ₗ[S]
        bracketHomology S D m
          (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
            2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)))
    (i : ℤ) : Nonempty (E.reducedCohomology S S i ≃ₗ[S] homology S D o i j) := by
  by_cases hi : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card < 0
  · have h1 : Subsingleton (homology S D o i j) :=
      BurnsideCochain.subsingleton_homology_of_add_neg S D o j hi
    have h2 : Subsingleton (E.reducedCohomology S S i) := by
      by_cases hlt : i < E.degree
      · exact FormalSuspension.subsingleton_reducedCohomology S S E hlt
      · have hq : (((i - E.degree).toNat : ℕ) : ℤ) + E.degree = i := by
          rw [Int.toNat_of_nonneg (by omega)]
          omega
        have h3 := hlow (i - E.degree).toNat (by omega)
        exact (FormalSuspension.reducedCohomologyEquiv S S E hq).toEquiv.subsingleton
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  · have hm : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card =
        ((i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card).toNat :
          ℕ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have hq : (((k + (i + (Finset.univ.filter fun c : Fin D.numCrossings =>
        D.sign o c = -1).card).toNat : ℕ) : ℕ) : ℤ) + E.degree = i := by
      push_cast
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    obtain ⟨e₂⟩ := hcoh (i + (Finset.univ.filter fun c : Fin D.numCrossings =>
      D.sign o c = -1).card).toNat
    obtain ⟨e₃⟩ := BurnsideCochain.nonempty_linearEquiv_bracketHomology_of_eq S D hm.symm
      (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
    exact ⟨(FormalSuspension.reducedCohomologyEquiv S S E hq).trans (e₂.trans e₃)⟩

variable {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}

/-- **From the cochains of a Khovanov functor to the reduced cohomology of the spectrum.**  Let
`F` be a Khovanov functor of the oriented diagram `(D, o)` in the quantum grading `j` and `R` a
`k`-dimensional spatial refinement of `F`.  If the cohomology of the space of the realisation
of `R` relative to its base point vanishes below the degree `k` and is isomorphic, in every
degree `k + m`, to the cohomology in the degree `m` of the cochains of `F`, for some signs of
the edges of the cube that square to one and anticommute around the faces, then the reduced
cohomology of the Khovanov spectrum made of `R`, the formal desuspension `n₋` times of the
realisation, is isomorphic to the Khovanov homology of `(D, o)` in the quantum grading `j`, in
every degree. -/
theorem nonempty_reducedCohomology_linearEquiv_homology_of_cochain
    (hF : IsBurnsideFunctor D o {j} F) {k : ℕ} (R : SpatialRefinement F k)
    (sg : (Fin D.numCrossings → Bool) → Fin D.numCrossings → ℤ) (h1 : ∀ s c, sg s c * sg s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sg s c * sg (Function.update s c true) c' = -(sg s c' * sg (Function.update s c' true) c))
    (hlow : ∀ q : ℕ, q < k → Subsingleton (AlgebraicTopology.relativeCohomology S
      R.realization.space.right S {R.realization.space.pt} q))
    (hcoh : ∀ m : ℕ, Nonempty
      (AlgebraicTopology.relativeCohomology S R.realization.space.right S
          {R.realization.space.pt} (k + m) ≃ₗ[S]
        (↥(LinearMap.ker (CubeCochain.differential F S S sg m)) ⧸
          (FilteredCohomology.coboundaries (CubeCochain.differential F S S sg) m).comap
            (LinearMap.ker (CubeCochain.differential F S S sg m)).subtype)))
    (i : ℤ) :
    Nonempty ((R.realization.suspend
        (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ))
      ).reducedCohomology S S i ≃ₗ[S] homology S D o i j) := by
  refine nonempty_reducedCohomology_linearEquiv_homology S
    (R.realization.suspend
      (-((Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card : ℤ))) k
    (sub_eq_add_neg _ _).symm hlow (fun m => ?_) i
  obtain ⟨e₁⟩ := hcoh m
  obtain ⟨e₂⟩ := BurnsideCochain.nonempty_linearEquiv_bracketHomology S hF sg h1 hanti m
  exact ⟨e₁.trans e₂⟩

end KhovanovB
