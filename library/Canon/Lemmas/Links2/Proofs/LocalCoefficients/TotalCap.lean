/-
The cap product of twisted cochains of all degrees at once.
-/
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Cap
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TwistedTotal

/-!
# The total cap product

A function on the singular simplices of all dimensions is a cochain in each degree.  Its cap product
`Canon.EdgeTwist.totalCap` with a chain is a chain in each degree, and there it is the cap product
with local coefficients of a part of the cochain.

## Main results

* `Published2.Links.LocalCoefficients.totalCap_eq`: the cap products agree in each degree.
-/

open Canon

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

/-- The part of degree `m` of a total cap product comes from the part of degree `k` of the cochain,
for `k + m = n`. -/
theorem degreePart_totalCap {W : Set X} (θ : EdgeTwist W R) {k m n : ℕ} (h : k + m = n)
    (Φ : AnySimplex W → R) (c : TwistedChains X R n) :
    degreePart m (θ.totalCap n Φ c) =
      θ.cap h (fun σ ↦ Φ ⟨k, σ⟩) (EdgeTwist.restrictChain R W n c) := by
  have key : ∀ (m' : ℕ) (h' : k + m' = n), m' = m → degreePart m (inclDegree m'
      (θ.cap h' (fun σ ↦ Φ ⟨k, σ⟩) (EdgeTwist.restrictChain R W n c))) =
        θ.cap h (fun σ ↦ Φ ⟨k, σ⟩) (EdgeTwist.restrictChain R W n c) := by
    rintro m' h' rfl
    exact degreePart_inclDegree _
  rw [θ.totalCap_apply, map_sum, Finset.sum_eq_single ⟨k, by omega⟩]
  · exact key _ _ (by simp only; omega)
  · rintro b - hb
    exact degreePart_inclDegree_of_ne (fun h' ↦ hb (Fin.ext (by simp only; omega))) _
  · simp

/-- **The total cap product.**  Let `θ` be a system of units on the singular edges of a subset `W`
of a space, `Φ` a function on the singular simplices of `W` of all dimensions and `c` a chain of
degree `n` of the space.  For `k + m = n` the part of degree `m` of their total cap product is the
cap product of the part of `Φ` of degree `k`, a cochain with coefficients in the system of rank one,
and the part of `c` in `W`, when the order of the vertices of all simplices is reversed. -/
theorem totalCap_eq {W : Set X} (θ : EdgeTwist W R) {k m n : ℕ} (h : k + m = n)
    (Φ : AnySimplex W → R) (c : TwistedChains X R n) :
    along (ofUnits (edgeTwistEquiv θ)) (reversal m)
        (chainEquiv θ m (degreePart m (θ.totalCap n Φ c))) =
      map (ContinuousMap.id W) (tensorTrivial θ) m
        (cap (ofUnits (edgeTwistEquiv θ)) (ofUnits (edgeTwistEquiv (EdgeTwist.trivial W R)))
          (show m + k = n by omega)
          (coalong (ofUnits (edgeTwistEquiv θ)) (reversal k) fun σ ↦ Φ ⟨k, σ⟩)
          (along (ofUnits (edgeTwistEquiv (EdgeTwist.trivial W R))) (reversal n)
            (chainEquiv (EdgeTwist.trivial W R) n (EdgeTwist.restrictChain R W n c)))) := by
  rw [degreePart_totalCap θ h]
  exact cap_eq θ h _ _

end Published2.Links.LocalCoefficients
