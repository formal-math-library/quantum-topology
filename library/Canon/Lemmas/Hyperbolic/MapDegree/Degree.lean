/-
The degree of a map to a hyperbolic manifold that is given off the vertices.
-/
import Canon.Hyperbolic.RefinedBlochInvariant
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SmallSimplex
import Canon.Lemmas.Hyperbolic.MapDegree.LocalClass

/-!
# The degree over a point of a hyperbolic manifold

A map from an oriented glued space without its vertices to an oriented hyperbolic manifold `M` has a
degree over each point of `M` whose preimage is compact. Neumann and Yang ask it to be one over
almost every point (neumann-yang-bloch-invariants-hyperbolic, page 3).

## Main definitions and results

* `Hyperbolic.HasDegreeOver`: the degree over a point.
* `Hyperbolic.HasDegreeOver.eq`: there is at most one.
-/

noncomputable section

open AlgebraicTopology FiniteTypeFoundations Set

namespace Hyperbolic

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The map `f` from the glued space without its vertices to the oriented hyperbolic manifold
`M = H³/Γ` has the degree `d` over the image `y` of the point `p` of hyperbolic space: its class over
`y` is `d` times the local orientation of `M` at `y`. This is tested on the tetrahedra `s` of
hyperbolic space that embed in `M` and have `p` as an interior point: the local orientation is the
class of `s` with its orientation sign. -/
def HasDegreeOver (K : OrderedGluing) (ε : Fin K.numTet → ℤ) (f : K.Space → CuspCompactification Γ)
    (p : UpperHalfSpace) (d : ℤ) : Prop :=
  ∀ (s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace)) (v : stdSimplex ℝ (Fin 4)),
    Function.Injective (projectedSimplex Γ s) → (∀ i, 0 < v.1 i) → s v = p →
      K.HasClassOver ε f (projectedSimplex Γ s v)
        (d • simplexSign (fun u => (s u).coordinates) •
          relativeHomology.ofSimplex ℤ univ {projectedSimplex Γ s v}ᶜ (subset_univ _) 3
            (projectedSimplex Γ s))

/-- **There is at most one degree over a point.** -/
theorem HasDegreeOver.eq (hΓ : IsTorsionFreeKleinian Γ) {K : OrderedGluing}
    {ε : Fin K.numTet → ℤ} {f : K.Space → CuspCompactification Γ} {p : UpperHalfSpace} {d d' : ℤ}
    (h : HasDegreeOver K ε f p d) (h' : HasDegreeOver K ε f p d') : d = d' := by
  let S : CompleteStructure (MulAction.orbitRel.Quotient Γ UpperHalfSpace) :=
    ⟨Γ, hΓ.free, hΓ.properlyDiscontinuous, .refl _⟩
  obtain ⟨s, v, P, hv, hs, hP, hinj, hbij⟩ := S.exists_smallSimplex hΓ.le_range p
  obtain rfl : P = projectedSimplex Γ s := ContinuousMap.ext hP
  have hsign : simplexSign (fun u => (s u).coordinates) ≠ 0 := by
    rw [simplexSign]
    split_ifs <;> decide
  have e := (h s v hinj hv hs).eq (h' s v hinj hv hs)
  rw [smul_smul, smul_smul] at e
  exact mul_right_cancel₀ hsign (hbij.1 e)

end Hyperbolic

end
