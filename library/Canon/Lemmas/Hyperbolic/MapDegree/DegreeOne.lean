/-
Degree-one ideal triangulations are those whose map has the local degree one.
-/
import Canon.Lemmas.Hyperbolic.MapDegree.Count

/-!
# Degree-one ideal triangulations and the local degree

Neumann and Yang ask of the map of a degree-one ideal triangulation of `M` that it has degree one
almost everywhere in `M` (neumann-yang-bloch-invariants-hyperbolic, page 3), and
`Hyperbolic.DegreeOneTriangulation` that the ideal simplices cover almost every point of `M` once,
counted with orientation. These are the same condition.

## Main result

* `Hyperbolic.exists_degreeOneTriangulation_iff_localDegree`
-/

noncomputable section

open AlgebraicTopology Filter Set SingularSubdivision Topology

namespace Hyperbolic

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- **A degree-one ideal triangulation is one whose map has degree one almost everywhere.** Let `f`
be a map to `M = H³/Γ` from tetrahedra `K` with the orientation `ε`, without their vertices, that
lifts on each tetrahedron to a map to an ideal simplex with its vertices. These data form a
degree-one ideal triangulation if and only if `f` has the local degree one over almost every point
`y` of `M`: it is continuous, the points that go to `y` form a compact set, and `f` carries the
class `α` of the oriented tetrahedra along this set to the local orientation of `M` at `y`. The
latter is the class of every tetrahedron `s` of hyperbolic space that embeds in `M` with `y` inside,
with its orientation sign; there are such tetrahedra around every point. -/
theorem exists_degreeOneTriangulation_iff_localDegree {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    (hε : K.IsOrientation ε) {f : K.Space → CuspCompactification Γ} (D : IdealizationData Γ K f)
    (h₁ : ∀ t x, (∀ i, x ≠ stdSimplex.vertex i) → D.lift t x ∈ idealSimplex (D.point t))
    (h₂ : ∀ t i, Tendsto (D.lift t) (𝓝[≠] stdSimplex.vertex i) (idealNhds (D.point t i))) :
    (∃ (R : DegreeOneTriangulation Γ) (h : _), R = ⟨K, ε, hε, f, D, h₁, h₂, h⟩) ↔
      ∀ᵐ p : UpperHalfSpace, ∀ (s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace))
        (v : stdSimplex ℝ (Fin 4)), Function.Injective (projectedSimplex Γ s) →
        (∀ i, 0 < v.1 i) → s v = p → ∀ y, projectedSimplex Γ s v = y →
          ∃ (g : C(K.offVertices, CuspCompactification Γ)) (α : homologyAlong ℤ (g ⁻¹' {y}) 3),
            (∀ x, g x = f x) ∧ IsCompact (g ⁻¹' {y}) ∧
            (relativeHomology.map ℤ K.inclOffVertices (subset_univ (g ⁻¹' {y})ᶜ)
              (subset_univ (Subtype.val '' (g ⁻¹' {y}))ᶜ) (mapsTo_univ _ _)
              (fun _ hx h => hx (Subtype.val_injective.mem_set_image.1 h)) 3).hom α =
                relativeClass _ (K.imageChain ε (ContinuousMap.id K.Space)) ∧
            (relativeHomology.map ℤ g (subset_univ (g ⁻¹' {y})ᶜ) (subset_univ {y}ᶜ)
              (mapsTo_univ _ _) (fun _ hx => hx) 3).hom α =
                simplexSign (fun u => (s u).coordinates) •
                  relativeHomology.ofSimplex ℤ univ {y}ᶜ (subset_univ _) 3
                    (projectedSimplex Γ s) := by
  have e := D.ae_coveringDegree_eq_one_iff hε h₁ h₂
  simp only [HasDegreeOver, one_smul] at e
  simp only [forall_eq']
  exact ⟨fun ⟨_, h, _⟩ => e.1 h, fun h => ⟨_, e.2 h, rfl⟩⟩

end Hyperbolic

end
