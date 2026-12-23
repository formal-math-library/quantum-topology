/-
The torsion of a fundamental family of cells and the torsion of its Euler structure.
-/
import Canon.Lemmas.Links2.EulerStructure.TorsionData
import Canon.Published2.EulerStructure.FamilyTorsion

/-!
# Torsions of fundamental families and of Euler structures

## Main results

* `Published2.EulerStructure.isFamilyTorsion_iff`: the torsion of a fundamental family of cells is
  the torsion of the Euler structure that it represents.
-/

universe u v

open AlgebraicTopology Topology Topology.CWComplex

namespace Published2.EulerStructure

variable {X E : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [Topology.CWComplex.Finite (Set.univ : Set X)] [TopologicalSpace E]
  [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] {p : C(E, X)} {F : Type v} [Field F]

/-- The torsion of a fundamental family of cells is the torsion of the Euler structure that it
represents. -/
theorem isFamilyTorsion_iff (hp : IsMaximalAbelianCovering p)
    (φ : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) →+* F)
    {f : FundamentalFamily p} {e : EulerStructure X} (hf : IsEulerTorsion.IsFamilyOf f e)
    (ω : HomologyOrientation X) (t : F) :
    IsFamilyTorsion hp φ f ω t ↔ IsEulerTorsion φ e ω t := by
  rw [IsEulerTorsion.iff_of_isFamilyOf hp φ ω hf]
  constructor
  · rintro ⟨N, ord, ε, t₀, c, k, h, h', d, h1, h2, h3, h4, h5, h6⟩
    exact ⟨N, ord, ε, c, k, h, h', d, t₀, h1, h2, h3, h4, (forall_isEmpty_cell_iff ord).1 h5, h6⟩
  · rintro ⟨N, ord, ε, c, k, h, h', d, t₀, h1, h2, h3, h4, h5, h6⟩
    exact ⟨N, ord, ε, t₀, c, k, h, h', d, h1, h2, h3, h4, (forall_isEmpty_cell_iff ord).2 h5, h6⟩

end Published2.EulerStructure
