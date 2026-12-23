/-
Systems of disjoint solid tori as tubes of the links formed by their cores.
-/
import Canon.Published2.SurgeryTori.Cores

/-!
# Disjoint solid tori as a tube

* `Published2.SurgeryTori.tube`: the tube of the link formed by the cores of disjoint solid tori.
* `Published2.SurgeryTori.coreLink_eq`: the cores of a tube of a link form the link.
-/

open scoped Manifold ContDiff

namespace Published2.SurgeryTori

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {ν : Fin n → ℝ × ℂ → M}

/-- The disjoint solid tori parametrized by `ν`, as a tube of the link formed by their cores. -/
def tube (hν : IsSolidTori ν) : Knot.Tube (coreLink hν) where
  toFun := ν
  contMDiff' i := by
    obtain ⟨L, T, rfl⟩ := hν
    exact T.contMDiff i
  periodic' i t w := by
    obtain ⟨L, T, rfl⟩ := hν
    exact T.periodic i t w
  mfderiv_injective' i p := by
    obtain ⟨L, T, rfl⟩ := hν
    exact T.mfderiv_injective i p
  injective' i j s t w w' h := by
    obtain ⟨L, T, rfl⟩ := hν
    exact T.injective h
  core' _ _ := rfl

/-- The cores of the solid tori of a tube of a link form the link. -/
theorem coreLink_eq {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) (h : IsSolidTori T.toFun) :
    coreLink h = L :=
  Knot.Link.ext T.core

end Published2.SurgeryTori
