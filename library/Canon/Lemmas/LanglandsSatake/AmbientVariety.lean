import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.Operations
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth

/-!
# The lattice ambients as smooth varieties

The ambient of lattices of a level, smooth and proper over the field, as a smooth variety.

## Main definitions

* `LanglandsSatake.ambientVariety`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.ProperComparison
open LanglandsStatement (MatrixRealisation)

namespace LanglandsSatake

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- A lattice ambient as a smooth variety. -/
abbrev ambientVariety (N : ℕ) : SmoothVariety k :=
  ⟨ρ.latticeAmbient N k, ρ.smooth_latticeAmbient N k,
    haveI := ρ.isProper_latticeAmbient N k; inferInstance,
    haveI := ρ.isProper_latticeAmbient N k; inferInstance⟩

end LanglandsSatake

end
