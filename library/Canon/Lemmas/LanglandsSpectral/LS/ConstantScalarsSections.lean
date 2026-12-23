import Canon.ClassicalLanglands.ConstantScalars

/-!
# Sections with constant scalars

A section of a sheaf of modules with scalars restricted to the constants is a section of the sheaf
of modules.  Stated once for any module, so that a particular module is not unfolded where the two
are compared.

## Main definitions

* `LanglandsSpectral.ofConstantScalars`: the underlying section.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace LanglandsSpectral

/-- A section of the sheaf with constant scalars, as a section of the module. -/
def ofConstantScalars {Y : Scheme.{u}} {R : CommRingCat.{u}} {f : Y ⟶ Spec R} {M : Y.Modules}
    {U : Y.Opens} (x : ((Scheme.Modules.toConstantScalars f).obj M).obj.obj (op U)) : Γ(M, U) :=
  x

end LanglandsSpectral

end
