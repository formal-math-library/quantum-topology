import Canon.LanglandsStatement.ExtensionCharacter
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Multiples of an extension

The functions `ξ, a` of a simple root `α` give an extension of `O` by the line `L_α` at every point
of `Bun_{N,F}`. We say without cohomology that it is a multiple of a fixed extension.

## Main definitions

* `LanglandsStatement.IsExtensionMultiple`: the extension of a point is `r` times a given one.
* `LanglandsStatement.HasExtensionMultiples`: the multiples of a non-split extension at all points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra
open AlgebraicGeometry.Scheme.Modules (structureModule)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}

/-- The extension that the functions `ξ, a` attach to a point is `r` times the extension
`L_α → W → O`: the lifts `w` of `1` to `W` give lifts `f w` of `1`, compatibly with restriction,
and a translation of `w` by `η` translates `f w` by `r η`. -/
def IsExtensionMultiple (A : BunUnipotentPoint P C F) (ξ a : H ⧸ P.borel) {α : X}
    {W : C.left.Modules} (i : F.associatedBundle (FDComod.character k α) ⟶ W)
    (π : W ⟶ structureModule C.left) (r : A.borel.algebra) : Prop :=
  ∃ f : ∀ U : C.left.Opens,
      {w : Γ(W, U) // π.app U w = (show Γ(structureModule C.left, U) from (1 : Γ(C.left, U)))} →
        borelFunctions A U,
    (∀ U w, IsUnitLift A ξ a U (f U w)) ∧
      (∀ (U : C.left.Opens) w w' (η : Γ(F.associatedBundle (FDComod.character k α), U)),
        w'.1 = w.1 + i.app U η →
          f U w' = f U w + scalarFunctions A U r * pullFixed A U (lineFunction η)) ∧
      ∀ (U V : C.left.Opens) (h : V ≤ U) w w',
        w'.1 = Scheme.Modules.sectionRes W h w.1 → f V w' = borelRes A h (f U w)

/-- There is a non-split extension of `O` by the line of the simple root `α` of which every point
`A` gives the multiple `s A`. -/
abbrev HasExtensionMultiples (P : Pinning k H X) (F : SchemeTorsor P.toBorelTorus.torusGroup C)
    (α : X) (s : ∀ A : BunUnipotentPoint P.toBorelTorus C F, A.borel.algebra) : Prop :=
  ∃ (ξ a : H ⧸ P.borel) (W : C.left.Modules) (i : F.associatedBundle (FDComod.character k α) ⟶ W)
    (π : W ⟶ structureModule C.left) (h : i ≫ π = 0), IsSimpleRootCoordinate P α ξ a ∧
      (ShortComplex.mk i π h).ShortExact ∧
      IsEmpty {σ : structureModule C.left ⟶ W // σ ≫ π = 𝟙 (structureModule C.left)} ∧
      ∀ A, IsExtensionMultiple A ξ a i π (s A)

end LanglandsStatement

end
