import Canon.Lemmas.LanglandsSpectral.LS.ResidueDuality

/-!
# The residue dualities of one residue on the curve

One pairing of the functions on the overlap of two charts of a curve gives residue dualities for
all groups, forms and local systems over fields.

## Main definitions

* `LanglandsSpectral.curveResidue`: the pairing of functions.
* `LanglandsSpectral.residueEquiv`: the duality of a torsor with connection over a field.
* `LanglandsSpectral.localSystemDuality`: the duality of a local system over a field.

## Main results

* `LanglandsSpectral.isResidueDuality_residueEquiv`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct KaehlerDifferential
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst
open ClassicalLanglands.DetCohomology.Lattice ClassicalLanglands.DetCohomology.Trace
  ClassicalLanglands.Picard

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- A pairing of functions on the overlap of two charts by residues: the value at `a db`. -/
def curveResidue (a b : Γ(X.left, C.U₀ ⊓ C.U₁)) : k :=
  (exists_functionDuality C.toTwoChartCurve).choose.B a (D k C.toTwoChartCurve.A b)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {V V' : FDComod.{u, u} k H}
  (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  (hperf : Function.Bijective B)

include hperf in
/-- The pairing gives a residue duality of every torsor with connection over a field. -/
theorem exists_isResidueDuality_curveResidue {K : Type u} [CommRing K] (hK : IsField K)
    [Algebra k K] {S : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    (hS : IsSpecBase K S sA) {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) {f : (X ⊗ S).left ⟶ Spec (CommRingCat.of K)}
    (hf : f = (CartesianMonoidalCategory.snd X S).left ≫ sA) :
    ∃ e, IsResidueDuality C B hB (sA := sA) c f (curveResidue C) e :=
  exists_residueDuality_of_isField B hB C hperf
    (exists_functionDuality C.toTwoChartCurve).choose_spec.1
    (exists_functionDuality C.toTwoChartCurve).choose_spec.2 hK hS c hf

/-- The residue duality of a torsor with connection over a field for the pairing. -/
def residueEquiv {K : Type u} [CommRing K] (hK : IsField K) [Algebra k K]
    {S : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    (hS : IsSpecBase K S sA) {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) :
    ResidueEquiv (V := V) (V' := V') c sA ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₀)
      ((CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ C.U₁) :=
  (exists_isResidueDuality_curveResidue C B hB hperf hK hS c rfl).choose

/-- It is the duality of the pairing. -/
theorem isResidueDuality_residueEquiv {K : Type u} [CommRing K] (hK : IsField K) [Algebra k K]
    {S : Over (Spec (CommRingCat.of k))} {sA : S.left ⟶ Spec (CommRingCat.of K)}
    (hS : IsSpecBase K S sA) {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ S)}
    (c : P.ConnectionAlongFst) :
    IsResidueDuality C B hB (sA := sA) c ((CartesianMonoidalCategory.snd X S).left ≫ sA)
      (curveResidue C) (residueEquiv C B hB hperf hK hS c) :=
  (exists_isResidueDuality_curveResidue C B hB hperf hK hS c rfl).choose_spec

variable (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
  (hA : IsField A.toBunPoint.algebra)

/-- **The residue duality of a local system over a field.** -/
def localSystemDuality :
    A.horizontalSections V' ≃ₗ[A.toBunPoint.algebra]
      Module.Dual (CommRingCat.of A.toBunPoint.algebra)
        (overlapForms C V A ⧸ overlapRelations C V A) :=
  sectionsResidueEquiv C (residueEquiv C B hB hperf hA
    (S := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)) (sA := 𝟙 _) rfl A.connection)

end LanglandsSpectral

end
