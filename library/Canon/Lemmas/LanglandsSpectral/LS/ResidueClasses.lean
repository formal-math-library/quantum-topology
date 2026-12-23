import Canon.Lemmas.LanglandsSpectral.LS.DeRhamAtPointCharts
import Canon.Lemmas.LanglandsSpectral.LS.ResidueDuality
import Mathlib.LinearAlgebra.Contraction

/-!
# Classes of degree two as functionals on horizontal sections

The classes of degree two on two charts, one-forms on the overlap modulo the image of the complex
of the charts, are the forms on the overlap modulo the relations of the charts.  A duality of a
space of sections with such classes makes the classes with coefficients in a module the linear
maps from the sections to the module.

## Main definitions

* `LanglandsSpectral.chartClassesEquiv`: the two descriptions of the classes.
* `LanglandsSpectral.classPairing`: a class with coefficients as a map on sections.

## Main results

* `LanglandsSpectral.range_chartSecond_covariantDerivative`.
* `LanglandsSpectral.classPairing_lTensor`, `LanglandsSpectral.bijective_classPairing`.
-/

noncomputable section

universe u v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood TensorProduct
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

namespace LanglandsSpectral

section Charts

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
  (V : FDComod.{u, u} k H) (U₀ U₁ : (X ⊗ S).left.Opens)

/-- The image of the complex of two charts among the one-forms consists of the relations. -/
theorem range_chartSecond_covariantDerivative :
    LinearMap.range (chartSecond (c.covariantDerivative sA V) U₀ U₁) =
      (c.chartRelations sA V U₀ U₁).map ((formsIso P sA V).hom.hom.app (op (U₀ ⊓ U₁))).hom := by
  rw [map_chartRelations_formsIso, chartSecond, LinearMap.range_coprod, LinearMap.range_neg,
    chartDiff, LinearMap.range_coprod, LinearMap.range_neg, sup_comm]

/-- The classes of degree two on two charts among the one-forms and among the forms. -/
def chartClassesEquiv :
    ((oneForms P sA V).obj.obj (op (U₀ ⊓ U₁)) ⧸
        LinearMap.range (chartSecond (c.covariantDerivative sA V) U₀ U₁)) ≃ₗ[A]
      ((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁)) ⧸
        c.chartRelations sA V U₀ U₁ :=
  (Submodule.Quotient.equiv _ _
    (((sheafToPresheaf _ _).mapIso (formsIso P sA V)).app (op (U₀ ⊓ U₁))).toLinearEquiv
    (range_chartSecond_covariantDerivative c sA V U₀ U₁).symm).symm

/-- The class of the one-form of a form is the class of the form. -/
theorem chartClassesEquiv_mk_formsIso
    (x : ((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁))) :
    chartClassesEquiv c sA V U₀ U₁
        (Submodule.Quotient.mk ((formsIso P sA V).hom.hom.app (op (U₀ ⊓ U₁)) x)) =
      Submodule.Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).2 rfl

end Charts

section Pairing

variable {K : Type u} [CommRing K] {Q S : Type v} [AddCommGroup Q] [Module K Q] [AddCommGroup S]
  [Module K S] (Ψ : S ≃ₗ[K] Module.Dual K Q) (V : Type v) [AddCommGroup V] [Module K V]

/-- A class with coefficients as a linear map on the sections dual to the classes. -/
def classPairing : Q ⊗[K] V →ₗ[K] S →ₗ[K] V :=
  dualTensorHom K S V ∘ₗ Ψ.toLinearMap.flip.rTensor V

/-- The value of a class with a coefficient at a section. -/
@[simp]
theorem classPairing_tmul (q : Q) (v : V) (s : S) :
    classPairing Ψ V (q ⊗ₜ[K] v) s = Ψ s q • v := by
  simp [classPairing]

/-- The pairing is natural in the coefficients. -/
theorem classPairing_lTensor {W : Type v} [AddCommGroup W] [Module K W] (ψ : V →ₗ[K] W)
    (t : Q ⊗[K] V) : classPairing Ψ W (ψ.lTensor Q t) = ψ ∘ₗ classPairing Ψ V t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul q v => exact LinearMap.ext fun s => by simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.comp_add]

/-- Over a field, with finitely many independent sections, the pairing is perfect. -/
theorem bijective_classPairing (hK : IsField K) [Module.Finite K S] :
    Function.Bijective (classPairing Ψ V) := by
  obtain ⟨F, rfl⟩ : ∃ F : Field K, F.toCommRing = ‹CommRing K› := ⟨hK.toField, rfl⟩
  have := Module.Finite.equiv Ψ
  have : Module.Finite K Q := (Module.finite_dual_iff K).1 this
  have hflip : Function.Bijective Ψ.toLinearMap.flip := by
    have h : Ψ.toLinearMap.flip = Ψ.toLinearMap.dualMap ∘ₗ Module.Dual.eval K Q :=
      LinearMap.ext fun q => LinearMap.ext fun s => rfl
    rw [h, LinearMap.coe_comp]
    exact Ψ.dualMap.bijective.comp (Module.evalEquiv K Q).bijective
  rw [classPairing, LinearMap.coe_comp]
  exact (dualTensorHomEquiv K S V).bijective.comp
    (LinearEquiv.rTensor V (LinearEquiv.ofBijective _ hflip)).bijective

end Pairing

end LanglandsSpectral

end
