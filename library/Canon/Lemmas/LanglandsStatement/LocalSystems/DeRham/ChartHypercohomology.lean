import Canon.Lemmas.ClassicalLanglands.Hypercohomology.TwoChart
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ResidueEquiv

/-!
# The top de Rham cohomology on two charts

On a separated base covered by two affine charts, where the bundle and its one-forms are
quasi-coherent, the second hypercohomology of the covariant derivative is the module of one-forms
on the overlap modulo those of the charts and the derivatives.

## Main results

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.nonempty_hypercohomology_two_equiv`,
  `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.nonempty_ker_equiv_dual_of_charts`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open ClassicalLanglands hiding associatedBundle

namespace AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
  {V : FDComod.{u, u} k H} {U₀ U₁ : (X ⊗ S).left.Opens}

/-- The forms of an open inside a chart, seen among the one-forms. -/
theorem map_range_formsIso {W W' : (X ⊗ S).left.Opens} (h : W ≤ W') :
    (LinearMap.range (((scalars (X := X) sA).obj (formsModule P V)).obj.map (homOfLE h).op).hom).map
        ((formsIso P sA V).hom.hom.app (op W)).hom =
      LinearMap.range ((oneForms P sA V).obj.map (homOfLE h).op).hom := by
  have hsurj : Function.Surjective ((formsIso P sA V).hom.hom.app (op W')).hom :=
    (((sheafToPresheaf _ _).mapIso (formsIso P sA V)).app (op W')).toLinearEquiv.surjective
  rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, (formsIso P sA V).hom.hom.naturality,
    ModuleCat.hom_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hsurj)]

/-- The relations of two charts among the one-forms. -/
theorem map_chartRelations_formsIso :
    (c.chartRelations sA V U₀ U₁).map ((formsIso P sA V).hom.hom.app (op (U₀ ⊓ U₁))).hom =
      LinearMap.range ((oneForms P sA V).obj.map
          (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom ⊔
        LinearMap.range ((oneForms P sA V).obj.map
          (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom ⊔
        LinearMap.range ((c.covariantDerivative sA V).hom.app (op (U₀ ⊓ U₁))).hom := by
  have hD : c.derivative sA V ≫ (formsIso P sA V).hom = c.covariantDerivative sA V := by
    rw [derivative, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [chartRelations, Submodule.map_sup, Submodule.map_sup, map_range_formsIso,
    map_range_formsIso, ← hD, ← LinearMap.range_comp]
  rfl

/-- **The second hypercohomology of the covariant derivative on two affine charts.** -/
theorem nonempty_hypercohomology_two_equiv [(X ⊗ S).left.IsSeparated]
    (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁) (hcover : ∀ y, y ∈ U₀ ∨ y ∈ U₁)
    [(P.associatedBundle V).IsQuasicoherent] [(formsModule P V).IsQuasicoherent]
    (hplus : CochainComplex.IsStrictlyGE (HomologicalComplex.double (c.covariantDerivative sA V)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0) :
    Nonempty (((hypercohomology A (X ⊗ S).left.toTopCat 2).obj
        ⟨HomologicalComplex.double (c.covariantDerivative sA V)
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl), 0, hplus⟩ : Type u) ≃ₗ[A]
      ((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁)) ⧸
        c.chartRelations sA V U₀ U₁) := by
  have hM : SplitsOnAffines (𝟙 (X ⊗ S).left)
      (TwoChart.underlying ((scalars (X := X) sA).obj (formsModule P V))) :=
    splitsOnAffines_of_isQuasicoherent _
  obtain ⟨e⟩ := TwoChart.nonempty_hypercohomology_double_equiv hU₀ hU₁ (hU₀.inf hU₁) hcover
    (fun _ _ h h' => h.inf h') (c.covariantDerivative sA V)
    (splitsOnAffines_of_isQuasicoherent (P.associatedBundle V))
    (hM.of_iso ((toAbelianSheaf _ _).mapIso (formsIso P sA V))) hplus
  exact ⟨e.trans (Submodule.Quotient.equiv _ _
    (((sheafToPresheaf _ _).mapIso (formsIso P sA V)).app (op (U₀ ⊓ U₁))).toLinearEquiv
    (map_chartRelations_formsIso c sA)).symm⟩

/-- Sections with zero derivative are those with zero covariant derivative. -/
theorem ker_derivative (W : (X ⊗ S).left.Opens) :
    LinearMap.ker ((c.derivative sA V).hom.app (op W)).hom =
      LinearMap.ker ((c.covariantDerivative sA V).hom.app (op W)).hom := by
  ext s
  exact map_eq_zero_iff _
    (((sheafToPresheaf _ _).mapIso (formsIso P sA V)).app (op W)).symm.toLinearEquiv.injective

/-- A duality of horizontal sections and the top classes on two charts is a duality of horizontal
sections and the second hypercohomology. -/
theorem nonempty_ker_equiv_dual_of_charts [(X ⊗ S).left.IsSeparated] {V' : FDComod.{u, u} k H}
    (hU₀ : IsAffineOpen U₀) (hU₁ : IsAffineOpen U₁) (hcover : ∀ y, y ∈ U₀ ∨ y ∈ U₁)
    (hM : (formsModule P V).IsQuasicoherent)
    (hplus : CochainComplex.IsStrictlyGE (HomologicalComplex.double (c.covariantDerivative sA V)
      (show (ComplexShape.up ℤ).Rel 0 1 from rfl)) 0)
    (e : LinearMap.ker ((c.derivative sA V').hom.app (op ⊤)).hom ≃ₗ[A] Module.Dual A
      (((scalars (X := X) sA).obj (formsModule P V)).obj.obj (op (U₀ ⊓ U₁)) ⧸
        c.chartRelations sA V U₀ U₁)) :
    Nonempty (LinearMap.ker ((c.covariantDerivative sA V').hom.app (op ⊤)).hom ≃ₗ[A]
      Module.Dual A ((hypercohomology A (X ⊗ S).left.toTopCat 2).obj
        ⟨HomologicalComplex.double (c.covariantDerivative sA V)
          (show (ComplexShape.up ℤ).Rel 0 1 from rfl), 0, hplus⟩ : Type u)) := by
  have : (P.associatedBundle V).IsQuasicoherent :=
    P.isTorsorAction.isQuasicoherent_associatedBundle V
  obtain ⟨f⟩ := c.nonempty_hypercohomology_two_equiv sA hU₀ hU₁ hcover hplus
  exact ⟨(LinearEquiv.ofEq _ _ (c.ker_derivative sA ⊤).symm).trans (e.trans f.dualMap)⟩

end AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
