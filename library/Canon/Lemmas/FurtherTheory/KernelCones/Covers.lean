/-
Covers of the sheaves on a product on which a kernel acts by its transform.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.FlatCover
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.CoherentAbelian
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalCover
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductSingle
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.FreeKernel
import Canon.Lemmas.FurtherTheory.KernelCones.Amplitude
import Canon.Lemmas.FurtherTheory.KernelCones.ExternalConvolution
import Canon.Lemmas.StatementNotions.EquivariantSheaf.KernelAdjoints.Criterion

/-!
# Covers on which a kernel acts by its transform

Every coherent sheaf on a product of two varieties `Y_a × Y_b` is a quotient of a finite sum of
external products of flat sheaves, and a kernel acts on these by its transform on the second factor.

## Main results

* `FurtherTheory.EquivariantSheaf.hasTwoDegreeCovers_convolution`
-/

open CategoryTheory CategoryTheory.Linear Limits AlgebraicGeometry GradedRingDiagram ComplexShape

open DerivedCategory (homologyFunctor singleFunctor)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- An additive functor that vanishes on the summands vanishes on a finite sum. -/
theorem isZero_map_biproduct {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {J : Type} [Finite J] (f : J → C) [HasBiproduct f]
    (h : ∀ j, IsZero (F.obj (f j))) : IsZero (F.obj (⨁ f)) := by
  cases nonempty_fintype J
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biproduct.total, F.map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [F.map_comp, (h j).eq_of_tgt (F.map (biproduct.π f j)) 0, zero_comp]

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P} {Y : GradedRingDiagram Q}

/-- The external product with a sheaf has cohomology only where the complex has. -/
theorem isZero_homology_externalProduct_single (M : W.Modules) {B : DerivedCategory Y.Modules}
    {j : ℤ} (hB : IsZero ((homologyFunctor Y.Modules j).obj B)) :
    IsZero ((homologyFunctor (W.prod Y).Modules j).obj
      (((derivedExternalProduct W Y).obj ((singleFunctor W.Modules 0).obj M)).obj B)) :=
  (((externalProduct W Y).obj M).map_isZero hB).of_iso ((homologyFunctor _ j).mapIso
    (((derivedExternalProduct W Y).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ W.Modules 0).app M) ≪≫
      derivedExternalProductObjSingleIso M).app B) ≪≫
    (((externalProduct W Y).obj M).mapDerivedHomologyIso j).app B)

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}

/-- The cohomology of a kernel applied to an external product. -/
theorem isZero_homology_convolution_externalProduct {K : DerivedCategory (X.prod Y).Modules}
    (A : W.Modules) {B : X.Modules} {n j : ℤ}
    (hB : IsZero ((homologyFunctor Y.Modules (j - n)).obj
      (((fourierMukai X Y).obj K).obj ((singleFunctor X.Modules 0).obj B)))) :
    IsZero ((homologyFunctor (W.prod Y).Modules j).obj (((convolution W X Y).obj K).obj
      ((singleFunctor _ n).obj (((externalProduct W X).obj A).obj B)))) :=
  isZero_homology_obj_single _ ((isZero_homology_externalProduct_single A hB).of_iso
    ((homologyFunctor _ _).mapIso (((convolution W X Y).obj K).mapIso
      (derivedExternalProductPairIso A B).symm ≪≫ convolutionExternalIso K _ _)))

section Charts

open CautisKamnitzer

variable {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- **Every coherent sheaf on `Y_a × Y_b` is a quotient of one on which additive functors vanish**
that vanish on the external products of flat coherent sheaves. -/
theorem exists_external_cover_isZero
    {M : ((chartDiagram ha d w).prod (chartDiagram hb d w)).Modules} (hM : IsCoherent M) :
    ∃ (L : _) (f : L ⟶ M), IsCoherent L ∧ Epi f ∧
      ∀ {R : Type} [Preorder R] {Z : GradedRingDiagram R} (F : _ ⥤ Z.Modules) [F.Additive],
        (∀ A B, isCoherentFlat _ A → isCoherentFlat _ B →
          IsZero (F.obj (((externalProduct _ _).obj A).obj B))) → IsZero (F.obj L) := by
  let X := chartDiagram ha d w
  let Y := chartDiagram hb d w
  have := Abelian.hasFiniteBiproducts (C := (X.prod Y).Modules)
  obtain ⟨J, hJ, A, B, f, hA, hB, hf⟩ := exists_external_cover hM
  let L := fun j => ((externalProduct X Y).obj (A j)).obj (B j)
  exact ⟨⨁ L, (biproduct.isoCoproduct L).hom ≫ Sigma.desc f,
    (isCoherent (X.prod Y)).prop_of_isLimit_fan (biproduct.isLimit L)
      fun j => IsCoherent.externalProduct (hA j).1 (hB j).1, inferInstance,
    fun F _ h => isZero_map_biproduct F L fun j => h _ _ (hA j) (hB j)⟩

variable [LinearOrder (Fin b → Fin 2)] {R : Type} [Preorder R] {Z : GradedRingDiagram R}
  [IsLocalizing Z] {m : ℕ} (hZ : ∀ U, Algebra.IsPolynomialLocalization ℂ (Z.ring U) m)
  {K : DerivedCategory ((chartDiagram hb d w).prod Z).Modules}
  (hK : isBoundedCoherent ((chartDiagram hb d w).prod Z) K)

include hZ hK in
/-- **Convolution with a kernel has covers in two neighbouring degrees** if its transform sends flat
coherent sheaves to two neighbouring degrees. -/
theorem hasTwoDegreeCovers_convolution {c : ℤ}
    (h : ∀ L, isCoherentFlat (chartDiagram hb d w) L → ∀ j : ℤ, j < c ∨ c + 1 < j →
      IsZero ((homologyFunctor Z.Modules j).obj
        (((fourierMukai (chartDiagram hb d w) Z).obj K).obj ((singleFunctor _ 0).obj L)))) :
    HasTwoDegreeCovers ((convolution (chartDiagram ha d w) (chartDiagram hb d w) Z).obj K) where
  exists_bound := exists_bound_convolution hb d w (isPolynomialLocalization_chartDiagram ha d w)
    hZ hK
  exists_cover M hM := by
    obtain ⟨L, f, hL, hf, hF⟩ := exists_external_cover_isZero ha hb d w hM
    exact ⟨L, f, hL, hf, fun n => ⟨c + n, fun j hj => hF (singleFunctor _ n ⋙
      (convolution _ _ Z).obj K ⋙ homologyFunctor _ j) fun A B _ hB =>
        isZero_homology_convolution_externalProduct A (h B hB (j - n) (by omega))⟩⟩

end Charts

end FurtherTheory.EquivariantSheaf
