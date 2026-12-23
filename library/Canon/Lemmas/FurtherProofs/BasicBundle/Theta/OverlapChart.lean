/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.Frames

/-!
# Functions on the overlap of the charts of a curve

The overlap of the two charts of a curve, times the spectrum of an algebra `R`, is the spectrum of
the tensor product of `R` and the functions on the overlap.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.chartFunction_fst`: functions of the curve.
* `ClassicalLanglands.Picard.TwoChartCover.chartFunction_snd`: functions of the parameters.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TensorProduct AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian LanglandsSpectral
open ClassicalLanglands.CurveBridge ClassicalLanglands.BunG ClassicalLanglands.BunG.Chart
open ClassicalLanglands.Picard (TwoChartCover)
open AlgebraicGeometry.DetCohomology

/-- The functions on an affine open on the spectrum. -/
theorem AlgebraicGeometry.IsAffineOpen.fromSpec_appLE {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (e : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ e = (Scheme.ΓSpecIso Γ(X, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  exact (congrArg (_ ≫ ·) ((Spec Γ(X, U)).presheaf.map_id _)).trans (Category.comp_id _)

namespace ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {R : Type u} [CommRing R] [Algebra k R]

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The overlap of the charts is affine. -/
theorem isAffineOpen_inf : IsAffineOpen (C.U₀ ⊓ C.U₁) :=
  C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t

/-- The chart of the overlap is the inclusion of the spectrum of its functions. -/
theorem overlap_left : (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀).left =
    C.isAffineOpen_inf.fromSpec :=
  C.isAffineOpen₀.map_fromSpec C.isAffineOpen_inf (homOfLE inf_le_left).op

theorem overlap_mem (x) : (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀).left x ∈ C.U₀ ⊓ C.U₁ :=
  C.isAffineOpen_inf.range_fromSpec.le ⟨x, congr($(C.overlap_left) x).symm⟩

/-- The values of functions on the overlap in its chart are the functions. -/
theorem chartFunction_overlap (a : C.toTwoChartCurve.A) :
    chartFunction (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) C.overlap_mem
      (show Γ(X.left, C.U₀ ⊓ C.U₁) from a) = a := by
  refine (bijective_toSpecSections_algebra (A := C.toTwoChartCurve.A)).1
    ((toSpecSections_specPullback _).trans ?_)
  have h (g : Spec (.of C.toTwoChartCurve.A) ⟶ X.left) (hg : g = C.isAffineOpen_inf.fromSpec)
      (e : ⊤ ≤ g ⁻¹ᵁ (C.U₀ ⊓ C.U₁)) : g.appLE (C.U₀ ⊓ C.U₁) ⊤ e =
        (Scheme.ΓSpecIso (.of C.toTwoChartCurve.A)).inv := by
    subst hg
    exact C.isAffineOpen_inf.fromSpec_appLE e
  exact congr($(h _ C.overlap_left _).hom a)

variable (R) in
/-- The chart of the overlap is that of the product. -/
theorem overlapChart_eq :
    C.overlapChart R = prodChart (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ C.ι₀) R := by
  rw [overlapChart, show (C.toTwoChartCurve.res₀ R).restrictScalars k =
    Algebra.TensorProduct.map (AlgHom.id k R) C.toTwoChartCurve.i₀ from
      Algebra.TensorProduct.ext' fun _ _ ↦ rfl, chart₀, algHomEquivSpec_map_prodChart _ rfl,
    algHomEquivSpec_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The image of the chart of the overlap. -/
theorem box_eq_range_overlapChart :
    (box X.hom ((Spec (.of R)).asOver (Spec (.of k))) (C.U₀ ⊓ C.U₁) ⊤ : Set (Total X.hom _)) =
      Set.range (C.overlapChart R).left := by
  rw [overlapChart_eq]
  exact coe_box_eq_range_prodChart _ ((congrArg (fun g : Spec (.of C.toTwoChartCurve.A) ⟶ X.left =>
    Set.range g) C.overlap_left).trans C.isAffineOpen_inf.range_fromSpec)

theorem overlapChart_mem (x) : (C.overlapChart R).left x ∈
    box X.hom ((Spec (.of R)).asOver (Spec (.of k))) (C.U₀ ⊓ C.U₁) ⊤ :=
  C.box_eq_range_overlapChart.ge ⟨x, rfl⟩

/-- The functions on the overlap are their values in its chart. -/
theorem bijective_chartFunction_overlapChart :
    Function.Bijective (chartFunction (C.overlapChart R) C.overlapChart_mem) :=
  have : IsOpenImmersion (C.overlapChart R).left :=
    isOpenImmersion_inter (C.isOpenPair_chart R) (C.isPullback_chart R)
  bijective_chartFunction _ fun _ hx => C.box_eq_range_overlapChart.le hx

/-- The values of functions of the curve in the overlap of the charts. -/
theorem chartFunction_fst (a : C.toTwoChartCurve.A) (h) :
    chartFunction (C.overlapChart R) C.overlapChart_mem
      ((fst X ((Spec (.of R)).asOver (Spec (.of k)))).left.appLE (C.U₀ ⊓ C.U₁) _ h
        (show Γ(X.left, C.U₀ ⊓ C.U₁) from a)) = 1 ⊗ₜ a := by
  refine (chartFunction_appLE (φ := Algebra.TensorProduct.includeRight) ?_ C.overlap_mem
    C.overlapChart_mem h _).trans (congrArg _ (C.chartFunction_overlap a))
  rw [overlapChart_eq, prodChart_fst]

/-- The values of the parameters in the overlap of the charts. -/
theorem chartFunction_snd (r : R) (h) :
    chartFunction (C.overlapChart R) C.overlapChart_mem
      ((snd X ((Spec (.of R)).asOver (Spec (.of k)))).left.appLE ⊤ _ h
        ((Scheme.ΓSpecIso (.of R)).inv r)) = r ⊗ₜ 1 :=
  Eq.trans (congrArg _ (by rfl)) (chartFunction_globalScalars
    (s := snd X ((Spec (.of R)).asOver (Spec (.of k)))) (φ := Algebra.TensorProduct.includeLeft)
    (by rw [overlapChart_eq, prodChart_snd]) C.overlapChart_mem r)

end ClassicalLanglands.Picard.TwoChartCover
