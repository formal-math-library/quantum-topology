import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.ChartPoint
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.TorsorFamilies
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.CoverDiagram
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.PairValues
import Canon.Lemmas.LanglandsStatement.RankOne.PicardPoints.CurveCharts

/-!
# Sections over the charts of a curve are lines

A line bundle `E` on a curve over an algebra `R` has sections over the two charts and over their
overlap.  These modules are the lines `x^*E` over `R ⊗ A`, for the charts `x` as points of the curve
over their algebras of functions `A`.

## Main definitions

* `LanglandsStatement.chartLines C`: the lines of the line bundles at the charts.
* `LanglandsStatement.chartValue₀`, `chartValue₁`, `chartValue`: the modules of sections are these
  lines.

## Main results

* `LanglandsStatement.chartLines_map_chartValue`: the comparison is natural in the line bundle.
* `LanglandsStatement.chartLines_map_fromFirst`, `chartLines_map_fromSecond`: it is compatible with
  restriction to the overlap.
* `LanglandsStatement.eq_of_chartLines`: maps of line bundles that agree at the charts are equal.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover appLE_graph_productMap)
open LanglandsStatement.RankOne (curveChartFamily)
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

section

variable {k : Type u} [Field k]

/-- Functions on a chart are their values at its tautological point. -/
theorem productMap_paramMap (R : CommAlgCat k) (A : Type u) [CommRing A] [Algebra k A]
    (z : R ⊗[k] A) :
    Algebra.TensorProduct.productMap (AlgHom.id k _) (Algebra.TensorProduct.includeRight :
      A →ₐ[k] R ⊗[k] A) (Picard.TwoChartCurve.paramMap
        ((DerivedGeometry.tensorLeft k).app (R, CommAlgCat.of k A)).hom A z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul r a =>
    refine (Algebra.TensorProduct.productMap_apply_tmul (AlgHom.id k _) _ _ a).trans ?_
    exact (Algebra.TensorProduct.tmul_mul_tmul r 1 1 a).trans (by rw [mul_one, one_mul])

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) (E : (picardPrestack X).obj)

/-- **The lines** `x^*E` over `R ⊗ A` for the line bundles `E` on `X_R` and the charts `x`. -/
abbrev chartLines : (picardPrestack X).obj × CoverVertex.{u} ⥤ LinePoint k :=
  pairLines (coverPoints C)

/-- The sections over the charts of a line bundle. -/
abbrev chartBundle : C.toTwoChartCurve.Bundle ((picardPrestack X).p.obj E) :=
  (curveChartFamily C).pointBundle E

section Functions

/-- The algebra `R ⊗ A` of a chart. -/
abbrev chartAlgebra (v : CoverVertex.{u}) : CommAlgCat.{u} k :=
  (pairAlgebras (coverPoints C)).obj (E, v)

/-- The map `X × Spec (R ⊗ A) ⟶ X × Spec R`. -/
abbrev chartProjection (v : CoverVertex.{u}) : totalOver X (chartAlgebra C E v) ⟶
    totalOver X E.base :=
  totalBase X ((toPushedBundles (coverPoints C)).app (E, v)).base

/-- The functions on the first chart at its tautological point. -/
theorem appLE_first : ∃ hi : ⊤ ≤ pairGraph (coverPoints C) (E, .first) ⁻¹ᵁ
      ((curveChartFamily C).model (chartAlgebra C E .first)).U₀,
    ∀ z : E.base ⊗[k] C.toTwoChartCurve.A₀, (pairGraph (coverPoints C) (E, .first)).appLE _ ⊤ hi
      ((chartProjection C E .first).appLE _ _ ((curveChartFamily C).preimage_U₀ _)
        (((curveChartFamily C).model E.base).e₀ z)) =
          (Scheme.ΓSpecIso (.of (chartAlgebra C E .first))).inv z := by
  obtain ⟨hi, h⟩ := @appLE_graph_productMap k _ X (E.base ⊗[k] C.toTwoChartCurve.A₀) _ _
    C.U₀ C.isAffineOpen₀ C.toTwoChartCurve.algebra₀
    (Algebra.TensorProduct.includeRight :
      C.toTwoChartCurve.A₀ →ₐ[k] E.base ⊗[k] C.toTwoChartCurve.A₀) _
    (pairGraph_fst (coverPoints C) (E, .first))
    (pairGraph_snd (coverPoints C) (E, .first)) _ C.model_U₀
    (C.model (E.base ⊗[k] C.toTwoChartCurve.A₀)).e₀.toRingHom
    (C.model_e₀_tmul (R := E.base ⊗[k] C.toTwoChartCurve.A₀))
  exact ⟨hi, fun z => (congrArg _ ((curveChartFamily C).appLE_e₀ _ _ z)).trans ((h _).trans
    (congrArg _ (productMap_paramMap E.base C.toTwoChartCurve.A₀ z)))⟩

/-- The functions on the second chart at its tautological point. -/
theorem appLE_second : ∃ hi : ⊤ ≤ pairGraph (coverPoints C) (E, .second) ⁻¹ᵁ
      ((curveChartFamily C).model (chartAlgebra C E .second)).U₁,
    ∀ z : E.base ⊗[k] C.toTwoChartCurve.A₁, (pairGraph (coverPoints C) (E, .second)).appLE _ ⊤ hi
      ((chartProjection C E .second).appLE _ _ ((curveChartFamily C).preimage_U₁ _)
        (((curveChartFamily C).model E.base).e₁ z)) =
          (Scheme.ΓSpecIso (.of (chartAlgebra C E .second))).inv z := by
  obtain ⟨hi, h⟩ := @appLE_graph_productMap k _ X (E.base ⊗[k] C.toTwoChartCurve.A₁) _ _
    C.U₁ C.isAffineOpen₁ C.toTwoChartCurve.algebra₁
    (Algebra.TensorProduct.includeRight :
      C.toTwoChartCurve.A₁ →ₐ[k] E.base ⊗[k] C.toTwoChartCurve.A₁) _
    (pairGraph_fst (coverPoints C) (E, .second))
    (pairGraph_snd (coverPoints C) (E, .second)) _ C.model_U₁
    (C.model (E.base ⊗[k] C.toTwoChartCurve.A₁)).e₁.toRingHom
    (C.model_e₁_tmul (R := E.base ⊗[k] C.toTwoChartCurve.A₁))
  exact ⟨hi, fun z => (congrArg _ ((curveChartFamily C).appLE_e₁ _ _ z)).trans ((h _).trans
    (congrArg _ (productMap_paramMap E.base C.toTwoChartCurve.A₁ z)))⟩

omit [IsSmoothProjectiveCurve X.hom] in
/-- The overlap is affine. -/
theorem isAffineOpen_overlap : IsAffineOpen (C.U₀ ⊓ C.U₁) :=
  C.basicOpen_t ▸ C.isAffineOpen₀.basicOpen C.t

/-- The graph of the tautological point of the overlap. -/
theorem pairGraph_overlap_fst : pairGraph (coverPoints C) (E, .overlap) ≫
    (CartesianMonoidalCategory.fst X ((algSpec (CommRingCat.of k)).obj
      (op (chartAlgebra C E .overlap)))).left =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      C.toTwoChartCurve.A →ₐ[k] E.base ⊗[k] C.toTwoChartCurve.A).toRingHom) ≫
        (isAffineOpen_overlap C).fromSpec :=
  (pairGraph_fst (coverPoints C) (E, .overlap)).trans (congrArg (Spec.map _ ≫ ·)
    (C.isAffineOpen₀.map_fromSpec (isAffineOpen_overlap C) (homOfLE inf_le_left).op))

/-- The functions on the overlap at its tautological point. -/
theorem appLE_overlap : ∃ hi : ⊤ ≤ pairGraph (coverPoints C) (E, .overlap) ⁻¹ᵁ
      (((curveChartFamily C).model (chartAlgebra C E .overlap)).U₀ ⊓
        ((curveChartFamily C).model (chartAlgebra C E .overlap)).U₁),
    ∀ z : E.base ⊗[k] C.toTwoChartCurve.A, (pairGraph (coverPoints C) (E, .overlap)).appLE _ ⊤ hi
      ((chartProjection C E .overlap).appLE _ _ ((curveChartFamily C).preimage_overlap _)
        (((curveChartFamily C).model E.base).e z)) =
          (Scheme.ΓSpecIso (.of (chartAlgebra C E .overlap))).inv z := by
  obtain ⟨hi, h⟩ := @appLE_graph_productMap k _ X (E.base ⊗[k] C.toTwoChartCurve.A) _ _
    (C.U₀ ⊓ C.U₁) (isAffineOpen_overlap C) C.toTwoChartCurve.algebra
    (Algebra.TensorProduct.includeRight :
      C.toTwoChartCurve.A →ₐ[k] E.base ⊗[k] C.toTwoChartCurve.A) _
    (pairGraph_overlap_fst C E)
    (pairGraph_snd (coverPoints C) (E, .overlap)) _ C.model_U₀_inf_U₁
    (C.model (E.base ⊗[k] C.toTwoChartCurve.A)).e.toRingHom
    (C.model_e_tmul (R := E.base ⊗[k] C.toTwoChartCurve.A))
  exact ⟨hi, fun z => (congrArg _ ((curveChartFamily C).appLE_e _ _ z)).trans ((h _).trans
    (congrArg _ (productMap_paramMap E.base C.toTwoChartCurve.A z)))⟩

end Functions

/-- The values of sections over the first chart, as a map of groups. -/
def firstValue : (chartBundle C E).M₀ →+ ((chartLines C).obj (E, CoverVertex.first)).module :=
  pairValue (D := coverPoints C) (c := (E, CoverVertex.first))
    ((curveChartFamily C).preimage_U₀ _) (appLE_first C E).1

/-- They are linear. -/
theorem firstValue_smul (z : E.base ⊗[k] C.toTwoChartCurve.A₀) (t : (chartBundle C E).M₀) :
    firstValue C E (z • t) =
      (show ((chartLines C).obj (E, CoverVertex.first)).base from z) • firstValue C E t :=
  pairValue_smul (D := coverPoints C) (c := (E, CoverVertex.first))
    ((curveChartFamily C).preimage_U₀ _) (appLE_first C E).1 ((appLE_first C E).2 z) t

/-- All elements are values. -/
theorem surjective_firstValue : Function.Surjective (firstValue C E) :=
  surjective_pairValue (D := coverPoints C) (c := (E, CoverVertex.first))
    ((curveChartFamily C).preimage_U₀ _) (appLE_first C E).1
    ((curveChartFamily C).model _).isAffineOpen₀ ((curveChartFamily C).model _).isAffineOpen₀
    fun z => ⟨_, (appLE_first C E).2 z⟩

/-- **The sections over the first chart are the line at it.** -/
def chartValue₀ : (chartBundle C E).M₀ ≃+
    ((chartLines C).obj (E, CoverVertex.first)).module :=
  AddEquiv.ofBijective (firstValue C E) ⟨Module.Invertible.injective_of_semilinear
    (A := ((chartLines C).obj (E, CoverVertex.first)).base)
    (R := E.base ⊗[k] C.toTwoChartCurve.A₀) (σ := RingHom.id (E.base ⊗[k] C.toTwoChartCurve.A₀))
    Function.injective_id (firstValue C E) (firstValue_smul C E)
    ((surjective_firstValue C E).range_eq ▸ Submodule.span_univ), surjective_firstValue C E⟩

theorem chartValue₀_apply (x : (chartBundle C E).M₀) : chartValue₀ C E x =
    pairValue (D := coverPoints C) (c := (E, CoverVertex.first))
      ((curveChartFamily C).preimage_U₀ _) (appLE_first C E).1 x :=
  rfl

/-- The values of sections over the second chart, as a map of groups. -/
def secondValue : (chartBundle C E).M₁ →+ ((chartLines C).obj (E, CoverVertex.second)).module :=
  pairValue (D := coverPoints C) (c := (E, CoverVertex.second))
    ((curveChartFamily C).preimage_U₁ _) (appLE_second C E).1

/-- They are linear. -/
theorem secondValue_smul (z : E.base ⊗[k] C.toTwoChartCurve.A₁) (t : (chartBundle C E).M₁) :
    secondValue C E (z • t) =
      (show ((chartLines C).obj (E, CoverVertex.second)).base from z) • secondValue C E t :=
  pairValue_smul (D := coverPoints C) (c := (E, CoverVertex.second))
    ((curveChartFamily C).preimage_U₁ _) (appLE_second C E).1 ((appLE_second C E).2 z) t

/-- All elements are values. -/
theorem surjective_secondValue : Function.Surjective (secondValue C E) :=
  surjective_pairValue (D := coverPoints C) (c := (E, CoverVertex.second))
    ((curveChartFamily C).preimage_U₁ _) (appLE_second C E).1
    ((curveChartFamily C).model _).isAffineOpen₁ ((curveChartFamily C).model _).isAffineOpen₁
    fun z => ⟨_, (appLE_second C E).2 z⟩

/-- **The sections over the second chart are the line at it.** -/
def chartValue₁ : (chartBundle C E).M₁ ≃+
    ((chartLines C).obj (E, CoverVertex.second)).module :=
  AddEquiv.ofBijective (secondValue C E) ⟨Module.Invertible.injective_of_semilinear
    (A := ((chartLines C).obj (E, CoverVertex.second)).base)
    (R := E.base ⊗[k] C.toTwoChartCurve.A₁) (σ := RingHom.id (E.base ⊗[k] C.toTwoChartCurve.A₁))
    Function.injective_id (secondValue C E) (secondValue_smul C E)
    ((surjective_secondValue C E).range_eq ▸ Submodule.span_univ), surjective_secondValue C E⟩

theorem chartValue₁_apply (x : (chartBundle C E).M₁) : chartValue₁ C E x =
    pairValue (D := coverPoints C) (c := (E, CoverVertex.second))
      ((curveChartFamily C).preimage_U₁ _) (appLE_second C E).1 x :=
  rfl

/-- The values of sections over the overlap, as a map of groups. -/
def overlapValue : (chartBundle C E).M →+ ((chartLines C).obj (E, CoverVertex.overlap)).module :=
  pairValue (D := coverPoints C) (c := (E, CoverVertex.overlap))
    ((curveChartFamily C).preimage_overlap _) (appLE_overlap C E).1

/-- They are linear. -/
theorem overlapValue_smul (z : E.base ⊗[k] C.toTwoChartCurve.A) (t : (chartBundle C E).M) :
    overlapValue C E (z • t) =
      (show ((chartLines C).obj (E, CoverVertex.overlap)).base from z) • overlapValue C E t :=
  pairValue_smul (D := coverPoints C) (c := (E, CoverVertex.overlap))
    ((curveChartFamily C).preimage_overlap _) (appLE_overlap C E).1 ((appLE_overlap C E).2 z) t

/-- All elements are values. -/
theorem surjective_overlapValue : Function.Surjective (overlapValue C E) :=
  surjective_pairValue (D := coverPoints C) (c := (E, CoverVertex.overlap))
    ((curveChartFamily C).preimage_overlap _) (appLE_overlap C E).1
    ((curveChartFamily C).model _).isAffineOpen ((curveChartFamily C).model _).isAffineOpen
    fun z => ⟨_, (appLE_overlap C E).2 z⟩

/-- **The sections over the overlap are the line at it.** -/
def chartValue : (chartBundle C E).M ≃+
    ((chartLines C).obj (E, CoverVertex.overlap)).module :=
  AddEquiv.ofBijective (overlapValue C E) ⟨Module.Invertible.injective_of_semilinear
    (A := ((chartLines C).obj (E, CoverVertex.overlap)).base)
    (R := E.base ⊗[k] C.toTwoChartCurve.A) (σ := RingHom.id (E.base ⊗[k] C.toTwoChartCurve.A))
    Function.injective_id (overlapValue C E) (overlapValue_smul C E)
    ((surjective_overlapValue C E).range_eq ▸ Submodule.span_univ), surjective_overlapValue C E⟩

theorem chartValue_apply (x : (chartBundle C E).M) : chartValue C E x =
    pairValue (D := coverPoints C) (c := (E, CoverVertex.overlap))
      ((curveChartFamily C).preimage_overlap _) (appLE_overlap C E).1 x :=
  rfl

/-- The map of sections over the charts of a map of line bundles. -/
abbrev chartBundleMap {E E' : (picardPrestack X).obj} (φ : E ⟶ E') :
    Picard.TwoChartCurve.Bundle.SemilinearMap ((picardPrestack X).p.map φ).hom (chartBundle C E)
      (chartBundle C E') :=
  (curveChartFamily C).pointMap φ

variable {E}

/-- The comparison over the first chart is linear. -/
theorem chartValue₀_smul (r : (picardPrestack X).p.obj E ⊗[k] C.toTwoChartCurve.A₀)
    (x : (chartBundle C E).M₀) : chartValue₀ C E (r • x) =
      (show ((chartLines C).obj (E, CoverVertex.first)).base from r) • chartValue₀ C E x :=
  firstValue_smul C E r x

/-- The comparison over the second chart is linear. -/
theorem chartValue₁_smul (r : (picardPrestack X).p.obj E ⊗[k] C.toTwoChartCurve.A₁)
    (x : (chartBundle C E).M₁) : chartValue₁ C E (r • x) =
      (show ((chartLines C).obj (E, CoverVertex.second)).base from r) • chartValue₁ C E x :=
  secondValue_smul C E r x

/-- The comparison over the overlap is linear. -/
theorem chartValue_smul (r : (picardPrestack X).p.obj E ⊗[k] C.toTwoChartCurve.A)
    (x : (chartBundle C E).M) : chartValue C E (r • x) =
      (show ((chartLines C).obj (E, CoverVertex.overlap)).base from r) • chartValue C E x :=
  overlapValue_smul C E r x

/-- The comparison over the first chart is natural in the line bundle. -/
theorem chartLines_map_chartValue₀ {E' : (picardPrestack X).obj} (φ : E ⟶ E')
    (x : (chartBundle C E).M₀) :
    ((chartLines C).map ((φ, 𝟙 CoverVertex.first) :
      (E, CoverVertex.first) ⟶ (E', CoverVertex.first))).map (chartValue₀ C E x) =
        chartValue₀ C E' ((chartBundleMap C φ).map₀ x) := by
  rw [chartValue₀_apply, chartValue₀_apply]
  exact pairLines_map_pairValue (D := coverPoints C) (c := (E, CoverVertex.first))
    (c' := (E', CoverVertex.first)) ((curveChartFamily C).preimage_U₀ _)
    (appLE_first C E).1 ((curveChartFamily C).preimage_U₀ _) (appLE_first C E').1
    (φ, 𝟙 CoverVertex.first) ((curveChartFamily C).preimage_U₀ _)
    ((curveChartFamily C).preimage_U₀ _) x

/-- The comparison over the second chart is natural in the line bundle. -/
theorem chartLines_map_chartValue₁ {E' : (picardPrestack X).obj} (φ : E ⟶ E')
    (x : (chartBundle C E).M₁) :
    ((chartLines C).map ((φ, 𝟙 CoverVertex.second) :
      (E, CoverVertex.second) ⟶ (E', CoverVertex.second))).map (chartValue₁ C E x) =
        chartValue₁ C E' ((chartBundleMap C φ).map₁ x) := by
  rw [chartValue₁_apply, chartValue₁_apply]
  exact pairLines_map_pairValue (D := coverPoints C) (c := (E, CoverVertex.second))
    (c' := (E', CoverVertex.second)) ((curveChartFamily C).preimage_U₁ _)
    (appLE_second C E).1 ((curveChartFamily C).preimage_U₁ _) (appLE_second C E').1
    (φ, 𝟙 CoverVertex.second) ((curveChartFamily C).preimage_U₁ _)
    ((curveChartFamily C).preimage_U₁ _) x

/-- The comparison over the overlap is natural in the line bundle. -/
theorem chartLines_map_chartValue {E' : (picardPrestack X).obj} (φ : E ⟶ E')
    (x : (chartBundle C E).M) :
    ((chartLines C).map ((φ, 𝟙 CoverVertex.overlap) :
      (E, CoverVertex.overlap) ⟶ (E', CoverVertex.overlap))).map (chartValue C E x) =
        chartValue C E' ((chartBundleMap C φ).map x) := by
  rw [chartValue_apply, chartValue_apply]
  exact pairLines_map_pairValue (D := coverPoints C) (c := (E, CoverVertex.overlap))
    (c' := (E', CoverVertex.overlap)) ((curveChartFamily C).preimage_overlap _)
    (appLE_overlap C E).1 ((curveChartFamily C).preimage_overlap _) (appLE_overlap C E').1
    (φ, 𝟙 CoverVertex.overlap) ((curveChartFamily C).preimage_overlap _)
    ((curveChartFamily C).preimage_overlap _) x

/-- The comparison and restriction from the first chart, over an idempotent map. -/
theorem chartLines_map_first_overlap {i : E ⟶ E} (hi : i ≫ i = i) (hb : i.base = 𝟙 _)
    (x : (chartBundle C E).M₀) :
    ((chartLines C).map ((i, CoverVertex.fromFirst) :
      (E, CoverVertex.first) ⟶ (E, CoverVertex.overlap))).map (chartValue₀ C E x) =
        chartValue C E ((chartBundle C E).ι₀ x) := by
  have h : ((curveChartFamily C).model E.base).U₀ ⊓ ((curveChartFamily C).model E.base).U₁ ≤
      totalBase X i.base ⁻¹ᵁ ((curveChartFamily C).model E.base).U₀ :=
    inf_le_left.trans ((curveChartFamily C).preimage_U₀ _)
  have e := pairLines_map_pairValue (D := coverPoints C) (c := (E, CoverVertex.first))
    (c' := (E, CoverVertex.overlap)) ((curveChartFamily C).preimage_U₀ _) (appLE_first C E).1
    ((curveChartFamily C).preimage_overlap _) (appLE_overlap C E).1 (i, CoverVertex.fromFirst) h
    (inf_le_left.trans ((curveChartFamily C).preimage_U₀ _)) x
  have e' : bundleSectionMap i h x = (chartBundle C E).ι₀ x :=
    bundleSectionMap_of_comp_self hi hb ((curveChartFamily C).model E.base).isAffineOpen₀ h
      inf_le_left x
  rw [chartValue₀_apply, chartValue_apply, ← e']
  exact e

/-- **The comparison is compatible with restriction** from the first chart to the overlap. -/
theorem chartLines_map_fromFirst (x : (chartBundle C E).M₀) :
    ((chartLines C).map ((𝟙 E, CoverVertex.fromFirst) :
      (E, CoverVertex.first) ⟶ (E, CoverVertex.overlap))).map (chartValue₀ C E x) =
        chartValue C E ((chartBundle C E).ι₀ x) :=
  chartLines_map_first_overlap C (Category.comp_id (𝟙 E)) rfl x

/-- The comparison and restriction from the second chart, over an idempotent map. -/
theorem chartLines_map_second_overlap {i : E ⟶ E} (hi : i ≫ i = i) (hb : i.base = 𝟙 _)
    (x : (chartBundle C E).M₁) :
    ((chartLines C).map ((i, CoverVertex.fromSecond) :
      (E, CoverVertex.second) ⟶ (E, CoverVertex.overlap))).map (chartValue₁ C E x) =
        chartValue C E ((chartBundle C E).ι₁ x) := by
  have h : ((curveChartFamily C).model E.base).U₀ ⊓ ((curveChartFamily C).model E.base).U₁ ≤
      totalBase X i.base ⁻¹ᵁ ((curveChartFamily C).model E.base).U₁ :=
    inf_le_right.trans ((curveChartFamily C).preimage_U₁ _)
  have e := pairLines_map_pairValue (D := coverPoints C) (c := (E, CoverVertex.second))
    (c' := (E, CoverVertex.overlap)) ((curveChartFamily C).preimage_U₁ _) (appLE_second C E).1
    ((curveChartFamily C).preimage_overlap _) (appLE_overlap C E).1 (i, CoverVertex.fromSecond) h
    (inf_le_right.trans ((curveChartFamily C).preimage_U₁ _)) x
  have e' : bundleSectionMap i h x = (chartBundle C E).ι₁ x :=
    bundleSectionMap_of_comp_self hi hb ((curveChartFamily C).model E.base).isAffineOpen₁ h
      inf_le_right x
  rw [chartValue₁_apply, chartValue_apply, ← e']
  exact e

/-- **The comparison is compatible with restriction** from the second chart to the overlap. -/
theorem chartLines_map_fromSecond (x : (chartBundle C E).M₁) :
    ((chartLines C).map ((𝟙 E, CoverVertex.fromSecond) :
      (E, CoverVertex.second) ⟶ (E, CoverVertex.overlap))).map (chartValue₁ C E x) =
        chartValue C E ((chartBundle C E).ι₁ x) :=
  chartLines_map_second_overlap C (Category.comp_id (𝟙 E)) rfl x

/-- **Maps of line bundles that agree at the charts are equal.** -/
theorem eq_of_chartLines {E' : (picardPrestack X).obj} {φ ψ : E ⟶ E'}
    (hb : (picardPrestack X).p.map φ = (picardPrestack X).p.map ψ)
    (h : ∀ v : CoverVertex.{u}, (chartLines C).map ((φ, 𝟙 v) : (E, v) ⟶ (E', v)) =
      (chartLines C).map ((ψ, 𝟙 v) : (E, v) ⟶ (E', v))) : φ = ψ := by
  refine (curveChartFamily C).ext_of_pointMap hb fun x => (chartValue C E').injective ?_
  have e := congrArg (fun m => m.map (chartValue C E x)) (h CoverVertex.overlap)
  exact (chartLines_map_chartValue C φ x).symm.trans (e.trans (chartLines_map_chartValue C ψ x))

end LanglandsStatement

end
