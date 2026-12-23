import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeRhamLegs
import Canon.Lemmas.LanglandsSpectral.LS.ResidueClasses

/-!
# Classes on two charts from the cokernels on the charts

When `π₀`, `π₁` and `π` describe the cokernels of a map of sheaves on two opens and their
intersection, the cokernel of the second map of the two charts is that of the maps between these
cokernels.  For the covariant derivative of a local system the classes of forms on the overlap
modulo the relations of the charts are this cokernel, linearly.

## Main results

* `LanglandsSpectral.exists_chartCokernelEquiv_of_legs`
* `LanglandsSpectral.exists_classesEquiv_of_legs`
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

namespace LanglandsSpectral

section Chart

variable {R : Type u} [CommRing R] {Y : Scheme.{u}}
  {E F : TopCat.Sheaf (ModuleCat.{u} R) Y.toTopCat} {D : E ⟶ F} {U₀ U₁ : Y.Opens}
  {M₀ M₁ M : ModuleCat.{u} R} {r₀ : M₀ ⟶ M} {r₁ : M₁ ⟶ M}
  {π₀ : F.obj.obj (op U₀) →ₗ[R] M₀} {π₁ : F.obj.obj (op U₁) →ₗ[R] M₁}
  {π : F.obj.obj (op (U₀ ⊓ U₁)) →ₗ[R] M}

/-- **The cokernel on two charts is that of the maps of the cokernels on the opens.** -/
theorem exists_chartCokernelEquiv_of_legs (hπ₀ : Function.Surjective π₀)
    (hπ₁ : Function.Surjective π₁) (hπ : Function.Surjective π)
    (hπk : LinearMap.ker π = LinearMap.range (D.hom.app (op (U₀ ⊓ U₁))).hom)
    (hr₀ : ∀ y, π (F.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op y) = r₀ (π₀ y))
    (hr₁ : ∀ y, π (F.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op y) = r₁ (π₁ y)) :
    ∃ e : (F.obj.obj (op (U₀ ⊓ U₁)) ⧸ LinearMap.range (chartSecond D U₀ U₁)) ≃ₗ[R]
        M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom),
      ∀ y, e (Submodule.Quotient.mk y) = Submodule.Quotient.mk (π y) := by
  have h₀ : LinearMap.range (π ∘ₗ (F.obj.map
      (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom) = LinearMap.range r₀.hom := by
    rw [show π ∘ₗ (F.obj.map (homOfLE (inf_le_left : U₀ ⊓ U₁ ≤ U₀)).op).hom = r₀.hom ∘ₗ π₀ from
      LinearMap.ext hr₀, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hπ₀)]
  have h₁ : LinearMap.range (π ∘ₗ (F.obj.map
      (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom) = LinearMap.range r₁.hom := by
    rw [show π ∘ₗ (F.obj.map (homOfLE (inf_le_right : U₀ ⊓ U₁ ≤ U₁)).op).hom = r₁.hom ∘ₗ π₁ from
      LinearMap.ext hr₁, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 hπ₁)]
  have hrange : LinearMap.range (chartSecond D U₀ U₁) =
      (LinearMap.range (r₀.hom.coprod r₁.hom)).comap π := by
    have h : (LinearMap.range (chartSecond D U₀ U₁)).map π =
        LinearMap.range (r₀.hom.coprod r₁.hom) := by
      rw [chartSecond, LinearMap.range_coprod, LinearMap.range_neg, chartDiff,
        LinearMap.range_coprod, LinearMap.range_neg, Submodule.map_sup, Submodule.map_sup,
        ← LinearMap.range_comp, ← LinearMap.range_comp, ← LinearMap.range_comp, h₀, h₁,
        LinearMap.range_coprod, show π ∘ₗ (D.hom.app (op (U₀ ⊓ U₁))).hom = 0 from
          LinearMap.range_le_ker_iff.1 hπk.ge, LinearMap.range_zero, bot_sup_eq]
    rw [← h, Submodule.comap_map_eq_self]
    rw [hπk, chartSecond, LinearMap.range_coprod]
    exact le_sup_left
  have hker : LinearMap.ker ((LinearMap.range (r₀.hom.coprod r₁.hom)).mkQ ∘ₗ π) =
      LinearMap.range (chartSecond D U₀ U₁) := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, hrange]
  refine ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective _
    ((Submodule.mkQ_surjective _).comp hπ)), fun y => rfl⟩

end Chart

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (C : Picard.TwoChartCover X.hom)
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (V : FDComod.{u, u} k H)
  {M₀ M₁ M : ModuleCat.{u} A.toBunPoint.algebra} {r₀ : M₀ ⟶ M} {r₁ : M₁ ⟶ M}
  {π₀ : (formsTerm A V).obj.obj (op (chartPreimage A C.U₀)) →ₗ[A.toBunPoint.algebra] M₀}
  {π₁ : (formsTerm A V).obj.obj (op (chartPreimage A C.U₁)) →ₗ[A.toBunPoint.algebra] M₁}
  {π : (formsTerm A V).obj.obj (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))
    →ₗ[A.toBunPoint.algebra] M}

/-- **The classes of forms on the overlap are the cokernel of the legs**, by the map that `π`
induces. -/
theorem exists_classesEquiv_of_legs (hπ₀ : Function.Surjective π₀)
    (hπ₁ : Function.Surjective π₁) (hπ : Function.Surjective π)
    (hπk : LinearMap.ker π = LinearMap.range
      ((A.covariantDerivative V).hom.app (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁))).hom)
    (hr₀ : ∀ y, π ((formsTerm A V).obj.map
      (homOfLE (inf_le_left : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op y) = r₀ (π₀ y))
    (hr₁ : ∀ y, π ((formsTerm A V).obj.map
      (homOfLE (inf_le_right : chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁ ≤ _)).op y) =
        r₁ (π₁ y)) :
    ∃ e : (M ⧸ LinearMap.range (r₀.hom.coprod r₁.hom)) ≃ₗ[A.toBunPoint.algebra]
        (overlapForms C V A ⧸ overlapRelations C V A),
      (∀ y, e (Submodule.Quotient.mk (π y)) =
        chartClassesEquiv A.connection (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V
          (chartPreimage A C.U₀) (chartPreimage A C.U₁) (Submodule.Quotient.mk y)) ∧
      ∀ x : overlapForms C V A, e (Submodule.Quotient.mk (π ((formsIso A.toBunPoint.torsor
        (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V).hom.hom.app
          (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁)) x))) = Submodule.Quotient.mk x := by
  have hex := exists_chartCokernelEquiv_of_legs (D := A.covariantDerivative V)
    (U₀ := chartPreimage A C.U₀) (U₁ := chartPreimage A C.U₁) hπ₀ hπ₁ hπ hπk hr₀ hr₁
  obtain ⟨e, he⟩ := hex
  have h : ∀ y, (e.symm.trans (chartClassesEquiv A.connection
      (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V (chartPreimage A C.U₀)
      (chartPreimage A C.U₁))) (Submodule.Quotient.mk (π y)) =
      chartClassesEquiv A.connection (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V
        (chartPreimage A C.U₀) (chartPreimage A C.U₁) (Submodule.Quotient.mk y) := fun y => by
    exact congrArg (chartClassesEquiv A.connection (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)
      V (chartPreimage A C.U₀) (chartPreimage A C.U₁)) (e.symm_apply_eq.2 (he y).symm)
  refine ⟨_, h, fun x => (h ((formsIso A.toBunPoint.torsor
    (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V).hom.hom.app
      (op (chartPreimage A C.U₀ ⊓ chartPreimage A C.U₁)) x)).trans ?_⟩
  exact chartClassesEquiv_mk_formsIso A.connection
    (A := CommRingCat.of A.toBunPoint.algebra) (𝟙 _) V (chartPreimage A C.U₀)
      (chartPreimage A C.U₁) x

end LanglandsSpectral

end
