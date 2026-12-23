import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison
import Canon.Lemmas.InfinityCat.LocalFibrewiseInvertible

/-!
# Injectivity on components of fibres along invertible edges

A map of left fibrations over a quasicategory that is injective on the components of the fibres
over the source of an invertible edge is so over its target.

## Main results

* `InfinityCat.injective_mapπ₀_fibre_of_isInvertibleEdge`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

variable {B W W' : SSet.{u}} {q : W ⟶ B} {q' : W' ⟶ B}

/-- **Injectivity on components of fibres moves along invertible edges.** -/
theorem injective_mapπ₀_fibre_of_isInvertibleEdge [Quasicategory B] (hq : leftFibrations q)
    (hq' : leftFibrations q') (f : W ⟶ W') (hf : f ≫ q' = q) {x y : B _⦋0⦌} (e : SSet.Edge x y)
    (he : IsInvertibleEdge e)
    (h : Function.Injective (SSet.mapπ₀ (pullbackFibreMap f hf (SSet.const (X := Δ[0]) x)))) :
    Function.Injective (SSet.mapπ₀ (pullbackFibreMap f hf (SSet.const (X := Δ[0]) y))) := by
  let K : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ B := snd _ _ ≫ SSet.yonedaEquiv.symm e.edge
  have h₀ : ι₀ ≫ K = SSet.const x := by
    rw [InfinityCat.ι₀_snd_yonedaEquiv_symm, e.src_eq]
  have h₁ : ι₁ ≫ K = SSet.const y := by
    rw [InfinityCat.ι₁_snd_yonedaEquiv_symm, e.tgt_eq]
  have hK : IsInvertibleTransformation K := fun z =>
    InfinityCat.isInvertibleEdge_of_edge_eq (f := e)
      (by simp [K, ← Category.assoc]) he
  have bij : ∀ {X : SSet.{u}} {r : X ⟶ B} (hr : leftFibrations r),
      Function.Bijective (SSet.mapπ₀ (mapOver.precomp ι₀ h₀ r ≫ (mapOver.pointIso r x).hom)) ∧
      Function.Bijective (SSet.mapπ₀ (mapOver.precomp ι₁ h₁ r ≫ (mapOver.pointIso r y).hom)) := by
    intro X r hr
    have := hr.kanComplex_mapOver K
    have := hr.kanComplex_mapOver (SSet.const x : Δ[0] ⟶ B)
    have := hr.kanComplex_mapOver (SSet.const y : Δ[0] ⟶ B)
    exact ⟨(((isEquivalence_iff_isWeakEquivalence _).1
      (isEquivalence_precomp_cylinder_zero hr K h₀)).comp
        (HigherCat.isWeakEquivalence_of_isIso _)).bijective_mapπ₀,
      (((isEquivalence_iff_isWeakEquivalence _).1
      (isEquivalence_precomp_cylinder_one hr K hK h₁)).comp
        (HigherCat.isWeakEquivalence_of_isIso _)).bijective_mapπ₀⟩
  have hsq : ∀ (i : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1]) {r : B _⦋0⦌}
      (hi : i ≫ K = SSet.const r) (a : (mapOver K q).π₀),
      SSet.mapπ₀ (mapOver.precomp i hi q' ≫ (mapOver.pointIso q' r).hom)
          (SSet.mapπ₀ (mapOver.postcomp K f hf) a) =
        SSet.mapπ₀ (pullbackFibreMap f hf _)
          (SSet.mapπ₀ (mapOver.precomp i hi q ≫ (mapOver.pointIso q r).hom) a) := by
    intro i r hi a
    rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply]
    congr 1
    rw [Category.assoc]
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [mapOver.postcomp_precomp, Category.assoc, mapOver.pointIso_hom_naturality]
  intro a a' haa
  obtain ⟨a, rfl⟩ := (bij hq).2.2 a
  obtain ⟨a', rfl⟩ := (bij hq).2.2 a'
  rw [← hsq, ← hsq] at haa
  have hK₀ := (bij hq').2.1 haa
  refine congrArg _ ((bij hq).1.1 (h ?_))
  rw [← hsq, ← hsq, hK₀]

end InfinityCat

end
