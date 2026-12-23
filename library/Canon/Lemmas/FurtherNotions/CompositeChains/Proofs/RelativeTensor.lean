import Canon.InfinityCat.RelativeTensorProduct
import Canon.Lemmas.Checks.Proofs.HigherCat.Operadic.Extension

/-!
# Composite algebras of bimodules

In a monoidal infinity-category with good relative tensor products every pair of bimodules over a
common algebra extends to a composite algebra over the objects over `[2]`, and the value of a
composite algebra at `(0, 2)` is a relative tensor product of the bimodules at `(0, 1)` and
`(1, 2)` over the algebra at `(1, 1)`.

## Main results

* `FurtherNotions.CompositeChains.exists_isRelativeTensorProduct`: the value at `(0, 2)`.
* `FurtherNotions.CompositeChains.exists_isComposite`: every pair of bimodules extends.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat Checks.OperadicExtension

namespace FurtherNotions.CompositeChains

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- **The value of a composite algebra at `(0, 2)`** is a relative tensor product of the pair of
bimodules to which it restricts. -/
theorem exists_isRelativeTensorProduct {M : NDelta.over.{u} DeltaN.two ⟶ C}
    (hM : DeltaAlg.IsComposite p DeltaN.two M) :
    ∃ x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌,
      M.app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk longMorphism.{u}))) = x.1 ∧
        IsRelativeTensorProduct p (nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫ M) x := by
  obtain ⟨hp, -, halg, h⟩ := hM
  have := hp.isCoCartesianFibration.1
  obtain ⟨G, h, x, h₁, h₂, h₀, hx⟩ := h longMorphism
  refine ⟨x, ?_, hp, isDeltaAlg_cellular halg, ι₀ ≫ barCells ▷ Δ[1] ≫ h,
    barCells ▷ Δ[1] ≫ (_ ◁ stdSimplex.δ 2) ≫ G, barCells ▷ Δ[1] ≫ h, fun k => ?_, ?_, ?_, rfl, ?_⟩
  · have e := congrArg (ι₁ ≫ ·) h₁
    have e' := congrArg (ι₁ ≫ ·) h₀
    simp only [← Category.assoc, ι₁_whiskerLeft_δ_zero, ι₁_nerveCocone, hx.1, const_comp] at e e'
    exact (congrArg (M.app (op ⦋0⦌)) (InfinityCat.const_app_vertex _ _).symm).trans
      ((ConcreteCategory.congr_hom (congr_app (e.symm.trans e') (op ⦋0⦌))
        (barCells.{u}.app (op ⦋0⦌) (nerveEquiv.symm (op (DeltaN.corolla 1))))).trans
          (InfinityCat.const_app_vertex _ _))
  · rw [← Category.assoc (lift _ _), lift_whiskerRight, const_comp]
    exact h₂ _
  · rw [ι₀_comp_assoc, reassoc_of% InfinityCat.ι₀_whiskerLeft_δ_two, h₁, ι₀_nerveCocone_assoc,
      reassoc_of% barCells_toOver]
  · rw [ι₁_comp_assoc, reassoc_of% Checks.OperadicExtension.ι₁_whiskerLeft_δ_two, h₀,
      ι₀_comp_assoc, Category.assoc, Category.assoc]
  · exact isColimitCocone_barCells hx

/-- **Composite algebras of bimodules**: where relative tensor products are good, every pair of
bimodules over a common algebra extends to a composite algebra over the objects over `[2]`, whose
value at `(0, 2)` is the relative tensor product of the pair. -/
theorem exists_isComposite (hp : HasGoodRelativeTensorProducts p)
    {A : NDelta.cellOver.{u} DeltaN.two ⟶ C}
    (hA : IsDeltaAlg (NDelta.cellOverProj DeltaN.two) p A) :
    ∃ (M : NDelta.over.{u} DeltaN.two ⟶ C) (x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌),
      nerveMap (DeltaN.cellular.{u} DeltaN.two).ι.op ≫ M = A ∧
        DeltaAlg.IsComposite p DeltaN.two M ∧
          M.app (op ⦋0⦌) (nerveEquiv.symm (op (Over.mk longMorphism.{u}))) = x.1 ∧
            IsRelativeTensorProduct p A x := by
  obtain ⟨M, rfl, hM, h⟩ := exists_operadicExtension hp A hA
  have hcomp : DeltaAlg.IsComposite p DeltaN.two M := isComposite_iff.2 ⟨hp, hM, h⟩
  obtain ⟨x, hx⟩ := exists_isRelativeTensorProduct hcomp
  exact ⟨M, x, rfl, hcomp, hx⟩

end FurtherNotions.CompositeChains
