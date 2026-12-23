import Canon.Lemmas.FurtherTheory.ExternalTensorProduct.TensorValues
import Canon.Lemmas.FurtherTheory.QCModule.FreeAction

/-!
# The tensor product of free sheaves

The tensor product on the infinity-category that underlies the monoidal infinity-category of sheaves
takes the free sheaves on two sets to the free sheaf on the product.

## Main results

* `FurtherTheory.QCModule.vertexIso_tensor_freeSheaf`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SimplicialModuleTuple

namespace FurtherTheory.QCModule

variable {k : Type u} [CommRing k]

/-- The two edges that keep one entry of a pair. -/
theorem cut_cellEdge_two (i : Fin 2) : (NDelta.cut.{u} 1).app _
    (NDelta.cellEdge (fun _ : Fin 1 => ⦋2⦌) fun _ => i).edge =
      (nerve.edgeMk (FinPtd.rho.{u} 2 i)).edge := by
  refine (CategoryTheory.nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
  funext j
  fin_cases i <;> fin_cases j <;> rfl

/-- The edge that joins the two entries of a pair. -/
theorem cut_edgeOf_two : (NDelta.cut.{u} 1).app _
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 3))).edge =
      (nerve.edgeMk (C := FinPtd.{u}) (x := FinPtd.of 2) (y := FinPtd.of 1)
        fun _ : Fin 2 => some (0 : Fin 1)).edge := by
  refine (CategoryTheory.nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ ?_)
  funext j
  fin_cases j <;> rfl

/-- **The tensor product of two free sheaves** is the free sheaf on the product of the sets. -/
theorem vertexIso_tensor_freeSheaf {W : Prestack k} {T}
    (hT : IsMonoidalProduct (associativeMonoidal (qcProj W)) T) {σ τ : Type u}
    {a b c : (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}) _⦋0⦌}
    (ha : (pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1)).app _ a.1 = (freeSheaf σ W).1)
    (hb : (pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1)).app _ b.1 = (freeSheaf τ W).1)
    (hc : (pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1)).app _ c.1 = (freeSheaf (σ × τ) W).1) :
    (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}).VertexIso
      (T.app _ (a, b)) c := by
  obtain ⟨e₀, he₀, hs₀, ht₀, hc₀⟩ :=
    exists_isCoCartesianEdge_member (FreeSheafProduct.factors σ τ) 0 W
  obtain ⟨e₁, he₁, hs₁, ht₁, hc₁⟩ :=
    exists_isCoCartesianEdge_member (FreeSheafProduct.factors σ τ) 1 W
  obtain ⟨e₂, he₂, hs₂, ht₂, hc₂⟩ :=
    FreeSheafProduct.exists_isCoCartesianEdge_freeSheaves_product σ τ W
  obtain ⟨l₀, hl₀, hl₀', hl₀c⟩ :=
    exists_associative_lift hc₀ _ (he₀.trans (cut_cellEdge_two 0).symm)
  obtain ⟨l₁, hl₁, hl₁', hl₁c⟩ :=
    exists_associative_lift hc₁ _ (he₁.trans (cut_cellEdge_two 1).symm)
  obtain ⟨l₂, hl₂, hl₂', hl₂c⟩ := exists_associative_lift hc₂ _ (he₂.trans cut_edgeOf_two.symm)
  have key : ∀ {x y : (associativeMonoidalTotal (qcProj W)) _⦋0⦌},
      (pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1)).app _ x =
        (pullback.fst (qcProj W) (NDelta.cut.{u + 1} 1)).app _ y →
      (associativeMonoidal (qcProj W)).app _ x = (associativeMonoidal (qcProj W)).app _ y → x = y :=
    app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
  have hmem : ∀ x : (deltaUnderlying 1 (associativeMonoidal (qcProj W)) : SSet.{u + 1}) _⦋0⦌,
      (associativeMonoidal (qcProj W)).app _ x.1 = NDelta.corolla 1 := fun x =>
    (vertex_mem_fibre_iff _ _ _).1 x.2
  refine ModuleObjects.vertexIso_of_isMonoidalProduct hT hl₀c hl₁c hl₂c hl₀' hl₁' hl₂'
    (key ?_ ?_) (key ?_ ?_) (key ?_ ?_) (key ?_ ?_) (key ?_ ?_)
  · rw [δ_naturality_apply, δ_naturality_apply, hl₁, hl₀, hs₁, hs₀]
  · rw [δ_naturality_apply, δ_naturality_apply, hl₁', hl₀']
    exact ComposableArrows.ext₀ rfl
  · rw [δ_naturality_apply, δ_naturality_apply, hl₂, hl₀, hs₂, hs₀]
  · rw [δ_naturality_apply, δ_naturality_apply, hl₂', hl₀']
    exact ComposableArrows.ext₀ rfl
  · rw [δ_naturality_apply, hl₀, ht₀, ha]
    rfl
  · rw [δ_naturality_apply, hl₀', hmem]
    exact ComposableArrows.ext₀ rfl
  · rw [δ_naturality_apply, hl₁, ht₁, hb]
    rfl
  · rw [δ_naturality_apply, hl₁', hmem]
    exact ComposableArrows.ext₀ rfl
  · rw [δ_naturality_apply, hl₂, ht₂, hc]
  · rw [δ_naturality_apply, hl₂', hmem]
    exact ComposableArrows.ext₀ rfl

end FurtherTheory.QCModule
