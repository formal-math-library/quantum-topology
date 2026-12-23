/-
Charts of an extension carried along a homotopy that moves the base point.
-/
import Canon.Lemmas.FurtherNotions.GradedExtension.ClassifyingMap
import Canon.Lemmas.FurtherNotions.KanRealization.HomotopyAlongEdge
import Canon.Lemmas.TensorCat.GradedExtension.Classify.CylinderChart
import Canon.Lemmas.TensorCat.GradedExtension.Classify.CylinderMap

/-!
# Charts along homotopies that move the base point

* `FurtherNotions.GradedExtension.IsCharted.of_homotopy`: a simplicial homotopy carries the charts of an
  extension from one end to the other when the edge over the base vertex carries `C`.
-/

noncomputable section

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet TensorCat
  TensorCat.BimodClass TensorCat.GradedExtension

open scoped CategoryTheory.Prod

namespace FurtherNotions.GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

section

variable {S : BimodClass.{w, w, w + 1, w + 2} k C} {J : Type} [Category.{w + 2} J]
  (K : nerve J ⊗ Δ[1] ⟶ S.sSet)

/-- The data of the ends of a simplicial homotopy. -/
theorem comap_sectL_ofMap (i : Fin 2) :
    (NerveData.ofMap (nerve.toCylinder J ≫ K)).comap (Prod.sectL J i) =
      NerveData.ofMap (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) ≫ K) :=
  (ofMap_nerveMap (Prod.sectL J i) (nerve.toCylinder J ≫ K)).symm

/-- The category on the vertical morphism over an object is that of the edge over its vertex. -/
theorem obj_vertical (j : J) :
    (NerveData.ofMap (nerve.toCylinder J ≫ K)).obj
        ((𝟙 j, homOfLE (Fin.zero_le (1 : Fin 2))) : (j, (0 : Fin 2)) ⟶ (j, 1)) =
      (show S.Simplex (Fin 2) from
        K.app (op ⦋1⦌) (verticalEdge (ComposableArrows.mk₀ j))).edge 0 1 (Fin.zero_le _) := by
  refine congrArg (fun z => (show S.Simplex (Fin 2) from
    K.app (op ⦋1⦌) z).edge 0 1 (Fin.zero_le _)) (Prod.ext (ComposableArrows.ext₁ rfl rfl ?_) ?_)
  · change 𝟙 j = 𝟙 j ≫ 𝟙 j ≫ 𝟙 j
    simp
  · refine congrArg SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
    fin_cases i <;> rfl

end

variable {G : Type (w + 2)} [Group G]

/-- A simplicial homotopy carries charts from one end to the other when the edge over the base
vertex carries `C`. -/
theorem IsCharted.of_homotopy [IsAlgClosed k] [Simple (𝟙_ C.carrier)] {E : GradedExtension C G}
    {K : nerve (SingleObj G) ⊗ Δ[1] ⟶ brauerPicardSSet C} (h : IsCharted E (ι₀ ≫ K))
    (hK : ((show (brauerPicardClass k C).Simplex (Fin 2) from
      K.app (op ⦋1⦌) (verticalEdge (ComposableArrows.mk₀ (SingleObj.star G)))).edge 0 1
        (Fin.zero_le _)).1.IsEquivalent (FinBimodCat.regular C)) :
    IsCharted E (ι₁ ≫ K) := by
  obtain ⟨U, hU⟩ := hK
  let D := NerveData.ofMap (S := brauerPicardClass k C) (nerve.toCylinder (SingleObj G) ≫ K)
  have key : ∀ X, X = NerveData.ofMap (ι₀ ≫ K) →
      Nonempty (E.Chart (J := SingleObj G) (fun f => (f : G)⁻¹) X) := by
    rintro _ rfl
    exact h
  have key' : ∀ X, X = NerveData.ofMap (ι₁ ≫ K) →
      E.Chart (J := SingleObj G) (fun f => (f : G)⁻¹) X → IsCharted E (ι₁ ≫ K) := by
    rintro _ rfl κ
    exact ⟨κ⟩
  have hV : ∀ j : SingleObj G, ∃ V : (D.obj (𝟙 j ×ₘ homOfLE (Fin.zero_le (1 : Fin 2)))).1 ⟶
      FinBimodCat.regular C, V.toFunctor.IsEquivalence := fun j => by
    have h := obj_vertical K j
    exact (congrArg (fun M => M.1.IsEquivalent (FinBimodCat.regular C)) h).mpr ⟨U, hU⟩
  choose V hV using hV
  obtain ⟨κ⟩ := key _ (comap_sectL_ofMap K 0)
  exact key' _ (comap_sectL_ofMap K 1) (exists_chart_comparisons_of_cylinder V hV κ).choose

end FurtherNotions.GradedExtension

end
