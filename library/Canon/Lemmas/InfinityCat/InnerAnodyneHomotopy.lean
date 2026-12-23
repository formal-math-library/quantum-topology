import Canon.Lemmas.InfinityCat.SliceLifting
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Homotopies along inner anodyne maps

A homotopy in a quasicategory extends along an inner anodyne map, with prescribed ends.  So two maps
to a quasicategory that agree along an inner anodyne map are homotopic relative to its source.

## Main results

* `SSet.exists_extension_ends_left_of_innerAnodyne`
* `SSet.exists_homotopy_of_innerAnodyne`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat

namespace SSet

variable {A B Y : SSet.{u}}

/-- Extension of a homotopy with prescribed ends along an inner anodyne inclusion. -/
theorem exists_extension_ends_left_of_innerAnodyne [Quasicategory Y] (A : B.Subcomplex)
    (hA : innerAnodyneExtensions A.ι) (G : Δ[1] ⊗ (A : SSet.{u}) ⟶ Y) (g₀ g₁ : B ⟶ Y)
    (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ G = A.ι ≫ g₀)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ G = A.ι ≫ g₁) :
    ∃ H : Δ[1] ⊗ B ⟶ Y, Δ[1] ◁ A.ι ≫ H = G ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ H = g₀ ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ H = g₁ := by
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds A
    (lift (snd (A : SSet.{u}) Δ[1]) (fst (A : SSet.{u}) Δ[1]) ≫ G) g₀ g₁
    (by rw [← h₀]; ext n x; rfl) (by rw [← h₁]; ext n x; rfl)
  have hanod : innerAnodyneExtensions
      (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι :=
    innerAnodyneExtensions_pushoutObjObjι' (Subcomplex.unionProd.pushoutObjObj A _) hA
  have := hanod _ (mem_innerFibrations (terminal.from Y))
  have sq : CommSq f (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).ι (terminal.from Y)
      (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (x : B.obj d) (j : Fin 2),
      (x, endSimplex d j) ∈ (A.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
    fun d x j => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨lift (snd Δ[1] B) (fst Δ[1] B) ≫ sq.lift, ?_, ?_, ?_⟩
  · ext d ⟨t, a⟩
    exact (congrArg (fun φ => φ.app d ⟨(a.1, t),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.2)⟩) sq.fac_left).trans (hfG d _ a.2)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 0), hends d x 0⟩) sq.fac_left).trans
      (hf₀ d _ rfl)
  · ext d x
    exact (congrArg (fun φ => φ.app d ⟨(x, endSimplex d 1), hends d x 1⟩) sq.fac_left).trans
      (hf₁ d _ rfl)

/-- Maps to a quasicategory that agree along an inner anodyne map are homotopic relative to its
source. -/
theorem exists_homotopy_of_innerAnodyne [Quasicategory Y] {i : A ⟶ B}
    (hi : innerAnodyneExtensions i) {f g : B ⟶ Y} (h : i ≫ f = i ≫ g) :
    ∃ H : Δ[1] ⊗ B ⟶ Y, Δ[1] ◁ i ≫ H = snd _ _ ≫ i ≫ f ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ H = f ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ H = g := by
  have : Mono i := by
    rw [innerAnodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at hi
    refine (?_ : _ ≤ MorphismProperty.monomorphisms SSet.{u}) _ hi
    refine MorphismProperty.retracts_le_iff.2 (le_trans
      (MorphismProperty.transfiniteCompositionsOfShape_monotone _ ?_)
      (MorphismProperty.transfiniteCompositionsOfShape_le _ _))
    rw [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
    exact innerHornInclusions_le_monomorphisms
  have hT : IsIso (Subcomplex.toRange i) := inferInstance
  have hW : innerAnodyneExtensions (Subcomplex.range i).ι :=
    (innerAnodyneExtensions.arrow_mk_iso_iff
      (Arrow.isoMk (@asIso _ _ _ _ (Subcomplex.toRange i) hT) (Iso.refl B)
        (show Subcomplex.toRange i ≫ (Subcomplex.range i).ι = i ≫ 𝟙 B by
          rw [Category.comp_id]; exact Subcomplex.toRange_ι i))).1 hi
  obtain ⟨H, hH, hH₀, hH₁⟩ := exists_extension_ends_left_of_innerAnodyne _ hW
    (snd _ _ ≫ (Subcomplex.range i).ι ≫ f) f g (by rw [lift_snd_assoc, Category.id_comp]) (by
      rw [lift_snd_assoc, Category.id_comp, ← cancel_epi (Subcomplex.toRange i)]
      simpa only [Subcomplex.toRange_ι_assoc] using h)
  refine ⟨H, ?_, hH₀, hH₁⟩
  rw [← Subcomplex.toRange_ι i, MonoidalCategory.whiskerLeft_comp, Category.assoc, hH,
    whiskerLeft_snd_assoc, Category.assoc]

end SSet
