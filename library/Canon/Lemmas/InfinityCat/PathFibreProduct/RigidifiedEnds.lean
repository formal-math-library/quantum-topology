import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.InfinityCat.PathFibreProduct.OfPath

/-!
# The ends of a rigidified fibre product by paths

Let `X → V ← U` be maps of left fibrations, `V` with a map `e` to `W`, and `π : T → W`.  The fibre
product by paths of `X` and `U` over `V`, rigidified along `π` through `X`, maps to both `X` and
`U` rigidified along `π`: to the second by composing the path in `V` with the rigidification.

## Main result

* `InfinityCat.pathFibreProduct.exists_rigidifiedEnds`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {X U V W T : Over B} (a : X ⟶ V) (b : U ⟶ V) (e : V ⟶ W) (π : T ⟶ W)

/-- **The ends of a rigidified fibre product by paths are rigidified.** -/
theorem exists_rigidifiedEnds (hW : leftFibrations W.hom) :
    ∃ (q₁ : pathFibreProduct (fst a b ≫ a ≫ e) π ⟶ pathFibreProduct (a ≫ e) π)
      (q₂ : pathFibreProduct (fst a b ≫ a ≫ e) π ⟶ pathFibreProduct (b ≫ e) π),
      q₁ ≫ fst _ _ = fst _ _ ≫ fst a b ∧ q₂ ≫ fst _ _ = fst _ _ ≫ snd a b := by
  let p := fst (fst a b ≫ a ≫ e) π
  let H := p.left ▷ Δ[1] ≫ homotopy a b ≫ e.left
  let K := homotopy (fst a b ≫ a ≫ e) π
  have hH : H ≫ W.hom = CartesianMonoidalCategory.fst _ _ ≫
      (pathFibreProduct (fst a b ≫ a ≫ e) π).hom := by
    simp only [H, Category.assoc, Over.w e, homotopy_hom, whiskerRight_fst_assoc, Over.w p]
  have hK : K ≫ W.hom = CartesianMonoidalCategory.fst _ _ ≫
      (pathFibreProduct (fst a b ≫ a ≫ e) π).hom := homotopy_hom _ _
  have hH₀ : ι₀ ≫ H = p.left ≫ (fst a b).left ≫ a.left ≫ e.left := by
    simp only [H, ι₀_comp_assoc]
    rw [reassoc_of% ι₀_homotopy]
  have hK₀ : ι₀ ≫ K = p.left ≫ (fst a b).left ≫ a.left ≫ e.left := by
    rw [ι₀_homotopy]
    simp [p]
  obtain ⟨γ, hγ₀, hγ₁⟩ := hW.exists_verticalPath_of_start H K (hH.trans hK.symm)
    (hH₀.trans hK₀.symm)
  let G := γ ▷ Δ[1] ≫ VerticalPath.ev W.hom
  have hG : G ≫ W.hom = CartesianMonoidalCategory.fst _ _ ≫
      (pathFibreProduct (fst a b ≫ a ≫ e) π).hom := by
    simp only [G, Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc]
    rw [← VerticalPath.source_comp, reassoc_of% hγ₀, hH, ι₁_fst_assoc]
  refine ⟨ofPath (p ≫ fst a b) (snd _ _) K hK ?_ ?_, ofPath (p ≫ snd a b) (snd _ _) G hG ?_ ?_,
    ofPath_fst _ _ _ _ _ _, ofPath_fst _ _ _ _ _ _⟩
  · exact hK₀.trans (by simp)
  · exact (ι₁_homotopy _ _).trans (by simp)
  · simp only [G, ← VerticalPath.comp_source, hγ₀, H, ι₁_comp_assoc]
    rw [reassoc_of% ι₁_homotopy]
    simp [p]
  · simp only [G, ← VerticalPath.comp_target, hγ₁, K]
    exact (ι₁_homotopy _ _).trans (by simp)

end InfinityCat.pathFibreProduct

end
