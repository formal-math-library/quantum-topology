import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.RelativeFibreMaps

/-!
# Relative fibres from strict fibres

For a left fibration `F` over a base, let a space `E₀` give a family of maps from an interval to
`F` over one path, such that the ends depend only on the images under a Kan fibration `E₀ ⟶ E₁`.
When `E₀` and `E₁` are weakly the fibres of `F` at the ends of the path, the fibres of `E₀ ⟶ E₁`
are weakly the relative fibres of `F`.

## Main results

* `FurtherNotions.isWeakEquivalence_relativeLift`
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FurtherNotions

variable {B : SSet.{u}} {F : Over B} (hF : leftFibrations F.hom) {e : (Δ[1] : SSet.{u}) ⟶ B}
  {b₀ b₁ : B _⦋0⦌} (he₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = b₀)
  (he₁ : e.app _ (stdSimplex.obj₀Equiv.symm (Fin.last 1)) = b₁)
  {E₀ E₁ L : SSet.{u}} [KanComplex E₀] [KanComplex E₁] (p : E₀ ⟶ E₁) [Fibration p]
  (H : (Δ[1] : SSet.{u}) ⊗ E₀ ⟶ F.left) (hH : H ≫ F.hom = fst _ _ ≫ e)
  (s : E₀ ⟶ pullback F.hom (SSet.const (X := Δ[0]) b₀))
  (hs : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H = s ≫ pullback.fst _ _)
  (hsw : HigherCat.IsWeakEquivalence s)
  (t : E₁ ⟶ pullback F.hom (SSet.const (X := Δ[0]) b₁))
  (ht : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫ H =
    p ≫ t ≫ pullback.fst _ _)
  (htw : HigherCat.IsWeakEquivalence t)
  {i : L ⟶ E₀} {x : Δ[0] ⟶ E₁} (hi : IsPullback i (stdSimplex.isTerminalObj₀.from L) p x)

include hF he₀ hs hsw ht htw hi

/-- **The fibres of a fibration of spaces are the relative fibres of a left fibration.** -/
theorem isWeakEquivalence_relativeLift
    (hend : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 L) ≫ Δ[1] ◁ i ≫ H =
      stdSimplex.isTerminalObj₀.from L ≫ (x ≫ t) ≫ pullback.fst _ _) :
    HigherCat.IsWeakEquivalence (mapOver.relativeLift (F := F) he₁ (x ≫ t) (Δ[1] ◁ i ≫ H)
      (by rw [Category.assoc, hH, whiskerLeft_fst_assoc]) hend) := by
  let m : E₀ ⟶ mapOver e F.hom := mapOver.curry e F.hom H hH
  have hm : Δ[1] ◁ m ≫ mapOver.ev e F.hom = H := mapOver.whiskerLeft_curry_ev _ _ _ _
  have hv : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, m ≫ lift (SSet.const v) (𝟙 _) ≫ mapOver.ev e F.hom =
      lift (SSet.const v) (𝟙 _) ≫ H := fun v => by
    rw [← hm, comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc,
      Category.id_comp]
  have hm₀ : m ≫ mapOver.evalTo F.hom he₀ = s := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, mapOver.evalTo_fst, hv, hs]
  have hm₁ : m ≫ mapOver.evalTo F.hom he₁ = p ≫ t := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, mapOver.evalTo_fst, hv, ht, Category.assoc]
  have hmw : HigherCat.IsWeakEquivalence m :=
    HigherCat.IsWeakEquivalence.of_comp_right
      (mapOver.isWeakEquivalence_evalTo hF he₀ (leftAnodyne_vertexZero 1)) (hm₀ ▸ hsw)
  have := hF.kanComplex_mapOver e
  have := InfinityCat.kanComplex_fibre_of_leftFibration hF b₁
  have := mapOver.fibration_evalTo hF he₁
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  refine Export.isWeakEquivalence_of_isPullback_cospan (α := m) (β := 𝟙 _) (γ := t) hmw
    (HigherCat.isWeakEquivalence_id _) htw hm₁.symm (Category.id_comp _).symm hi
    (IsPullback.of_hasPullback _ _) ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (pullback.lift_fst _ _ _).trans (mapOver.hom_ext _ _ ?_)
  rw [mapOver.whiskerLeft_curry_ev, MonoidalCategory.whiskerLeft_comp, Category.assoc, hm]

end FurtherNotions
