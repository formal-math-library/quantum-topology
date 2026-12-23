/-
The diagonal of a map whose self-intersection is classical.
-/
import Canon.DerivedGeometry.ClassicalAmong
import Canon.DerivedGeometry.Prestack
import Canon.DerivedGeometry.UnderlyingScheme
import Canon.InfinityCat.FibrewisePaths
import Canon.Lemmas.InfinityCat.CatTransfer.OverFactor
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LocalAlongInjective

/-!
# The diagonal of a map whose self-intersection is classical

Let a prestack that is classical among prestacks with some property be equivalent over animated
algebras to the fibre product by paths of a map `z` with itself. If on points over ordinary
algebras the first projection followed by the diagonal is the identity up to homotopy, it is so
everywhere, so the diagonal of `z` is an equivalence over animated algebras.

## Main results

* `NonClassicalClause.isEquivalenceOver_diagonal`
-/

universe u

open CategoryTheory Simplicial DerivedGeometry InfinityCat InfinityCat.CatTransfer
open SSet (leftFibrations)

noncomputable section

namespace LanglandsStatement.LocalSystemsP1.NonClassicalClause

variable {k : Type u} [CommRing k]

/-- The map of points over ordinary algebras commutes with the inclusions. -/
theorem classicalPointsMap_inclusion {X Y : Over (animatedAlgebras k)} (φ : X ⟶ Y) :
    classicalPointsMap φ ≫ (classicalPointsInclusion Y).left =
      (classicalPointsInclusion X ≫ φ).left := by
  refine (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (CartesianMonoidalCategory.whiskerRight_fst _ _)).trans (Category.assoc _ _ _).symm)

/-- If the fibre product by paths of `z` with itself is equivalent to a classical object and the
first projection followed by the diagonal is homotopic to the identity on points over ordinary
algebras, the diagonal is an equivalence over animated algebras. -/
theorem isEquivalenceOver_diagonal {U V X : Over (animatedAlgebras k)} (z : U ⟶ V)
    (P : ObjectProperty (Over (animatedAlgebras k))) (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) (hX : SSet.IsUniversalMapTo P (classicalPointsInclusion X))
    (e : X ⟶ pathFibreProduct z z)
    (he : IsEquivalenceOver X.hom (pathFibreProduct z z).hom e.left)
    (hclass : AreNaturallyEquivalentOver (pathFibreProduct z z).hom
      (classicalPointsInclusion (pathFibreProduct z z) ≫ pathFibreProduct.fst z z ≫
        pathFibreProduct.lift (𝟙 U) (𝟙 U) rfl).left
      (classicalPointsInclusion (pathFibreProduct z z)).left) :
    IsEquivalenceOver U.hom (pathFibreProduct z z).hom
      (pathFibreProduct.lift (f := z) (g := z) (𝟙 U) (𝟙 U) rfl).left := by
  have := animatedAlgebras.quasicategory k
  have hP := pathFibreProduct.leftFibrations_hom z z hU hU hV
  have hXl : leftFibrations X.hom := hX.1
  have := hP.innerFibration
  have := hXl.innerFibration
  have := hU.innerFibration
  have hcP := leftFibrations.isCoCartesianFibration hP
  have hcX := leftFibrations.isCoCartesianFibration hXl
  obtain ⟨he', g₀, hg₀, heg, hge⟩ := id he
  let g : pathFibreProduct z z ⟶ X := Over.homMk g₀ hg₀
  let d : U ⟶ pathFibreProduct z z := pathFibreProduct.lift (𝟙 U) (𝟙 U) rfl
  let π := pathFibreProduct.fst z z ≫ d
  have hdf : d ≫ pathFibreProduct.fst z z = 𝟙 U := by
    apply Over.OverMorphism.ext
    exact (Limits.pullback.lift_fst_assoc _ _ _ _).trans (Limits.pullback.lift_fst _ _ _)
  have hid : AreNaturallyEquivalentOver X.hom (e ≫ π ≫ g).left (𝟙 X : X ⟶ X).left := by
    refine hX.areNaturallyEquivalentOver hXl hX.2.1 (f := e ≫ π ≫ g) (f' := 𝟙 X) ?_
    have h := areNaturallyEquivalentOver_comp_right g₀ hg₀
      (areNaturallyEquivalentOver_comp_left (classicalPointsMap e) hclass)
    simp only [Over.comp_left, reassoc_of% classicalPointsMap_inclusion e,
      classicalPointsMap_inclusion e, Category.assoc] at h
    have h' := areNaturallyEquivalentOver_symm hcX
      (areNaturallyEquivalentOver_comp_left (classicalPointsInclusion X).left heg)
    simpa [π, d, g] using areNaturallyEquivalentOver_trans hcX h h'
  have hπ : AreNaturallyEquivalentOver (pathFibreProduct z z).hom π.left (𝟙 _) := by
    have h₁ := areNaturallyEquivalentOver_comp_right e.left he'
      (areNaturallyEquivalentOver_comp_left g₀ hid)
    simp only [Over.comp_left, Over.id_left, Category.assoc, Category.id_comp, g,
      Over.homMk_left] at h₁
    have h₂ := areNaturallyEquivalentOver_comp_left π.left hge
    have h₃ := areNaturallyEquivalentOver_comp_left (g₀ ≫ e.left ≫ π.left) hge
    have h₄ := areNaturallyEquivalentOver_comp_right π.left (Over.w π) hge
    simp only [Category.assoc, Category.comp_id, Category.id_comp] at h₂ h₃ h₄
    exact areNaturallyEquivalentOver_trans hcP (areNaturallyEquivalentOver_symm hcP h₄)
      (areNaturallyEquivalentOver_trans hcP (areNaturallyEquivalentOver_symm hcP h₃)
        (areNaturallyEquivalentOver_trans hcP h₁ hge))
  refine ⟨Over.w d, (pathFibreProduct.fst z z).left, Over.w _, ?_, ?_⟩
  · rw [← Over.comp_left, hdf]
    exact areNaturallyEquivalentOver_rfl _
  · simpa [π, d] using hπ

end LanglandsStatement.LocalSystemsP1.NonClassicalClause

end
