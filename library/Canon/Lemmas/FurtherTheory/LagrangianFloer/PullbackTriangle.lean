/-
Pull back of the distinguished triangle of vanishing cycles.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ResolvedCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated

/-!
# Pull back of the distinguished triangle of vanishing cycles

The maps of vanishing cycles are maps of the distinguished triangles of the comparison with the
nearby cycles.

## Main results

* `FurtherTheory.LagrangianFloer.exists_triangle_vanishingCyclesMap`
-/

open CategoryTheory CochainComplex.mappingCone

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [CommRing k] {U U' P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
  {G : U' ⟶ U} (h : j ≫ i = i' ≫ G)

/-- The maps of cones of inverse images are maps of triangles. -/
theorem exists_triangle_restrictCone {A B : SheafComplex k U} {a : A ⟶ B}
    {A' B' : SheafComplex k U'} {a' : A' ⟶ B'} (s : A ⟶ (directImageFunctor k G).obj A')
    (t : B ⟶ (directImageFunctor k G).obj B') (w : a ≫ t = s ≫ (directImageFunctor k G).map a') :
    ∃ τ : (inverseImageFunctor k j).mapTriangle.obj (triangle ((inverseImageFunctor k i).map a)) ⟶
        triangle ((inverseImageFunctor k i').map a'),
      τ.hom₁ = restrictHom k h s ∧ τ.hom₂ = restrictHom k h t ∧ τ.hom₃ = restrictCone h s t w :=
  ⟨(mapTriangleIso _ _).hom ≫ triangleMap _ _ (restrictHom k h s) (restrictHom k h t)
    ((map_comp_restrictHom h a t).trans ((congrArg _ w).trans (restrictHom_comp_map h s a').symm)),
      Category.id_comp _, Category.id_comp _, rfl⟩

/-- **Maps of vanishing cycles are maps of triangles.** -/
theorem exists_triangle_vanishingCyclesMap {f : U → ℂ} {f' : U' → ℂ} {l : C(expCover f', ℂ)}
    (hl : ∀ y, Complex.exp (l y) = f (G y.1.1)) {C : SheafComplex k U} {C' : SheafComplex k U'}
    (c : C ⟶ (directImageFunctor k G).obj C') :
    ∃ e, (toCoverDirectImage k f).app C ≫ coverHom hl e =
        c ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app C') ∧
      ∃ τ : (inverseImageFunctor k j).mapTriangle.obj (triangle ((toNearbyCycles k f i).app C)) ⟶
          triangle ((toNearbyCycles k f' i').app C'),
        τ.hom₁ = restrictHom k h c ∧ τ.hom₂ = restrictHom k h (coverHom hl e) ∧
          τ.hom₃ = vanishingCyclesMap k h hl c :=
  ⟨_, (exists_resolution_map k hl c).choose_spec,
    exists_triangle_restrictCone h c _ (exists_resolution_map k hl c).choose_spec⟩

end FurtherTheory.LagrangianFloer

end
