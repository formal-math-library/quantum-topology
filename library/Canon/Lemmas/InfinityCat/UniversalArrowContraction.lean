import Canon.Lemmas.ComplementaryLemmas.CoaffineStack.UniversalCones
import Canon.Lemmas.InfinityCat.InitialTransformation
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible

/-!
# A criterion for universal arrows

An arrow `e` from `c` to the image of `d` under a map `G` is universal as soon as there is a
transformation from the constant map at `d` to the projection of the objects under `c` that carries
`e` to the arrows of these objects and is invertible at `e`.

## Main result

* `InfinityCat.isUniversalArrow_of_transformation`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open ComplementaryLemmas.CoaffineStack (squareToTriangle_faces)

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}

/-- **A criterion for universal arrows.** -/
theorem isUniversalArrow_of_transformation (e : Edge c (G.app _ d))
    {x : underObjects G c ⊗ Δ[1] ⟶ D} (x₀ : ι₀ ≫ x = SSet.const d)
    (x₁ : ι₁ ≫ x = underObjects.base G c)
    (h : constCls _ e ≫ MapEdge.cls (x ≫ G) (by rw [reassoc_of% x₀, const_comp])
        (g := underObjects.base G c ≫ G) (by rw [reassoc_of% x₁]) =
      MapEdge.cls (underObjects.homotopy (𝟙 _)) (underObjects.homotopy_ends _).1
        ((underObjects.homotopy_ends _).2.trans (by rw [Category.id_comp])))
    (hx : D.IsInvertibleEdge (MapEdge.component x x₀ x₁ (underObjects.ofEdge e)).edge) :
    IsUniversalArrow G e := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
  obtain ⟨f₀, f₁, f₂, f₃⟩ := squareToTriangle_faces σ
  have := underObjects.quasicategory G c
  let g := underObjects.mk x _ (f₀.trans (by rw [h₂, ι₀_constEdge, comp_const])) (f₁.trans h₀)
  have hg : g ≫ underObjects.base G c = x := underObjects.mk_base _ _ _ _
  have g₀ : ι₀ ≫ g = SSet.const (underObjects.ofEdge e) := by
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, hg, x₀, const_comp, underObjects.base_ofEdge]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, f₂, h₂,
        underObjects.homotopy_const_ofEdge]
      rfl
  have g₁ : ι₁ ≫ g = 𝟙 _ := by
    refine underObjects.hom_ext ?_ ?_
    · rw [Category.assoc, hg, x₁, Category.id_comp]
    · rw [underObjects.homotopy_comp, underObjects.homotopy_mk, f₃, h₁]
  refine underObjects.isUniversalArrow_of_isStronglyInitial
    (isStronglyInitial_of_transformation g g₀ g₁
      ((underObjects.leftFibrations_base G c).isInvertibleEdge_of_map ?_))
  convert hx using 1
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [Category.assoc, hg]

end InfinityCat
