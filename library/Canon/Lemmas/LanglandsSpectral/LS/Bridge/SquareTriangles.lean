import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Squares with one collapsed side

The two monotone maps from the square to the triangle that collapse the side at the start or at
the end of the first interval, and the two triangles of a square.

## Main definitions

* `LanglandsSpectral.startCollapse`, `LanglandsSpectral.endCollapse`;
* `LanglandsSpectral.startTriangle`, `LanglandsSpectral.endTriangle`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsSpectral

/-- A monotone map of vertices, as a map from the square to the triangle. -/
def squareTriangleMap (f : Fin 2 × Fin 2 →o Fin 3) :
    (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app _ := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    (f.comp ((SSet.stdSimplex.objEquiv x.1).toOrderHom.prod
      (SSet.stdSimplex.objEquiv x.2).toOrderHom)))
  naturality _ _ _ := rfl

/-- The square to the triangle, with the side at the start of the first interval sent to the
first vertex. -/
def startCollapse : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
  squareTriangleMap ⟨fun x => if x.1 = 0 then 0 else x.2.succ, by decide⟩

/-- The square to the triangle, with the side at the end of the first interval sent to the last
vertex. -/
def endCollapse : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
  squareTriangleMap ⟨fun x => if x.1 = 1 then 2 else x.2.castSucc, by decide⟩

/-- The triangle of the square through the side at the start of the first interval. -/
def startTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.stdSimplex.σ 0) (SSet.stdSimplex.σ 1)

/-- The triangle of the square through the side at the end of the first interval. -/
def endTriangle : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (SSet.stdSimplex.σ 1) (SSet.stdSimplex.σ 0)

/-- Maps of standard simplices into a square agree when their vertices do. -/
theorem square_hom_ext {n : ℕ} {φ ψ : (Δ[n] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (h₁ : φ ≫ fst _ _ = ψ ≫ fst _ _) (h₂ : φ ≫ snd _ _ = ψ ≫ snd _ _) : φ = ψ :=
  CartesianMonoidalCategory.hom_ext _ _ h₁ h₂

/-- The sides of the collapse at the start. -/
theorem sides_startCollapse :
    lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ startCollapse.{u} =
        SSet.stdSimplex.δ 2 ∧
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ startCollapse.{u} =
        SSet.stdSimplex.δ 1 ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫
          startCollapse.{u} = SSet.stdSimplex.δ 0 ∧
      startCollapse.{u} ≫ SSet.stdSimplex.σ 1 = fst _ _ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  iterate 3
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨a, b⟩
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => ?_)))
  change Fin.predAbove 1 (if (SSet.stdSimplex.objEquiv a).toOrderHom i = 0 then (0 : Fin 3) else
    ((SSet.stdSimplex.objEquiv b).toOrderHom i).succ) = (SSet.stdSimplex.objEquiv a).toOrderHom i
  generalize (SSet.stdSimplex.objEquiv a).toOrderHom i = x
  generalize (SSet.stdSimplex.objEquiv b).toOrderHom i = y
  revert x y
  decide

/-- The sides of the collapse at the end. -/
theorem sides_endCollapse :
    lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ endCollapse.{u} =
        SSet.stdSimplex.δ 1 ∧
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ endCollapse.{u} =
        SSet.stdSimplex.δ 0 ∧
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫
          endCollapse.{u} = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 2) ∧
      endCollapse.{u} ≫ SSet.stdSimplex.σ 0 = fst _ _ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  iterate 3
    apply SSet.yonedaEquiv.injective
    apply SSet.stdSimplex.objEquiv.injective
    ext i : 3
    fin_cases i <;> rfl
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨a, b⟩
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => ?_)))
  change Fin.predAbove 0 (if (SSet.stdSimplex.objEquiv a).toOrderHom i = 1 then (2 : Fin 3) else
    ((SSet.stdSimplex.objEquiv b).toOrderHom i).castSucc) =
      (SSet.stdSimplex.objEquiv a).toOrderHom i
  generalize (SSet.stdSimplex.objEquiv a).toOrderHom i = x
  generalize (SSet.stdSimplex.objEquiv b).toOrderHom i = y
  revert x y
  decide

/-- The faces of the triangle at the start. -/
theorem faces_startTriangle :
    SSet.stdSimplex.δ 2 ≫ startTriangle.{u} =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ∧
      SSet.stdSimplex.δ 0 ≫ startTriangle.{u} =
        lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ∧
      SSet.stdSimplex.δ 1 ≫ startTriangle.{u} = lift (𝟙 Δ[1]) (𝟙 Δ[1]) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine square_hom_ext ?_ ?_ <;>
    · apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext i : 3
      fin_cases i <;> rfl

/-- The faces of the triangle at the end. -/
theorem faces_endTriangle :
    SSet.stdSimplex.δ 2 ≫ endTriangle.{u} =
        lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ∧
      SSet.stdSimplex.δ 0 ≫ endTriangle.{u} =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ∧
      SSet.stdSimplex.δ 1 ≫ endTriangle.{u} = lift (𝟙 Δ[1]) (𝟙 Δ[1]) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine square_hom_ext ?_ ?_ <;>
    · apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext i : 3
      fin_cases i <;> rfl

end LanglandsSpectral

end
