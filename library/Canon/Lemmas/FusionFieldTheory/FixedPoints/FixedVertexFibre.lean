/-
The homotopy fibre over a fixed vertex, with its action.
-/
import Canon.Lemmas.CobordismLow.Equivariant.PathAction
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Truncated
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.KanFibration
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.HigherCat.HomotopyFiberProduct

/-!
# The homotopy fibre over a fixed vertex

A simplicial group acts on the homotopy fibre of an equivariant map over a vertex of the target
which it fixes, and the projection of the fibre to the source is equivariant.

* `FusionFieldTheory.fixedVertexFibreModObj`: the action on the fibre.
* `FusionFieldTheory.isModHom_fixedVertexFibre_fst`: the projection.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {G Y R : SSet.{u}} [GrpObj G] [ModObj G Y] [ModObj G R]

/-- The action of a simplicial group on the point. -/
@[reducible] def pointModObj (G : SSet.{u}) [GrpObj G] : ModObj G (Δ[0] : SSet.{u}) where
  smul := snd G Δ[0]
  one_smul := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  mul_smul := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A vertex fixed by every simplex of the group is an equivariant map from the point. -/
theorem isModHom_const_of_fixed (r₀ : R _⦋0⦌)
    (hfix : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
      smulApp G R g (R.map (c.unop.const ⦋0⦌ 0).op r₀) = R.map (c.unop.const ⦋0⦌ 0).op r₀) :
    letI := pointModObj G
    IsModHom G (SSet.const r₀ : Δ[0] ⟶ R) := by
  let _ := pointModObj G
  exact (isModHom_iff_smulApp G _ _ _).2 fun c g x => (hfix c g).symm

/-- The action on the homotopy fibre over a fixed vertex. -/
@[reducible] def fixedVertexFibreModObj (f : Y ⟶ R) [IsModHom G f] (r₀ : R _⦋0⦌)
    (hfix : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
      smulApp G R g (R.map (c.unop.const ⦋0⦌ 0).op r₀) = R.map (c.unop.const ⦋0⦌ 0).op r₀) :
    ModObj G (hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)) :=
  letI := pointModObj G
  haveI := isModHom_const_of_fixed r₀ hfix
  CobordismLow.hoPullbackModObj (G := G) f (SSet.const r₀ : Δ[0] ⟶ R)

/-- The projection of the homotopy fibre to the source is equivariant. -/
theorem isModHom_fixedVertexFibre_fst (f : Y ⟶ R) [IsModHom G f] (r₀ : R _⦋0⦌)
    (hfix : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c),
      smulApp G R g (R.map (c.unop.const ⦋0⦌ 0).op r₀) = R.map (c.unop.const ⦋0⦌ 0).op r₀) :
    letI := fixedVertexFibreModObj f r₀ hfix
    IsModHom G (hoPullback.fst f (SSet.const r₀ : Δ[0] ⟶ R)) :=
  letI := pointModObj G
  haveI := isModHom_const_of_fixed r₀ hfix
  CobordismLow.isModHom_hoPullback_fst (G := G) f (SSet.const r₀ : Δ[0] ⟶ R)

end FusionFieldTheory
