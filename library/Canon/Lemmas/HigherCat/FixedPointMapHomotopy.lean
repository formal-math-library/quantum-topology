/-
Homotopy fixed points joined by an edge restrict equivariant maps by homotopic maps.
-/
import Canon.Lemmas.HigherCat.FixedPointMap
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The restriction along a homotopy fixed point up to homotopy

Composition of equivariant maps from `P'` to `P` with equivariant maps from `P` to `Y` is a map
of simplicial sets in both arguments, so an edge from `v` to `v'` gives a homotopy from the
restriction along `v` to the restriction along `v'`. Homotopy fixed points of `P` are the case
of the universal space in the place of `P'`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

variable {G P Y : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y]

section General

variable {P' : SSet.{u}} [ModObj G P']

/-- An equivariant map from `P'` to `P` composed with an equivariant map from `P` to `Y`, for
simplices of both of one dimension. -/
def equivariantHom.compPair :
    (equivariantHom G P Y).toSSet ⊗ (equivariantHom G P' P).toSSet ⟶
      (equivariantHom G P' Y).toSSet where
  app n := ↾fun x => ⟨x.2.1.comp x.1.1, fun c b g e =>
    (congrArg (x.1.1.app c b) (x.2.2 c b g e)).trans (x.1.2 c b g _)⟩
  naturality n m θ := by
    ext x
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext e
    rfl

/-- An edge between two equivariant maps from `P'` to `P` gives a homotopy between the
restrictions of equivariant maps along them. -/
theorem equivariantHom.exists_homotopy_precomp {v v' : (equivariantHom G P' P).toSSet _⦋0⦌}
    (e : SSet.Edge v v') :
    ∃ H : (equivariantHom G P Y).toSSet ⊗ Δ[1] ⟶ (equivariantHom G P' Y).toSSet,
      SSet.ι₀ ≫ H = equivariantHom.precomp v ∧
        SSet.ι₁ ≫ H = equivariantHom.precomp v' := by
  have hend : ∀ (i : Fin 2) (w : (equivariantHom G P' P).toSSet _⦋0⦌),
      SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm w →
      ∀ (n : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj n),
        (∀ j, SSet.stdSimplex.asOrderHom s j = 1 - i) →
          (SSet.yonedaEquiv.symm e.edge).app n s =
            (equivariantHom G P' P).toSSet.map (n.unop.const ⦋0⦌ 0).op w := by
    intro i w hw n s hs
    have hs' : s = (SSet.stdSimplex.δ i).app n
        (SSet.stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0)) := by
      apply SSet.stdSimplex.ext
      intro j
      refine (hs j).trans ?_
      fin_cases i <;> rfl
    rw [hs']
    exact congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ (equivariantHom G P' P).toSSet =>
      φ.app n (SSet.stdSimplex.objEquiv.symm (n.unop.const ⦋0⦌ 0))) hw
  have h0 : SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm v :=
    (SSet.stdSimplex.δ_comp_yonedaEquiv_symm e.edge 1).trans (congrArg _ e.src_eq)
  have h1 : SSet.stdSimplex.δ 0 ≫ SSet.yonedaEquiv.symm e.edge = SSet.yonedaEquiv.symm v' :=
    (SSet.stdSimplex.δ_comp_yonedaEquiv_symm e.edge 0).trans (congrArg _ e.tgt_eq)
  refine ⟨(_ ◁ SSet.yonedaEquiv.symm e.edge) ≫ equivariantHom.compPair, ?_, ?_⟩
  · ext n y
    refine Eq.trans (congrArg (fun a => equivariantHom.compPair.app n (y, a))
      (hend 1 v h0 n _ fun j => ?_)) rfl
    rfl
  · ext n y
    refine Eq.trans (congrArg (fun a => equivariantHom.compPair.app n (y, a))
      (hend 0 v' h1 n _ fun j => ?_)) rfl
    rfl

end General

/-- An edge between two homotopy fixed points of `P` gives a homotopy between the restrictions
of equivariant maps along them. -/
theorem homotopyFixedPoints.exists_homotopy_precomp {v v' : (homotopyFixedPoints G P) _⦋0⦌}
    (e : SSet.Edge v v') :
    ∃ H : (equivariantHom G P Y).toSSet ⊗ Δ[1] ⟶ homotopyFixedPoints G Y,
      SSet.ι₀ ≫ H = homotopyFixedPoints.precomp v ∧
        SSet.ι₁ ≫ H = homotopyFixedPoints.precomp v' :=
  equivariantHom.exists_homotopy_precomp e

end HigherCat
