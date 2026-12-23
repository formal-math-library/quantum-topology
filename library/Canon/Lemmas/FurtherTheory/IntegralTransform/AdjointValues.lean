import Canon.LanglandsStatement.TwistedCohomology
import Canon.Lemmas.FurtherTheory.InfinityCat.OverObjectsSlice
import Canon.Lemmas.InfinityCat.LinearTransform.RightAdjointValue

/-!
# Values of a right adjoint, in families

An integral transform is given by edges, each of which is the value of a right adjoint of `hC` at
its end.  For one edge this says that its start, with the edge as counit, is terminal among the
objects whose image maps to the end.  A family of such edges is a functor with a transformation
that makes it a right adjoint of `hC` along the functor of the ends.

## Main results

* `isRightAdjointValue_iff`: the value of a right adjoint as a terminal object with its counit.
* `isRightAdjointOn_of_values`: families of values are right adjoint functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat

namespace FurtherTheory.IntegralTransform

variable {C E X : SSet.{u}} {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {hC : C ⟶ E}
  {h : hC ≫ qE = qC}

/-- A value of a right adjoint with its edge is a terminal object over the end of the edge, with
its counit. -/
theorem isRightAdjointValue_iff (c : C _⦋0⦌) (e : E _⦋1⦌) :
    IsRightAdjointValue hC h c e ↔ ∃ (y : (deltaUnderlying 1 qE : SSet.{u}) _⦋0⦌)
      (v : (overObjects (fibreMap hC h (NDelta.corolla 1)) y) _⦋0⦌), SSet.IsHomTerminal _ v ∧
        ((overObjects.base _ y).app _ v).1 = c ∧
        SSet.yonedaEquiv (counitEdge v ≫ (deltaUnderlying 1 qE).ι) = e := by
  refine exists_congr fun y => ?_
  simp only [← Category.assoc]
  exact exists_overObjects_iff (SSet.yonedaEquiv_symm_zero y).symm
    (fun (a : (fibre qC (NDelta.corolla 1) : SSet.{u}) _⦋0⦌)
      (b : Δ[1] ⟶ (deltaUnderlying 1 qE : SSet.{u})) =>
        a.1 = c ∧ SSet.yonedaEquiv (b ≫ (deltaUnderlying 1 qE).ι) = e)

/-- The family of an object over `d` is its counit edge. -/
theorem snd_counitEdge {C D : SSet.{u}} {F : C ⟶ D} {d : D _⦋0⦌} (v : (overObjects F d) _⦋0⦌) :
    snd _ _ ≫ counitEdge v = overObjects.homotopy (SSet.yonedaEquiv.symm v) := by
  rw [counitEdge, ← Category.assoc]
  refine (congrArg (· ≫ overObjects.homotopy (SSet.yonedaEquiv.symm v)) ?_).trans
    (Category.id_comp _)
  exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- **Values of a right adjoint in families.**  A transformation with values of a right adjoint of
`hC` as components makes its start a right adjoint of `hC` on its end. -/
theorem isRightAdjointOn_of_values (H : X ⊗ Δ[1] ⟶ (deltaUnderlying 1 qE : SSet.{u}))
    {G : X ⟶ (fibre qC (NDelta.corolla 1) : SSet.{u})} (h₀ : ι₀ ≫ H = G ≫ fibreMap hC h _)
    (hv : ∀ x, IsRightAdjointValue hC h (G.app _ x).1
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H ≫ (deltaUnderlying 1 qE).ι))) :
    LanglandsStatement.IsRightAdjointOn (fibreMap hC h (NDelta.corolla 1)) (ι₁ ≫ H) G := by
  refine ⟨H, h₀, rfl, fun x => ?_⟩
  obtain ⟨y, v, hv', hc, he⟩ := (isRightAdjointValue_iff _ _).1 (hv x)
  have he' : counitEdge v = lift (SSet.const x) (𝟙 Δ[1]) ≫ H := by
    rw [← cancel_mono (deltaUnderlying 1 qE).ι, Category.assoc]
    exact SSet.yonedaEquiv.injective he
  obtain rfl : y = (ι₁ ≫ H).app _ x := by
    have e : (SSet.const y : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{u})) =
        SSet.const x ≫ ι₁ ≫ H := by
      refine (overObjects.ι₁_homotopy (F := fibreMap hC h (NDelta.corolla 1))
        (SSet.yonedaEquiv.symm v)).symm.trans ?_
      rw [← snd_counitEdge, he', ← Category.assoc, ι₁_snd, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp only [Category.assoc, lift_fst, lift_snd, ι₁_fst, ι₁_snd, comp_const,
          Category.comp_id]
    rw [SSet.const_comp] at e
    have := congrArg (fun φ : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{u}) =>
      φ.app _ (stdSimplex.obj₀Equiv.symm 0)) e
    rwa [InfinityCat.const_app_vertex, InfinityCat.const_app_vertex] at this
  refine ⟨v, hv', Subtype.ext hc, ?_⟩
  rw [← snd_counitEdge, he', ← Category.assoc]
  refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp
  · simp

end FurtherTheory.IntegralTransform
