import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherFusion.Ribbon.CoherentEdge
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Coherent transformations on components

A homotopy coherent transformation is natural on sets of path components: at every arrow the two
ways round its square differ by the edge that it assigns to the arrow.

## Main results

* `FurtherTheory.mapπ₀_component_naturality`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

namespace FurtherTheory

variable {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}}

/-- On path components, the components of a coherent transformation commute with arrows. -/
theorem mapπ₀_component_naturality (φ : (coherentNat F G) _⦋0⦌) {a b : D} (f : a ⟶ b)
    (p : SSet.π₀ (F.obj a)) :
    SSet.mapπ₀ (G.map f) (SSet.mapπ₀ (coherentNat.component φ a) p) =
      SSet.mapπ₀ (coherentNat.component φ b) (SSet.mapπ₀ (F.map f) p) := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective p
  simp only [SSet.mapπ₀_mk]
  have hval : ∀ (d : D) (y : (F.obj d) _⦋0⦌),
      φ.1.pointAt d y = (coherentNat.component φ d).app (op ⦋0⦌) y := fun d y => by
    have : Subsingleton ((Δ[0] : SSet.{u}) _⦋0⦌) :=
      ⟨fun s t => SSet.stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))⟩
    refine congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌))
      (Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
    exact SSet.yonedaEquiv_const y
  rw [← hval, ← hval]
  have hv : ∀ i j : Fin 2, i ≠ j →
      (intervalVertex i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) = SSet.stdSimplex.δ j := fun i j h => by
    refine SSet.yonedaEquiv.injective ?_
    refine (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_)))
    funext k
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv (φ.1.edgeAt f x)) ?_ ?_)
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← hv 0 1 (by decide),
      φ.2.intervalVertex_zero_edgeAt f x, SSet.yonedaEquiv_const]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← hv 1 0 (by decide),
      φ.2.intervalVertex_one_edgeAt f x, SSet.yonedaEquiv_const]

end FurtherTheory
