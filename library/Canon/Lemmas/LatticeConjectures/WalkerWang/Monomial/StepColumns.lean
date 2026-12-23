import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Walk

/-!
# Monomial columns of the steps along a curve

A step of the string of `B_p^s` acts on the state of one vertex, the moving junction or both
junctions, so a monomial column of its small matrix gives one on the whole index.

## Main results

* `LatticeConjectures.isColumn_stepMatrix_turn`, `LatticeConjectures.isColumn_stepMatrix_pass`.
-/

-- the states and pairs of junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace LatticeConjectures

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [DecidableEq V]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (T : FusionTheory M)
  (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir}) (p : P) (s : M)
  (X : L.plaquetteVertices p → Σ a b c, T.V a b c)

/-- A turn is a scalar. -/
theorem isColumn_stepMatrix_turn (top : Bool) (Z : (L.plaquetteVertices p → Σ a b c, T.V a b c) ×
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) :
    IsColumn (L.stepMatrix T B b p s (Sum.inr (Sum.inl top))) Z Z
      (if top then star (T.topologicalSpin B s) else T.topologicalSpin B s) := fun Y => by
  simp [PlaquetteCurves.stepMatrix, Matrix.one_apply]

/-- A passage that is monomial on the two junctions is monomial on the whole index. -/
theorem isColumn_stepMatrix_pass {down above : Bool}
    {J J' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)} {k : ℂ}
    (hk : IsColumn (passMatrix T B s down above) J J' k) :
    IsColumn (L.stepMatrix T B b p s (Sum.inr (Sum.inr (down, above)))) (X, J) (X, J') k := by
  rintro ⟨Y, I⟩
  simp only [PlaquetteCurves.stepMatrix, Matrix.of_apply, hk _, Prod.mk.injEq]
  by_cases hY : Y = X <;> simp [hY]

end LatticeConjectures
