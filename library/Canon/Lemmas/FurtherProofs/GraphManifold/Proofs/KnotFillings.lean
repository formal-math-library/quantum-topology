/-
The hat ranks of the surgeries on a knot from the curves of its exterior.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.KnotLines
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.SolidCurves

/-!
# The curves of a tree and of the solid tori that fill it

In one basis of the boundary torus the curves of a tree meet the straight curve of every solid torus
that fills it as often as the hat homology of the closed space tells.

## Main results

* `FurtherProofs.GraphManifold.Code.exists_curves`
-/

open HeegaardFloer Module

noncomputable section

namespace FurtherProofs.GraphManifold

/-- **The curves of the fillings.**  In one basis the solid tori are straight lines. -/
theorem Code.exists_curves (c : Code) {D : Matrix (Fin 2) (Fin 2) ℤ} (hD : D.det = 1) :
    ∃ M : SignedCurves, ∀ {a b : ℤ} {B : Gluing}, D.mulVec (B.1.col 0) = ![b, a] →
      ∃ W : SignedCurves, W.IsRay ![-a, b] ∧ ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y],
        (⟨c, B, .solid⟩ : ClosedCode).Realises Y →
          (∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), IsHatHomology Y V ∧
            finrank (ZMod 2) V = M.intersection W) ∧ ∀ y : Y,
              Nat.card (Abelianization (FundamentalGroup Y y)) = (M.cross W).natAbs := by
  let g' : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![D 0 1, D 1 1; -D 0 0, -D 1 0], by
    rw [Matrix.det_fin_two_of, ← hD, Matrix.det_fin_two]
    ring⟩
  obtain ⟨W', hW'⟩ := c.exists_hasCurves g'
  refine ⟨W'.reflect, fun {a b B} hB => ?_⟩
  let g : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨B.symm.1 * g'.1 * !![0, 1; 1, 0], by
    rw [Matrix.det_mul, Matrix.det_mul, B.symm.2, g'.2]
    simp⟩
  obtain ⟨W, hW⟩ := Code.solid.exists_hasCurves g
  obtain ⟨d, hd, hr, hm, h⟩ := hW.exists_isStraight
  have h0 := congrFun hB 0
  have h1 := congrFun hB 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.col_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  have e0 : g.1 1 0 = a := by
    rw [← h1]
    simp [g, g', Gluing.symm, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have e1 : g.1 1 1 = b := by
    rw [← h0]
    simp [g, g', Gluing.symm, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine ⟨W, ⟨d, hd, hr, hm, ?_⟩, fun hY => hW.exists_isHatHomology hW' ?_ hY.symm⟩
  · rw [e0, e1] at h
    refine h.elim (fun h => ⟨1, Or.inl rfl, by simpa using h⟩) fun h => ⟨-1, Or.inr rfl, ?_⟩
    convert h using 1
    simp
  · rw [Matrix.mul_assoc _ !![0, 1; 1, 0]]
    simp [← Matrix.one_fin_two]

end FurtherProofs.GraphManifold

end
