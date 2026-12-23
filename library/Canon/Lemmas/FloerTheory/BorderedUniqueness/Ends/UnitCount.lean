/-
The counts without corners at the extra point between unit generators of a left code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Homology
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ChordFreeMatrix
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeQuotient

/-!
# The chord-free counts of a left code

Between unit generators the polygons of the capped mirrored code without corners at the extra
point are counted by the chord-free part of the structure of the code, in the opposite direction.

## Main results

* `FloerTheory.BorderedUniqueness.labelCount_unitCapped`: the count.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.TorusAlgebra BorderedFloer.LoopExchange BorderedFloer.CodeGluing BorderedFloer.CurvePairing
  BorderedFloer.CurveClassification BorderedFloer.CurveTwist HeegaardFloer FloerTheory.DiagonalPiece
  FloerTheory.BorderedUniqueness.Mirror

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {N : TypeD (BorderedGenerators p₀ low₀ up₀)} (h : IsLoopCode p₀ edge₀ low₀ P₀)
  (hup : ∀ d, ¬IsAlphaEnd p₀ d → up₀ (edge₀ d).1 = up₀ d.1)
  (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) (hδ : N.δ = typeDMatrix p₀ edge₀ low₀ up₀ P₀)

include h hup hδ in
/-- **The count without labels between unit generators** is the chord-free coefficient, from the
second to the first. -/
theorem labelCount_unitCapped (a a' : BorderedGenerators p₀ low₀ up₀) :
    labelCount (oldPoint p₀) (edge p₀ (exchangeEdge p₀ edge₀))
        (marked p₀ (P₀.image (exchangeCorner p₀))) ∅ (unitCapped hi a).1 (unitCapped hi a').1 =
      unitMatrix N.idem N.δ a' a := by
  have hloop := DiagonalPiece.isLoopCode (isLoopCode_exchange h) (up_exchangeEdge hup)
  set z : FreeGen N := ⟨(a, unitPath (N.idem a)), (start_unitPath _).1.symm⟩
  set z' : FreeGen N := ⟨(a', unitPath (N.idem a')), (start_unitPath _).1.symm⟩
  obtain ⟨hc, -⟩ := block_eq_labelCount hloop (unitCapped hi a) (unitCapped hi a')
  refine hc.symm.trans ?_
  have hsum : ∀ k, block (typeDMatrix (oldPoint p₀) (edge p₀ (exchangeEdge p₀ edge₀)) (low up₀)
      (DiagonalPiece.up (exchangeLow low₀)) (marked p₀ (P₀.image (exchangeCorner p₀)))) k k
        (unitCapped hi a) (unitCapped hi a') = block (freeModule N).typeDδ k k z z' := fun k => by
    rw [← typeDMatrix_submatrix_cappedGenerators h hup hi hδ]
    rfl
  rw [Matrix.add_apply, hsum, hsum]
  simp only [TorusModule.typeDδ, block_ofParts_00, block_ofParts_11, TorusModule.dAt,
    Matrix.of_apply]
  show (if z.1.2.stop = 0 then freeLeft N z z' else 0) +
    (if z.1.2.stop = 1 then freeLeft N z z' else 0) = _
  have bit : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have hsplit : (if z.1.2.stop = 0 then freeLeft N z z' else 0) +
      (if z.1.2.stop = 1 then freeLeft N z z' else 0) = freeLeft N z z' := by
    rcases bit z.1.2.stop with e | e <;> simp [e]
  rw [hsplit]
  show (unitPath (N.idem a')).coeff (N.δ a' a * (unitPath (N.idem a)).elem) = _
  have he := N.idem_mul_δ_mul_idem a' a
  rw [← he]
  simp only [unitMatrix]
  generalize N.idem a = j at he ⊢
  generalize N.idem a' = i at he ⊢
  rw [← he]
  generalize N.δ a' a = d
  rcases bit i with rfl | rfl <;> rcases bit j with rfl | rfl <;>
    simp [unitPath, Path.coeff, Path.elem, e₀, e₁, coe_mul_apply, Fin.sum_univ_four,
      coe_ι_apply, sideIdem, TorusAlgebra.ofCoeffs]

end FloerTheory.BorderedUniqueness
