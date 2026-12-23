/-
The hat homology of the mirrored code capped and glued.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Generators

/-!
# Morphisms as hat homology

The mirrored code of `N`, reflected and capped by the diagonal piece, glued to a nice code with
the structure `X`, has as its hat homology the homology of the morphisms from `N` to `X`.

## Main results

* `FloerTheory.BorderedUniqueness.Mirror.finrank_glueHomology_eq_morphisms`: the glued complex.
* `FloerTheory.BorderedUniqueness.Mirror.finrank_hatHomology_eq_morphisms`: the hat homology.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness.Mirror

open BorderedFloer BorderedFloer.LoopExchange BorderedFloer.CodeGluing BorderedFloer.CurveTwist
  BorderedFloer.CurvePairing HeegaardFloer FloerTheory.DiagonalPiece

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {N : TypeD (BorderedGenerators p₀ low₀ up₀)}

variable (h : IsLoopCode p₀ edge₀ low₀ P₀)
  (hup : ∀ d, ¬IsAlphaEnd p₀ d → up₀ (edge₀ d).1 = up₀ d.1)
  (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) (hδ : N.δ = typeDMatrix p₀ edge₀ low₀ up₀ P₀)

variable {K : Type*} [Fintype K] [DecidableEq K]

include h hup hi hδ in
/-- **The glued complex of the capped mirrored code is the complex of morphisms out of the
structure of the code.** -/
theorem finrank_glueHomology_eq_morphisms
    {M : TypeD (BorderedGenerators (oldPoint p₀) (low up₀) (DiagonalPiece.up (exchangeLow low₀)))}
    (hM : M.δ = typeDMatrix (oldPoint p₀) (edge p₀ (exchangeEdge p₀ edge₀)) (low up₀)
      (DiagonalPiece.up (exchangeLow low₀)) (marked p₀ (P₀.image (exchangeCorner p₀))))
    (hMi : ∀ x, M.idem x = generatorIdem (low up₀) x.1) (X : TypeD K) :
    Module.finrank (ZMod 2) (homology (glueDiff M X)) =
      Module.finrank (ZMod 2) (homology (morphismDiff N X)) := by
  rw [finrank_glueHomology_congr_renaming (A := (freeModule N).typeD) (cappedGenerators hi)
      (fun z => (hMi _).trans (generatorIdem_cappedGenerators hi z))
      (by rw [hM]; exact typeDMatrix_submatrix_cappedGenerators h hup hi hδ) X,
    finrank_glueHomology_freeModule]

include h hup hi hδ in
/-- **The hat homology of the capped mirrored code glued to a nice code is the homology of the
morphisms from the structure of the code to that of the other one.** -/
theorem finrank_hatHomology_eq_morphisms {m₂ n g₂ G : ℕ} {p₂ : Fin m₂}
    {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4} {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2}
    {up₂ : Fin m₂ → Fin (g₂ + 1)} {P₂ : Finset (Fin m₂ × ZMod 4)}
    {e : {p // p ≠ oldPoint p₀} ⊕ {q // q ≠ p₂} ≃ Fin n}
    {a : (Fin (g + 1) ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g + 1 + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
    {edge' : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
    {P : Finset (Fin n × ZMod 4)}
    (H : IsGluedCode (oldPoint p₀) (edge p₀ (exchangeEdge p₀ edge₀)) (low up₀)
      (DiagonalPiece.up (exchangeLow low₀)) (marked p₀ (P₀.image (exchangeCorner p₀))) p₂ edge₂
      low₂ up₂ P₂ e a b edge' circ P)
    (h₂ : IsLoopCode p₂ edge₂ low₂ P₂) {X : TypeD (BorderedGenerators p₂ low₂ up₂)}
    (hX : X.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂) (hXi : ∀ x, X.idem x = generatorIdem low₂ x.1)
    {Y : TypeD K} (hY : X.IsHomotopyEquivalent Y) :
    Module.finrank (ZMod 2) (hatHomology edge' circ P) =
      Module.finrank (ZMod 2) (CurvePairing.homology (morphismDiff N Y)) := by
  obtain ⟨N', hi', hδ', -⟩ := exists_typeD_exchange h.edge_edge hi hδ
  obtain ⟨M, hM, hMi⟩ := exists_typeD (isLoopCode_exchange h) (up_exchangeEdge hup) hi' hδ'
  rw [H.finrank_hatHomology_eq_glue (isLoopCode (isLoopCode_exchange h) (up_exchangeEdge hup)) h₂
      (DiagonalPiece.up_edge (isLoopCode_exchange h)) hM hX hMi hXi hY,
    finrank_glueHomology_eq_morphisms h hup hi hδ hM hMi Y]

end FloerTheory.BorderedUniqueness.Mirror
