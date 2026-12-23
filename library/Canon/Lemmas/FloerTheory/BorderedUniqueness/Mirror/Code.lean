/-
The code of a nice bordered diagram read from the other side.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Homology
import Canon.Lemmas.BorderedFloer.LoopExchange.Code

/-!
# The mirrored code of a nice bordered diagram

With its loops exchanged, the code of a nice bordered diagram is again such a code, the circle
labels stay constant along the arcs, and its structure is the dual one.

## Main results

* `FloerTheory.BorderedUniqueness.Mirror.isLoopCode_exchange`: the mirrored code is nice.
* `FloerTheory.BorderedUniqueness.Mirror.up_exchangeEdge`: its circle labels.
* `FloerTheory.BorderedUniqueness.Mirror.exists_typeD_exchange`: its structure is the dual one.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness.Mirror

open BorderedFloer BorderedFloer.LoopExchange BorderedFloer.CodeGluing BorderedFloer.CurveTwist
  HeegaardFloer

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- Renaming an end keeps the kind of its curve. -/
theorem isAlphaEnd_exchangeEnd (d : Fin m × ZMod 4) :
    IsAlphaEnd p₀ (exchangeEnd p₀ d) ↔ IsAlphaEnd p₀ d := by
  by_cases h : d.1 = p₀
  · exact iff_of_true (Or.inl h) (Or.inl h)
  · have key : ∀ j : ZMod 4, (-j + 0 = 0 ∨ -j + 0 = 2) ↔ (j = 0 ∨ j = 2) := by decide
    simp only [IsAlphaEnd, h, false_or]
    show d.1 = p₀ ∨ (-d.2 + quarter p₀ d.1 = 0 ∨ -d.2 + quarter p₀ d.1 = 2) ↔ _
    rw [quarter, if_neg h, key, or_iff_right h]

/-- The α-curve of a renamed end: the two loops change places. -/
theorem alphaLabel_exchangeEnd (d : Fin m × ZMod 4) :
    alphaLabel p₀ (exchangeLow low) (exchangeEnd p₀ d) =
      Sum.map id Fin.rev (alphaLabel p₀ low d) := by
  unfold alphaLabel
  show (if d.1 = p₀ then _ else _) = _
  by_cases h : d.1 = p₀
  · rw [if_pos h, if_pos h]
    show Sum.inr (if -d.2 + quarter p₀ d.1 = 0 ∨ -d.2 + quarter p₀ d.1 = 2 then 0 else 1) = _
    rw [quarter, if_pos h, Sum.map_inr]
    have key : ∀ j : ZMod 4, (if -j + 1 = 0 ∨ -j + 1 = 2 then (0 : Fin 2) else 1) =
        Fin.rev (if j = 0 ∨ j = 2 then 0 else 1) := by decide
    rw [key]
  · rw [if_neg h, if_neg h]
    rfl

/-- A renamed end is where the renamed arc from the renamed end leads. -/
theorem exists_exchangeEnd (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (d : Fin m × ZMod 4) :
    ∃ c, d = exchangeEnd p₀ c ∧ exchangeEdge p₀ edge d = exchangeEnd p₀ (edge c) :=
  ⟨exchangeEnd p₀ d, (exchangeEnd_exchangeEnd p₀ d).symm, by
    conv_lhs => rw [← exchangeEnd_exchangeEnd p₀ d]
    exact exchangeEdge_exchangeEnd p₀ edge _⟩

/-- **The mirrored code of a nice code is nice.** -/
theorem isLoopCode_exchange (h : IsLoopCode p₀ edge low P) :
    IsLoopCode p₀ (exchangeEdge p₀ edge) (exchangeLow low) (P.image (exchangeCorner p₀)) where
  edge_edge := exchangeEdge_involutive h.edge_edge
  edge_ne d hd := by
    obtain ⟨c, rfl, e⟩ := exists_exchangeEnd p₀ edge d
    refine h.edge_ne c ?_
    have := congrArg (exchangeEnd p₀) (e.symm.trans hd)
    rwa [exchangeEnd_exchangeEnd, exchangeEnd_exchangeEnd] at this
  isAlphaEnd_edge d hd := by
    obtain ⟨c, rfl, e⟩ := exists_exchangeEnd p₀ edge d
    rw [e, isAlphaEnd_exchangeEnd]
    exact h.isAlphaEnd_edge c ((isAlphaEnd_exchangeEnd c).1 hd)
  alphaLabel_edge d hd := by
    obtain ⟨c, rfl, e⟩ := exists_exchangeEnd p₀ edge d
    rw [e, alphaLabel_exchangeEnd, alphaLabel_exchangeEnd,
      h.alphaLabel_edge c ((isAlphaEnd_exchangeEnd c).1 hd)]
  faceNext_mem d := by
    obtain ⟨c, rfl⟩ : ∃ c, exchangeCorner p₀ c = d :=
      ⟨_, exchangeCorner_exchangeCorner p₀ d⟩
    have hmem : faceNext (exchangeEdge p₀ edge) (exchangeCorner p₀ c) ∈
        faceOf (exchangeEdge p₀ edge) (exchangeCorner p₀ c) :=
      (mem_faceOf_iff (exchangeEdge_involutive h.edge_edge)).2 ⟨1, rfl⟩
    rw [faceOf_exchange h.edge_edge, Finset.mem_image] at hmem
    obtain ⟨c', hc', e⟩ := hmem
    obtain ⟨n, rfl⟩ := (mem_faceOf_iff h.edge_edge).1 hc'
    rw [← e, (exchangeCorner_injective p₀).mem_finset_image,
      (exchangeCorner_injective p₀).mem_finset_image]
    exact iterate_mem_iff h.faceNext_mem n c
  base_mem := by
    rw [mem_image_exchangeCorner, exchangeCorner_self, neg_zero]
    exact h.base_mem
  hasSmallFaces := hasSmallFaces_exchange h.edge_edge h.hasSmallFaces

/-- **The circle labels of the mirrored code are constant along its arcs.** -/
theorem up_exchangeEdge (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (d : Fin m × ZMod 4) (hd : ¬IsAlphaEnd p₀ d) :
    up (exchangeEdge p₀ edge d).1 = up d.1 := by
  obtain ⟨c, rfl, e⟩ := exists_exchangeEnd p₀ edge d
  rw [e]
  exact hup c fun hc => hd ((isAlphaEnd_exchangeEnd c).2 hc)

/-- The generators of the mirrored code are those of the code. -/
def exchangeGenerators (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1)) :
    BorderedGenerators p₀ (exchangeLow low) up ≃ BorderedGenerators p₀ low up :=
  Equiv.subtypeEquivRight fun _ => isBorderedGenerator_exchange

/-- **The structure of the mirrored code is the dual one**, on the same generators. -/
theorem exists_typeD_exchange (hedge : ∀ d, edge (edge d) = d)
    {N : TypeD (BorderedGenerators p₀ low up)} (hi : ∀ x, N.idem x = generatorIdem low x.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P) :
    ∃ N' : TypeD (BorderedGenerators p₀ (exchangeLow low) up),
      (∀ x, N'.idem x = generatorIdem (exchangeLow low) x.1) ∧
      N'.δ = typeDMatrix p₀ (exchangeEdge p₀ edge) (exchangeLow low) up
        (P.image (exchangeCorner p₀)) ∧
      (∀ x, N'.idem x = (dual N).idem (exchangeGenerators p₀ low up x)) ∧
      N'.δ = (dual N).δ.submatrix (exchangeGenerators p₀ low up) (exchangeGenerators p₀ low up) :=
  ⟨{  idem x := (dual N).idem (exchangeGenerators p₀ low up x)
      δ := (dual N).δ.submatrix (exchangeGenerators p₀ low up) (exchangeGenerators p₀ low up)
      idem_mul_δ_mul_idem x y := (dual N).idem_mul_δ_mul_idem _ _
      δ_mul_δ := by
        rw [Matrix.submatrix_mul_equiv, (dual N).δ_mul_δ]
        rfl },
    fun x => by
      show N.idem _ + 1 = _
      rw [hi, generatorIdem_exchange (isBorderedGenerator_exchange.1 x.2)]
      rfl,
    Matrix.ext fun x y => by
      rw [typeDMatrix_exchange hedge, ← hδ]
      rfl,
    fun _ => rfl, rfl⟩

end FloerTheory.BorderedUniqueness.Mirror
