/-
The hat complex of the capped mirrored code glued to a nice code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.GlueComplex

/-!
# The hat complex as the complex of morphisms

The hat complex of the capped mirrored code of `N` glued to a nice code with the structure `X` is
the complex of morphisms from `N` to `X`: at a generator of `N`, a path from its idempotent and a
generator of `X` a morphism has the value of the function at their join.

## Main definitions

* `FloerTheory.BorderedUniqueness.Mirror.hatEquivMorphisms`: the equivalence.

## Main results

* `FloerTheory.BorderedUniqueness.Mirror.coeff_hatEquivMorphisms`: its values.
* `FloerTheory.BorderedUniqueness.Mirror.hatEquivMorphisms_hatDifferential`: the differentials.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness.Mirror

open BorderedFloer BorderedFloer.LoopExchange BorderedFloer.CodeGluing BorderedFloer.CurveTwist
  BorderedFloer.CurvePairing HeegaardFloer FloerTheory.DiagonalPiece

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {N : TypeD (BorderedGenerators p₀ low₀ up₀)}
  {m₂ n g₂ G : ℕ} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)}
  {e : {p // p ≠ oldPoint p₀} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin (g + 1) ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g + 1 + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge' : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)}
  (H : IsGluedCode (oldPoint p₀) (edge p₀ (exchangeEdge p₀ edge₀)) (low up₀)
    (DiagonalPiece.up (exchangeLow low₀)) (marked p₀ (P₀.image (exchangeCorner p₀))) p₂ edge₂
    low₂ up₂ P₂ e a b edge' circ P)
  (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) {X : TypeD (BorderedGenerators p₂ low₂ up₂)}
  (hXi : ∀ x, X.idem x = generatorIdem low₂ x.1)

/-- Pairs with a capped generator as pairs with a generator and a path. -/
def cappedPairs :
    idemPairs (fun x : BorderedGenerators (oldPoint p₀) (low up₀)
        (DiagonalPiece.up (exchangeLow low₀)) => generatorIdem (low up₀) x.1)
      (fun y : BorderedGenerators p₂ low₂ up₂ => generatorIdem low₂ y.1) ≃ₗ[ZMod 2]
    idemPairs (freeModule N).idem X.idem where
  toFun f := ⟨f.1.submatrix (cappedGenerators hi) id, fun z y hne => f.2 _ y fun h =>
    hne ((generatorIdem_cappedGenerators hi z).symm.trans (h.trans (hXi y).symm))⟩
  invFun f := ⟨f.1.submatrix (cappedGenerators hi).symm id, fun x y hne => f.2 _ y fun h =>
    hne <| by
      have hz := generatorIdem_cappedGenerators hi ((cappedGenerators (p₀ := p₀) hi).symm x)
      rw [Equiv.apply_symm_apply] at hz
      exact hz.trans (h.trans (hXi y))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| Matrix.ext fun x y => by simp
  right_inv f := Subtype.ext <| Matrix.ext fun z y => by simp

/-- **The functions on the glued generators as morphisms.** -/
def hatEquivMorphisms :
    ({x : Finset (Fin n) // IsGenerator circ x} → ZMod 2) ≃ₗ[ZMod 2] morphisms N X :=
  H.pairsEquiv.trans ((cappedPairs hi hXi).trans (morphismValues X).symm)

/-- **The values of a morphism are the values at the joined generators.** -/
theorem coeff_hatEquivMorphisms (w : {x : Finset (Fin n) // IsGenerator circ x} → ZMod 2)
    (z : FreeGen N) (η : BorderedGenerators p₂ low₂ up₂) (hz : z.1.2.stop = X.idem η) :
    z.1.2.coeff ((hatEquivMorphisms H hi hXi w).1 z.1.1 η) =
      w ⟨joinGenerator e (cappedGenerators hi z).1 η.1,
        H.isGenerator_joinGenerator (cappedGenerators hi z).2 η.2
          ((generatorIdem_cappedGenerators hi z).trans (hz.trans (hXi η)))⟩ := by
  show (morphismValues X ((morphismValues X).symm (cappedPairs hi hXi (H.pairsEquiv w)))).1 z η = _
  rw [LinearEquiv.apply_symm_apply]
  exact dif_pos ((generatorIdem_cappedGenerators hi z).trans (hz.trans (hXi η)))

variable (h : IsLoopCode p₀ edge₀ low₀ P₀)
  (hup : ∀ d, ¬IsAlphaEnd p₀ d → up₀ (edge₀ d).1 = up₀ d.1)
  (hδ : N.δ = typeDMatrix p₀ edge₀ low₀ up₀ P₀) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
  (hX : X.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂)

include h hup hδ h₂ hX in
/-- **The hat differential is the differential of morphisms.** -/
theorem hatEquivMorphisms_hatDifferential
    (w : {x : Finset (Fin n) // IsGenerator circ x} → ZMod 2) :
    hatEquivMorphisms H hi hXi (hatDifferential edge' circ P w) =
      morphismDiff N X (hatEquivMorphisms H hi hXi w) := by
  obtain ⟨N', hi', hδ', -⟩ := exists_typeD_exchange h.edge_edge hi hδ
  obtain ⟨M, hM, hMi⟩ := exists_typeD (isLoopCode_exchange h) (up_exchangeEdge hup) hi' hδ'
  have h₁ := isLoopCode (isLoopCode_exchange h) (up_exchangeEdge hup)
  have hnice : CurvePairing.IsNice M :=
    isNice_of_isLoopCode h₁ (up_edge (isLoopCode_exchange h)) hM
  have hw := pairsEquiv_hatDifferential H h₁ h₂ hM hX hnice (by rw [hX]; exact block_02_eq_zero h₂)
    (by rw [hX]; exact block_13_eq_zero h₂) hMi hXi w
  refine (morphismValues X).injective ?_
  rw [morphismValues_morphismDiff]
  simp only [hatEquivMorphisms, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  refine Subtype.ext ?_
  show (H.pairsEquiv (hatDifferential edge' circ P w)).1.submatrix (cappedGenerators hi) id =
    glueTotal (freeModule N).typeD X ((H.pairsEquiv w).1.submatrix (cappedGenerators hi) id)
  rw [hw]
  exact glueTotal_submatrix (A := (freeModule N).typeD) (cappedGenerators hi)
    (by rw [hM]; exact typeDMatrix_submatrix_cappedGenerators h hup hi hδ) X _

end FloerTheory.BorderedUniqueness.Mirror
