/-
The morphism of an equivalence cycle at a nice diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeQuotient

/-!
# The end of the core

At a nice diagram the hat matrix of the glued diagram is the polygon matrix of the glued code.
The split quotient pins the chord-free differential of the right piece, so an equivalence cycle
there is a morphism from `N` to `X` whose chord-free part is an equivalence onto the generators of
`X` in the idempotents of `N`.

## Main results

* `FloerTheory.BorderedUniqueness.IsSplitQuotient.right_eq`: the second differential is determined.
* `FloerTheory.BorderedUniqueness.exists_morphism_of_hasEquivalenceCycle`: the morphism.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.LoopExchange BorderedFloer.CodeGluing BorderedFloer.CurvePairing
  BorderedFloer.CurveClassification HeegaardFloer FloerTheory.DiagonalPiece Matrix
  FloerTheory.BorderedUniqueness.Mirror

variable {A Y Z Z' : Type*} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype Z]
  [Fintype Z'] {s : A → ZMod 2} {t : Y → ZMod 2}

omit [Fintype A] [Fintype Y] [Fintype Z] in
/-- **A split quotient determines the differential of the second factor** on the generators
paired with some generator of the first. -/
theorem IsSplitQuotient.right_eq {e : {p : A × Y // s p.1 = t p.2} → Z} {d : Matrix Z Z (ZMod 2)}
    {dA : Matrix A A (ZMod 2)} {dR dR' : Matrix Y Y (ZMod 2)} (h : IsSplitQuotient e d dA dR)
    (h' : IsSplitQuotient e d dA dR') (hR : IsIdemCompatible t t dR)
    (hR' : IsIdemCompatible t t dR') (ht : ∀ y, ∃ a, s a = t y) : dR = dR' := by
  ext y y'
  by_cases hyy : t y = t y'
  · obtain ⟨a, ha⟩ := ht y
    have e₁ := h.2.2 ⟨(a, y), ha⟩ ⟨(a, y'), ha.trans hyy⟩
    rw [h'.2.2 ⟨(a, y), ha⟩ ⟨(a, y'), ha.trans hyy⟩, if_pos rfl, if_pos rfl] at e₁
    exact (add_left_cancel e₁).symm
  · rw [hR y y' hyy, hR' y y' hyy]

/-- An equivalence cycle of a renamed complex is one of the complex. -/
theorem hasEquivalenceCycle_rename (Φ : Z ≃ Z')
    {e : {p : A × Y // s p.1 = t p.2} → Z} {e' : {p : A × Y // s p.1 = t p.2} → Z'}
    (he : ∀ p, e' p = Φ (e p)) {d : Matrix Z Z (ZMod 2)} {d' : Matrix Z' Z' (ZMod 2)}
    (hd : ∀ z z', d' (Φ z) (Φ z') = d z z') {dA : Matrix A A (ZMod 2)} {dR : Matrix Y Y (ZMod 2)}
    (h : HasEquivalenceCycle e' d' dA dR) : HasEquivalenceCycle e d dA dR := by
  obtain ⟨w, hw, hM⟩ := h
  refine ⟨w ∘ Φ, funext fun z => ?_, ?_⟩
  · have hz := congrFun hw (Φ z)
    rw [Pi.zero_apply, Matrix.vecMul, dotProduct, ← Φ.sum_comp] at hz
    simpa [Matrix.vecMul, dotProduct, hd] using hz
  · convert hM using 1
    ext a y
    simp only [quotientMatrix]
    split_ifs with hay
    · exact congrArg w (he _).symm
    · rfl

omit [Fintype A] [Fintype Y] [Fintype Z] [Fintype Z'] in
/-- A split quotient of a renamed complex is one of the complex. -/
theorem isSplitQuotient_rename (Φ : Z ≃ Z') {e : {p : A × Y // s p.1 = t p.2} → Z}
    {e' : {p : A × Y // s p.1 = t p.2} → Z'} (he : ∀ p, e' p = Φ (e p))
    {d : Matrix Z Z (ZMod 2)} {d' : Matrix Z' Z' (ZMod 2)}
    (hd : ∀ z z', d' (Φ z) (Φ z') = d z z') {dA : Matrix A A (ZMod 2)} {dR : Matrix Y Y (ZMod 2)}
    (h : IsSplitQuotient e' d' dA dR) : IsSplitQuotient e d dA dR := by
  refine ⟨fun p q hpq => h.1 (by rw [he, he, hpq]), fun z hz q => ?_, fun p q => ?_⟩
  · rw [← hd, ← he]
    exact h.2.1 _ (fun ⟨p, hp⟩ => hz ⟨p, Φ.injective (by rw [← he, hp])⟩) q
  · rw [← hd, ← he, ← he]
    exact h.2.2 p q

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {N : TypeD (BorderedGenerators p₀ low₀ up₀)}
  {m₂ n g₂ G : ℕ} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)}
  {ι : {p // p ≠ oldPoint p₀} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin (g + 1) ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g + 1 + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge' : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)}
  (H : IsGluedCode (oldPoint p₀) (edge p₀ (exchangeEdge p₀ edge₀)) (low up₀)
    (DiagonalPiece.up (exchangeLow low₀)) (marked p₀ (P₀.image (exchangeCorner p₀))) p₂ edge₂
    low₂ up₂ P₂ ι a b edge' circ P)
  (h : IsLoopCode p₀ edge₀ low₀ P₀) (hup : ∀ d, ¬IsAlphaEnd p₀ d → up₀ (edge₀ d).1 = up₀ d.1)
  (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) (hδ : N.δ = typeDMatrix p₀ edge₀ low₀ up₀ P₀)
  (h₂ : IsLoopCode p₂ edge₂ low₂ P₂) {X : TypeD (BorderedGenerators p₂ low₂ up₂)}
  (hXi : ∀ x, X.idem x = generatorIdem low₂ x.1) (hX : X.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂)
  {σ : Y → BorderedGenerators p₂ low₂ up₂} {s₀ : BorderedGenerators p₀ low₀ up₀ → ZMod 2}
  (hs : ∀ x, s₀ x = N.idem x) (ht : ∀ y, t y = X.idem (σ y)) (hσ : Function.Injective σ)
  (hrange : ∀ y', (∃ x, N.idem x = X.idem y') → y' ∈ Set.range σ)
  (hσ' : ∀ y, ∃ x, N.idem x = X.idem (σ y))

include h hup hδ h₂ hX hσ hrange hσ' in
/-- **The end.**  An equivalence cycle on a split quotient of a complex with the matrix of the
glued code is a morphism from `N` to `X` with a chord-free equivalence. -/
theorem exists_morphism_of_hasEquivalenceCycle
    (Φ : {x : Finset (Fin n) // IsGenerator circ x} ≃ Z) {d : Matrix Z Z (ZMod 2)}
    (hd : ∀ z z', d (Φ z) (Φ z') = polygonMatrix edge' circ P z z')
    {e : {p : BorderedGenerators p₀ low₀ up₀ × Y // s₀ p.1 = t p.2} → Z}
    (he : ∀ p, e p = Φ (quotientPair H hi hXi σ hs ht p)) {dR : Matrix Y Y (ZMod 2)}
    (hR : IsIdemCompatible t t dR) (hq : IsSplitQuotient e d (unitMatrix N.idem N.δ) dR)
    (hc : HasEquivalenceCycle e d (unitMatrix N.idem N.δ) dR) :
    ∃ c : Matrix (BorderedGenerators p₀ low₀ up₀) (BorderedGenerators p₂ low₂ up₂) TorusAlgebra,
      N.IsCompatible X c ∧ N.δ * c = c * X.δ ∧
        IsMatrixEquivalence N.idem (unitMatrix N.idem N.δ) (X.idem ∘ σ)
          ((unitMatrix X.idem X.δ).submatrix σ σ) (unitMatrixOn σ c N.idem) := by
  obtain ⟨c, hcc, hcyc, hM⟩ := (hasEquivalenceCycle_code_iff H hi hXi σ hs ht h hup hδ h₂ hX _).1
    (hasEquivalenceCycle_rename Φ he hd hc)
  refine ⟨c, hcc, hcyc, ?_⟩
  have hdR : dR = (unitMatrix X.idem X.δ).submatrix σ σ :=
    (isSplitQuotient_rename Φ he hd hq).right_eq
      (isSplitQuotient_code H hi hXi σ hs ht h hup hδ h₂ hX hσ hrange) hR
      (fun y y' hne => isIdemCompatible_unitMatrix isCompatible_δ (σ y) (σ y') fun e' =>
        hne ((ht y).trans (e'.trans (ht y').symm)))
      fun y => (hσ' y).imp fun x hx => (hs x).trans (hx.trans (ht y).symm)
  rw [← hdR]
  convert hM using 1
  · exact funext fun x => (hs x).symm
  · exact funext fun y => (ht y).symm

end FloerTheory.BorderedUniqueness

end
