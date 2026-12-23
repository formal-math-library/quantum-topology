/-
The chord-free quotient of the hat complex of a code glued to a capped mirrored code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.MorphismQuotient
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.ChainMap

/-!
# The quotient on the glued code

In the hat complex of the capped mirrored code of `N` glued to a nice code with the structure `X`
the generators whose crossing in the piece is an idempotent are the pairs of a generator of `N`
and one of `X` of the same idempotent.  They span a split quotient with the chord-free
differentials of the two structures, and its equivalence cycles are the morphisms from `N` to `X`
with chord-free equivalences.

## Main definitions

* `FloerTheory.BorderedUniqueness.unitPath`: the path of an idempotent.
* `FloerTheory.BorderedUniqueness.unitCapped`: a generator of `N` with that path.
* `FloerTheory.BorderedUniqueness.polygonMatrix`: the hat differential of a code as a matrix.
* `FloerTheory.BorderedUniqueness.quotientPair`: the numbering of the quotient.

## Main results

* `FloerTheory.BorderedUniqueness.isSplitQuotient_code`: the quotient.
* `FloerTheory.BorderedUniqueness.hasEquivalenceCycle_code_iff`: its equivalence cycles.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness

open BorderedFloer BorderedFloer.LoopExchange BorderedFloer.CodeGluing BorderedFloer.CurvePairing
  BorderedFloer.CurveClassification HeegaardFloer FloerTheory.DiagonalPiece Matrix
  FloerTheory.BorderedUniqueness.Mirror

/-- The path of an idempotent. -/
def unitPath (i : ZMod 2) : CurvePairing.Path :=
  if i = 0 then ⟨(0, 0), by decide⟩ else ⟨(1, 1), by decide⟩

/-- The path of an idempotent stays in it. -/
theorem start_unitPath : ∀ i, (unitPath i).start = i ∧ (unitPath i).stop = i := by decide

/-- The paths at the idempotents are the diagonal ones. -/
theorem exists_unitPath_iff : ∀ q : CurvePairing.Path,
    q = unitPath q.start ↔ q.1.1 = q.1.2 := by decide

/-- The hat differential of a code as a matrix: at `(z, z')` the count from `z` to `z'`. -/
def polygonMatrix {n G : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
    (circ : Fin n × Bool → Fin G) (P : Finset (Fin n × ZMod 4)) :
    Matrix {x : Finset (Fin n) // IsGenerator circ x} {x : Finset (Fin n) // IsGenerator circ x}
      (ZMod 2) :=
  Matrix.of fun z z' => (polygonCount edge P z.1 z'.1 : ZMod 2)

/-- The matrix is that of the differential. -/
theorem vecMul_polygonMatrix {n G : ℕ} (edge : Fin n × ZMod 4 → Fin n × ZMod 4)
    (circ : Fin n × Bool → Fin G) (P : Finset (Fin n × ZMod 4))
    (w : {x : Finset (Fin n) // IsGenerator circ x} → ZMod 2) :
    w ᵥ* polygonMatrix edge circ P = hatDifferential edge circ P w := by
  rw [hatDifferential, Matrix.mulVecLin_apply, ← Matrix.vecMul_transpose]
  rfl

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {N : TypeD (BorderedGenerators p₀ low₀ up₀)}

/-- A generator of `N` with the path of its idempotent. -/
def unitCapped (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) (x : BorderedGenerators p₀ low₀ up₀) :
    BorderedGenerators (oldPoint p₀) (low up₀) (DiagonalPiece.up (exchangeLow low₀)) :=
  cappedGenerators hi ⟨(x, unitPath (N.idem x)), (start_unitPath _).1.symm⟩

/-- It has the idempotent of the generator. -/
theorem generatorIdem_unitCapped (hi : ∀ x, N.idem x = generatorIdem low₀ x.1)
    (x : BorderedGenerators p₀ low₀ up₀) :
    generatorIdem (low up₀) (unitCapped hi x).1 = N.idem x :=
  (generatorIdem_cappedGenerators hi _).trans (start_unitPath _).2

variable {m₂ n g₂ G : ℕ} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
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
  {Y : Type*} (σ : Y → BorderedGenerators p₂ low₂ up₂) {s : BorderedGenerators p₀ low₀ up₀ → ZMod 2}
  {t : Y → ZMod 2} (hs : ∀ x, s x = N.idem x) (ht : ∀ y, t y = X.idem (σ y))

include hi hXi hs ht in
/-- The two parts of a pair of the quotient have one idempotent. -/
theorem generatorIdem_unitCapped_eq
    (p : {p : BorderedGenerators p₀ low₀ up₀ × Y // s p.1 = t p.2}) :
    generatorIdem (low up₀) (unitCapped hi p.1.1).1 = generatorIdem low₂ (σ p.1.2).1 :=
  (generatorIdem_unitCapped hi _).trans
    ((hs _).symm.trans (p.2.trans ((ht _).trans (hXi _))))

/-- **The numbering of the quotient**: the joined generators with an idempotent in the piece. -/
def quotientPair (p : {p : BorderedGenerators p₀ low₀ up₀ × Y // s p.1 = t p.2}) :
    {x : Finset (Fin n) // IsGenerator circ x} :=
  ⟨joinGenerator e (unitCapped hi p.1.1).1 (σ p.1.2).1,
    H.isGenerator_joinGenerator (unitCapped hi p.1.1).2 (σ p.1.2).2
      (generatorIdem_unitCapped_eq hi hXi σ hs ht p)⟩

include hs ht in
/-- The value of a chain there is the coefficient of its morphism at the idempotent. -/
theorem unitMatrix_hatEquivMorphisms (w : {x : Finset (Fin n) // IsGenerator circ x} → ZMod 2)
    (p : {p : BorderedGenerators p₀ low₀ up₀ × Y // s p.1 = t p.2}) :
    unitMatrix N.idem (hatEquivMorphisms H hi hXi w).1 p.1.1 (σ p.1.2) =
      w (quotientPair H hi hXi σ hs ht p) := by
  refine Eq.trans ?_ (coeff_hatEquivMorphisms H hi hXi w
    ⟨(p.1.1, unitPath (N.idem p.1.1)), (start_unitPath _).1.symm⟩ (σ p.1.2)
    ((start_unitPath _).2.trans ((hs _).symm.trans (p.2.trans (ht _)))))
  simp only [unitMatrix, unitPath]
  split_ifs <;> rfl

variable (h : IsLoopCode p₀ edge₀ low₀ P₀)
  (hup : ∀ d, ¬IsAlphaEnd p₀ d → up₀ (edge₀ d).1 = up₀ d.1)
  (hδ : N.δ = typeDMatrix p₀ edge₀ low₀ up₀ P₀) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
  (hX : X.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂)

include h hup hδ h₂ hX in
/-- The chains of the glued code are the morphisms, as complexes. -/
theorem hatEquivMorphisms_vecMul (w : {x : Finset (Fin n) // IsGenerator circ x} → ZMod 2) :
    hatEquivMorphisms H hi hXi (w ᵥ* polygonMatrix edge' circ P) =
      morphismDiff N X (hatEquivMorphisms H hi hXi w) := by
  rw [vecMul_polygonMatrix]
  exact hatEquivMorphisms_hatDifferential H hi hXi h hup hδ h₂ hX w

variable [Fintype Y] [DecidableEq Y] (hσ : Function.Injective σ)
  (hrange : ∀ y', (∃ x, N.idem x = X.idem y') → y' ∈ Set.range σ)

include h hup hδ h₂ hX hσ hrange in
/-- **The generators with an idempotent in the piece span a split quotient.** -/
theorem isSplitQuotient_code :
    IsSplitQuotient (quotientPair H hi hXi σ hs ht) (polygonMatrix edge' circ P)
      (unitMatrix N.idem N.δ) ((unitMatrix X.idem X.δ).submatrix σ σ) :=
  isSplitQuotient_of_morphisms hs ht (hatEquivMorphisms H hi hXi)
    (hatEquivMorphisms_vecMul H hi hXi h hup hδ h₂ hX) hσ hrange
    (unitMatrix_hatEquivMorphisms H hi hXi σ hs ht)

include h hup hδ h₂ hX in
/-- **Its equivalence cycles are morphisms with chord-free equivalences.** -/
theorem hasEquivalenceCycle_code_iff (dR : Matrix Y Y (ZMod 2)) :
    HasEquivalenceCycle (quotientPair H hi hXi σ hs ht) (polygonMatrix edge' circ P)
        (unitMatrix N.idem N.δ) dR ↔
      ∃ c : Matrix (BorderedGenerators p₀ low₀ up₀) (BorderedGenerators p₂ low₂ up₂) TorusAlgebra,
        N.IsCompatible X c ∧ N.δ * c = c * X.δ ∧
          IsMatrixEquivalence s (unitMatrix N.idem N.δ) t dR (unitMatrixOn σ c N.idem) :=
  hasEquivalenceCycle_iff_morphism hs ht (hatEquivMorphisms H hi hXi)
    (hatEquivMorphisms_vecMul H hi hXi h hup hδ h₂ hX)
    (unitMatrix_hatEquivMorphisms H hi hXi σ hs ht) dR

end FloerTheory.BorderedUniqueness

end
