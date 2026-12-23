/-
The split quotient and the identity cycle of a nice diagram near the complex structure.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeQuotient
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.GluedGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.IdentityCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.RegularCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Transport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle

/-!
# The start of the chain of unit cycles

The left piece has the capped mirrored code of a structure `N` and the right piece a nice code
with a copy of `N`.  At every regular path of any data the pairs of a chord-free generator and a
generator of the right piece span a split quotient of the hat complex of the glued diagram, and
the identity of `N` is there a cycle that is a homotopy equivalence.  So no marks, bounds or
thresholds are needed: the right piece has unit cycles over all right paths.

## Main results

* `FloerTheory.BorderedUniqueness.exists_splitQuotient_of_code`: the quotient with its cycle.
* `FloerTheory.BorderedUniqueness.hasUnitCycle_of_code`: unit cycles over all right paths.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis FloerAnalysis.CodeCells BorderedFloer
  BorderedFloer.Gluing BorderedFloer.CodeGluing BorderedFloer.LoopExchange
  BorderedFloer.CurveClassification FloerTheory.DiagonalPiece FloerTheory.BorderedUniqueness.Mirror
  FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The generators of a code that occupy the second loop are those that miss the first. -/
theorem exists_low_one_iff {m g : ℕ} {p₀ : Fin m} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} (x : BorderedGenerators p₀ low up) :
    (∃ p ∈ x.1, low p = Sum.inr 1) ↔ ¬∃ p ∈ x.1, low p = Sum.inr 0 := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 x.2.2.2.2
  have key : ∀ p ∈ x.1, ∀ s, low p = Sum.inr s → p = r := fun p hp s hs =>
    Finset.mem_singleton.1 (hr ▸ Finset.mem_filter.2 ⟨hp, s, hs⟩)
  constructor
  · rintro ⟨p, hp, hp1⟩ ⟨q, hq, hq0⟩
    rw [key p hp 1 hp1] at hp1
    rw [key q hq 0 hq0, hp1] at hq0
    exact absurd (Sum.inr.inj hq0) (by decide)
  · intro h0
    obtain ⟨hrx, s, hs⟩ := Finset.mem_filter.1 (hr ▸ Finset.mem_singleton_self r :
      r ∈ x.1.filter fun p => ∃ s, low p = Sum.inr s)
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · exact absurd ⟨r, hrx, hs⟩ h0
    · exact ⟨r, hrx, hs⟩

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {hd : 0 < L.genus + H.genus}
  -- the code of `N` and its capped mirror on the left piece
  {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {N : TypeD (BorderedGenerators p₀ low₀ up₀)} (hi : ∀ x, N.idem x = generatorIdem low₀ x.1)
  (h₀ : IsLoopCode p₀ edge₀ low₀ P₀)
  (hup : ∀ d, ¬IsAlphaEnd p₀ d → up₀ (edge₀ d).1 = up₀ d.1)
  (hδ : N.δ = typeDMatrix p₀ edge₀ low₀ up₀ P₀)
  {a₁ : Fin (g + 1) → Circle → L.Surface} {b₁ : Fin (g + 1 + 1) → Circle → L.Surface}
  {l₁ : Fin 2 → Circle → L.Surface} {pt₁ : Fin (m + 8) → L.Surface}
  {c₁ : Fin (m + 8) → OpenPartialHomeomorph (univ : Set L.Surface) ℂ} {w₁ : L.Surface}
  (hL : IsBorderedCodeAt univ a₁ b₁ l₁ (oldPoint p₀)
    (DiagonalPiece.edge p₀ (exchangeEdge p₀ edge₀)) (DiagonalPiece.low up₀)
    (DiagonalPiece.up (exchangeLow low₀)) (marked p₀ (P₀.image (exchangeCorner p₀))) pt₁ c₁ w₁)
  {α₁ : Fin (g + 1) ≃ Fin L.alphaCount} {β₁ : Fin (g + 1 + 1) ≃ Fin (1 + L.alphaCount)}
  (ha₁ : ∀ i, range (a₁ i) = range (L.alpha (α₁ i)))
  (hb₁ : ∀ j, range (b₁ j) = range (L.beta (β₁ j)))
  (hl₁ : ∀ s, range (l₁ s) = range (L.arc s.rev))
  {eL : BorderedGenerators p₀ low₀ up₀ → L.Generator}
  (heL : ∀ x, (eL x).1 = pt₁ '' (unitCapped hi x).1)
  -- the code of the right piece, with a copy of `N`
  {m₂ g₂ : ℕ} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2}
  {up₂ : Fin m₂ → Fin (g₂ + 1)} {X : TypeD (BorderedGenerators p₂ low₂ up₂)}
  (hXi : ∀ x, X.idem x = generatorIdem low₂ x.1) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
  (hX : X.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂)
  {a₂ : Fin g₂ → Circle → H.Surface} {b₂ : Fin (g₂ + 1) → Circle → H.Surface}
  {l₂ : Fin 2 → Circle → H.Surface} {pt₂ : Fin m₂ → H.Surface}
  {c₂ : Fin m₂ → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w₂ : H.Surface}
  (hH : IsBorderedCodeAt univ a₂ b₂ l₂ p₂ edge₂ low₂ up₂ P₂ pt₂ c₂ w₂)
  {α₂ : Fin g₂ ≃ Fin H.alphaCount} {β₂ : Fin (g₂ + 1) ≃ Fin (1 + H.alphaCount)}
  (ha₂ : ∀ i, range (a₂ i) = range (H.alpha (α₂ i)))
  (hb₂ : ∀ j, range (b₂ j) = range (H.beta (β₂ j)))
  (hl₂ : ∀ s, range (l₂ s) = range (H.arc s))
  (φ : BorderedGenerators p₀ low₀ up₀ ≃ BorderedGenerators p₂ low₂ up₂)
  (hφi : ∀ x, X.idem (φ x) = N.idem x) (hφδ : ∀ x y, X.δ (φ x) (φ y) = N.δ x y)
  -- the code of the glued diagram
  {n : ℕ} {eg : {p // p ≠ oldPoint p₀} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin (g + 1) ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin (gluedDiagram L H hd).d}
  {b : Fin (g + 1 + 1) ⊕ Fin (g₂ + 1) ≃ Fin (gluedDiagram L H hd).d}
  {edge' : Fin n × ZMod 4 → Fin n × ZMod 4}
  {circ : Fin n × Bool → Fin (gluedDiagram L H hd).d} {P : Finset (Fin n × ZMod 4)}
  (G : IsGluedCode (oldPoint p₀) (DiagonalPiece.edge p₀ (exchangeEdge p₀ edge₀))
    (DiagonalPiece.low up₀) (DiagonalPiece.up (exchangeLow low₀))
    (marked p₀ (P₀.image (exchangeCorner p₀))) p₂ edge₂ low₂ up₂ P₂ eg a b edge' circ P)
  {σ : Fin n × ZMod 4 ≃ (FloerAnalysis.Cells.cellPair (gluedDiagram L H hd)).Dart}
  (hread : IsReading (FloerAnalysis.Cells.cellPair (gluedDiagram L H hd)) (gluedBasepoint L H)
    edge' circ P σ)
  (hleft : ∀ p j, (σ (eg (Sum.inl p), j)).1.1 = left L H (pt₁ p.1))
  (hright : ∀ q j, (σ (eg (Sum.inr q), j)).1.1 = right L H (pt₂ q.1))
  (hbs : HasBigonSquareFaces edge' P) (hadm : IsAdmissibleCode edge' P)

include hi h₀ hup hδ hL ha₁ hb₁ hl₁ heL hXi h₂ hX hH ha₂ hb₂ hl₂ hφi hφδ G hread hleft hright hbs
  hadm in
/-- **The quotient with its identity cycle.**  At all regular paths of data the pairs span a
split quotient with an equivalence cycle. -/
theorem exists_splitQuotient_of_code [Fintype (gluedBased L H).Generator]
    [Fintype (MatchedGenerator L H eL)] [DecidableEq (MatchedGenerator L H eL)] :
    ∃ (e : {p : BorderedGenerators p₀ low₀ up₀ × MatchedGenerator L H eL //
          chosenIdem L eL p.1 = matchedIdem L H p.2} → (gluedBased L H).Generator)
      (dR : Matrix (MatchedGenerator L H eL) (MatchedGenerator L H eL) (ZMod 2)),
      (∀ p, IsGluedPair L H (e p) (eL p.1.1) p.1.2.1) ∧
        IsIdemCompatible (matchedIdem L H) (matchedIdem L H) dR ∧
        ∀ (data : FarFloer.Based.AnalyticData (gluedBased L H))
          (K : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
            (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)),
          data.IsPath K → IsRegularBothWays (gluedBased L H) K →
            IsSplitQuotient e (hatMatrix (gluedBased L H) K) (unitMatrix N.idem N.δ) dR ∧
              HasEquivalenceCycle e (hatMatrix (gluedBased L H) K) (unitMatrix N.idem N.δ) dR := by
  obtain ⟨φ₁, hφ₁, hocc₁⟩ := exists_generatorEquiv (π := Fin.revPerm) hL ha₁ hb₁ hl₁
  obtain ⟨φ₂, hφ₂, hocc₂⟩ := exists_generatorEquiv (π := Equiv.refl _) hH ha₂ hb₂ hl₂
  have hflip : Function.Injective fun i : ZMod 2 => i + 1 := add_left_injective 1
  have hidem₁ : ∀ x, chosenIdem L eL x = N.idem x + 1 := fun x => by
    rw [chosenIdem, show eL x = φ₁ (unitCapped hi x) from
      Subtype.ext ((heL x).trans (hφ₁ _).symm), ← generatorIdem_unitCapped hi x, leftIdem,
      show (0 : Fin 2) = Fin.revPerm (1 : Fin 2) from rfl]
    simp only [hocc₁, exists_low_one_iff, generatorIdem]
    split_ifs <;> rfl
  have hidem₂ : ∀ y, rightIdem H (φ₂ y) = X.idem y + 1 := fun y => by
    rw [hXi, rightIdem, show (1 : Fin 2) = Equiv.refl (Fin 2) 1 from rfl]
    simp only [hocc₂, exists_low_one_iff, generatorIdem]
    split_ifs <;> rfl
  -- every generator of the right piece is matched
  have hmatched : ∀ y, ∃ x, leftIdem L (eL x) = rightIdem H y := fun y => ⟨φ.symm (φ₂.symm y), by
    rw [← chosenIdem, hidem₁, ← hφi, φ.apply_symm_apply, ← hidem₂, φ₂.apply_symm_apply]⟩
  let τ : MatchedGenerator L H eL ≃ BorderedGenerators p₂ low₂ up₂ :=
    (Equiv.subtypeUnivEquiv hmatched).trans φ₂.symm
  have hs : ∀ x, chosenIdem L eL x = N.idem x + 1 := hidem₁
  have ht : ∀ y : MatchedGenerator L H eL, matchedIdem L H y = X.idem (τ y) + 1 := fun y => by
    rw [← hidem₂]
    exact congrArg (rightIdem H) (φ₂.apply_symm_apply y.1).symm
  obtain ⟨eGen, hgen⟩ := exists_generators hread
  set t : MatchedGenerator L H eL → ZMod 2 := fun y => X.idem (τ y)
  have hpair := fun p : {p : BorderedGenerators p₀ low₀ up₀ × MatchedGenerator L H eL //
      chosenIdem L eL p.1 = matchedIdem L H p.2} =>
    (pair_iff hflip hs ht p.1.1 p.1.2).1 p.2
  refine ⟨fun p => eGen (quotientPair G hi hXi τ (fun _ => rfl) (fun _ => rfl) ⟨p.1, hpair p⟩),
    (unitMatrix X.idem X.δ).submatrix τ τ, fun p => ?_, ?_, fun data K hKp hKr => ?_⟩
  · exact isGluedPair_of_joinGenerator hleft hright hgen (unitCapped hi p.1.1).2.1 (τ p.1.2).2.1
      rfl (heL _) ((congrArg Subtype.val (φ₂.apply_symm_apply p.1.2.1)).symm.trans (hφ₂ _))
  · intro y y' hne
    exact isIdemCompatible_unitMatrix isCompatible_δ _ _ fun e => hne (by rw [ht, ht, e])
  · have hK := hatMatrix_eq_polygonCount_of_isRegularBothWays data hread hbs hadm hgen hKp hKr
    refine ⟨?_, ?_⟩
    · exact IsSplitQuotient.transport hflip hs ht eGen
        (fun p p' e => by
          have : (⟨p'.1, hpair p'⟩ : {p : BorderedGenerators p₀ low₀ up₀ ×
              MatchedGenerator L H eL // N.idem p.1 = t p.2}) = p := Subtype.ext e.symm
          rw [this]) hK
        (isSplitQuotient_code G hi hXi τ (fun _ => rfl) (fun _ => rfl) h₀ hup hδ h₂ hX τ.injective
          fun y _ => τ.surjective y)
    · refine HasEquivalenceCycle.transport hflip hs ht eGen
        (fun p p' e => by
          have : (⟨p'.1, hpair p'⟩ : {p : BorderedGenerators p₀ low₀ up₀ ×
              MatchedGenerator L H eL // N.idem p.1 = t p.2}) = p := Subtype.ext e.symm
          rw [this]) hK ?_
      exact (hasEquivalenceCycle_code_iff G hi hXi τ (fun _ => rfl) (fun _ => rfl) h₀ hup hδ h₂ hX
        _).2 (exists_cycle_of_equiv φ hφi hφδ τ)

include hi h₀ hup hδ hL ha₁ hb₁ hl₁ heL hXi h₂ hX hH ha₂ hb₂ hl₂ hφi hφδ G hread hleft hright hbs
  hadm in
/-- **A nice diagram with a copy of `N` has a unit cycle.**  The quotient is the same at every
regular path, so no marks or bounds are needed. -/
theorem hasUnitCycle_of_code :
    HasUnitCycle L H eL (unitMatrix N.idem N.δ) := by
  intro _ _ _
  obtain ⟨e, dR, he, hdR, hgood⟩ := exists_splitQuotient_of_code hi h₀ hup hδ hL ha₁ hb₁ hl₁ heL
    hXi h₂ hX hH ha₂ hb₂ hl₂ φ hφi hφδ G hread hleft hright hbs hadm
  exact ⟨e, he, fun X _ _ => ⟨∅, ∅, finite_empty, isClosed_empty, interior_empty, notMem_empty _,
    empty_disjoint _, empty_subset _, fun M D₁ _ _ _ => ⟨univ, Filter.univ_mem, fun J₁ _ _ =>
      ⟨univ, isOpen_univ, subset_univ _, fun U P data _ _ _ _ _ _ =>
        ⟨univ, isOpen_univ, mem_univ _, fun J _ hJp hJr => ⟨dR, hdR, hgood data J hJp hJr⟩⟩⟩⟩⟩⟩

end FloerTheory.BorderedUniqueness

end
