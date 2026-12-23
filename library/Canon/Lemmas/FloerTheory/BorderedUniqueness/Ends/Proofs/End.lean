/-
A unit cycle over the complex structure at a nice diagram gives a chord-free equivalence.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeIdempotents
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CycleMorphism
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.End
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.GluedGenerators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.NiceCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.Paths
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Transport
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Shielded
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.GoodPathExists

/-!
# The end of the chain of unit cycles at the complex structure

At a nice right piece a unit cycle is read at the complex structure: its marks with one more
point in every region carry data of both capped pieces and of the glued diagram, the complex
structure is a split path over itself, and near it some path is regular both ways and has the
counts of the code.  So there is a morphism from `N` to `X` with a chord-free equivalence.

## Main results

* `FloerTheory.BorderedUniqueness.HasUnitCycleWith.exists_frequently`: the quotients near the
  complex structure.
* `FloerTheory.BorderedUniqueness.hasChordFreeEquivalence_of_hasUnitCycleWith`: the end.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.CodeCells BorderedFloer
  BorderedFloer.Gluing BorderedFloer.CodeGluing BorderedFloer.LoopExchange
  BorderedFloer.CurveClassification FloerTheory.DiagonalPiece FloerTheory.BorderedUniqueness.Mirror
  FarFloer.Based FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

variable {A : Type} [Fintype A] [DecidableEq A] {eL : A → L.Generator} {dA : Matrix A A (ZMod 2)}
  {G : Set (EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface H.genus))}

/-- **The quotients near the complex structure.**  A unit cycle over right paths that contain the
complex structure, regular for both capped pieces, has split quotients with equivalence cycles at
paths of some data as close as we like to the complex structure. -/
theorem HasUnitCycleWith.exists_frequently (hcyc : HasUnitCycleWith L H eL dA G)
    (hG : complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus) ∈ G)
    (hfree : ∀ i, IsFreeRegular (cappedBased L H i)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)))
    [Fintype (gluedBased L H).Generator] [Fintype (MatchedGenerator L H eL)]
    [DecidableEq (MatchedGenerator L H eL)] :
    ∃ e : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
        (gluedBased L H).Generator,
      (∀ p, IsGluedPair L H (e p) (eL p.1.1) p.1.2.1) ∧
      ∃ data : FarFloer.Based.AnalyticData (gluedBased L H),
        ∃ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
            (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)) in
          𝓝[{K | data.IsPath K}] complexStructurePath (d := (gluedBased L H).d)
            (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d),
          ∃ dR : Matrix (MatchedGenerator L H eL) (MatchedGenerator L H eL) (ZMod 2),
            IsIdemCompatible (matchedIdem L H) (matchedIdem L H) dR ∧
            IsSplitQuotient e (hatMatrix (gluedBased L H) K) dA dR ∧
            HasEquivalenceCycle e (hatMatrix (gluedBased L H) K) dA dR := by
  obtain ⟨e, he, hX⟩ := hcyc
  obtain ⟨Q, F, hQ, -, hFint, hwF, hQF, hQoff, hM⟩ := hX ∅ isClosed_empty interior_empty
  obtain ⟨M, hMfin, hQM, hw, hMF, hMoff, hmeet⟩ := Cap.exists_marks L H hQ hQoff hFint
    (hQF.mono_right subset_union_right) hwF
  obtain ⟨data, hdata⟩ := exists_data_marked (gluedBased L H) hMfin hMoff (fun _ => hw) hmeet
  obtain ⟨D₁, hD₁⟩ := Cap.exists_commonData L H hMfin hMoff hw hmeet
  obtain ⟨N, hN, hN'⟩ := hM M D₁ hQM hMF fun i => (hD₁ i).1
  obtain ⟨U, hU, hUsub, hsplit⟩ := hN' _ ⟨hG, mem_of_mem_nhds hN⟩
    ⟨fun _ _ _ _ _ => rfl, fun i =>
      ⟨(D₁ i).toNearlySymmetricData.isPath_complexStructurePath, hfree i⟩⟩
  have hpiece := isSplitPiece_cappedBased L H 0
  obtain ⟨O₁, O₂, hO₁, hO₂, hCO, hKO, hd⟩ := SeparatedNhds.of_isCompact_isCompact
    hpiece.isCompact_left hpiece.isCompact (hpiece.disjoint.symm.mono_right hpiece.subset_source)
  obtain ⟨O, hO, hjO, hgood⟩ := hsplit U _ data hU hUsub Subset.rfl hdata
    data.toNearlySymmetricData.isPath_complexStructurePath
    (isScaledSplit_complexStructurePath hO₁ hO₂ hd hCO hKO hU fun x hx => hUsub
      (hx.elim (fun ⟨r, hr, hrx⟩ => Or.inr fun hn => hr (by
        rw [← hrx, SymmetricProductSpace.points_mk, Multiset.coe_nodup, List.nodup_ofFn] at hn
        exact hn))
        fun ⟨a, ha, ham⟩ => Or.inl ⟨a, ha, ham.imp (fun h => h.elim) id⟩))
  refine ⟨e, he, data, ?_⟩
  rw [frequently_iff]
  intro V hV
  obtain ⟨O', hO', hjO', hsub⟩ := mem_nhdsWithin.1 hV
  obtain ⟨J, hJ, hJp, hreg⟩ := data.toNearlySymmetricData.exists_generic_near_complexStructure
    (holdsForGenericPath_isRegularBothWays data) ((hO.inter hO').mem_nhds ⟨hjO, hjO'⟩)
  exact ⟨J, hsub ⟨hJ.2, hJp⟩, hgood J hJ.1 hJp hreg⟩

variable {hd : 0 < L.genus + H.genus}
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
  -- the code of the right piece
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
  -- the code of the glued diagram
  {n : ℕ} {eg : {p // p ≠ oldPoint p₀} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin (g + 1) ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin (gluedDiagram L H hd).d}
  {b : Fin (g + 1 + 1) ⊕ Fin (g₂ + 1) ≃ Fin (gluedDiagram L H hd).d}
  {edge' : Fin n × ZMod 4 → Fin n × ZMod 4}
  {circ : Fin n × Bool → Fin (gluedDiagram L H hd).d} {P : Finset (Fin n × ZMod 4)}
  (hcode : IsGluedCode (oldPoint p₀) (DiagonalPiece.edge p₀ (exchangeEdge p₀ edge₀))
    (DiagonalPiece.low up₀) (DiagonalPiece.up (exchangeLow low₀))
    (marked p₀ (P₀.image (exchangeCorner p₀))) p₂ edge₂ low₂ up₂ P₂ eg a b edge' circ P)
  {σ : Fin n × ZMod 4 ≃ (FloerAnalysis.Cells.cellPair (gluedDiagram L H hd)).Dart}
  (hread : IsReading (FloerAnalysis.Cells.cellPair (gluedDiagram L H hd)) (gluedBasepoint L H)
    edge' circ P σ)
  (hleft : ∀ p j, (σ (eg (Sum.inl p), j)).1.1 = left L H (pt₁ p.1))
  (hright : ∀ q j, (σ (eg (Sum.inr q), j)).1.1 = right L H (pt₂ q.1))
  (hbs : HasBigonSquareFaces edge' P) (hadm : IsAdmissibleCode edge' P)

include hi h₀ hup hδ hL ha₁ hb₁ hl₁ heL hXi h₂ hX hH ha₂ hb₂ hl₂ hcode hread hleft hright hbs
  hadm in
/-- **The end.**  A unit cycle over right paths that contain the complex structure, regular for
both capped pieces, gives a morphism from `N` to `X` with a chord-free equivalence. -/
theorem hasChordFreeEquivalence_of_hasUnitCycleWith
    {G' : Set (EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus))}
    (hcyc : HasUnitCycleWith L H eL (unitMatrix N.idem N.δ) G')
    (hG : complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus) ∈ G')
    (hfree : ∀ i, IsFreeRegular (cappedBased L H i)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))) :
    HasChordFreeEquivalence N X := by
  classical
  obtain ⟨φ₁, hφ₁, hocc₁⟩ := exists_generatorEquiv (π := Fin.revPerm) hL ha₁ hb₁ hl₁
  obtain ⟨φ₂, hφ₂, hocc₂⟩ := exists_generatorEquiv (π := Equiv.refl _) hH ha₂ hb₂ hl₂
  obtain ⟨eGen, hgen⟩ := exists_generators hread
  have := (gluedBased L H).finite_generator
  have : Finite H.Generator := Finite.of_equiv _ φ₂
  have : Finite (MatchedGenerator L H eL) := Finite.of_injective _ Subtype.val_injective
  have := Fintype.ofFinite (gluedBased L H).Generator
  have := Fintype.ofFinite (MatchedGenerator L H eL)
  obtain ⟨e, he, data, hfreq⟩ := hcyc.exists_frequently hG hfree
  have hflip : Function.Injective fun i : ZMod 2 => i + 1 := add_left_injective 1
  have hs : ∀ x, chosenIdem L eL x = N.idem x + 1 := fun x => by
    rw [chosenIdem, show eL x = φ₁ (unitCapped hi x) from
      Subtype.ext ((heL x).trans (hφ₁ _).symm), ← generatorIdem_unitCapped hi x]
    exact leftIdem_eq_add_one (hocc₁ _ 0)
  have hidem₂ : ∀ y, rightIdem H (φ₂ y) = X.idem y + 1 := fun y => by
    rw [hXi]
    exact rightIdem_eq_add_one (hocc₂ _ 0)
  set τ : MatchedGenerator L H eL → BorderedGenerators p₂ low₂ up₂ := fun y => φ₂.symm y.1
  have ht : ∀ y, matchedIdem L H y = X.idem (τ y) + 1 := fun y => by
    rw [← hidem₂]
    exact congrArg (rightIdem H) (φ₂.apply_symm_apply y.1).symm
  have hrange : ∀ y', (∃ x, N.idem x = X.idem y') → y' ∈ range τ := fun y' ⟨x, hx⟩ =>
    ⟨⟨φ₂ y', x, (hs x).trans (by rw [hidem₂, hx])⟩, φ₂.symm_apply_apply y'⟩
  have hτ' : ∀ y, ∃ x, N.idem x = X.idem (τ y) := fun y => by
    obtain ⟨x, hx⟩ := y.2
    exact ⟨x, hflip ((hs x).symm.trans (hx.trans (ht y)))⟩
  have hτ : Function.Injective τ := fun y y' h => Subtype.ext (φ₂.symm.injective h)
  have hs' : ∀ x, N.idem x = chosenIdem L eL x + 1 := fun x => by
    rw [hs, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have ht' : ∀ y, X.idem (τ y) = matchedIdem L H y + 1 := fun y => by
    rw [ht, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  set e' : {p : BorderedGenerators p₀ low₀ up₀ × MatchedGenerator L H eL //
      N.idem p.1 = X.idem (τ p.2)} → (gluedBased L H).Generator := fun p =>
    eGen (quotientPair hcode hi hXi τ (fun _ => rfl) (fun _ => rfl) p)
  have hee' : ∀ p p', p.1 = p'.1 → e' p' = Equiv.refl _ (e p) := fun p p' h => by
    refine IsGluedPair.eq ?_ (he p)
    rw [h]
    exact isGluedPair_of_joinGenerator hleft hright hgen (unitCapped hi p'.1.1).2.1
      (τ p'.1.2).2.1 rfl (heL _)
      ((congrArg Subtype.val (φ₂.apply_symm_apply p'.1.2.1)).symm.trans (hφ₂ _))
  obtain ⟨K, ⟨dR, hR, hq, hc⟩, hK⟩ := (hfreq.and_eventually
    (eventually_hatMatrix_eq_polygonCount data hread hbs hadm hgen)).exists
  obtain ⟨c, hcc, hcδ, hM⟩ := exists_morphism_of_hasEquivalenceCycle hcode h₀ hup hi hδ h₂ hXi hX
    (fun _ => rfl) (fun _ => rfl) hτ hrange hτ' eGen hK (fun _ => rfl)
    (fun y y' hne => hR y y' fun e => hne (by rw [ht', ht', e]))
    (IsSplitQuotient.transport hflip hs' ht' (Equiv.refl _) hee' (fun _ _ => rfl) hq)
    (HasEquivalenceCycle.transport hflip hs' ht' (Equiv.refl _) hee' (fun _ _ => rfl) hc)
  exact ⟨_, inferInstance, inferInstance, τ, c, hτ, hrange, hτ', hcc, hcδ, hM⟩

end FloerTheory.BorderedUniqueness

end
