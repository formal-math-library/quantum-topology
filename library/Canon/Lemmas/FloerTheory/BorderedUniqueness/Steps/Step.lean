/-
The passage of unit cycles along one step of the right piece.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Transfer

/-!
# One step of the right piece

A step from the right piece `H` to the right piece `H'` is made near the complex structure.  The
marks of `H'` are chosen among those that also serve `H`; for a right path of `H'` near the complex
structure there is one of `H` near it, for a split path of `H'` one of `H`, and at each regular
path near the first a regular path near the second, with a chain map between the hat complexes
that acts on the split quotients by a matrix that is an equivalence.  So unit cycles pass from `H`
to `H'`.

## Main definitions

* `FloerTheory.BorderedUniqueness.HasStepMap`: the chain map at two paths.
* `FloerTheory.BorderedUniqueness.IsStep`: the steps.

## Main results

* `FloerTheory.BorderedUniqueness.HasUnitCycleWith.of_isStep`: unit cycles pass along steps.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing FarFloer.Based Matrix
open FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Map

variable {A Y Y' X X' : Type*} [Fintype A] [DecidableEq A] [Fintype Y] [DecidableEq Y] [Fintype Y']
  [DecidableEq Y'] [Fintype X] [Fintype X'] {s : A → ZMod 2} {t : Y → ZMod 2} {t' : Y' → ZMod 2}

/-- A step map between complexes with split quotients: whatever the second differential `dR` of
the first, the second one has a split quotient and a chain map acts on the two by a matrix which is
an equivalence when both second differentials square to zero and it commutes with them. -/
def HasStepMap (e : {p : A × Y // s p.1 = t p.2} → X) (e' : {p : A × Y' // s p.1 = t' p.2} → X')
    (d : Matrix X X (ZMod 2)) (d' : Matrix X' X' (ZMod 2)) (dA : Matrix A A (ZMod 2)) : Prop :=
  d * d = 0 ∧ d' * d' = 0 ∧ ∀ dR, IsIdemCompatible t t dR → IsSplitQuotient e d dA dR →
    ∃ (dR' : Matrix Y' Y' (ZMod 2)) (F : Matrix X X' (ZMod 2)) (G : Matrix Y Y' (ZMod 2)),
      IsIdemCompatible t' t' dR' ∧ IsSplitQuotient e' d' dA dR' ∧ IsIdemCompatible t t' G ∧
      d * F = F * d' ∧ (∀ x, x ∉ Set.range e → ∀ q, F x (e' q) = 0) ∧
      (∀ p q, F (e p) (e' q) = if p.1.1 = q.1.1 then G p.1.2 q.1.2 else 0) ∧
      (dR * dR = 0 → dR' * dR' = 0 → dR * G = G * dR' → IsMatrixEquivalence t dR t' dR' G)

/-- A step map moves a cycle that gives an equivalence. -/
theorem HasStepMap.transfer {e : {p : A × Y // s p.1 = t p.2} → X}
    {e' : {p : A × Y' // s p.1 = t' p.2} → X'} {d : Matrix X X (ZMod 2)}
    {d' : Matrix X' X' (ZMod 2)} {dA : Matrix A A (ZMod 2)} {dR : Matrix Y Y (ZMod 2)}
    (h : HasStepMap e e' d d' dA) (hA : dA * dA = 0) (hA' : IsIdemCompatible s s dA)
    (hsur : ∀ y, ∃ a, s a = t y) (hsur' : ∀ y, ∃ a, s a = t' y) (hR : IsIdemCompatible t t dR)
    (hq : IsSplitQuotient e d dA dR) (hc : HasEquivalenceCycle e d dA dR) :
    ∃ dR', IsIdemCompatible t' t' dR' ∧ IsSplitQuotient e' d' dA dR' ∧
      HasEquivalenceCycle e' d' dA dR' := by
  obtain ⟨hd, hd', h⟩ := h
  obtain ⟨dR', F, G, hR', hq', hG, hF, hout, hblock, heq⟩ := h dR hR hq
  exact ⟨dR', hR', hq', hc.transfer hq hq' hR hR' hA hA' hd hd' hsur hsur' hG hF hout hblock heq⟩

end Map

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H H' : AnalyticBorderedDiagram W) {A : Type} [Fintype A] [DecidableEq A]
  (eL : A → L.Generator) (dA : Matrix A A (ZMod 2))

/-- **A step** from `H` with right paths in `G` to `H'`: marks of `H'` off a nowhere dense set give
marks of `H`, and right paths, split paths and regular paths of `H'` near the first give those of
`H` with a step map. -/
def IsStep (G : Set (EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
    (SymmetricProductSpace (gluedBased L H).Surface H.genus))) : Prop :=
  ∀ [Fintype (gluedBased L H).Generator] [Fintype (MatchedGenerator L H eL)]
    [DecidableEq (MatchedGenerator L H eL)] [Fintype (gluedBased L H').Generator]
    [Fintype (MatchedGenerator L H' eL)] [DecidableEq (MatchedGenerator L H' eL)]
    (e : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
      (gluedBased L H).Generator), (∀ p, IsGluedPair L H (e p) (eL p.1.1) p.1.2.1) →
    ∃ e' : {p : A × MatchedGenerator L H' eL // chosenIdem L eL p.1 = matchedIdem L H' p.2} →
        (gluedBased L H').Generator,
      (∀ p, IsGluedPair L H' (e' p) (eL p.1.1) p.1.2.1) ∧
      ∀ X : Set (GluedSurface L H'), IsClosed X → interior X = ∅ →
        ∃ X₀ : Set (GluedSurface L H), IsClosed X₀ ∧ interior X₀ = ∅ ∧
          ∀ Q₀ F₀ : Set (GluedSurface L H), Q₀.Finite → IsClosed F₀ → interior F₀ = ∅ →
            gluedBasepoint L H ∉ F₀ → Disjoint Q₀ (X₀ ∪ F₀) →
            Q₀ ⊆ offCurves (range ∘ (gluedBased L H).lower) (range ∘ (gluedBased L H).upper) →
          ∃ Q F : Set (GluedSurface L H'), Q.Finite ∧ IsClosed F ∧ interior F = ∅ ∧
            gluedBasepoint L H' ∉ F ∧ Disjoint Q (X ∪ F) ∧
            Q ⊆ offCurves (range ∘ (gluedBased L H').lower) (range ∘ (gluedBased L H').upper) ∧
            ∀ (M : Set (GluedSurface L H')) (D : (i : Fin 2) → AnalyticData (cappedBased L H' i)),
              Q ⊆ M → Disjoint M F → (∀ i, (D i).marked = M) →
              ∃ (M₀ : Set (GluedSurface L H))
                (D₀ : (i : Fin 2) → AnalyticData (cappedBased L H i)),
                Q₀ ⊆ M₀ ∧ Disjoint M₀ F₀ ∧ (∀ i, (D₀ i).marked = M₀) ∧
                ∀ N₀ ∈ 𝓝 (complexStructurePath
                    (SymmetricProductSpace (gluedBased L H).Surface H.genus)),
                ∃ N ∈ 𝓝 (complexStructurePath
                    (SymmetricProductSpace (gluedBased L H').Surface H'.genus)),
                  ∀ J₁ ∈ N, IsGoodRight L H' D J₁ →
                  ∃ J₁₀ ∈ G ∩ N₀, IsGoodRight L H D₀ J₁₀ ∧
                    ∀ V₀, IsOpen V₀ → switchSet L H M₀ ⊆ V₀ →
                    ∃ V, IsOpen V ∧ switchSet L H' M ⊆ V ∧
                      ∀ (U : Set (SymmetricProductSpace (gluedBased L H').Surface L.genus))
                        (P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H').d → ℂ)
                          (SymmetricProductSpace (gluedBased L H').Surface (gluedBased L H').d))
                        (E : AnalyticData (gluedBased L H')),
                        IsOpen U → switchSet L H' M ⊆ U → U ⊆ V → E.marked = M → E.IsPath P →
                        IsScaledSplit (S := (gluedBased L H').Surface) (leftCore L H')
                          (rightCore L H') J₁ U P →
                        ∃ (U₀ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus))
                          (P₀ : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
                            (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
                          (E₀ : AnalyticData (gluedBased L H)),
                          IsOpen U₀ ∧ switchSet L H M₀ ⊆ U₀ ∧ U₀ ⊆ V₀ ∧ E₀.marked = M₀ ∧
                          E₀.IsPath P₀ ∧
                          IsScaledSplit (S := (gluedBased L H).Surface) (leftCore L H)
                            (rightCore L H) J₁₀ U₀ P₀ ∧
                          ∀ O₀, IsOpen O₀ → P₀ ∈ O₀ →
                            ∃ O, IsOpen O ∧ P ∈ O ∧
                              ∀ J ∈ O, E.IsPath J → IsRegularBothWays (gluedBased L H') J →
                                ∃ J₀ ∈ O₀, E₀.IsPath J₀ ∧
                                  IsRegularBothWays (gluedBased L H) J₀ ∧
                                  HasStepMap e e' (hatMatrix (gluedBased L H) J₀)
                                    (hatMatrix (gluedBased L H') J) dA

variable {L H H' eL dA}

/-- **Unit cycles pass along a step.** -/
theorem HasUnitCycleWith.of_isStep {G : Set (EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus))}
    (hc : HasUnitCycleWith L H eL dA G) (hA : dA * dA = 0)
    (hA' : IsIdemCompatible (chosenIdem L eL) (chosenIdem L eL) dA)
    [Finite (gluedBased L H).Generator] [Finite (MatchedGenerator L H eL)]
    (hs : IsStep L H H' eL dA G) : HasUnitCycle L H' eL dA := by
  classical
  intro _ _ _
  let _ := Fintype.ofFinite (gluedBased L H).Generator
  let _ := Fintype.ofFinite (MatchedGenerator L H eL)
  obtain ⟨e, he, hc⟩ := hc
  obtain ⟨e', he', hs⟩ := hs e he
  refine ⟨e', he', fun X hX hXi => ?_⟩
  obtain ⟨X₀, hX₀, hX₀i, hs⟩ := hs X hX hXi
  obtain ⟨Q₀, F₀, hQ₀, hF₀, hF₀i, hw₀, hQF₀, hoff₀, hc⟩ := hc X₀ hX₀ hX₀i
  obtain ⟨Q, F, hQ, hF, hFi, hw, hQF, hoff, hs⟩ := hs Q₀ F₀ hQ₀ hF₀ hF₀i hw₀ hQF₀ hoff₀
  refine ⟨Q, F, hQ, hF, hFi, hw, hQF, hoff, fun M D hQM hMF hD => ?_⟩
  obtain ⟨M₀, D₀, hQM₀, hMF₀, hD₀, hs⟩ := hs M D hQM hMF hD
  obtain ⟨N₀, hN₀, hc⟩ := hc M₀ D₀ hQM₀ hMF₀ hD₀
  obtain ⟨N, hN, hs⟩ := hs N₀ hN₀
  refine ⟨N, hN, fun J₁ hJ₁ hgood => ?_⟩
  obtain ⟨J₁₀, hJ₁₀, hgood₀, hs⟩ := hs J₁ hJ₁.2 hgood
  obtain ⟨V₀, hV₀, hsw₀, hc⟩ := hc J₁₀ hJ₁₀ hgood₀
  obtain ⟨V, hV, hsw, hs⟩ := hs V₀ hV₀ hsw₀
  refine ⟨V, hV, hsw, fun U P E hU hUM hUV hE hEP hsplit => ?_⟩
  obtain ⟨U₀, P₀, E₀, hU₀, hUM₀, hUV₀, hE₀, hEP₀, hsplit₀, hs⟩ :=
    hs U P E hU hUM hUV hE hEP hsplit
  obtain ⟨O₀, hO₀, hPO₀, hc⟩ := hc U₀ P₀ E₀ hU₀ hUM₀ hUV₀ hE₀ hEP₀ hsplit₀
  obtain ⟨O, hO, hPO, hs⟩ := hs O₀ hO₀ hPO₀
  refine ⟨O, hO, hPO, fun J hJ hJp hJr => ?_⟩
  obtain ⟨J₀, hJ₀, hJ₀p, hJ₀r, hmap⟩ := hs J hJ hJp hJr
  obtain ⟨dR, hR, hq, hcyc⟩ := hc J₀ hJ₀ hJ₀p hJ₀r
  exact hmap.transfer hA hA' (fun y => y.2) (fun y => y.2) hR hq hcyc

end FloerTheory.BorderedUniqueness

end
