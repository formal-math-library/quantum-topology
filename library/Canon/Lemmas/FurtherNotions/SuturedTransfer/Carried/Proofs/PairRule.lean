/-
The signs that characters give to the domains of inner pairs.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Pairs
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Selection

/-!
# Inner pairs with the same twisted groups

A character gives signs to the domains of an inner pair on a capping through the diagrams that
realise the pair.  Two inner pairs are related when they are realised together and then have the
same twisted groups on the chosen generators.

## Main definitions

* `FurtherNotions.SuturedTransfer.pairRule`: the signs.
* `FurtherNotions.SuturedTransfer.TwistRelatedIn`: the relation of inner pairs.

## Main results

* `FurtherNotions.SuturedTransfer.TwistRelatedIn.symm`,
  `FurtherNotions.SuturedTransfer.TwistRelatedIn.trans`.
-/

open Set Function HeegaardFloer FloerAnalysis FarFloer.Sutured FarFloer.Sutured.Nodes
open FurtherTheory.SuturedGraded
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (cappedDiagram)
open FarFloer.Based.Isotopy (withCircles)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {O : Set γ.Spinc} {p q r : CirclePair (cappedDiagram C hs)}

/-- The signs that a character gives to the domains of an inner pair: those of the realising
diagrams, read on the capping. -/
def pairRule (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p) (χ : Character M) :
    SignRule (withCircles hp.lower hp.upper hp.crosses) := fun F ε =>
  ∃ (E : BalancedDiagram γ) (P : E.Surface → ℤ), IsRealisedBy p E ∧ charRule E χ P ε ∧
    ∀ q ∈ offCurves (range ∘ p.1) (range ∘ p.2),
      F q = C.extend (extend E.inclusion P 0 ∘ D.inclusion) q

/-- Both pairs are inner; one is realised if and only if the other is, and then they have the same
twisted groups on their chosen generators. -/
def TwistRelatedIn (O : Set γ.Spinc) (p q : CirclePair (cappedDiagram C hs)) : Prop :=
  ∃ (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q),
    ((∃ E, IsRealisedBy p E) ↔ ∃ E, IsRealisedBy q E) ∧
      ∀ E, IsRealisedBy p E →
        KeepsTwistedGroups (pairRule hp) (pairIn O hp) (pairRule hq) (pairIn O hq) ∧
          KeepsTwistedGroups (pairRule hq) (pairIn O hq) (pairRule hp) (pairIn O hp)

/-- The relation is symmetric. -/
theorem TwistRelatedIn.symm (h : TwistRelatedIn O p q) : TwistRelatedIn O q p := by
  obtain ⟨hp, hq, hiff, hrel⟩ := h
  refine ⟨hq, hp, hiff.symm, fun E hE => ?_⟩
  obtain ⟨E', hE'⟩ := hiff.2 ⟨E, hE⟩
  exact (hrel E' hE').symm

/-- The relation is transitive. -/
theorem TwistRelatedIn.trans (h : TwistRelatedIn O p q) (h' : TwistRelatedIn O q r) :
    TwistRelatedIn O p r := by
  obtain ⟨hp, hq, hiff, hrel⟩ := h
  obtain ⟨_, hr, hiff', hrel'⟩ := h'
  refine ⟨hp, hr, hiff.trans hiff', fun E hE => ?_⟩
  obtain ⟨h₁, h₂⟩ := hrel E hE
  obtain ⟨E', hE'⟩ := hiff.1 ⟨E, hE⟩
  obtain ⟨h₁', h₂'⟩ := hrel' E' hE'
  exact ⟨h₁.trans h₁', h₂'.trans h₂⟩

end FurtherNotions.SuturedTransfer

end
