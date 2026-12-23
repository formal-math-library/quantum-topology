/-
Shifts that keep twisted groups relate inner pairs.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Nodes.Proofs.OuterSmallMoves
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Pairs
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.BandModel
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Dual

/-!
# Shifts between inner pairs

Two inner pairs with one family in common are realised together, and a shift of the crossings of
the other family keeps the twisted groups for the degrees on the common one.  If the chosen
generators correspond under the shift, then the pairs are related.

## Main results

* `FurtherNotions.SuturedTransfer.KeepsTwistedGroups.of_dual`: interchanged diagrams.
* `FurtherNotions.SuturedTransfer.twistRelatedIn_of_shift`: the first families are the same.
* `FurtherNotions.SuturedTransfer.twistRelatedIn_of_shift_swap`: the second families are the same.
-/

open Set Function HeegaardFloer FloerAnalysis FarFloer.Sutured FarFloer.Sutured.Nodes
open FurtherTheory.SuturedGraded
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (BasedDiagram cappedDiagram)
open FarFloer.Based.Isotopy (withCircles)
open FarFloer.Signs (IsTranslateBy)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SuturedTransfer

section Dual

variable {P Q : BasedDiagram} {Λ : Type*} {R : Λ → SignRule P} {R' : Λ → SignRule Q}
  {S : Set P.Generator} {S' : Set Q.Generator}

/-- A total rule is total on the interchanged diagram. -/
theorem IsTotalOn.dual {R : SignRule P} (h : IsTotalOn R S) :
    IsTotalOn (D := P.dual) R (dualSet S) := fun _ hx φ F hF h0 =>
  h _ hx (Duality.classEquiv φ) F (fun q hq n =>
    (Duality.hasClassMultiplicity_classEquiv_iff φ n).trans (hF q (offCurves_swap ▸ hq) n)) h0

/-- **Interchanged diagrams** keep twisted groups if the diagrams do. -/
theorem KeepsTwistedGroups.of_dual (hP : P.IsAdmissible) (hQ : Q.IsAdmissible)
    (hS : IsClassClosed S) (hS' : IsClassClosed S') (htot : ∀ l, IsTotalOn (R l) S)
    (htot' : ∀ l, IsTotalOn (R' l) S') (htw : ∀ l o, ∃ o₁, IsTwist (R l) S o o₁)
    (htw' : ∀ l o, ∃ o₁, IsTwist (D := Q.dual) (R' l) (dualSet S') o o₁)
    (h : KeepsTwistedGroups (P := P.dual) (Q := Q.dual) R (dualSet S) R' (dualSet S')) :
    KeepsTwistedGroups R S R' S' := fun G hG =>
  (h G (HasTwistedGroups.of_dual (D := P.dual) (BasedDiagram.isAdmissible_dual hP) hS.swap
    (fun l => (htot l).dual) htw hG)).of_dual hQ hS' htot' htw'

end Dual

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {O : Set γ.Spinc} {a b c : Fin D.size → Circle → C.Closed}
  {T : C.Closed → C.Closed}
  (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
    A.HasClassAt P s → B.HasClassAt P s)

include hfield

/-- **A shift relates inner pairs with one first family.** -/
theorem twistRelatedIn_of_shift (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, b))
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (a, c))
    (hiff : (∃ E, IsRealisedBy (C := C) (hs := hs) (a, b) E) ↔
      ∃ E, IsRealisedBy (C := C) (hs := hs) (a, c) E)
    (hkeep : ShiftKeepsGroups (D := withCircles hp.lower hp.upper hp.crosses) (Character M) b c T)
    (hcompat : ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairIn O hp ↔ v ∈ pairIn O hq)) :
    TwistRelatedIn O (C := C) (hs := hs) (a, b) (a, c) := by
  refine ⟨hp, hq, hiff, fun E hE => ?_⟩
  obtain ⟨E', hE'⟩ := hiff.1 ⟨E, hE⟩
  have h := hkeep (isDiagramFamily_withCircles hp.upper) hp.crosses
    (isDiagramFamily_withCircles hq.upper) hq.crosses (pairIn O hp) (pairIn O hq)
    (isClassClosed_pairIn hfield hp) (isClassClosed_pairIn hfield hq) hcompat
  exact ⟨keepsTwistedGroups_pairRule_of_lowerRule hp hq rfl hE hE' fun n G => (h n G).1,
    keepsTwistedGroups_pairRule_of_lowerRule hq hp rfl hE' hE fun n G => (h n G).2⟩

/-- **A shift relates inner pairs with one second family.** -/
theorem twistRelatedIn_of_shift_swap (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (b, a))
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ (c, a))
    (hiff : (∃ E, IsRealisedBy (C := C) (hs := hs) (b, a) E) ↔
      ∃ E, IsRealisedBy (C := C) (hs := hs) (c, a) E)
    (hkeep : ShiftKeepsGroups (D := withCircles hp.upper hp.lower hp.swap.crosses) (Character M)
      b c T)
    (hcompat : ∀ x v, IsTranslateBy a T x.1 v.1 → (x ∈ pairIn O hp ↔ v ∈ pairIn O hq)) :
    TwistRelatedIn O (C := C) (hs := hs) (b, a) (c, a) := by
  refine ⟨hp, hq, hiff, fun E hE => ?_⟩
  obtain ⟨E', hE'⟩ := hiff.1 ⟨E, hE⟩
  have hcl := isClassClosed_pairIn (O := O) hfield hp
  have hcl' := isClassClosed_pairIn (O := O) hfield hq
  have h := hkeep (isDiagramFamily_withCircles hp.swap.upper) hp.swap.crosses
    (isDiagramFamily_withCircles hq.swap.upper) hq.swap.crosses _ _ hcl.swap hcl'.swap
    fun x v hxv => hcompat _ _ hxv
  exact ⟨KeepsTwistedGroups.of_dual hp.admissible hq.admissible hcl hcl'
      (fun χ => isTotalOn_pairRule hp hE χ _) (fun χ => isTotalOn_pairRule hq hE' χ _)
      (exists_isTwist_pairRule hp hE · _) (exists_isTwist_pairRule_swap hq hE' · _)
      (keepsTwistedGroups_pairRule_of_swap hp hq rfl hE hE' fun n G => (h n G).1),
    KeepsTwistedGroups.of_dual hq.admissible hp.admissible hcl' hcl
      (fun χ => isTotalOn_pairRule hq hE' χ _) (fun χ => isTotalOn_pairRule hp hE χ _)
      (exists_isTwist_pairRule hq hE' · _) (exists_isTwist_pairRule_swap hp hE · _)
      (keepsTwistedGroups_pairRule_of_swap hq hp rfl hE' hE fun n G => (h n G).2)⟩

end FurtherNotions.SuturedTransfer

end
