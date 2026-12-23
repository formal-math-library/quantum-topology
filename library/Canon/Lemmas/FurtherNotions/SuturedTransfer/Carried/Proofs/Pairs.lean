/-
Twisted groups of inner pairs from the degrees on their circles.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.PairCappings
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.PairDegrees

/-!
# Twisted groups of inner pairs

Twisted groups for the signs of characters pass from one inner pair to another with the same first
family as soon as those for one number for each of its circles do, and likewise for the second
family.

## Main results

* `FurtherNotions.SuturedTransfer.keepsTwistedGroups_pairRule_of_lowerRule`: the first family.
* `FurtherNotions.SuturedTransfer.keepsTwistedGroups_pairRule_of_swap`: the second family.
-/

open Set Function HeegaardFloer FloerAnalysis FarFloer.Sutured FarFloer.Sutured.Nodes
open Manifold3 (circleSet IsPeriodicDomain)
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FarFloer.Based (BasedDiagram cappedDiagram)
open FarFloer.Based.Isotopy (withCircles)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- **Rules that agree on loops** have the same twisted groups. -/
theorem HasTwistedGroups.congr {P : BasedDiagram} {Λ : Type*} {R R' : Λ → SignRule P}
    {S : Set P.Generator} {G : Λ → ModuleCat.{0} ℤ} (hG : HasTwistedGroups R S G)
    (htot : ∀ l, IsTotalOn (R' l) S) (h : ∀ l, ∀ x ∈ S, ∀ (φ : DiskClass P x x) F ε ε',
      HasDomain P φ F → (∀ i, F (P.w i) = 0) → R l F ε → R' l F ε' → ε = ε') :
    HasTwistedGroups R' S G := by
  obtain ⟨o, ho⟩ := hG
  refine ⟨o, fun l o₁ h₁ => ho l o₁ fun x hx φ F ε hF h0 hε => ?_⟩
  obtain ⟨ε', hε'⟩ := htot l x hx φ F hF h0
  exact h l x hx φ F ε ε' hF h0 hε hε' ▸ h₁ x hx φ F ε' hF h0 hε'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {o' : Manifold.Orientation (𝓡∂ 3) M} {γ' : SuturedManifold o'}
  {D E E' : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K} {hs : 0 < D.size}
  {p q : CirclePair (cappedDiagram C hs)}

/-- **The signs of a character are those of degrees on the first family**, the same for all realised
pairs with this family. -/
theorem keepsTwistedGroups_pairRule_of_lowerRule
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q) (h1 : q.1 = p.1)
    (hE : IsRealisedBy p E) (hE' : IsRealisedBy q E')
    {S : Set (withCircles hp.lower hp.upper hp.crosses).Generator}
    {S' : Set (withCircles hq.lower hq.upper hq.crosses).Generator}
    (h : ∀ n : Character M → Fin D.size → ℤ, KeepsTwistedGroups
      (fun χ => lowerRule (withCircles hp.lower hp.upper hp.crosses) (n χ)) S
      (fun χ => lowerRule (withCircles hq.lower hq.upper hq.crosses) (n χ)) S') :
    KeepsTwistedGroups (pairRule hp) S (pairRule hq) S' := by
  choose n hn using exists_pairDegrees hp hE
  exact fun G hG => (h n G (hG.congr (fun χ => isTotalOn_lowerRule _ _ _)
    fun χ x _ φ F ε ε' hF h0 h₁ h₂ => hn χ hp rfl (isPeriodicDomain_of_loop_pair hp hF h0)
      h₁ h₂)).congr
      (fun χ => isTotalOn_pairRule hq hE' χ S')
      fun χ x _ φ F ε ε' hF h0 h₁ h₂ =>
        (hn χ hq h1 (isPeriodicDomain_of_loop_pair hq hF h0) h₂ h₁).symm

/-- The domain of a map on the reversed diagram is the opposite one. -/
theorem IsMapDomain.reversal {η : C(OnePoint ((𝓡∂ 3).interior M), Circle)} {P : E.Surface → ℤ}
    (hP : IsMapDomain E η P) (hγ : γ.IsReversal γ') : IsMapDomain (E.reversal hγ) η (-P) := by
  obtain ⟨θ, h1, hθ, f, g, hf, hg, h⟩ := hP
  have h' : ∀ z ∉ circleSet E.upper ∪ circleSet E.lower, ((-P z : ℤ) : ℝ) = g z - f z :=
    fun z hz => by rw [Int.cast_neg, h z fun hz' => hz hz'.symm, neg_sub]
  exact ⟨θ, h1, hθ, g, f, hg, hf, h'⟩

/-- The signs of a pair are those of the interchanged pair on the reversed capping. -/
theorem pairRule_reversed (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hγ : γ.IsReversal γ') {χ : Character M} {F : C.Closed → ℤ} {ε : ℤˣ}
    (h : pairRule hp χ F ε) : pairRule (hp.reversed hγ) χ (-F) ε := by
  obtain ⟨E, P, hE, ⟨η, hη, hε⟩, hF⟩ := h
  have h : ∀ q ∈ offCurves (range ∘ p.2) (range ∘ p.1),
      (-F) q = C.extend (extend E.inclusion (-P) 0 ∘ D.inclusion) q := fun q hq => by
    rw [Pi.neg_apply, hF q (offCurves_swap ▸ hq), ← extend_neg]
    refine congrArg (C.extend · q) (funext fun z => ?_)
    rw [Pi.neg_apply, comp_apply, comp_apply, ← Pi.neg_apply, ← Function.extend_neg, neg_zero]
  exact ⟨E.reversal hγ, -P, hE.reversed hγ, ⟨η, hη.reversal hγ, hε⟩, h⟩

/-- **The numbers of a character on inner pairs** with one second family. -/
theorem exists_pairDegrees_swap (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hE : IsRealisedBy p E) (χ : Character M) :
    ∃ n : Fin D.size → ℤ, ∀ {q : CirclePair (cappedDiagram C hs)}
      (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q), q.2 = p.2 →
      ∀ {F : C.Closed → ℤ} {b : Set C.Closed} {ε ε' : ℤˣ},
        IsPeriodicDomain univ (circleSet q.2) (circleSet q.1) b F → pairRule hq χ F ε →
          lowerRule (withCircles hq.swap.lower hq.swap.upper hq.swap.crosses) n F ε' → ε = ε' := by
  have hγ := γ.isReversal_reversed
  have hsum : ∀ a b : Fin D.size → ℤ, (-1 : ℤˣ) ^ (∑ i, a i * b i) = (-1) ^ (∑ i, a i * (-b) i) :=
    fun a b => by simp
  obtain ⟨n, hn⟩ := exists_pairDegrees (hp.reversed hγ) (hE.reversed hγ) χ
  refine ⟨n, fun {q} hq h2 F b ε ε' hF h ⟨v, hv, hε'⟩ =>
    hn (hq.reversed hγ) h2 hF.neg (pairRule_reversed hq hγ h)
      ⟨-v, fun i s hi => HS.hasJump_neg (f := F) (hv i s hi), hε'.trans (hsum n v)⟩⟩

/-- **The same for the second family**: the rules are read on the interchanged pairs. -/
theorem keepsTwistedGroups_pairRule_of_swap
    (hp : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ p)
    (hq : IsInnerPair (cappedDiagram C hs) C.map.targetᶜ q) (h2 : q.2 = p.2)
    (hE : IsRealisedBy p E) (hE' : IsRealisedBy q E')
    {S : Set (withCircles hp.swap.lower hp.swap.upper hp.swap.crosses).Generator}
    {S' : Set (withCircles hq.swap.lower hq.swap.upper hq.swap.crosses).Generator}
    (h : ∀ n : Character M → Fin D.size → ℤ, KeepsTwistedGroups
      (fun χ => lowerRule (withCircles hp.swap.lower hp.swap.upper hp.swap.crosses) (n χ)) S
      (fun χ => lowerRule (withCircles hq.swap.lower hq.swap.upper hq.swap.crosses) (n χ)) S') :
    KeepsTwistedGroups (P := withCircles hp.swap.lower hp.swap.upper hp.swap.crosses)
      (Q := withCircles hq.swap.lower hq.swap.upper hq.swap.crosses)
      (pairRule hp) S (pairRule hq) S' := by
  choose n hn using exists_pairDegrees_swap hp hE
  exact fun G hG => (h n G (hG.congr (fun χ => isTotalOn_lowerRule _ _ _)
    fun χ x _ φ F ε ε' hF h0 h₁ h₂ => hn χ hp rfl (isPeriodicDomain_of_loop_pair hp.swap hF h0)
      h₁ h₂)).congr
      (fun χ x _ φ F hF h0 => exists_pairRule hq hE' χ
        (isPeriodicDomain_swap (isPeriodicDomain_of_loop_pair hq.swap hF h0)))
      fun χ x _ φ F ε ε' hF h0 h₁ h₂ =>
        (hn χ hq h2 (isPeriodicDomain_of_loop_pair hq.swap hF h0) h₂ h₁).symm

end FurtherNotions.SuturedTransfer

end
