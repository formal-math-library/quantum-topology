/-
Triples of families of circles in another cyclic order.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.LowerTranslates
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MetricChange
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TurnedBounds

/-!
# Triples in another order

The second, the third and the first family of a triple form a triple.  What is asked of the domains
of discs and triangles between selected generators holds for both or for none.

## Main definitions

* `FurtherProofs.FloerNaturality.turnedTriple`: the triple in the other order.
* `FurtherProofs.FloerNaturality.turnedSets`: the selected generators.

## Main results

* `FurtherProofs.NeckTriangles.HasLowTriangleBound.turn`: bounds for triangles.
* `FurtherProofs.FloerNaturality.hasLowDomainBound_turnedSets`: bounds for discs.
* `FurtherProofs.FloerNaturality.IsProductSetting.turnedTriple`: settings for triangle maps.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)

noncomputable section

namespace FurtherProofs

namespace FloerNaturality

open NeckTriangles

variable {D : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)} {n : ℕ}

/-- The triple that begins with the second family. -/
abbrev turnedTriple (D : MultiDiagram 3) : MultiDiagram 3 :=
  D.face ![1, 2, 0] (by decide) D.two_le

/-- The selected generators of the triple that begins with the second family. -/
def turnedSets (V : ∀ i j, Set (D.Generator i j)) : ∀ i j, Set ((turnedTriple D).Generator i j)
  | 0, 1 => V 1 2
  | 1, 2 => swapSet (V 0 2)
  | 0, 2 => swapSet (V 0 1)
  | _, _ => ∅

/-- The circles are the same. -/
theorem circleUnion_turnedTriple : circleUnion (turnedTriple D) = circleUnion D :=
  (show Surjective ![(1 : Fin 3), 2, 0] by decide).iUnion_comp fun i => ⋃ m, range (D.curve i m)

end FloerNaturality

open FloerNaturality

/-- **Bounds for triangles** hold in the other order. -/
theorem NeckTriangles.HasLowTriangleBound.turn {D : MultiDiagram 3}
    {V : ∀ i j, Set (D.Generator i j)} {n : ℕ} (h : HasLowTriangleBound D V n) :
    HasLowTriangleBound (turnedTriple D) (turnedSets V) n := by
  intro x hx y hy v hv ψ f μ m hf hμ hm hnn p hp
  rw [circleUnion_turnedTriple] at hnn hp
  exact h (swapGenerator v) hv x hx (swapGenerator y) hy (rotateClass ψ) f μ m
    (fun w h₁ h₂ h₃ => isTriangleMultiplicity_rotateClass_iff.2 (hf w h₂ h₃ h₁))
    ((isTriangleIndex_rotateClass_iff (D.isCurveFamily_curve 1) (D.isCurveFamily_curve 2)
      (D.isCurveFamily_curve 0) (D.transverse 1 2 (by decide)) (D.transverse 1 0 (by decide))
      (D.transverse 2 0 (by decide))).2 hμ) hm hnn p hp

namespace FloerNaturality

/-- **Bounds for discs** of a pair hold in the other order. -/
theorem hasLowDomainBound_swap {N : ℕ} {D : MultiDiagram N} {i j : Fin N} (hij : i ≠ j)
    {S : Set (D.Generator i j)} {n : ℕ} (h : HasLowDomainBound (D.pair i j hij) S n) :
    HasLowDomainBound (D.pair j i hij.symm) (swapSet S) n := by
  have hoff : offCurves (range ∘ D.curve i) (range ∘ D.curve j) =
      offCurves (range ∘ D.curve j) (range ∘ D.curve i) := congrArg compl (union_comm _ _)
  intro x hx y hy φ f μ e hμ hf hle hnn
  exact hoff ▸ h (swapGenerator y) hy (swapGenerator x) hx (Duality.classEquiv φ) f μ e
    ((isMaslovIndex_classEquiv_iff (D := D.pair j i hij.symm) φ _).2 hμ)
    (fun p hp k => (Duality.hasClassMultiplicity_classEquiv_iff φ k).trans (hf p (hoff ▸ hp) k))
    hle (hoff ▸ hnn)

variable {D : MultiDiagram 3} {V : ∀ i j, Set (D.Generator i j)} {n : ℕ}

/-- **Bounds for discs** of the triple hold in the other order. -/
theorem hasLowDomainBound_turnedSets
    (h : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) n) (i j : Fin 3)
    (hij : i < j) : HasLowDomainBound ((turnedTriple D).pair i j hij.ne) (turnedSets V i j) n := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  exacts [h 1 2 (by decide), hasLowDomainBound_swap (by decide) (h 0 1 (by decide)),
    hasLowDomainBound_swap (by decide) (h 0 2 (by decide))]

/-- Closed sets of generators of the triple are closed in the other order. -/
theorem isClassClosed_turnedSets
    (h : ∀ i j (hij : i < j), IsClassClosed (D.pair i j hij.ne) (V i j)) (i j : Fin 3)
    (hij : i < j) : IsClassClosed ((turnedTriple D).pair i j hij.ne) (turnedSets V i j) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  exacts [h 1 2 (by decide), isClassClosed_swap (by decide) (h 0 1 (by decide)),
    isClassClosed_swap (by decide) (h 0 2 (by decide))]

/-- **Settings for triangle maps** of the triple are some in the other order. -/
theorem IsProductSetting.turnedTriple {m : Fin D.k} {f₁ f₂ f : Flavour} {S₁ : Set (D.Generator 0 1)}
    {S₂ : Set (D.Generator 1 2)} {S₃ : Set (D.Generator 0 2)}
    (h : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃) :
    IsProductSetting (turnedTriple D) (i := 2) (j := 0) (l := 1) m f₁ f₂ f S₁ S₂ S₃ := by
  have e : (⋃ a, familySet (FloerNaturality.turnedTriple D).curve a) = ⋃ a, familySet D.curve a :=
    circleUnion_turnedTriple
  refine ⟨by decide, h.one, h.fst, h.snd, h.top, fun x hx y hy v hv ψ ψ' μ h₁ h₂ h₃ h₄ => ?_,
    fun hf μ x hx y hy v hv => ?_⟩
  · rw [e] at h₄ ⊢
    exact h.triangles x hx y hy v hv ψ ψ' μ h₁ h₂ h₃ h₄
  · rw [e]
    exact h.finite hf μ x hx y hy v hv

/-- Data that differ in the metric near the diagonal do so for each face. -/
theorem IsSameOff.face {N M : ℕ} {D : MultiDiagram N} {Δ Δ' : MultiAnalyticData D}
    (h : IsSameOff Δ Δ') {e : Fin M → Fin N} (he : Injective e) (hM : 2 ≤ M) :
    IsSameOff (Δ.face e he hM) (Δ'.face e he hM) :=
  ⟨h.marked_eq, h.nearDiagonal_eq, h.inner_eq⟩

end FloerNaturality

end FurtherProofs

end
