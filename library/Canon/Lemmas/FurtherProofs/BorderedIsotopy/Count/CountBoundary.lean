/-
The counts of twisted curves form a morphism of type A modules.
-/
import Canon.Lemmas.BorderedFloer.CountModule.MapEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.EndsParity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Moving
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Basic

/-!
# The boundary of the counts of twisted curves

The twisted curves of index zero from generators of the lower diagram to generators of the diagram
are counted by a function whose boundary is the number of ends of the twisted curves of index one.
So it vanishes.

## Main definitions

* `BorderedFloer.Isotopy.TwistedDiagram.ofLower`: generators of the lower diagram as generators.
* `BorderedFloer.Isotopy.birthCount`: the counts.

## Main results

* `BorderedFloer.Isotopy.countBoundary_birthCount`: their boundary vanishes.
-/

open Set HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

/-- A generator of the lower diagram is one of the diagram. -/
def TwistedDiagram.ofLower (x : H.lower.Generator) : H.Generator :=
  ⟨x.1, (TwistedDiagram.isGenerator_lower_iff.1 x.2).1⟩

/-- Different generators stay different. -/
theorem TwistedDiagram.ofLower_injective : Function.Injective H.ofLower := fun x y h =>
  Subtype.ext (show (H.ofLower x).1 = (H.ofLower y).1 by rw [h])

variable (J : H.StructureFamily)

/-- The number mod two of the twisted curves of index zero from a generator of the lower diagram to
one of the diagram. -/
def birthCount (x : H.lower.Generator) (z : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : ZMod 2 :=
  movingCount J (H.ofLower x) z ρs

variable {J}

/-- Twisted curves start at generators of the lower diagram. -/
theorem exists_ofLower_eq {x y : H.Generator} {n : H.Surface → ℤ}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (h : (tautMaps H J x y n ρs).Nonempty) :
    ∃ x' : H.lower.Generator, H.ofLower x' = x := by
  obtain ⟨w, -, X, _, _, Pm, Pp, E, u, v, hc, -⟩ := h
  refine ⟨⟨x.1, TwistedDiagram.isGenerator_lower_iff.2 ⟨x.2, disjoint_left.2 fun a ha => ?_⟩⟩, rfl⟩
  rw [← hc.asymptotic.1.2] at ha
  obtain ⟨q, hq, rfl⟩ := ha
  exact (isSimpleCurve_of_isCurve hc).notMem_support hq

/-- No twisted curves start elsewhere. -/
theorem movingCount_eq_zero {x : H.Generator} (hx : x ∉ range H.ofLower) (y : H.Generator)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) : movingCount J x y ρs = 0 := by
  rw [movingCount, show countedCurves _ 0 (tautMaps H J) x y ρs = ∅ from
    eq_empty_of_forall_notMem fun w ⟨_, _, hw⟩ => hx (exists_ofLower_eq ⟨w, hw⟩), ncard_empty,
    Nat.cast_zero]

/-- **The boundary of the counts vanishes.** -/
theorem countBoundary_birthCount [Fintype H.lower.Generator] [Fintype H.Generator]
    (hl : IsClassFamily H.toAnalyticBorderedDiagram (H.lowerOrbits J))
    (hm : IsClassFamily H.toAnalyticBorderedDiagram (tautMaps H J))
    (hu : IsClassFamily H.toAnalyticBorderedDiagram (H.imageModuliSpace J))
    (hlf : ∀ x y ρs, (countedCurves H.toAnalyticBorderedDiagram 1 (H.lowerOrbits J) x y ρs).Finite)
    (hmf : ∀ x y ρs, (countedCurves H.toAnalyticBorderedDiagram 0 (tautMaps H J) x y ρs).Finite)
    (huf : ∀ x y ρs,
      (countedCurves H.toAnalyticBorderedDiagram 1 (H.imageModuliSpace J) x y ρs).Finite)
    (hlow : ∀ x y ρs, lowerCount J (H.ofLower x) (H.ofLower y) ρs = H.lower.curveCount J x y ρs)
    (hchain : ∀ x y ρs, movingCount J x y ρs ≠ 0 → IsChordChain Z (H.occupied x) ρs)
    (hJ : J ∈ H.admissibleStructures) (h : H.HasEvenEnds J) (x : H.lower.Generator)
    (z : H.Generator) {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hc : IsChordChain Z (H.lower.occupied x) ρs) :
    countBoundary (H := H.lower) (H' := H.toAnalyticBorderedDiagram) J J (birthCount J) x z ρs =
      0 := by
  classical
  rw [countBoundary_eq_ends (H := H.lower) (H' := H.toAnalyticBorderedDiagram) J J
    (F := birthCount J) (fun x z ρs => hchain _ _ _) x z hne hc]
  have key := sum_ends_eq_zero hl hm hu hlf hmf huf hJ h (H.ofLower x) z hne hc
  have hsum : ∑ y, ∑ j ∈ Finset.range (ρs.length + 1),
      lowerCount J (H.ofLower x) y (ρs.take j) * movingCount J y z (ρs.drop j) =
      ∑ y, ∑ j ∈ Finset.range (ρs.length + 1),
        H.lower.curveCount J x y (ρs.take j) * birthCount J y z (ρs.drop j) := by
    refine (Fintype.sum_of_injective H.ofLower TwistedDiagram.ofLower_injective _ _
      (fun y hy => ?_) fun y => ?_).symm
    · exact Finset.sum_eq_zero fun j _ => by rw [movingCount_eq_zero hy, mul_zero]
    · exact Finset.sum_congr rfl fun j _ => by rw [← hlow]; rfl
  rw [hsum] at key
  rw [← key]
  exact congrArg₂ _ (congrArg₂ _ (add_comm _ _) rfl) rfl

end BorderedFloer.Isotopy
