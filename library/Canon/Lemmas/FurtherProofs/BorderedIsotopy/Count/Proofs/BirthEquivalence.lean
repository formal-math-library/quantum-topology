/-
The type A modules before and after a birth, for generic structures.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.GenericEnds
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.AngularExists
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.ConstantCurve
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.Equivalence
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.LeadingCurve
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Lower.Counts

/-!
# The type A modules before and after a birth

When a finger of a β-circle is pushed over an α-curve, the type A modules of the two diagrams for a
generic structure are homotopy equivalent.

## Main results

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.isHomotopyEquivalent_of_hasEvenEnds`: the equivalence.
-/

open scoped Manifold Topology
open Set Filter HeegaardFloer FloerAnalysis FloerTheory.BorderedNice FurtherProofs

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The static curves below of index one are finitely many. -/
theorem finite_lowerOrbits {H : TwistedDiagram Z} {J : H.StructureFamily} {V : Set H.Surface}
    {W : H.Surface → ℂ} (hW : IsAngularField H W) (hadm : H.lower.IsProvinciallyAdmissible)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hfin : ∀ (x y : H.lower.Generator) (n : H.Surface → ℤ)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), (∀ ρ ∈ ρs, ρ.Nonempty) →
        IsStronglyBoundaryMonotone Z (H.lower.occupied x) ρs →
          H.lower.embeddedIndex x y n ρs = 1 → (H.lower.imageModuliSpace J x y n ρs).Finite)
    (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    (countedCurves H.toAnalyticBorderedDiagram 1 (H.lowerOrbits J) x y ρs).Finite := by
  by_cases hxy : x ∈ range H.ofLower ∧ y ∈ range H.ofLower
  · obtain ⟨⟨x', rfl⟩, y', rfl⟩ := hxy
    have h := TwistedDiagram.bijOn_lowerOrbits (x := H.ofLower x') (y := H.ofLower y') (x' := x')
      (y' := y') (ρs := ρs) hW hV hJ rfl rfl 1
    exact .of_finite_image (h.image_eq ▸ finite_counted hadm hV hJ hfin x' y' ρs) h.injOn
  · refine finite_empty.subset ?_
    rintro O ⟨n, -, w, ⟨-, X, _, _, Pm, Pp, E, u, v, h, -⟩, -⟩
    have hoff : ∀ {g : H.Generator}, (∀ a ∈ g.1, H.twist.bot 0 a = a) → g ∈ range H.ofLower :=
      fun {g} hg => ⟨⟨g.1, TwistedDiagram.isGenerator_lower_iff.2 ⟨g.2, disjoint_left.2
        fun a ha => TwistedDiagram.notMem_support (g.2.1 ha).1.1 (g.2.1 ha).2 (hg a ha)⟩⟩, rfl⟩
    refine hxy ⟨hoff fun a ha => ?_, hoff fun a ha => ?_⟩
    · obtain ⟨q, hq, rfl⟩ := h.asymptotic.1.2.ge ha
      simpa [Twist.bot, Twist.slice] using (h.fixed.1 q hq).self_of_nhds 0
    · obtain ⟨q, hq, rfl⟩ := h.asymptotic.2.2.ge ha
      simpa [Twist.bot, Twist.top, Twist.slice] using (h.fixed.2 q hq).self_of_nhds 0

namespace BirthDisc.IsFinger

variable {H : AnalyticBorderedDiagram Z} {D : BirthDisc H}

/-- **The equivalence of a birth** for a generic structure. -/
theorem isHomotopyEquivalent_of_hasEvenEnds (hD : D.IsFinger) (h : H.IsProvinciallyAdmissible)
    (h' : D.twisted.lower.IsProvinciallyAdmissible)
    (hcell : H.HoldsForGenericStructure fun J => ∀ x y n ρs, Cell H x y ρs n →
      Boundedness.IsPositiveDomain H x y n → ∃ C, H.imageModuliSpace J x y n ρs = {C})
    (hends : H.HoldsForGenericStructure fun J => D.twisted.HasEvenEnds J) :
    H.HoldsForGenericStructure fun J => ∀ M M', H.IsTypeAModule J M →
      D.twisted.lower.IsTypeAModule J M' → M.IsHomotopyEquivalent M' := by
  obtain ⟨W, hW⟩ := exists_isAngularField (H := D.twisted) ⟨_, D, rfl⟩
  have h1 := Strips.finite_images_and_even_ends H h
  have h2 : H.HoldsForGenericStructure fun J => ∀ (x y : D.twisted.lower.Generator)
      (n : H.Surface → ℤ) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      (∀ ρ ∈ ρs, ρ.Nonempty) → IsStronglyBoundaryMonotone Z (D.twisted.lower.occupied x) ρs →
        D.twisted.lower.embeddedIndex x y n ρs = 1 →
          (D.twisted.lower.imageModuliSpace J x y n ρs).Finite := fun V hVo hpV hVc => by
    obtain ⟨G, hG, hGd, hGP⟩ :=
      Strips.finite_images_and_even_ends D.twisted.lower h' V hVo hpV hVc
    exact ⟨G, hG, hGd, fun J hJ x y n ρs hne hm => (hGP J hJ x y n ρs hne hm).1⟩
  intro V hVo hpV hVc
  obtain ⟨G, hG, hGd, hGP⟩ := holdsForGenericStructure_and H
    (holdsForGenericStructure_and H hcell hends) (holdsForGenericStructure_and H h1 h2)
    V hVo hpV hVc
  refine ⟨G, hG, hGd, fun J hJ M M' hM hM' => ?_⟩
  obtain ⟨⟨hone, he⟩, hf, hf'⟩ := hGP J hJ
  have hV := hVo.mem_nhds hpV
  have := finite_generators (H := H)
  have := finite_generators (H := D.twisted.lower)
  have := Fintype.ofFinite H.Generator
  have := Fintype.ofFinite D.twisted.lower.Generator
  have : Finite D.PairIndex := Subtype.finite
  have := Fintype.ofFinite D.PairIndex
  have hadm : ∀ f, H.IsPeriodicDomain f → (∀ a ∈ H.endChart.source \ H.alphaSet, f a = 0) →
      (∀ a ∉ H.alphaSet ∪ H.betaSet ∪ D.twisted.twist.support, 0 ≤ f a) →
        ∀ a ∉ H.alphaSet ∪ H.betaSet, f a = 0 := fun f hf h0 hpos a ha =>
    hD.eq_zero_of_isPeriodicDomain h' hf h0 hpos ha
  obtain ⟨r, ht, ht'⟩ := hD.exists_heights h' hV J.2
  exact (Isotopy.isHomotopyEquivalent_of_hasEvenEnds (H := D.twisted) hM' hM hadm he
    (finite_lowerOrbits hW h' hV J.2 hf') (fun x y n ρs hne hm => (hf x y n ρs hne hm).1)
    (TwistedDiagram.lowerCount_ofLower hW hV J.2) hD.pairs r
    (fun x => movingCount_ofLower_self hV J.2 hadm x) (hD.curveCount_pair h' hV J.2 hone) ht
    ht').symm

end BirthDisc.IsFinger

end BorderedFloer.Isotopy
