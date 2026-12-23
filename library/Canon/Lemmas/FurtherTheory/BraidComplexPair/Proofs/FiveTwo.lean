import Canon.Bridge.Proofs.Clasper.KnotCommutator
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.FurtherTheory.BraidComplexPair.FiveTwo
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.SphereReflection
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Values
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Cases

/-!
# The knot `5₂` in the complex of its braid

A knot `5₂` is, with one of its directions and up to reflection, the closure of the braid
`σ₀³ σ₁ σ₀⁻¹ σ₁` on three strands.

## Main results

* `FurtherTheory.BraidComplexPair.exists_isClosedBraid_of_isClosure`: a closure of the word of the
  closure diagram of the knot `5₂` is isotopic to a closed braid of this word;
* `FurtherTheory.BraidComplexPair.exists_linkSet_fiveTwo`: the complex of the braid word is glued
  onto the sphere with any given knot `5₂` as its link.
-/

noncomputable section

open TuraevViro QuantumHyperbolic.BraidComplex
open scoped Manifold

namespace FurtherTheory.BraidComplexPair

/-- The word is conjugate to the word of the closure diagram of the knot `5₂`. -/
theorem mk_fiveTwoWord :
    Braid.BraidGroup.mk 3 (FreeGroup.mk fiveTwoWord) =
      Braid.BraidGroup.mk 3 (FreeGroup.mk [(0, true), (0, true)]) *
        Braid.BraidGroup.mk 3 (FreeGroup.mk Canon.FiveTwo.word) *
          (Braid.BraidGroup.mk 3 (FreeGroup.mk [(0, true), (0, true)]))⁻¹ := by
  rw [← map_inv, ← map_mul, ← map_mul]
  exact congrArg _ (FreeGroup.reduce.exact (by decide))

/-- A closure of the word of the closure diagram is isotopic to a closed braid of the word. -/
theorem exists_isClosedBraid_of_isClosure {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk Canon.FiveTwo.word)) L) :
    ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid fiveTwoWord L' ∧ L'.IsotopicB L := by
  obtain ⟨w, L', hw, hL', hiso⟩ :=
    h.conj (Braid.BraidGroup.mk 3 (FreeGroup.mk [(0, true), (0, true)]))
  obtain ⟨L'', hL'', hiso'⟩ := hL'.exists_isotopic_of_mk_eq (hw.trans mk_fiveTwoWord.symm)
  exact ⟨L'', hL'', hiso'.symm.trans hiso⟩

/-- A knot of space with the closure diagram of a word is isotopic to a closure of the word. -/
theorem exists_isClosure_of_represents {m : ℕ} {w : Canon.BraidWord m}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : w.closureDiagram.Represents K.toPeriodOne) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L ∧ L.IsotopicB K := by
  obtain ⟨L, hL, ht⟩ := Braid.exists_isClosure_of_other (K := K.toPeriodOneKnot) ⟨w, rfl, h⟩
  rw [← Braid.groupEquiv_mk, MulEquiv.symm_apply_apply] at hL
  exact ⟨L, hL, Knot.Link.type_toPeriodOneKnot_eq_iff.1 ht⟩

/-- Link diagrams with the same edges, signs and circles without crossings are equal. -/
theorem linkDiagram_ext {D D' : Canon.LinkDiagram} (h : D.numCrossings = D'.numCrossings)
    (h' : D.numFreeCircles = D'.numFreeCircles)
    (he : ∀ x, Prod.map (Fin.cast h) id (D.edge x) = D'.edge (Prod.map (Fin.cast h) id x))
    (hp : ∀ c, D.isPositive c = D'.isPositive (Fin.cast h c)) : D = D' := by
  obtain ⟨⟨n, m, e, _, _⟩, p, _⟩ := D
  obtain ⟨⟨n', m', e', _, _⟩, p', _⟩ := D'
  obtain rfl : n = n' := h
  obtain rfl : m = m' := h'
  obtain rfl : e = e' := Equiv.ext he
  obtain rfl : p = p' := funext hp
  rfl

/-- The mirror of the closure diagram of the knot `5₂` is the closure diagram of the word with all
crossings changed. -/
theorem mirror_closureDiagram :
    Canon.FiveTwo.word.closureDiagram.mirror =
      Canon.BraidWord.closureDiagram (Canon.FiveTwo.word.map fun x => (x.1, !x.2)) :=
  linkDiagram_ext rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- **The model of the knot `5₂`**: the complex of the braid word of the knot `5₂` is glued onto
the sphere with any given knot `5₂` as its link. -/
theorem exists_linkSet_fiveTwo
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsFiveTwo K) :
    ∃ φ : GluedSpace (side fiveTwoWord) (perm fiveTwoWord) (fun _ _ => False) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, linkSet fiveTwoWord φ = K.carrier := by
  obtain ⟨K₀, D, hiso, hD, hrep⟩ := VolumeConjecture.Expansion.FiveTwo.exists_representative hK
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- a knot of space with the diagram `D` and the points of `K`
  obtain ⟨K₁, hrep, g, hg⟩ : ∃ K₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      D.Represents K₁.toPeriodOne ∧
        Knot.CoarseEquivalent K₁.toSphere.carrier K.carrier := by
    rcases hrep with h | h
    · exact ⟨K₀, h, hiso.coarseEquivalent_carrier_sphere⟩
    · refine ⟨K₀.reverse, by rwa [Knot.Link.toPeriodOne_reverse], ?_⟩
      rw [Knot.Link.toSphere_reverse, Knot.Link.carrier_reverse]
      exact hiso.coarseEquivalent_carrier_sphere
  have key : ∀ {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
      (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Braid.IsClosedBraid fiveTwoWord L → L.IsotopicB L' →
        f '' L'.toSphere.carrier = K.carrier →
      ∃ φ : GluedSpace (side fiveTwoWord) (perm fiveTwoWord) (fun _ _ => False) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, linkSet fiveTwoWord φ = K.carrier := by
    intro L L' f hL hLL hf
    obtain ⟨e, he⟩ := hLL.toSphere.coarseEquivalent_carrier_sphere
    refine exists_linkSet_fiveTwoWord hL (e.trans f) ?_
    rw [← hf, ← he, ← Set.image_comp]
    rfl
  rcases hD with rfl | rfl
  · obtain ⟨L, hL, hLK⟩ := exists_isClosure_of_represents hrep
    obtain ⟨L', hL', hLL⟩ := exists_isClosedBraid_of_isClosure hL
    exact key g hL' (hLL.trans hLK) hg
  · rw [mirror_closureDiagram] at hrep
    obtain ⟨L, hL, hLK⟩ := exists_isClosure_of_represents hrep
    obtain ⟨L', hL', hLL⟩ :=
      exists_isClosedBraid_of_isClosure (VolumeConjecture.Expansion.isClosure_mirror hL)
    refine key (L' := K₁.mirror) (Braid.reflectDiffeomorph.toHomeomorph.symm.trans g) hL'
      (hLL.trans (hLK.map _ _ _ _)) ?_
    rw [Braid.mirror_toSphere_eq_mapDiffeo, Knot.Link.carrier_mapDiffeo, ← hg, ← Set.image_comp]
    exact Set.image_congr fun x _ =>
      congrArg g (Braid.reflectDiffeomorph.toHomeomorph.symm_apply_apply x)

end FurtherTheory.BraidComplexPair
