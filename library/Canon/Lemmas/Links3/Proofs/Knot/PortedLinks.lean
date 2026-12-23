/-
Reverses, mirror images, unknots and split links: the proofs' versions and the official ones.
-/
import Canon.Lemmas.SharedLemmasB.LinkOperations
import Canon.Lemmas.FloerLinks.Detection.SplitOfFree
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.SplitIsotopy

/-!
# Mirror images, reverses, unknots and split links

Some proofs use links `Port.Link` of `ℝ³` with components of period one; the change of parameter
`SharedLemmasB.LinkComplement.linkEquiv` identifies them with the official links `Knot.Link`, whose
components have period `2π`.  Under it mirror images, reverses and unknots correspond.  A link of
the 3-sphere is split in the sense of `FloerLinks.Detection.IsSplit` exactly when the links of
`ℝ³` isotopic to it are split.

## Main results

* `Published3.Links.PortedLinks.linkEquiv_mirror`, `linkEquiv_reverse`, `isUnknot_iff`
* `Published3.Links.PortedLinks.isSplit_iff`
-/

open Metric SharedLemmasB.LinkComplement
open scoped Manifold

namespace Published3.Links.PortedLinks

/-- **Mirror images.**  The mirror image of a link of period one is, after the change of parameter,
the mirror image of the official link. -/
theorem linkEquiv_mirror (L : Port.Link) :
    linkEquiv L.mirror = ⟨L.numComponents, (linkEquiv L).2.mirror⟩ :=
  SharedLemmasB.LinkOperations.linkEquiv_mirror L

/-- **Reverses.**  The reverse of a link of period one is, after the change of parameter, the
reverse of the official link. -/
theorem linkEquiv_reverse (L : Port.Link) :
    linkEquiv L.reverse = ⟨L.numComponents, (linkEquiv L).2.reverse⟩ :=
  SharedLemmasB.LinkOperations.linkEquiv_reverse L

/-- **Unknots.**  A link of period one is an unknot exactly when it has one component and the
official knot that it gives is an unknot. -/
theorem isUnknot_iff (L : Port.Link) :
    L.IsUnknot ↔ ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      linkEquiv L = ⟨1, K⟩ ∧ K.IsUnknot := by
  constructor
  · intro h
    obtain ⟨r, e, -⟩ := id h
    obtain ⟨⟨n, K⟩, rfl⟩ := linkEquiv.symm.surjective L
    obtain rfl : n = 1 := Fin.equiv_iff_eq.1 ⟨e⟩
    exact ⟨K, by simp, (SharedLemmasB.LinkOperations.isUnknot_linkEquiv_symm_iff K).1 h⟩
  · rintro ⟨K, hK, h⟩
    rw [← linkEquiv.symm_apply_apply L, hK]
    exact (SharedLemmasB.LinkOperations.isUnknot_linkEquiv_symm_iff K).2 h

/-- **Split links.**  A link `L` of the 3-sphere is split exactly when the link `k` of `ℝ³` isotopic
to it is split; by `Knot.Link.exists_isotopic_toSphere` there is always such a link `k`. -/
theorem isSplit_iff {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB k.toSphere) :
    FloerLinks.Detection.IsSplit L ↔ k.IsSplitLink :=
  ⟨fun ⟨_, h', hs⟩ => (Knot.Link.isotopic_of_isotopic_toSphere_both h' h).isSplitLink_iff.1 hs,
    fun hs => ⟨k, h, hs⟩⟩

end Published3.Links.PortedLinks
