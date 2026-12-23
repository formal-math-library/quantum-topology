/-
Müller's basis of the reduced stated skein algebra: the set of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.MullerDiagram
import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ReducedAlgebra
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.MullerDiagram
import Canon.Other.Proofs.Skein.Stated.Reduced.Proofs
import Canon.Skein.MullerBasis.Proofs

/-!
# Müller's basis

In the proofs Müller's basis consists of the classes of stated tangles of framed curves, and
officially of the classes of stated tangles of bands.  Both sets are bases of the reduced stated
skein algebra, and each official diagram is represented by one of the proofs, so the two bases
correspond under the isomorphism of the two algebras
(`Published3.Links.Tangles.reducedSkeinEquiv`), which sends the class of framed curves to the class
of the bands that they represent.

## Main results

* `Published2.Links.StatedTangle.image_signedMullerBasis`
-/

open Set Canon.Skein Skein
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.StatedTangle

/-- Müller's basis is not empty: it contains the class of the empty tangle. -/
theorem nonempty_mullerBasis {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (r : Rˣ) :
    (ReducedStatedSkein.mullerBasis o R r).Nonempty := by
  have hc (x : F) : connectedComponentIn (Prod.fst '' (∅ : Set (F × ℝ))) x = ∅ := by
    rw [image_empty, connectedComponentIn_eq_empty (notMem_empty x)]
  refine ⟨_, StatedTangle.empty (𝓡∂ 2) ((𝓡∂ 2).boundary F) ℤˣ, ⟨⟨⟨0, 0, Fin.elim0, Fin.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_,
    ?_⟩, fun x h => ?_⟩, fun z => ?_, fun p hp => hp.elim, fun x _ l p hp => hp.elim,
    fun ψ _ => ⟨1, fun x _ l p hp => hp.elim⟩⟩, rfl⟩
  · change Prod.fst '' (∅ : Set (F × ℝ)) = _
    simp
  · change Prod.fst '' (∅ : Set (F × ℝ)) ∩ _ = _
    simp
  · obtain ⟨ψ, -, -, -, e⟩ := h
    exact (e.trans (hc x)).le (mem_image_of_mem ψ pt_mem_cornerCurve)
  · exact ordConnected_empty

variable {S : Canon.MarkedSurface}

/-- **Müller's basis.**  Let every boundary circle of a marked surface contain a marked point, or
let the surface have no boundary.  The isomorphism of the reduced stated skein algebra of the proofs
and the official one carries Müller's basis of the proofs to the official one. -/
theorem image_signedMullerBasis (hS : S.IsPuncturedBordered ∨ S.boundary = ∅)
    {R : Type*} [CommRing R] {u : Rˣ} :
    Published3.Links.Tangles.reducedSkeinEquiv hS ''
        ReducedStatedSkeinAlgebra.signedMullerBasis S u =
      ReducedStatedSkein.mullerBasis (MarkedSurface.puncturedOrientation S) R u := by
  set Φ := Published3.Links.Tangles.reducedSkeinEquiv (R := R) (u := u) hS
  have hsub : ReducedStatedSkein.mullerBasis (MarkedSurface.puncturedOrientation S) R u ⊆
      Φ '' ReducedStatedSkeinAlgebra.signedMullerBasis S u := by
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨α, hα, hm⟩ := exists_represents_isMullerDiagram hS hT
    exact ⟨_, ⟨α, hm, rfl⟩, Published3.Links.Tangles.reducedSkeinEquiv_mk hS
      ((Published3.Links.Tangles.represents_iff S.puncturedOrientation).2 hα)⟩
  have hne := nonempty_mullerBasis (MarkedSurface.puncturedOrientation S) R u
  rcases subsingleton_or_nontrivial R with h | h
  · have := Module.subsingleton R (ReducedStatedSkein (MarkedSurface.puncturedOrientation S) R u)
    rw [Subsingleton.eq_univ_of_nonempty hne, Subsingleton.eq_univ_of_nonempty (hne.mono hsub)]
  have hS' : Surface.IsPuncturedBordered (MarkedSurface.puncturedOrientation S) ∨
      (CompactSpace S.punctured ∧ T2Space S.punctured ∧ (𝓡∂ 2).boundary S.punctured = ∅) := by
    by_cases hm : S.marked.Nonempty
    · exact .inl (isPuncturedBordered_punctured (hS.elim id fun hb =>
        ⟨hm, fun x hx => (hb.le hx).elim⟩))
    · have hb := hS.resolve_left fun h => hm h.1
      refine .inr ⟨?_, inferInstance, eq_empty_of_forall_notMem fun x hx => hb.le
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hx)⟩
      refine isCompact_iff_compactSpace.1 (?_ : IsCompact ((S.marked : Set S.carrier)ᶜ))
      rw [Finset.not_nonempty_iff_eq_empty.1 hm, Finset.coe_empty, compl_empty]
      exact isCompact_univ
  have h₁ :=
    (ReducedStatedSkeinAlgebra.signedMullerBasis_linearIndependent_and_span_proved S hS R u).1
  have h₂ := (mullerBasis_linearIndependent_and_span_proved
    (MarkedSurface.puncturedOrientation S) hS' R u).2
  refine eq_of_linearIndepOn_id_of_span_subtype ?_ hsub fun x _ => h₂ ▸ Submodule.mem_top
  exact LinearIndepOn.id_image (v := Φ) (h₁.map' Φ.toLinearMap Φ.toLinearEquiv.ker)

end Published2.Links.StatedTangle
