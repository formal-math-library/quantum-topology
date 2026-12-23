/-
The surgery invariant of coloured triples of the proofs is the official one.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Existence
import Canon.Lemmas.Links2.Proofs.CGP.AdmissibleTriple
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SurgeryFormula

/-!
# The surgery invariant of a compatible triple

Let a coloured triple of the proofs read an official triple of the same closed oriented 3-manifold,
in the sense of `CGP.IsTripleReading`, for `r ≥ 2`. Then both have the same values of the invariant
`N` that is computed from computable surgery presentations. The presentations are not the same: the
proofs draw the link and the graph by one sliced diagram, the official notion by a ribbon diagram of
the cube.

## Main results

* `Published2.Links.ColouredTriple.isCGPInvariant_iff`
-/

open CategoryTheory Set AlgebraicTopology QuantumGroup UnrolledSl2 CGP
open scoped Manifold ContDiff

namespace Published2.Links.ColouredTriple

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {Y : Canon.ColouredTriple r}
  {T : RibbonGraphB.InManifold (WeightModuleB r)
    (Manifold.Orientation.ofOther Y.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- A computable presentation of a reading gives an official one of the triple that it reads. -/
theorem exists_isComputablePresentation_of_isComputable (hY : IsTripleReading Y T w)
    {D : Canon.SurgeryRibbonDiagram r}
    {g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (hD : D.IsComputable Y g) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Y.manifold.carrier)
      (Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty :
        RibbonGraphB.Boundary (WeightModuleB r)) RibbonGraphB.Boundary.empty)
      (κ : Fin n → Fin Λ.graph.ribbons)
      (k : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsComputablePresentation T w Tb φ Λ κ k := by
  obtain ⟨⟨L, num, G, τ, ψ, σ, hdep, hτ, hg, hcar, hdeg⟩, hcomp⟩ := hD
  obtain ⟨P, R, rfl, hc, hω⟩ := id hY
  have he : Canon.IsOrientationPreserving Y.manifold.orientation
      (Manifold.Orientation.ofOther Y.manifold.orientation).toOther
      (Diffeomorph.refl (𝓡 3) Y.manifold.carrier ∞) := by
    rw [Manifold.Orientation.toOther_ofOther]
    exact Canon.isOrientationPreserving_id _
  have hR : Y.IsReadBy L ψ ⟨G, hdep.1⟩ (g ∘ num) := ⟨hdep.disjoint, hcar, hdeg⟩
  obtain ⟨Lk, Tb, φ, Λ, κ, k, hk, hval, hcol⟩ :=
    exists_presentation_of_isReadBy (G₀ := Y.graph) (hG₀ := Y.isClosed) (θ := Y.omega) he P
      ((image_id _).trans hY.image_eq) (fun γ γ' h => hω γ γ' h) hτ hg hR
  refine ⟨_, Lk, Tb, φ, Λ, κ, k, hk, ?_⟩
  have hnum : L.numComponents = D.numSurgery := Fin.equiv_iff_eq.1 ⟨num⟩
  refine hcomp.imp (fun h => ⟨hnum ▸ h.1, fun i m => ?_⟩) fun ⟨h0, e, hp⟩ => ⟨hnum.trans h0, ?_⟩
  · obtain ⟨j, hj⟩ := hval i
    rw [hj]
    exact h.2 _ m
  · obtain ⟨z, hz, -, hze⟩ := exists_mem_strands hY e (t := 0) (by
      rcases e with i | i <;> simp [Canon.EmbeddedRibbonGraph.domain])
    obtain ⟨ρ, hρ⟩ := Export.CGPTriple.exists_ribbon_of_mem_strands P hz
    obtain ⟨ρ', hρ'⟩ := hcol ρ
    refine ⟨ρ', ?_⟩
    rw [hρ', hρ]
    exact (Bridge.projective_toOtherObj_iff _).1 (hze ▸ hp)

/-- **The surgery invariants agree.** For `r ≥ 2`, a coloured triple of the proofs which reads an
official triple has the same values of the invariant `N` as the official triple. -/
theorem isCGPInvariant_iff (hY : IsTripleReading Y T w) {x : ℂ} :
    Y.IsCGPInvariant x ↔ IsSurgeryValue r T w x := by
  have hback := fun {y : ℂ} (hy : IsSurgeryValue r T w y) =>
    hY.isCGPInvariant (figuresHaveValues_of_wordsAreDrawn (wordsAreDrawn r)) hy
  refine ⟨fun hx => ?_, hback⟩
  obtain ⟨hc, h4, D, g, L, Ω, y, -, hD, -⟩ := id hx
  obtain ⟨n, Lk, Tb, φ, Λ, κ, k, h⟩ := exists_isComputablePresentation_of_isComputable hY hD
  choose α hα using fun i => QuotientAddGroup.mk_surjective (k (κ i))
  obtain ⟨v, hv⟩ :=
    exists_isRenormalizedValue (wordsAreDrawn r) (Nat.AtLeastTwo.one_lt (n := r)) h α hα
  have hval : IsSurgeryValue r T w (v / surgeryNormalization r
      (Lk.linkingMatrix fun i => (Tb.corePair i).sphereLinkingNumber 0 1)) :=
    ⟨h4, hY.isCompatible_of hc, n, Lk, Tb, φ, Λ, κ, k, α, v, h, hα, hv, rfl⟩
  rwa [Canon.ColouredTriple.IsCGPInvariant.unique hx (hback hval)]

end Published2.Links.ColouredTriple
