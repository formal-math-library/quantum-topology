/-
All triples of one turned around two-handle have a nonzero product when one has.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.DualTube
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.TubeBends
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Bent
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.MovedSides
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.PointMoved
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.Start

/-!
# The triples of a turned around two-handle

Two triples of one turned around two-handle are placed at two sides of the surgered manifold.
Chains of bends off the tube of the dual knot, and an isotopy that rests on it, join the sides.
Each step keeps the property that the product of one structure is not zero.  So this property does
not depend on the triple (Ozsváth and Szabó, *Holomorphic triangles and invariants for smooth
four-manifolds*, Section 4).

## Main results

* `FurtherProofs.ContactClass.hasNonzeroProduct_triple_of_triple`.
-/

open Set Function HeegaardFloer FloerAnalysis Canon
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FloerTheory.TriangleEdges (triple)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}

/-- Chains of bends are followed. -/
theorem IsTurnedTriple.exists_of_isBendOff_chain {E : DualTube X X₀ T} {D : MultiDiagram 3}
    {L L' : Set X.carrier} {e : D.Surface → X₀.carrier}
    (h : IsTurnedTriple E D (E.toBase ⁻¹' L) e)
    (hU : MOV.IsSide (M := (reversed X₀).toClosed) (E.toBase ⁻¹' L))
    (hL : MOV.IsSide (M := (reversed X).toClosed) L)
    (hc : Relation.ReflTransGen (HandleCalculus.IsBendOff T.closedTube) L L') :
    ∃ (D' : MultiDiagram 3) (e' : D'.Surface → X₀.carrier),
      IsTurnedTriple E D' (E.toBase ⁻¹' L') e' ∧
      MOV.IsSide (M := (reversed X₀).toClosed) (E.toBase ⁻¹' L') ∧
      MOV.IsSide (M := (reversed X).toClosed) L' ∧
      ∀ s, HasNonzeroProduct D' 0 1 2 (placedGenerators (E.toBase ⁻¹' L') e' s) ↔
        HasNonzeroProduct D 0 1 2 (placedGenerators (E.toBase ⁻¹' L) e s) := by
  have : ConnectedSpace (reversed X₀).toClosed.carrier := X₀.connectedSpace
  have : ConnectedSpace (reversed X).toClosed.carrier := X.connectedSpace
  induction hc with
  | refl => exact ⟨D, e, h, hU, hL, fun _ => Iff.rfl⟩
  | tail _ hb ih =>
    obtain ⟨D', e', h', hU', hL', hQ⟩ := ih
    have hb' := isBendOff_preimage (E := E) hb
    obtain ⟨D'', e'', h'', hQ'⟩ := h'.exists_of_isBendOff hU' hb'
    exact ⟨D'', e'', h'', isSide_of_isBendOff (M := (reversed X₀).toClosed) hU' hb',
      isSide_of_isBendOff (M := (reversed X).toClosed) hL' hb, fun s => (hQ' s).trans (hQ s)⟩

variable {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
  {h : W.IsTwoHandle T c} {s : X₀.SpinClass} {D₀ D₀' : AnalyticDiagram (-X₀.orientation)}
  {J₀ : D₀.StructurePath} {J₀' : D₀'.StructurePath} {D₁ D₁' : AnalyticDiagram (-X.orientation)}
  {J : D₁.StructurePath} {J' : D₁'.StructurePath}

/-- **The triples of one turned two-handle** all have a product that is not zero when one has. -/
theorem hasNonzeroProduct_triple_of_triple (σ : TurnedTwoHandleTriple h D₀ J₀ D₁ J)
    (hd : 0 < D₀.genus + 1 - 1) (σ' : TurnedTwoHandleTriple h D₀' J₀' D₁' J')
    (hd' : 0 < D₀'.genus + 1 - 1)
    (hQ : HasNonzeroProduct (triple σ.toTripleData hd) 0 1 2 (D₀.spinGenerators s)) :
    HasNonzeroProduct (triple σ'.toTripleData hd') 0 1 2 (D₀'.spinGenerators s) := by
  obtain ⟨E, hE⟩ := exists_dualTube_of_isTwoHandle h
  obtain ⟨V, V', hV, hV', hf⟩ := exists_bends_of_turnedTwoHandleTriple σ σ'
  obtain ⟨h1, hs1, hU1, hL1, he1⟩ := isTurnedTriple_triple σ hd hE
  obtain ⟨h2, hs2, hU2, hL2, he2⟩ := isTurnedTriple_triple σ' hd' hE
  rw [← hs1] at hQ
  rw [← hs2]
  rw [← he1] at h1 hU1 hQ
  rw [← he2] at h2 hU2 ⊢
  have hcc := Relation.ReflTransGen.lift (p := HandleCalculus.IsBendOff T.closedTube)
    (fun V : Set X.carrier => (closure V)ᶜ)
    (fun _ _ h => isBendOff_compl_closure h) _ _ hV
  have hcc' := Relation.ReflTransGen.lift (p := HandleCalculus.IsBendOff T.closedTube)
    (fun V : Set X.carrier => (closure V)ᶜ)
    (fun _ _ h => isBendOff_compl_closure h) _ _ hV'
  obtain ⟨D₂, e₂, h3, hU3, hL3, hQ3⟩ := h1.exists_of_isBendOff_chain hU1 hL1 hcc
  obtain ⟨D₃, e₃, h4, hU4, hL4, hQ4⟩ := h2.exists_of_isBendOff_chain hU2 hL2 hcc'
  rw [← hQ3] at hQ
  rw [← hQ4]
  obtain ⟨H, hH, h0, hT, hHU⟩ := exists_isotopy_preimage (E := E) hf
  obtain ⟨h5, hs5⟩ := h3.move hH h0 hT
  rw [hHU] at h5 hs5
  rw [← hs5] at hQ
  -- the basepoint
  have hr : range (H 1 ∘ e₂) = range e₃ := h5.placed.range_eq.trans h4.placed.range_eq.symm
  let w : Fin D₂.k := Fin.cast h3.one.symm 0
  let w' : Fin D₃.k := Fin.cast h4.one.symm 0
  obtain ⟨y, hy⟩ := hr.superset (mem_range_self (D₃.w w'))
  obtain ⟨G, hG, hG0, hGT, hGU, hGw⟩ := h5.exists_pointMove hU4 (D₂.w w) y
  obtain ⟨h6, hs6⟩ := h5.move hG hG0 hGT
  rw [hGU] at h6 hs6
  rw [← hs6] at hQ
  refine h6.hasNonzeroProduct_of_same_side h4 hU4
    (by rwa [image_preimage_eq _ E.toBase.surjective]) (fun m m' => ?_) hQ
  have := h3.one
  have := h4.one
  rw [show m = w from Fin.ext (by omega), show m' = w' from Fin.ext (by omega)]
  exact hGw.trans hy

end FurtherProofs.ContactClass

end
