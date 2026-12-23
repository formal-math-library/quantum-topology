/-
The middle system of a twisted frame comes from the diagram of the knot by moves.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TriangleQuadruple
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.Proofs.TunnelDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.SpinSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.OneSide

/-!
# The middle system and the diagram of the knot

In a turned two-handle triple the third family and the middle system of a twisted frame both bound
discs in the upper handlebody of the manifold of the knot.  So isotopies and handleslides off the
basepoint lead from the one to the other.

## Main results

* `FurtherProofs.ContactClass.IsTwistedFrame.areEquivalentFamilies_middle`
-/

open Set Function Topology HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FloerTheory.TriangleEdges (triple)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open DualCore

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {W : BasedCobordism X X₀} {c : X.carrier × unitInterval → W.bordism.carrier}
  {h : W.IsTwoHandle T c} {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J} {t : ℕ} {F : TriangleFrame D₀.Surface t}
  {i k : Fin (D₀.genus + 1 - 1)} {G : ℝ × ℝ → D₀.Surface} {γ : Circle → D₀.Surface} {s₀ δ : ℝ}
  {χ : ℝ → ℝ} {Q L : Set D₀.Surface} {circ : D₀.Surface → Fin (t + 1)} {lo hi : D₀.Surface → ℝ}
  {ch : D₀.Surface → OpenPartialHomeomorph (univ : Set D₀.Surface) ℂ}
  {q : D₀.Surface → ZMod 4 → D₀.Surface} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **The middle system** comes from the third family by isotopies and handleslides off the
basepoint. -/
theorem IsTwistedFrame.areEquivalentFamilies_middle [Nonempty D₀.Surface]
    (hF : IsTwistedFrame D₀.upper σ.third F i k G γ s₀ δ χ) (hz : F.base = D₀.basepoint)
    (hs : F.IsSmall Q L circ lo hi ch q hε hε')
    (hc : IsPreconnected (Manifold3.circleSet (F.middleSystem hε hε'))ᶜ)
    (ht : t + 1 = D₀.genus + 1 - 1) :
    AreEquivalentFamilies F.base (fun j => σ.third (Fin.cast ht j)) (F.middleSystem hε hε') := by
  have hd : 0 < D₀.genus + 1 - 1 := i.pos
  have h0 := isPlaced_surfaceMap σ hd
  let E := (triple σ.toTripleData hd).pair 0 2 (by decide)
  have hw : range E.w = {D₀.basepoint} := range_const
  have h1 : MOV.IsSystem {D₀.basepoint} σ.third :=
    hw ▸ (isDiagramFamily_iff_isSystem rfl).1 (Isotopy.isDiagramFamily_upper E)
  have hlt : ε < 1 := hs.lt_half.trans (by norm_num)
  have h2 : MOV.IsSystem {D₀.basepoint} (F.middleSystem hε hε') :=
    ⟨F.isSmoothEmbedding_middleSystem hε hlt hs.le_radius,
      F.disjoint_middleSystem hε hlt hs.le_radius, fun j => disjoint_singleton_right.2 fun hj =>
        hs.base_notMem.2.2.1 (hz ▸ mem_iUnion.2 ⟨j, hj⟩), hc⟩
  have hS : Surface.IsOfType D₀.Surface (t + 1) 0 0 := ht ▸ E.isOfType
  have := hS.compactSpace
  have := hS.connectedSpace
  obtain ⟨l, -⟩ := σ.surfaceEquiv.2.1.2.1.subset ⟨k, rfl⟩
  have hup := (diagramStage_sides (X := reversed X) (B := D) (hd := l.pos)).2
  obtain ⟨hrev, hcl, hfr⟩ := (isSide_diagramStage (X := reversed X) (B := D) (hd := l.pos)).reverse
  rw [hup] at hcl
  have h3 := MOV.systemsJoined_of_boundsDiscIn (M := (reversed X).toClosed.reverse) hrev hS
    h0.contMDiff h0.isEmbedding.injective h0.injective_mfderiv (h0.range_eq.trans hfr.symm)
    (h1.reindex (finCongr ht)) h2
    (fun j => hcl.symm ▸ (h0.upper_null (Fin.cast ht j)).imp fun f hf =>
      ⟨hf.1.trans (sdiff_subset.trans hup.subset), hf.2⟩)
    fun j => hcl.symm ▸ hF.boundsDiscIn_middleSystem hε hlt hs.le_radius j
  rw [hz]
  exact (areEquivalent_of_systemsJoined (A := diagramStage (X := reversed X₀) D₀ hd)
    (hw.symm ▸ h3) (0 : Fin 1)).1

end FurtherProofs.ContactClass

end
