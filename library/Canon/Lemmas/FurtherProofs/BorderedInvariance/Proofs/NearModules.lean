/-
Type A modules near the puncture of a diagram.
-/
import Canon.BorderedFloer.Invariants.Proofs.Reduction
import Canon.Lemmas.FloerTheory.BorderedNice.RigidDomain
import Canon.Lemmas.FurtherProofs.BorderedCells.Proofs.CellCount
import Canon.Lemmas.FurtherProofs.BorderedGlue.NearPuncture
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedNice
import Canon.Lemmas.FurtherProofs.BorderedInvariance.MatchedRegions
import Canon.Lemmas.FurtherProofs.BorderedInvariance.Radial
import Canon.Lemmas.FurtherProofs.BorderedRigid.Proofs.RigidCells

/-!
# Modules near the puncture

The type A module of a generic structure is read off from the diagrams with small charts at the
puncture.  So a module that serves all these diagrams is determined by the diagram up to homotopy
equivalence.

## Main definitions

* `FurtherProofs.BorderedInvariance.HaveNearModule`: one module serves two diagrams.

## Main results

* `FurtherProofs.BorderedInvariance.HaveNearModule.trans`: this is transitive.
-/

open scoped Manifold ContDiff Topology
open Set Filter BorderedFloer BorderedFloer.AnalyticBorderedDiagram FloerTheory.BorderedMoves
open FurtherProofs.BorderedGlue

noncomputable section

namespace FurtherProofs

variable {k : ℕ} {Z : PointedMatchedCircle k} {S T U : AnalyticBorderedDiagram Z}
  {M M' : AInfinityModule (borderedDGA Z)}

namespace BorderedGlue

/-- **Matched diagrams** have the same properties near the puncture. -/
theorem HoldsNearPuncture.of_match {P : AnalyticBorderedDiagram Z → Prop}
    (h : HoldsNearPuncture P S) (e : SurfaceMatch S T) (ha : e.MatchesAlpha) (hb : e.MatchesBeta)
    (hc : e.MatchesArcs) : HoldsNearPuncture P T := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨e.map '' N, ?_, fun H f fa fb fc hcl hφ harc => h H (e.trans f) (ha.trans fa)
    (hb.trans fb) (hc.trans fc) ?_ hφ harc⟩
  · rw [← e.map_puncture]
    exact e.map.toHomeomorph.isOpenMap.image_mem_nhds hN
  · show _ ⊆ (f.map ∘ e.map) '' N
    rwa [image_comp]

/-- A weaker property holds near the puncture as well. -/
theorem HoldsNearPuncture.mono {P Q : AnalyticBorderedDiagram Z → Prop}
    (h : HoldsNearPuncture P S) (hPQ : ∀ H, P H → Q H) : HoldsNearPuncture Q S :=
  let ⟨N, hN, h⟩ := h
  ⟨N, hN, fun H e ha hb hc hcl hφ harc => hPQ H (h H e ha hb hc hcl hφ harc)⟩

/-- An equivalent module serves as well. -/
theorem HasGenericModule.congr (h : HasGenericModule M S) (e : M.IsHomotopyEquivalent M') :
    HasGenericModule M' S := fun V h₁ h₂ h₃ =>
  let ⟨G, hG, hGd, hP⟩ := h V h₁ h₂ h₃
  ⟨G, hG, hGd, fun J hJ N hN => (hP J hJ N hN).trans e⟩

/-- A module near the puncture is a generic module. -/
theorem HoldsNearPuncture.hasGenericModule (h : HoldsNearPuncture (HasGenericModule M) S) :
    HasGenericModule M S := by
  obtain ⟨r, hr, h⟩ := h.exists_radius
  have hs : min (r / 2) 1 ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, min_le_right _ _⟩
  exact (h _ hs ((min_le_left _ _).trans_lt (half_lt_self hr))).of_shrinkTo hs

/-- The generic modules of a provincially admissible diagram are equivalent. -/
theorem HasGenericModule.isHomotopyEquivalent (hS : S.IsProvinciallyAdmissible)
    (h : HasGenericModule M S) (h' : HasGenericModule M' S) : M.IsHomotopyEquivalent M' := by
  obtain ⟨-, -, -, -, J, -, ⟨h₁, h₂⟩, N, hN⟩ := exists_of_holdsForGenericStructure S
    (holdsForGenericStructure_and S (holdsForGenericStructure_and S h h')
      (FloerTheory.Bordered.holdsForGenericStructure_typeA S hS))
  exact (h₁ N hN).symm.trans (h₂ N hN)

end BorderedGlue

namespace BorderedInvariance

open BorderedFloer.Gluing FloerTheory.BorderedPairing FloerTheory.BorderedNice

/-- **In nice diagrams** the curves without chords and with one chord are counted by the rigid
domains, for every structure. -/
theorem curveCount_eq_ncard_of_isNiceBordered [NeZero k] (L : AnalyticBorderedDiagram Z.reverse)
    (hS : IsNiceBordered S) {V : Set S.Surface} (hV : V ∈ 𝓝 S.puncture) {J : S.StructureFamily}
    (hJ : (J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, ℂ) S.Surface) ∈ S.structuresSplitOver V)
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hρ : ρs = [] ∨ ∃ c ∈ properChords Z, ρs = [{c}]) (x y : S.Generator) :
    S.curveCount J x y ρs = (rigidDomains S x y ρs).ncard := by
  refine curveCount_eq_ncard hV hJ fun n hn => ?_
  have ⟨C⟩ : Nonempty (Cell S x y ρs n) := by
    obtain rfl | ⟨c, hc, rfl⟩ := hρ
    exacts [BorderedRigid.nonempty_cell_nil L (Nat.pos_of_neZero k) hS hn,
      BorderedRigid.nonempty_cell_singleton L (Nat.pos_of_neZero k) hS hc.1 hc.2 hn]
  exact BorderedCells.exists_moduliSpace_eq_singleton C hn.2.1 hJ

/-- **Nice diagrams** that are identified off the punctures have the same generic modules. -/
theorem exists_hasGenericModule_of_isNiceBordered [NeZero k] (L : AnalyticBorderedDiagram Z.reverse)
    (hn : IsNiceBordered S) (hS : S.IsProvinciallyAdmissible) :
    ∃ M, ∀ T, Nonempty (EndMatch S T) → HasGenericModule M T := by
  obtain ⟨V, hV, hp, -, J, hJ, M, hM⟩ := exists_of_holdsForGenericStructure S
    (FloerTheory.Bordered.holdsForGenericStructure_typeA S hS)
  refine ⟨M, fun T ⟨e⟩ V' hV' hp' _ => ⟨univ, IsGδ.univ, dense_univ, fun J' _ M' hM' => ?_⟩⟩
  exact (e.isHomotopyEquivalent hn (e.isNiceBordered hn)
    (fun _ hρ => curveCount_eq_ncard_of_isNiceBordered L hn (hV.mem_nhds hp) hJ hρ)
    (fun _ hρ => curveCount_eq_ncard_of_isNiceBordered L (e.isNiceBordered hn) (hV'.mem_nhds hp')
      J'.2 hρ) hM hM').symm

/-- One module serves near the punctures of both diagrams. -/
def HaveNearModule (S T : AnalyticBorderedDiagram Z) : Prop :=
  ∃ M, HoldsNearPuncture (HasGenericModule M) S ∧ HoldsNearPuncture (HasGenericModule M) T

namespace HaveNearModule

/-- This is symmetric. -/
theorem symm (h : HaveNearModule S T) : HaveNearModule T S :=
  h.imp fun _ => And.symm

/-- It is transitive over provincially admissible diagrams. -/
theorem trans (h : HaveNearModule S T) (hT : T.IsProvinciallyAdmissible)
    (h' : HaveNearModule T U) : HaveNearModule S U := by
  obtain ⟨M, hS, hM⟩ := h
  obtain ⟨M', hM', hU⟩ := h'
  exact ⟨M', hS.mono fun _ h => h.congr (hM.hasGenericModule.isHomotopyEquivalent hT
    hM'.hasGenericModule), hU⟩

/-- The type A modules of the two diagrams are equivalent for generic structures. -/
theorem holdsForGenericStructure (h : HaveNearModule S T) :
    S.HoldsForGenericStructure fun J => T.HoldsForGenericStructure fun J' =>
      ∀ M M', S.IsTypeAModule J M → T.IsTypeAModule J' M' → M.IsHomotopyEquivalent M' := by
  obtain ⟨N, hS, hT⟩ := h
  intro V h₁ h₂ h₃
  obtain ⟨G, hG, hGd, hP⟩ := hS.hasGenericModule V h₁ h₂ h₃
  refine ⟨G, hG, hGd, fun J hJ V' h₁' h₂' h₃' => ?_⟩
  obtain ⟨G', hG', hGd', hP'⟩ := hT.hasGenericModule V' h₁' h₂' h₃'
  exact ⟨G', hG', hGd', fun J' hJ' M M' hM hM' => (hP J hJ M hM).trans (hP' J' hJ' M' hM').symm⟩

/-- Nice diagrams that are identified off the punctures have a common module. -/
theorem of_isNiceBordered [NeZero k] (L : AnalyticBorderedDiagram Z.reverse)
    (hn : IsNiceBordered S) (hS : S.IsProvinciallyAdmissible) (e : EndMatch S T) :
    HaveNearModule S T := by
  obtain ⟨M, hM⟩ := exists_hasGenericModule_of_isNiceBordered L hn hS
  exact ⟨M, ⟨univ, univ_mem, fun H f fa fb fc _ _ _ => hM H ⟨.ofSurfaceMatch f fa fb fc⟩⟩,
    ⟨univ, univ_mem, fun H f fa fb fc _ _ _ => hM H ⟨e.trans (.ofSurfaceMatch f fa fb fc)⟩⟩⟩

end HaveNearModule

end BorderedInvariance

end FurtherProofs

end
