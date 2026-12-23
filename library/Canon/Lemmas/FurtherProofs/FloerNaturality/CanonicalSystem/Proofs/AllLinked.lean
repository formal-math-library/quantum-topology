/-
Any two vertices of a based manifold have a naturality map.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.SphereEdge
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.VertexRelation
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerTheory.Naturality.ContinuationFamilies

/-!
# All vertices have naturality maps

The stages of two vertices of positive genus are joined by isotopies of the manifold, moves of
circles and bends.  Vertices over one side are linked on their surface, the generators of a vertex
are those of its images under isotopies, and every bend has the chain map of a stabilisation.  So
any two vertices have a naturality map.

## Main definitions

* `FurtherProofs.FloerNaturality.AreJoined`: a naturality map is a homotopy equivalence.

## Main results

* `FurtherProofs.FloerNaturality.exists_isNaturalityMap`: any two vertices have such a map.
-/

open Set HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FurtherTheory.FloerNaturality.Placement StatementNotions
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' n'' : FloerVertex X f s}

/-- A naturality map between the complexes of the vertices is a homotopy equivalence. -/
def AreJoined (n n' : FloerVertex X f s) : Prop :=
  ∃ φ ψ, IsNaturalityMap n n' φ ∧ n.IsHomotopyInverse n' φ ψ

namespace AreJoined

/-- The relation is symmetric. -/
theorem symm (h : AreJoined n n') : AreJoined n' n :=
  let ⟨φ, ψ, hφ, hψ⟩ := h
  ⟨ψ, φ, hφ.symm ψ hψ, hψ.symm⟩

/-- The relation is transitive. -/
theorem trans (h : AreJoined n n') (h' : AreJoined n' n'') : AreJoined n n'' :=
  let ⟨_, _, hφ, hψ⟩ := h
  let ⟨_, _, hφ', hψ'⟩ := h'
  ⟨_, _, hφ.trans hφ', hψ.comp hψ'⟩

/-- Vertices of positive genus over one side are joined. -/
theorem of_lowerBody_eq (hg : 0 < n.diagram.genus)
    (h : n.diagram.lowerBody = n'.diagram.lowerBody) : AreJoined n n' :=
  let ⟨φ, ψ, hφ, hψ⟩ := areSurfaceLinked_of_lowerBody_eq hg h
  ⟨φ, ψ, hφ.isNaturalityMap, hψ⟩

/-- **A vertex and its image** under an isotopy are joined. -/
theorem of_isImage {d : BasedDiffeomorphism X X} (hd : d.IsIsotopicToId) (h : n.IsImage d n') :
    AreJoined n n' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨e, he, hc⟩ := exists_equiv_matchingMap (pushesForward_of_isIsotopicToId hd s) hk
  exact ⟨_, _, .diffeomorphism d hd k hk _ (he ▸ hc.homotopic),
    isEquivariantHomotopyInverse_of_equiv hc⟩

/-- **The ends of a stabilisation** with a chain map are joined. -/
theorem of_isStabilisationChainMap {K : StabilisationDatum n.diagram n.path} {ε : ℝ}
    {J' : n'.diagram.StructurePath} (hs : n.diagram.IsAdmissibleFor Flavour.minus s)
    (hgen : K.IsGeneralPosition s) (hlong : IsLongNeck K ε s J')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsStabilisationChainMap n n' K ε J' φ) :
    AreJoined n n' :=
  let ⟨ψ, hψ⟩ := exists_isHomotopyInverse_of_isStabilisationChainMap hlong hφ
  ⟨φ, ψ, .stabilisation K hs hgen ε J' hlong.1 hlong φ hφ, hψ⟩

/-- **Discs with long necks** lead to joined vertices. -/
theorem exists_of_hasLongNecks {m : FloerVertex X f s}
    {z : OpenPartialHomeomorph m.diagram.Surface ℂ} {P : FloerVertex X f s → Prop}
    (h : HasLongNecks m z P) : ∃ m', P m' ∧ AreJoined m m' := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hzm, hz, hdisj, hnear, hadm, hgen, -, hε⟩ := h
  obtain ⟨ε, m', hd, J', hP, -, hlong, hJ⟩ := hε.exists
  have hr := FloerTheory.GenericPaths.isRegular_of_mem hd m'.mem_generic
  obtain ⟨T, L, hL, hreg⟩ := FloerTheory.ContinuationEdge.exists_isRegularStripFamily' m'.diagram hd
    hJ.1 hJ.2 hr.1 hr.2
  obtain ⟨φ, hφ⟩ := exists_isStabilisationChainMap hlong hL hreg
  exact ⟨m', hP, of_isStabilisationChainMap hadm hgen hlong hφ⟩

/-- **Every vertex is joined to one of positive genus.** -/
theorem exists_pos (n : FloerVertex X f s) :
    ∃ n' : FloerVertex X f s, 0 < n'.diagram.genus ∧ AreJoined n n' := by
  rcases Nat.eq_zero_or_pos n.diagram.genus with h | h
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨n', K, ε, J', h0, hs, hgen, -, hlong, hconst⟩ :=
      exists_stabilisation_of_genus_eq_zero FloerTheory.GenericPaths.nonempty_genericPaths n h
    have hr := FloerTheory.GenericPaths.isRegular_of_mem (by omega) n'.mem_generic
    obtain ⟨T, L, hL, hreg⟩ := FloerTheory.ContinuationEdge.exists_isRegularStripFamily' n'.diagram
      (by omega) hlong.2.1 (fun x y φ u hu ⟨t, ht⟩ => absurd (hconst x y φ u hu t) ht) hr.1 hr.2
    obtain ⟨φ, hφ⟩ := exists_isStabilisationChainMap hlong hL hreg
    exact ⟨n', h0, of_isStabilisationChainMap hs hgen hlong hφ⟩
  · exact ⟨n, h, of_lowerBody_eq h rfl⟩

end AreJoined

/-- **Being joined is a relation along the steps** between the stages of vertices. -/
theorem isVertexRelation_areJoined : IsVertexRelation (AreJoined (f := f) (s := s)) where
  symm := AreJoined.symm
  trans := AreJoined.trans
  of_lowerBody_eq := .of_lowerBody_eq
  of_isImage := .of_isImage
  exists_of_hasLongNecks _ := AreJoined.exists_of_hasLongNecks
  exists_pos := AreJoined.exists_pos

/-- **Any two vertices have a naturality map.** -/
theorem exists_isNaturalityMap (n n' : FloerVertex X f s) : ∃ φ, IsNaturalityMap n n' φ :=
  let ⟨φ, _, hφ, _⟩ := isVertexRelation_areJoined.rel n n'
  ⟨φ, hφ⟩

end FurtherProofs.FloerNaturality

end
