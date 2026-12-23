/-
Relations between the vertices of a based manifold that hold along the steps between stages.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Bends.BendMap
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStagesJoined
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.SideLinks
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChainSteps.Proofs.PlacedBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.FloerSteps.Proofs.Sides
import Canon.Lemmas.FurtherProofs.FloerNaturality.GoodNecks.Proofs.SplitRegular

/-!
# Relations that hold between all vertices

The stages of two vertices of positive genus are joined by isotopies of the manifold, moves of
circles and bends, and bends are stabilisations with long necks.  So a relation between vertices
that is symmetric and transitive, that holds over one side and for images under isotopies, and that
leads along long necks and from each vertex to one of positive genus, holds between any two
vertices.

## Main definitions

* `FurtherProofs.FloerNaturality.IsVertexRelation R`: the relation holds along the steps.

## Main results

* `FurtherProofs.FloerNaturality.IsVertexRelation.rel`: it holds between any two vertices.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.MOV FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {n n' : FloerVertex X f s}
  {A B : Stage X.toClosed} {R : FloerVertex X f s → FloerVertex X f s → Prop}

/-- The relation `R` between vertices holds along the steps between their stages: it is symmetric
and transitive, holds over one side and for images under isotopies, and leads from each disc with
long necks to some vertex at their ends and from each vertex to one of positive genus. -/
structure IsVertexRelation (R : FloerVertex X f s → FloerVertex X f s → Prop) : Prop where
  symm : ∀ {n n'}, R n n' → R n' n
  trans : ∀ {n n' n''}, R n n' → R n' n'' → R n n''
  of_lowerBody_eq : ∀ {n n' : FloerVertex X f s}, 0 < n.diagram.genus →
    n.diagram.lowerBody = n'.diagram.lowerBody → R n n'
  of_isImage : ∀ {n n' : FloerVertex X f s} {d : BasedDiffeomorphism X X}, d.IsIsotopicToId →
    n.IsImage d n' → R n n'
  exists_of_hasLongNecks : ∀ {m : FloerVertex X f s}
    {z : OpenPartialHomeomorph m.diagram.Surface ℂ} {P : FloerVertex X f s → Prop},
      0 < m.diagram.genus → HasLongNecks m z P → ∃ m', P m' ∧ R m m'
  exists_pos : ∀ n : FloerVertex X f s, ∃ n', 0 < n'.diagram.genus ∧ R n n'

/-- The side of a vertex over a stage. -/
theorem side_of_isOver (hn : A.IsOver n.diagram) : n.side.carrier = A.side :=
  (MOV.interior_fst_eq n.diagram.isDiagram.complexStructure.isHeegaardSplitting).trans
    (by rw [hn.upperBody_eq, compl_compl])

namespace IsVertexRelation

variable (hR : IsVertexRelation R)
include hR

/-- Vertices over a stage and at the side of a carried one are related. -/
theorem of_isCarriedKeeping {A' : Stage X.toClosed}
    (h : Stage.IsCarriedKeeping (M := X.toClosed) {X.basepoint} A A') (hB : B.side = A'.side)
    (hn : A.IsOver n.diagram) (hn' : B.IsOver n'.diagram) : R n n' := by
  obtain ⟨Ψ, φ, hΨ, h0, hL, hφ, hside, hmap⟩ := h
  obtain ⟨d, hd, hiso, hs⟩ := exists_basedDiffeomorphism_of_family (s := s) hΨ h0 fun t =>
    (hL t).le (mem_image_of_mem _ (mem_singleton _))
  have hp := hn.push hs hφ (by rw [hd]; exact hside) (by rw [hd]; exact hmap)
  exact hR.trans (hR.of_isImage hiso (n.isImage_push hs))
    (hR.of_lowerBody_eq hp.isDiagramOverStage.genus_pos
      (by rw [hp.lowerBody_eq, hn'.lowerBody_eq, hB]))

/-- The sides of a bend off the basepoint have related vertices. -/
theorem exists_of_isBendIn {ψ : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))}
    (hg : 0 < n.diagram.genus) (hψ : IsBendIn ψ n.side.carrier n'.side.carrier)
    (hw : X.basepoint ∉ ψ.source) :
    ∃ m m' : FloerVertex X f s, m.side = n.side ∧ m'.side = n'.side ∧ R m m' := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨g, hg', hs⟩ := n.side.exists_isSplittingSet
  obtain ⟨H, M, hM, -⟩ := Canon.IsSplittingSet.exists_middleSurface (M := X.toClosed) hg' hs
  have hU : Canon.IsFlowMovable 3 (Canon.SplittingNode.mk H M).middle.lowSide n.side.carrier :=
    hM.symm
  have hN := (Link.IsFrontierSurface.of_isPlaced (n.stage hg).placed).genus_eq
    (N := Canon.SplittingNode.mk H M) hU
  obtain ⟨m, z, hm, hz, -⟩ := exists_hasLongNecks_of_isBendIn (f := f) (s := s) (hasGoodNecks X) hU
    (hN ▸ (n.isOver_stage hg).isDiagramOverStage.genus_pos) hψ hw
  obtain ⟨m', hm', h⟩ := hR.exists_of_hasLongNecks
    ((genus_eq_of_lowerBody_eq (lowerBody_eq_of_side_eq hm)).symm ▸ hg) hz
  exact ⟨m, m', hm, hm', h⟩

/-- Vertices over stages that differ by one move are related. -/
theorem of_isStepKeeping (h : Stage.IsStepKeeping (M := X.toClosed) {X.basepoint} A B)
    (hn : A.IsOver n.diagram) (hn' : B.IsOver n'.diagram) : R n n' := by
  have key : ∀ {P Q : Stage X.toClosed} {a b : FloerVertex X f s},
      Stage.IsCarriedKeeping (M := X.toClosed) {X.basepoint} P Q ∨ P.IsCircleStep Q ∨
        P.IsBendStep Q → P.IsOver a.diagram → Q.IsOver b.diagram → R a b := by
    rintro P Q a b (h | h | ⟨ψ, -, -, hψ, -, -, -, hw, -⟩) ha hb
    · exact hR.of_isCarriedKeeping h rfl ha hb
    · exact hR.of_lowerBody_eq ha.isDiagramOverStage.genus_pos
        (by rw [ha.lowerBody_eq, hb.lowerBody_eq, h.1])
    · rw [range_comp, ha.basepoint_eq, a.inclusion_basepoint, disjoint_singleton_right] at hw
      have hg := ha.isDiagramOverStage.genus_pos
      have hg' := hb.isDiagramOverStage.genus_pos
      have hab : IsBendIn ψ a.side.carrier b.side.carrier := by
        rw [side_of_isOver ha, side_of_isOver hb]
        exact ⟨hψ.1, hψ.2.1, hψ.2.2.1, hψ.2.2.2.1⟩
      obtain ⟨m, m', hm, hm', h⟩ := hR.exists_of_isBendIn hg hab hw
      exact hR.trans (hR.of_lowerBody_eq hg (lowerBody_eq_of_side_eq hm.symm))
        (hR.trans h (hR.symm (hR.of_lowerBody_eq hg' (lowerBody_eq_of_side_eq hm'.symm))))
  rcases h with h | h
  exacts [key h hn hn', hR.symm (key h hn' hn)]

/-- **The relation holds between any two vertices.** -/
theorem rel (n n' : FloerVertex X f s) : R n n' := by
  have hpaths : ∀ D : AnalyticDiagram X.orientation, (GenericPaths D).Nonempty :=
    FloerTheory.GenericPaths.nonempty_genericPaths
  obtain ⟨k, hg, h₁⟩ := hR.exists_pos n
  obtain ⟨k', hg', h₂⟩ := hR.exists_pos n'
  obtain ⟨A, B, A', B', hc, hs, hB, hc', hs', hB', ⟨-, hwB⟩, hj⟩ :=
    Stage.IsInvariant.exists_joinedAtPoint (M := X.toClosed)
      (D := AnalyticBridge.pointed k.diagram (by omega))
      (D' := AnalyticBridge.pointed k'.diagram (by omega)) (ι := k.diagram.inclusion)
      (ι' := k'.diagram.inclusion) (w := X.basepoint) (H₁ := k.diagram.lowerBody)
      (H₂ := k.diagram.upperBody) (H₁' := k'.diagram.lowerBody) (H₂' := k'.diagram.upperBody)
      (Stage.isInvariant_isStronglyAdmissibleFor (M := X.toClosed) X.orientation s) rfl
      k.diagram.isDiagram rfl k'.diagram.isDiagram (fun _ => k.inclusion_basepoint)
      fun _ => k'.inclusion_basepoint
  obtain ⟨m, hm, -⟩ := B.exists_vertex_over hB hwB f hpaths
  have key : ∃ m' : FloerVertex X f s, B'.IsOver m'.diagram ∧ R m m' := by
    clear hB' hs'
    induction hj with
    | refl => exact ⟨m, hm, hR.of_lowerBody_eq hm.isDiagramOverStage.genus_pos rfl⟩
    | @tail P Q _ hPQ ih =>
      obtain ⟨p, hp, h⟩ := ih
      obtain ⟨q, hq, -⟩ := Q.exists_vertex_over hPQ.2.1 hPQ.2.2 f hpaths
      exact ⟨q, hq, hR.trans h (hR.of_isStepKeeping hPQ.1 hp hq)⟩
  obtain ⟨m', hm', h⟩ := key
  exact hR.trans h₁ (hR.trans (hR.of_isCarriedKeeping hc hs.1 (k.isOver_stage hg) hm)
    (hR.trans h (hR.trans (hR.symm (hR.of_isCarriedKeeping hc' hs'.1 (k'.isOver_stage hg') hm'))
      (hR.symm h₂))))

end IsVertexRelation

end FurtherProofs.FloerNaturality

end
