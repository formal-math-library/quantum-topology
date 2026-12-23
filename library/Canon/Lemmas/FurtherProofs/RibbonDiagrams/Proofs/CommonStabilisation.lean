/-
Diagrams of one manifold have a common stabilisation next to the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesOfDiagrams
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.NearStabilisation

/-!
# Common stabilisations

Any two diagrams with one basepoint of a connected three-manifold become level after stabilisations
next to the basepoint (Reidemeister and Singer).  A stabilised diagram is determined by the number
of stabilisations up to level diagrams, so the sequence of moves between two diagrams can be
straightened.

## Main definitions

* `FurtherProofs.RibbonDiagrams.IsStabilisedLevel r D D'`: `D'` is level with an `r`-fold
  stabilisation of `D` next to the basepoint.

## Main results

* `FurtherProofs.RibbonDiagrams.exists_common_stabilisation`: two diagrams of a manifold.
-/

noncomputable section

open Set Function Topology Metric Canon
open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Stab

/-- The diagram `D'` is level with an `r`-fold stabilisation of `D` next to the basepoint. -/
def IsStabilisedLevel : ℕ → PointedDiagram → PointedDiagram → Prop
  | 0, D, D' => AreLevel D D'
  | r + 1, D, D' => ∃ E, IsNearStabilisation D E ∧ IsStabilisedLevel r E D'

variable {D D' D₁ D₁' E E' : PointedDiagram} {r s : ℕ}

/-- Level diagrams have as many basepoints. -/
theorem AreLevel.k_eq (h : AreLevel D D') : D.k = D'.k := by
  obtain ⟨-, φ, -, hw, -⟩ := h
  exact k_eq_of_image φ.injective.injOn hw

/-- A diagram with one basepoint has a stabilisation next to it. -/
theorem exists_isNearStabilisation (hk : D.k = 1) : ∃ E, IsNearStabilisation D E := by
  obtain ⟨c, hc, hdis, -, hm⟩ := exists_nearCoordinates D (⟨0, by omega⟩ : Fin D.k)
    isClosed_empty (empty_disjoint _)
  rw [union_empty] at hm
  exact ⟨_, isNearStabilisation_modelDiagram hc hdis hm⟩

/-- Stabilising changes neither the number of basepoints. -/
theorem IsStabilisedLevel.k_eq (h : IsStabilisedLevel r D D') : D.k = D'.k := by
  induction r generalizing D with
  | zero => exact AreLevel.k_eq h
  | succ r ih =>
    obtain ⟨E, hE, h⟩ := h
    exact hE.k_eq.trans (ih h)

/-- Stabilisations exist any number of times. -/
theorem exists_isStabilisedLevel (r : ℕ) (hk : D.k = 1) : ∃ E, IsStabilisedLevel r D E := by
  induction r generalizing D with
  | zero => exact ⟨D, .refl D⟩
  | succ r ih =>
    obtain ⟨E, hE⟩ := exists_isNearStabilisation hk
    obtain ⟨F, hF⟩ := ih (hE.k_eq.symm.trans hk)
    exact ⟨F, E, hE, hF⟩

/-- **Stabilisations of level diagrams, equally many times, are level.** -/
theorem IsStabilisedLevel.areLevel (hk : D.k = 1) (h : AreLevel D D')
    (h₁ : IsStabilisedLevel r D D₁) (h₁' : IsStabilisedLevel r D' D₁') : AreLevel D₁ D₁' := by
  induction r generalizing D D' with
  | zero => exact (AreLevel.symm h₁).trans (h.trans h₁')
  | succ r ih =>
    obtain ⟨E, hE, h₁⟩ := h₁
    obtain ⟨E', hE', h₁'⟩ := h₁'
    exact ih (hE.k_eq.symm.trans hk) (hE.areLevel hk h hE') h₁ h₁'

/-- Only the diagrams up to level ones matter. -/
theorem IsStabilisedLevel.congr (hk : D.k = 1) (h : IsStabilisedLevel r D D₁)
    (hD : AreLevel D D') (hD₁ : AreLevel D₁ D₁') : IsStabilisedLevel r D' D₁' := by
  induction r generalizing D D' with
  | zero => exact (AreLevel.symm hD).trans (AreLevel.trans h hD₁)
  | succ r ih =>
    obtain ⟨E, hE, h⟩ := h
    obtain ⟨E', hE'⟩ := exists_isNearStabilisation (hD.k_eq.symm.trans hk)
    exact ⟨E', hE', ih (hE.k_eq.symm.trans hk) h (hE.areLevel hk hD hE')⟩

/-- Stabilisations add up. -/
theorem IsStabilisedLevel.add (hk : D.k = 1) (h : IsStabilisedLevel r D E)
    (h' : IsStabilisedLevel s E E') : IsStabilisedLevel (s + r) D E' := by
  induction r generalizing D with
  | zero => exact h'.congr (h.k_eq.symm.trans hk) (AreLevel.symm h) (.refl _)
  | succ r ih =>
    obtain ⟨F, hF, h⟩ := h
    exact ⟨F, hF, ih (hF.k_eq.symm.trans hk) h⟩

/-- The two diagrams have a common stabilisation next to the basepoint. -/
def AreStablyLevel (D D' : PointedDiagram) : Prop :=
  ∃ r s E, IsStabilisedLevel r D E ∧ IsStabilisedLevel s D' E

/-- Having a common stabilisation is transitive. -/
theorem AreStablyLevel.trans {D'' : PointedDiagram} (hk : D.k = 1) (h : AreStablyLevel D D')
    (h' : AreStablyLevel D' D'') : AreStablyLevel D D'' := by
  obtain ⟨r, s, E, hr, hs⟩ := h
  obtain ⟨s', t, E', hs', ht⟩ := h'
  have hkE : E.k = 1 := hr.k_eq.symm.trans hk
  have hk' : D'.k = 1 := hs.k_eq.trans hkE
  have hkE' : E'.k = 1 := hs'.k_eq.symm.trans hk'
  have hk'' : D''.k = 1 := ht.k_eq.trans hkE'
  obtain ⟨F, hF⟩ := exists_isStabilisedLevel s' hkE
  obtain ⟨F', hF'⟩ := exists_isStabilisedLevel s hkE'
  have h1 := hs.add hk' hF
  have h2 := hs'.add hk' hF'
  rw [add_comm] at h2
  exact ⟨s' + r, s + t, F, hr.add hk hF,
    (ht.add hk'' hF').congr hk'' (.refl _) (h2.areLevel hk' (.refl _) h1)⟩

/-- Having a common stabilisation is symmetric. -/
theorem AreStablyLevel.symm (h : AreStablyLevel D D') : AreStablyLevel D' D :=
  let ⟨r, s, E, hr, hs⟩ := h
  ⟨s, r, E, hs, hr⟩

/-- Level diagrams have a common stabilisation. -/
theorem AreLevel.areStablyLevel (h : AreLevel D D') : AreStablyLevel D D' :=
  ⟨0, 0, D', h, .refl D'⟩

/-- A diagram has a common stabilisation with its stabilisations. -/
theorem IsNearStabilisation.areStablyLevel (h : IsNearStabilisation D D') : AreStablyLevel D D' :=
  ⟨1, 0, D', ⟨D', h, .refl D'⟩, .refl D'⟩

variable {M : Canon.ClosedOrientedManifold 3}

/-- Carrying a stage along and moving its circles leads to a level diagram. -/
theorem areLevel_of_isCarried_or_isCircleStep {A B : Stage M}
    (h : Stage.IsCarried A B ∨ Stage.IsCircleStep A B) : AreLevel A.diagram B.diagram := by
  rcases h with ⟨F, φ, -, hφ, -, -⟩ | ⟨-, e, -, hw, hc⟩
  · exact areLevel_of_isPointedDiffeomorphism A.k_eq_one B.k_eq_one hφ
  · rcases hc with ⟨hl, hu⟩ | hc
    · exact areLevel_of_isIsotopic A.k_eq_one B.k_eq_one
        ⟨e, hw, image_empty _, by simpa using hl, by simpa using hu⟩
    · exact areLevel_of_isHandleslide A.k_eq_one B.k_eq_one
        ⟨e, hw, image_empty _, by simpa using hc⟩

/-- A bend stabilises next to the basepoint. -/
theorem isNearStabilisation_of_isBendStep {A B : Stage M} (h : Stage.IsBendStep A B) :
    IsNearStabilisation A.diagram B.diagram := by
  obtain ⟨ψ, q, f, -, -, -, -, -, ⟨m, hm⟩, -, hf, hw, -⟩ := h
  exact ⟨q, f, m, hf, hw.symm, hm⟩

/-- A move of stages leads to diagrams with a common stabilisation. -/
theorem areStablyLevel_of_isStep {A B : Stage M} (h : Stage.IsStep A B) :
    AreStablyLevel A.diagram B.diagram := by
  have key : ∀ {A B : Stage M}, Stage.IsElementaryStep A B →
      AreStablyLevel A.diagram B.diagram := fun h =>
    (or_assoc.2 h).elim (fun h => (areLevel_of_isCarried_or_isCircleStep h).areStablyLevel)
      fun h => (isNearStabilisation_of_isBendStep h).areStablyLevel
  exact h.elim key fun h => (key h).symm

/-- **Two diagrams of a connected manifold have a common stabilisation** next to the basepoint. -/
theorem exists_common_stabilisation [ConnectedSpace M.carrier] (hk : D.k = 1)
    (hD : D.IsDiagramOf (_root_.Manifold.Orientation.ofOther M.orientation)) (hk' : D'.k = 1)
    (hD' : D'.IsDiagramOf (_root_.Manifold.Orientation.ofOther M.orientation)) :
    AreStablyLevel D D' := by
  obtain ⟨H₁, H₂, ι, h⟩ := hD
  obtain ⟨H₁', H₂', ι', h'⟩ := hD'
  obtain ⟨-, hj⟩ := Stage.isInvariant_isAdmissible.areJoined_ofDiagram (Q := fun _ => True)
    (fun _ _ => trivial) (fun _ _ => trivial) hk h hk' h' trivial trivial
  suffices key : ∀ X, Relation.ReflTransGen (fun X Y : Stage M => X.IsStep Y ∧ True)
      (Stage.ofDiagram hk h) X → AreStablyLevel D X.diagram from key _ hj
  intro X hX
  induction hX with
  | refl => exact (AreLevel.refl D).areStablyLevel
  | tail _ hs ih => exact ih.trans hk (areStablyLevel_of_isStep hs.1)

end FurtherProofs.RibbonDiagrams

end
