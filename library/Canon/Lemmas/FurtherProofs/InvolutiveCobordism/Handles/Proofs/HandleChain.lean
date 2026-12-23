/-
Heegaard diagrams of sequences of surgeries.
-/
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.HandleDiagram
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.HandleStabilised
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.TwoHandleSequence

/-!
# Diagrams of sequences of surgeries

One-handles and stabilisations next to the basepoint commute.  So a sequence of surgeries on framed
zero-spheres, followed by surgeries on framed circles, is read on one surface: after stabilisations
the diagram of the first manifold gets one-handles, and then its upper circles are exchanged.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_isHandleChain_isSurgeryChain`: the diagrams of the
  sequence.
-/

noncomputable section

open Set Metric Topology

namespace FurtherProofs.InvolutiveCobordism

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.OneHandle RibbonDiagrams

variable {D D' E E' : PointedDiagram} {k l r : ℕ}

/-- Only the ends up to level diagrams matter. -/
theorem IsNearHandle.congr (hk : D.k = 1) (h : IsNearHandle D E) (hD : AreLevel D D')
    (hE : AreLevel E E') : IsNearHandle D' E' := by
  obtain ⟨E'', h''⟩ := exists_isNearHandle (hD.k_eq.symm.trans hk)
  obtain ⟨c, hc, hdis, m, hm, hl⟩ := id h''
  exact ⟨c, hc, hdis, m, hm, hl.trans ((h.areLevel hk hD h'').symm.trans hE)⟩

/-- One-handles and stabilisations next to the basepoint commute. -/
theorem IsNearHandle.isNearStabilisation (hk : D.k = 1) (h : IsNearHandle D E)
    (hD : IsNearStabilisation D D') (hE : IsNearStabilisation E E') : IsNearHandle D' E' := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  let m : Fin D.k := ⟨0, by omega⟩
  -- a disc next to the basepoint, off a neighbourhood of it
  obtain ⟨c₀, hc₀, hdis₀, -, hm₀⟩ := exists_nearCoordinates D m isClosed_empty (empty_disjoint _)
  rw [union_empty] at hm₀
  set R := connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)
  have hpw : c₀.point 0 ≠ D.w m := fun h =>
    disjoint_left.1 hdis₀ (c₀.point_mem 0) (.inr ⟨m, h.symm⟩)
  obtain ⟨W, W', hW, hW', hpW, hwW', hWW'⟩ := t2_separation hpw
  have hR : IsOpen R := (isClosed_iUnion_of_finite fun j =>
    (D.isClosed_circles j).1.union (D.isClosed_circles j).2).isOpen_compl.connectedComponentIn
  obtain ⟨c, hcp, hc, hcs⟩ := exists_coordinates (hR.inter hW) ⟨hm₀, hpW⟩
  have hs : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) :=
    disjoint_left.2 fun x hx h => by
      obtain ⟨h1, h2⟩ := hcs hx
      rcases h with h | ⟨m', rfl⟩
      · exact connectedComponentIn_subset _ _ h1 (iUnion_union_distrib _ _ ▸ h)
      · exact disjoint_left.1 hWW' h2 (hs.elim m m' ▸ hwW')
  -- another disc, off the first one
  obtain ⟨c', hc', hdis', hcc', hm'⟩ := exists_nearCoordinates D m hW'.isClosed_compl
    (disjoint_left.2 fun x hx ⟨m', hm'⟩ => hx (hm' ▸ hs.elim m m' ▸ hwW'))
  have hcc : Disjoint (c.coord 0).source (c'.coord 0).source := disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 hcc' hx' fun h => disjoint_left.1 hWW' (hcs hx).2 h
  have hm : c.point 0 ∈ R := (hcs (c.point_mem 0)).1
  have hm'' : c'.point 0 ∈ R :=
    connectedComponentIn_mono _ (compl_subset_compl.2 subset_union_left) hm'
  obtain ⟨E₁, hE₁, hDE⟩ :=
    exists_isNearStabilisation_oneHandleDiagram hc hdis hc' hdis' hcc hm hm''
  have h1 : IsNearHandle D (oneHandleDiagram D c hc hdis) := ⟨c, hc, hdis, m, hm, .refl _⟩
  have h2 : AreLevel (oneHandleDiagram D c hc hdis) E := h1.areLevel hk (.refl D) h
  have hk₁ : (modelDiagram D c' hc' hdis').k = 1 := hk
  have hk₂ : (oneHandleDiagram D c hc hdis).k = 1 := hk
  exact hDE.congr hk₁ (IsNearStabilisation.areLevel hk (.refl D)
    (isNearStabilisation_modelDiagram hc' hdis' hm'') hD)
    (IsNearStabilisation.areLevel hk₂ h2 hE₁ hE)

/-- A one-handle has as many basepoints. -/
theorem IsNearHandle.k_eq (h : IsNearHandle D E) : D.k = E.k := by
  obtain ⟨c, hc, hdis, m, hm, hl⟩ := h
  exact hl.k_eq

/-- One-handles and several stabilisations commute. -/
theorem IsNearHandle.isStabilisedLevel (hk : D.k = 1) (h : IsNearHandle D E)
    (hD : IsStabilisedLevel r D D') (hE : IsStabilisedLevel r E E') : IsNearHandle D' E' := by
  induction r generalizing D E with
  | zero => exact h.congr hk hD hE
  | succ r ih =>
    obtain ⟨D₁, hD₁, hD⟩ := hD
    obtain ⟨E₁, hE₁, hE⟩ := hE
    exact ih (hD₁.k_eq.symm.trans hk) (h.isNearStabilisation hk hD₁ hE₁) hD hE

/-- One-handles, `k` of them, lead from `D` to `E` through diagrams of connected
three-manifolds. -/
def IsHandleChain : ℕ → PointedDiagram → PointedDiagram → Prop
  | 0, D, E => AreLevel D E
  | k + 1, D, E => ∃ D', IsNearHandle D D' ∧ (∃ N, IsBasedDiagramOf N D') ∧ IsHandleChain k D' E

/-- **One-handles followed by two-handles.**  From a stabilisation of any diagram of a manifold,
one-handles and surgery steps lead to a diagram of the result of surgeries on framed zero-spheres
followed by surgeries on framed knots. -/
theorem exists_isHandleChain_isSurgeryChain {Y Z M : BordismB.ClosedOrientedManifold 3}
    (h : IsSurgerySequence IsOneHandleSurgery k Y Z)
    (h' : IsSurgerySequence IsTwoHandleSurgery l Z M) (hD : IsBasedDiagramOf Y D) :
    ∃ r D' E F, IsStabilisedLevel r D D' ∧ IsBasedDiagramOf Y D' ∧ IsHandleChain k D' E ∧
      IsSurgeryChain l E F ∧ IsBasedDiagramOf M F := by
  induction k generalizing Y D with
  | zero =>
    obtain ⟨r, D', F, hr, hF, hM⟩ := exists_isSurgeryChain h' (hD.of_diffeomorphic h)
    obtain ⟨D'', hD'', hr'⟩ := exists_isStabilisedLevel_isBasedDiagramOf r hD
    exact ⟨r, D'', D', F, hr', hD'', hr'.areLevel hD.2.1 (.refl D) hr, hF, hM⟩
  | succ k ih =>
    obtain ⟨Y', hY', h⟩ := h
    obtain ⟨E₁, hE₁, hb⟩ := exists_isNearHandle_isBasedDiagramOf hY' hD
    obtain ⟨r, D₁, E, F, hr, hb₁, hE, hF, hM⟩ := ih h hb
    obtain ⟨D', hD', hr'⟩ := exists_isStabilisedLevel_isBasedDiagramOf r hD
    exact ⟨r, D', E, F, hr', hD', ⟨D₁, hE₁.isStabilisedLevel hD.2.1 hr' hr, ⟨Y', hb₁⟩, hE⟩, hF, hM⟩

end FurtherProofs.InvolutiveCobordism
