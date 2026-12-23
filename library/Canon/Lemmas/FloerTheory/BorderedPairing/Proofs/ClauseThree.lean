/-
The last clause of the pairing theorem from invariance and nice diagrams.
-/
import Canon.Lemmas.BorderedFloer.BoxTensor.Representatives
import Canon.Lemmas.BorderedFloer.Gluing.Admissible
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.GluedIsDiagramOf
import Canon.Lemmas.FloerTheory.BorderedPairing.Proofs.NicePairing
import Canon.Lemmas.FloerTheory.HatInvariance.Proofs.Closed
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Grid.SomePath

/-!
# The pairing of representatives

The representatives of the two invariants are those of admissible nice diagrams, whose box tensor
product is the hat complex of the glued diagram, and by invariance of the closed hat complex that
of every admissible diagram of the glued manifold.  So the last clause of the pairing theorem
follows from the invariance of the two modules, their existence for generic structures and the
existence of admissible nice diagrams.

## Main results

* `FloerTheory.BorderedPairing.connectedSpace_of_gluing`: the glued manifold is connected.
* `FloerTheory.BorderedPairing.holdsForGenericPath_boxDifferential`: the clause from its inputs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {W : PointedMatchedCircle k} {Y₁ : Type*} [TopologicalSpace Y₁] [T2Space Y₁]
  [ChartedSpace (EuclideanHalfSpace 3) Y₁] [IsManifold (𝓡∂ 3) ∞ Y₁]
  {o₁ : Manifold.Orientation (𝓡∂ 3) Y₁} {φ₁ : W.reverse.Surface → Y₁} {Y₂ : Type*}
  [TopologicalSpace Y₂] [T2Space Y₂] [ChartedSpace (EuclideanHalfSpace 3) Y₂]
  [IsManifold (𝓡∂ 3) ∞ Y₂] {o₂ : Manifold.Orientation (𝓡∂ 3) Y₂} {φ₂ : W.Surface → Y₂}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {j₁ : Y₁ → Y} {j₂ : Y₂ → Y}

omit [T2Space Y] [CompactSpace Y] in
/-- Two connected pieces glued along a surface form a connected manifold. -/
theorem connectedSpace_of_gluing (hj : IsBorderedGluing o₁ φ₁ o₂ φ₂ oY j₁ j₂) :
    ConnectedSpace Y := by
  have := hj.bordered.1.connectedSpace
  have := hj.bordered.2.connectedSpace
  let p : W.Surface := PointedMatchedCircle.Surface.mk ⟨0, by simp⟩
  have he : j₁ (φ₁ (PointedMatchedCircle.Surface.conj W p)) = j₂ (φ₂ p) :=
    (hj.eq_iff _ _).2 ⟨p, rfl, rfl⟩
  rw [connectedSpace_iff_univ, ← hj.union_eq_univ]
  exact (isConnected_range hj.isEmbedding_left.continuous).union
    ⟨j₂ (φ₂ p), ⟨_, he⟩, mem_range_self _⟩
    (isConnected_range hj.isEmbedding_right.continuous)

/-- **The last clause of the pairing theorem from its inputs**: the invariance of the modules,
their existence for generic structures, and admissible nice diagrams of the two manifolds. -/
theorem holdsForGenericPath_boxDifferential (hj : IsBorderedGluing o₁ φ₁ o₂ φ₂ oY j₁ j₂)
    (hinvA : TypeAInvariant o₁ φ₁) (hinvD : TypeDInvariant o₂ φ₂)
    (hA : ∀ H : AnalyticBorderedDiagram W.reverse, H.IsProvinciallyAdmissible →
      H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M)
    (hD : ∀ H : AnalyticBorderedDiagram W, H.IsProvinciallyAdmissible →
      H.HoldsForGenericStructure fun J => ∃ N, H.IsTypeDStructure J N)
    (hnice₁ : ∃ H : AnalyticBorderedDiagram W.reverse,
      H.Represents o₁ φ₁ ∧ H.IsAdmissible ∧ IsNiceBordered H ∧ 1 ≤ H.genus)
    (hnice₂ : ∃ H : AnalyticBorderedDiagram W,
      H.Represents o₂ φ₂ ∧ H.IsAdmissible ∧ IsNiceBordered H ∧ 1 ≤ H.genus)
    (M : AInfinityModule (borderedDGA W.reverse)) (N : TypeDStructure (borderedDGA W.reverse))
    (hM : IsTypeARepresentative o₁ φ₁ M) (hN : IsTypeDRepresentative o₂ φ₂ N)
    (hb : M.IsBounded ∨ N.IsBounded) (D : AnalyticDiagram oY) (hDadm : D.IsAdmissible) :
    D.HoldsForGenericPath fun J =>
      IsChainHomotopyEquivalent (D.hatBoundaryMap J) (boxDifferential M N) := by
  have := connectedSpace_of_gluing hj
  obtain ⟨H₁, hr₁, ha₁, hn₁, hg₁⟩ := hnice₁
  obtain ⟨H₂, hr₂, ha₂, hn₂, hg₂⟩ := hnice₂
  have hp₁ : H₁.IsProvinciallyAdmissible := fun n hn _ => ha₁ n hn
  have hp₂ : H₂.IsProvinciallyAdmissible := fun n hn _ => ha₂ n hn
  have hd : 0 < H₁.genus + H₂.genus := by omega
  obtain ⟨J₁, J₂, M₀, N₀, hs₁, hs₂, hM₀, hM₀b, hN₀, hN₀b, hglued⟩ :=
    exists_nice_pairing hd hn₁ hn₂ (by omega) ha₁ ha₂ (hinvA H₁ H₁ hr₁ hp₁ hr₁ hp₁)
      (hinvD H₂ H₂ hr₂ hp₂ hr₂ hp₂) (hA H₁ hp₁) (hD H₂ hp₂)
  have hMr : IsTypeARepresentative o₁ φ₁ M₀ := ⟨H₁, hr₁, hp₁, fun V h₁ h₂ h₃ => by
    obtain ⟨G, hG, hGd, hP⟩ := holdsForGenericStructure_and H₁ (hA H₁ hp₁) hs₁ V h₁ h₂ h₃
    exact ⟨G, hG, hGd, fun J hJ =>
      let ⟨⟨M', hM'⟩, e⟩ := hP J hJ
      ⟨M', hM', e M₀ M' hM₀ hM'⟩⟩⟩
  have hNr : IsTypeDRepresentative o₂ φ₂ N₀ := ⟨H₂, hr₂, hp₂, fun V h₁ h₂ h₃ => by
    obtain ⟨G, hG, hGd, hP⟩ := holdsForGenericStructure_and H₂ (hD H₂ hp₂) hs₂ V h₁ h₂ h₃
    exact ⟨G, hG, hGd, fun J hJ =>
      let ⟨⟨N', hN'⟩, e⟩ := hP J hJ
      ⟨N', hN', e N₀ N' hN₀ hN'⟩⟩⟩
  obtain ⟨A⟩ := Diag.nonempty_analyticData (gluedDiagram H₁ H₂ hd)
  obtain ⟨U, hUo, hU, G, hG, hGd, hclosed⟩ :=
    HatInvariance.holdsForGenericPath_isChainHomotopyEquivalent D hDadm (gluedDiagram H₁ H₂ hd)
      rfl (isDiagramOf_gluedDiagram hj hr₁ hr₂ hd)
      (isAdmissible_gluedDiagram H₁ H₂ hd ha₁ hp₂) A
  refine ⟨U, hUo, hU, G, hG, hGd, fun J hJ => ?_⟩
  obtain ⟨S, hS, hSd, hboth⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall
    (P := fun i : Bool => cond i
      (fun J' => IsChainHomotopyEquivalent (D.hatBoundaryMap J.1)
        ((gluedDiagram H₁ H₂ hd).hatDifferential J'))
      fun J' => IsChainHomotopyEquivalent ((gluedDiagram H₁ H₂ hd).hatDifferential J')
        (boxDifferential M₀ N₀))
    (Bool.forall_bool.2 ⟨hglued A, hclosed J hJ⟩)
  obtain ⟨J', hJ'⟩ := Grid.exists_of_holdsForGenericPath A.toNearlySymmetricData
    (P := fun J' => ∀ i : Bool, cond i
      (fun J' => IsChainHomotopyEquivalent (D.hatBoundaryMap J.1)
        ((gluedDiagram H₁ H₂ hd).hatDifferential J'))
      (fun J' => IsChainHomotopyEquivalent ((gluedDiagram H₁ H₂ hd).hatDifferential J')
        (boxDifferential M₀ N₀)) J') ⟨S, hS, hSd, hboth⟩
  exact isChainHomotopyEquivalent_of_representatives hinvA hinvD hM hN hb hMr hNr hM₀b hN₀b
    ((hJ' true).trans (hJ' false))

end FloerTheory.BorderedPairing
