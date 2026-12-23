/-
The two families of a step bound discs in one piece of a filling.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.ISO.PairDomains
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.LevelEmbedding
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.DiscPairs
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.SmoothHeegaard

/-!
# The pair of two steps in a filling

In the filling of slope `N / q` the surface splits the new solid torus with the tunnels from the
exterior, and the circles of both families of a step bound discs in the first.  As they meet twice
at every index and in no other points, they are joined to two waves off every point off them, so
the hat differential of their pair vanishes for generic paths.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.isJoinedToWaves`: the families are joined to waves.
* `KnotFloer.SurgeryFormula.IsStepSystem.holdsForGenericPath_hatDifferential_eq_zero`: the
  differential of their pair.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer
open FloerAnalysis.Isotopy (wave periodic_wave contDiff_wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsStepSystem

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φT : Fin t → E3 → Y} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b' b η : ℝ}
  {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M}
  (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
  (h : SurfaceCollar oY T φT oX C) (hφ : IsTunnelCharts T.closedTube φT)
  (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φT))
  (hM : IsOrientedDehnSurgery oY T (fun _ => N) (fun _ => (q : ℤ)) oM)

include D h hφ hH hM

/-- **The families of a step are joined to waves** off every point off both. -/
theorem isJoinedToWaves {x : S}
    (hx : x ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ)) :
    IsJoinedToWaves {x} (waveFamily F v' γ') (waveFamily F v γ) := by
  have := F.isOfType.compactSpace
  obtain ⟨u, w, huw⟩ := D.upper.strands.coprime
  obtain ⟨Fl⟩ := Filling.nonempty_of_isOrientedDehnSurgery hM (r := -u) (s := w)
    (show w * N - (q : ℤ) * (-u) = 1 by linarith)
  have hs := (Fl.isSmoothHeegaardSplitting hφ hH).symm
  have hsplit := Bridge.isHeegaardSplitting_of_smooth hs
  have := hsplit.compactSpace
  have := hsplit.connectedSpace
  let M' : Canon.ClosedOrientedManifold 3 := { carrier := M, orientation := oM.toOther }
  have : ConnectedSpace M'.carrier := inferInstanceAs (ConnectedSpace M)
  have hι := isSmoothEmbedding_level_comp (h.isLocalDiffeomorph_comp Fl) (h.injective_comp Fl) Φ
  have hrange : range (level (Fl.extend ∘ C) ∘ Φ) = Fl.upperBody φT ∩ Fl.lowerBody φT := by
    rw [range_comp, show range ⇑Φ = univ from Φ.toEquiv.range_eq_univ, image_univ,
      h.range_level_comp Fl hφ, inter_comm]
  have hdisc : ∀ {u : ℝ × ℝ} {c : Circle → S} {b₁ : ℝ} {L₁ : ℤ → ℝ → ℝ},
      IsFractionalSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b₁ η L₁ c →
      ∀ k, MOV.BoundsDiscIn (Fl.upperBody φT)
        ((level (Fl.extend ∘ C) ∘ Φ) ∘ waveFamily F u c k) := fun {u _ _ _} E k =>
    E.exists_upperDisc h hφ Fl (contDiff_wave u).continuous (periodic_wave u) k
  have e := isJoinedToWaves_of_boundsDiscIn (M := M') (D := D.isMovePair.diagram hx) rfl hs hι
    hrange (fun i j hij => (D.exists_inter_eq_pair i).2 j hij.symm)
    (fun k => by
      obtain ⟨a, c, hac, he⟩ := (D.exists_inter_eq_pair k).1
      exact (congrArg Set.ncard he).trans (Set.ncard_pair hac))
    (hdisc D.upper) (hdisc D.lower)
  rwa [show range (D.isMovePair.diagram hx).w = ({x} : Set S) from range_const (ι := Fin 1)] at e

/-- **The differential of the pair vanishes** for generic paths. -/
theorem holdsForGenericPath_hatDifferential_eq_zero (I : BP.MoveInputs) {x₀ : S}
    (hx₀ : ∀ i, x₀ ∉ circleSet (stepFamilies F v' v γ' γ i))
    (hadm : (D.quadruple x₀ hx₀).IsAdmissible) (Δ : MultiAnalyticData (D.quadruple x₀ hx₀)) :
    (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (D.isMovePair.diagram (fun e => e.elim (hx₀ 1) (hx₀ 2) : x₀ ∉ circleSet
        (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))).hatDifferential J = 0 := by
  have hw := D.isJoinedToWaves h hφ hH hM
    (fun e => e.elim (hx₀ 1) (hx₀ 2) : x₀ ∉ circleSet (waveFamily F v' γ') ∪
      circleSet (waveFamily F v γ))
  rw [← show range ((D.quadruple x₀ hx₀).pair 1 2 (by decide)).w = ({x₀} : Set S) from
    range_const (ι := Fin 1)] at hw
  exact hw.holdsForGenericPath_eq_zero I rfl (hadm.pair (i := 1) (j := 2) (by decide))
    (Δ.pairData 1 2 (by decide))

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsStepSystem

end
