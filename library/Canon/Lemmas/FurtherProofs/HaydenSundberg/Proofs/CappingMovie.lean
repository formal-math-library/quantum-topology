/-
Capping movies keep the classes that every dot kills.
-/
import Canon.Bridge.Proofs.BarNatan.StepValue
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.LastingCycle
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.MoviePieces

/-!
# Capping movies keep lasting cycles

The steps of a movie of isotopies, Reidemeister moves and deaths have values that send lasting
cycles to lasting cycles, so a class that is lasting before a movie of this kind is still there at
its end.

## Main results

* `FurtherProofs.HaydenSundberg.keepsLastingCycles_of_isCappingMovie`.
-/

noncomputable section

open CategoryTheory
open Canon (LinkDiagram VirtualTangleDiagram)
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology
open Canon.LinkCobordism (drawnBracket)
open Knot.HaydenSundberg (IsCappingMovie)
open TopologicalFour.BallSurfaces

attribute [local instance] Mat_.linear

namespace FurtherProofs.HaydenSundberg

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Knot.Frame X} {G : Knot.Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- The cobordism has a value that sends lasting cycles to lasting cycles. -/
def KeepsLastingCycles (F : Knot.Frame X) (G : Knot.Frame Y)
    (E : Knot.LinkCobordism F.link G.link) : Prop :=
  ∃ ψ : drawnBracket F.drawnDiagram ⟶ drawnBracket G.drawnDiagram,
    E.toSlab.IsFormalValue F.toDrawing G.toDrawing ((toKobUpToSign ℤ).map ψ) ∧
      ∀ z, IsLastingCycle F.drawnDiagram.diagram z →
        IsLastingCycle G.drawnDiagram.diagram (formalChains GaussianInt ψ z)

/-- A track keeps lasting cycles. -/
theorem keepsLastingCycles_of_isTrack (h : E.IsTrack) : KeepsLastingCycles F G E :=
  let ⟨ψ, hψ⟩ := exists_map_isFormalValue E
  ⟨ψ, hψ, fun _ hz => hz.of_isTrack h hψ⟩

/-- A death keeps lasting cycles. -/
theorem keepsLastingCycles_of_isDeathStep (hk : s.kind = .death) (hs : Knot.IsDeathStep F G E s) :
    KeepsLastingCycles F G E := by
  obtain ⟨-, -, -, W, M, -, -, -, -, -, -, hμ⟩ := hs.exists_underlies hk
  obtain ⟨g, -, ⟨h₁, h₂, φ, χ, ψ, hφ, hχ, hψ, rfl⟩, hv⟩ := hs.isStepValue hk hμ
  refine ⟨φ ≫ χ ≫ ψ, hv, fun z hz => ?_⟩
  rw [formalChains_comp, formalChains_comp,
    Canon.LinkHomology.MovieStep.formalChains_relabel (R := GaussianInt) _ hφ,
    Canon.LinkHomology.MovieStep.formalChains_death (R := GaussianInt) hχ,
    Canon.LinkHomology.MovieStep.formalChains_relabel (R := GaussianInt) _ hψ]
  exact ((hz.relabelChains M h₁).deathChains (isPlanar_of_ofLinkDiagram h₁)).relabelChains _
    G.toDrawing.isPlanar_ofLinkDiagram

/-- Isotopic cobordisms both keep lasting cycles. -/
theorem KeepsLastingCycles.of_isotopicB {S T : Knot.LinkCobordism F.link G.link}
    (h : KeepsLastingCycles F G T) (hS : S.IsotopicB T) : KeepsLastingCycles F G S :=
  let ⟨ψ, hψ, hz⟩ := h
  ⟨ψ, hψ.of_isotopic (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab hS), hz⟩

/-- **A capping movie keeps lasting cycles.** -/
theorem keepsLastingCycles_of_isCappingMovie {m : Knot.Movie X Y} (hm : IsCappingMovie m)
    {J : List (Σ W : Σ P : Diagram.PD, P.Orientation, Knot.Frame W)} (h : m.Represents F J G E) :
    KeepsLastingCycles F G E :=
  induction_of_isCappingMovie (P := fun F G E => KeepsLastingCycles F G E)
    (fun F => ⟨𝟙 _, by
      rw [CategoryTheory.Functor.map_id]
      exact .of_isCylinder (Knot.LinkCobordism.isCylinder_toSlab F.link) F.toDrawing,
      fun z hz => by rwa [formalChains_id]⟩)
    (fun hk hE => by
      unfold Knot.MovieStep.IsRealizedBy at hE
      rcases hk with hk | hk | hk <;> rw [hk] at hE
      · obtain ⟨Φ, e, htr, -⟩ := hE
        exact keepsLastingCycles_of_isTrack (isTrack_of_trace htr)
      · obtain ⟨Φ, e, -, -, -, -, htr, -⟩ := hE
        exact keepsLastingCycles_of_isTrack (isTrack_of_trace htr)
      · exact keepsLastingCycles_of_isDeathStep hk hE)
    (fun ⟨φ, hφ, hz⟩ ⟨ψ, hψ, hw⟩ => ⟨φ ≫ ψ, isFormalValue_stack_map hφ hψ, fun z h => by
      rw [formalChains_comp]
      exact hw _ (hz z h)⟩)
    (fun hS h => h.of_isotopicB hS) hm h

end FurtherProofs.HaydenSundberg

end
