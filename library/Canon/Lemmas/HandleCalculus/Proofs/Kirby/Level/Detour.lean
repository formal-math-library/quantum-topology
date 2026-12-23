/-
A detour round a circle is a move of diagrams.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.SpatialMoves
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Detour.Banded

/-!
# The detour is a move of diagrams

At a site the line without a dot may run round the other side of the circle: up to isotopies this
is a band slide, so the diagrams drawn by the two links are related by moves.

## Main results

* `HandleCalculus.Detour.IsSite.areMoveRelated_slideGraph`: the detour.
-/

noncomputable section

open Set Real
open scoped ContDiff
open Canon (SpatialFramedLink)

namespace HandleCalculus.Detour.IsSite

open Cerf

variable {U : SpatialFramedLink} {i j : Fin U.numComponents} {η δ : ℝ}
  {q : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)} (hs : IsSite U i j η δ q)
include hs

/-- **The detour relates the diagrams by moves**, whatever the dots off the line. -/
theorem areMoveRelated_slideGraph (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1) {s : Set (Fin U.numComponents)}
    (hi : i ∉ s) : AreMoveRelated U s (hs.stage profile_slideGraph 0 h0) s := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hst : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hstI : ∀ u, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have e1 : AreMoveRelated U s (hs.stage profile_line 0 h0) s :=
    areMoveRelated_of_isIsotopicVia (hs.isIsotopicVia_stage_line profile_line h0) fun _ => Iff.rfl
  have e2 : AreMoveRelated (hs.stage profile_line 0 h0) s (hs.stage profile_line 1 h1) s :=
    areMoveRelated_of_isIsotopicVia (hs.isIsotopicVia_stage (F := fun _ _ => -3) contDiff_const
      (fun _ => profile_line) hst hst hstI profile_line profile_line h0 h1 rfl rfl
      smoothTransition.zero smoothTransition.one smoothTransition.zero smoothTransition.one)
      fun _ => Iff.rfl
  obtain ⟨φ, hφ⟩ := hs.isBandedAlong h1
  have e3 : AreMoveRelated (hs.stage profile_line 1 h1) s (hs.stage profile_detour 1 h1) s :=
    areMoveRelated_of_isBandedAlong hφ hi fun _ => Iff.rfl
  have e4 : AreMoveRelated (hs.stage profile_detour 1 h1) s (hs.stage profile_slideGraph 1 h1) s :=
    areMoveRelated_of_isIsotopicVia (hs.isIsotopicVia_stage
      (F := fun u x => (1 - smoothTransition u) * detourGraph x +
        smoothTransition u * slideGraph x)
      (((contDiff_const.sub (hst.comp contDiff_fst)).mul (contDiff_detourGraph.comp
        contDiff_snd)).add ((hst.comp contDiff_fst).mul (contDiff_slideGraph.comp contDiff_snd)))
      (fun u => profile_mix (hstI u).1 (hstI u).2) (σ := fun _ => 1) (τ := fun _ => 1)
      contDiff_const contDiff_const (fun _ => h1) profile_detour profile_slideGraph h1 h1
      (by simp) (by simp) rfl rfl rfl rfl) fun _ => Iff.rfl
  have e5 : AreMoveRelated (hs.stage profile_slideGraph 1 h1) s
      (hs.stage profile_slideGraph 0 h0) s :=
    areMoveRelated_of_isIsotopicVia (hs.isIsotopicVia_stage (F := fun _ => slideGraph)
      (contDiff_slideGraph.comp contDiff_snd) (fun _ => profile_slideGraph)
      (σ := fun u => 1 - smoothTransition u) (τ := fun u => 1 - smoothTransition u)
      (contDiff_const.sub hst) (contDiff_const.sub hst)
      (fun u => ⟨by linarith [(hstI u).2], by linarith [(hstI u).1]⟩)
      profile_slideGraph profile_slideGraph h1 h0 rfl rfl (by simp) (by simp) (by simp) (by simp))
      fun _ => Iff.rfl
  exact (((e1.trans e2).trans e3).trans e4).trans e5

end HandleCalculus.Detour.IsSite

end
