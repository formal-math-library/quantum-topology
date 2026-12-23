/-
Dual families for the resolutions of a diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamiliesBijection
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsReduction
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsResolution

/-!
# Dual families for resolutions

A resolution is swept with a positive tilt, so a property of webs that depends on the events only
and passes through the moves of brick webs holds of it, unless a thickness exceeds `N`; in that
case the web has no colourings and its dual families are empty.

* `GlFoam.PlaneWeb.IsSweep.exists_hasSweep`: the events of a sweep.
* `GlFoam.hasDualFamilies_of_not_isGl`: webs without colourings.
* `GlFoam.DrawnDiagram.hasDualFamilies_resolution_of_moves`: every resolution has dual families,
  given the moves.
-/

namespace GlFoam

/-- A sweep has a list of events. -/
theorem PlaneWeb.IsSweep.exists_hasSweep {Γ : PlaneWeb} {ε : ℝ} (h : Γ.IsSweep ε) :
    ∃ es, Γ.HasSweep ε es := by
  classical
  set l := Γ.points.toList.mergeSort fun p q => decide (level ε p ≤ level ε q)
  have hperm : l.Perm Γ.points.toList := List.mergeSort_perm _ _
  refine ⟨_, h, l, fun p => by rw [hperm.mem_iff, Finset.mem_toList], ?_, rfl⟩
  have hle : l.Pairwise fun p q => decide (level ε p ≤ level ε q) :=
    List.pairwise_mergeSort (fun a b c h₁ h₂ => by simp at h₁ h₂ ⊢; linarith)
      (fun a b => by simpa using le_total (level ε a) (level ε b)) _
  have hnd : l.Pairwise (· ≠ ·) := hperm.nodup_iff.2 Γ.points.nodup_toList
  refine (hle.and hnd).imp_of_mem fun {p q} hp hq hpq => ?_
  refine lt_of_le_of_ne (by simpa using hpq.1) fun he => hpq.2 ?_
  exact h.injOn (Finset.mem_toList.1 (hperm.mem_iff.1 hp))
    (Finset.mem_toList.1 (hperm.mem_iff.1 hq)) he

/-- A web with a thickness above `N` has no colourings, so its dual families are empty. -/
theorem hasDualFamilies_of_not_isGl {N : ℕ} {Γ : PlaneWeb} (h : ¬ Γ.IsGl N) :
    HasDualFamilies N Γ :=
  hasDualFamilies_of_isEmpty fun c hc => h fun e => by
    rw [← hc.1 e]
    simpa using Finset.card_le_univ (c e)

namespace DrawnDiagram

open ColumnWord PlaneWeb in
/-- Dual families that are kept by traces and pass through the moves of brick webs exist for
every resolution. -/
theorem hasDualFamilies_resolution_of_moves (D : DrawnDiagram) (N : ℕ)
    (htrace : IsTraceInvariant fun Γ => HasDualFamilies N Γ)
    (hmoves : BrickMoves N fun H => HasDualFamilies N (Brick.web H)) (r : D.State) :
    HasDualFamilies N (D.resolution r) := by
  by_cases hgl : (D.resolution r).IsGl N
  · obtain ⟨ε, hε, hs⟩ := D.exists_isSweep_resolution r
    obtain ⟨es, hes⟩ := hs.exists_hasSweep
    exact hmoves.of_hasSweep htrace hε hes hgl
  · exact hasDualFamilies_of_not_isGl hgl

end DrawnDiagram

end GlFoam
