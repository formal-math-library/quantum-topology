/-
The map of a stage of bigons and squares is nice.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Proofs.Admissible
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.UnmarkedFaces
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Bands
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageCurves

/-!
# The map of a stage is nice

In a based stage whose regions without base points are bigons and squares a domain without corners
does not drop across the lower circles, so it vanishes.

## Main results

* `FurtherProofs.BorderedNice.IsBased.isNiceMap`.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer Manifold3
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice.IsBased

open BorderedSlides (IsDomain IsNiceMap)

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {m : ℕ}
  {w : Fin m → Capped C H} {b : Fin H.genus → Circle → Capped C H}
  (h : IsBased γ w b₀ b ρ)
  (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
include h

/-- **The map of a stage of bigons and squares is nice**: only the zero function is a domain without
corners. -/
theorem isNiceMap (hp : IsPolygonal γ w b ρ)
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2) :
    IsNiceMap (stageCurves G) := by
  have hcomm : ∀ x, ¬ G.toSquareMap.marked x →
      G.toSquareMap.sA (G.toSquareMap.sB x) = G.toSquareMap.sB (G.toSquareMap.sA x) :=
    fun x hx => sA_sB_eq_of_half_le_two _ (hhalf x hx)
  refine ⟨hcomm, fun v hv => ?_⟩
  have hle := weight_le_fA G.toSquareMap v (fun d => (d.1 : Capped C H) ∈ ⋃ l, range (γ l))
    (fun d => by
      obtain ⟨i, hi, hi'⟩ := FarFloer.Sutured.exists_circle_edgeStep G false d
      exact h.mem_cap_iff hi' hi)
    hv.sA hv.sB (fun d hd => by
      have hc := hv.corner d (not_not.1 fun ho => hd ((h.crossing_mem_cap_iff d.1).2 ho))
      simp only [BorderedSlides.cornerSum, Set.indicator_empty, sub_self, mul_zero] at hc
      linarith)
    hv.nonneg hv.marked hcomm
    fun X hX hs hf => h.exists_based_dart_free G hp X hX
      (fun a d hd => by cases a; exacts [(hs d hd).2, (hs d hd).1]) hf
  have hflip : ∀ d, v (G.toSquareMap.fA d) = v d := fun d =>
    le_antisymm ((hle _).trans_eq (congrArg v (G.toSquareMap.fA_fA d))) (hle d)
  have := h.isFreeSystem.finite_region h.isCrossed (stageBase C H ρ w)
  funext d
  by_contra hd
  obtain ⟨d', hd', hm'⟩ := G.exists_based_dart false h.closure_complement_eq hp h.stageBase_mem
    (fun z hz => h.exists_base_free hz) {d | v d ≠ 0} ⟨d, hd⟩
    (fun a d hd e => hd (by cases a; exacts [(hv.sB d).symm.trans e, (hv.sA d).symm.trans e]))
    fun d hd e => hd ((hflip d).symm.trans e)
  exact hd' (hv.marked d' hm')

end FurtherProofs.BorderedNice.IsBased
