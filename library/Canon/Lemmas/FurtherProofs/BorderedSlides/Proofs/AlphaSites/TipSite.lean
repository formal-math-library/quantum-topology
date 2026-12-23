/-
A gate in a stage of bigons and squares is a place for a slide of a lower circle.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Algorithm
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CircleDarts
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Replace
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.SiteIsos
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidAlphaCurves
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageNice

/-!
# Gates are places for slides

In a based stage of bigons and squares a gate whose second line is an α-circle, with marked faces on
both sides, is a place for a slide of the first line in the exchanged map.

## Main results

* `FurtherProofs.BorderedNice.IsBased.isTipSite_of_isGate`: the place for the slide.
* `FurtherProofs.BorderedNice.IsBased.exists_isTipSite_of_isGate`: the same with a given sign.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedSlides Sutured.Nice

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M N : SquareMap} {ι κ : Type} {C : Curves M ι κ}

/-- Exchanging the kinds of curves keeps a map nice. -/
theorem IsNiceMap.swap (hC : IsNiceMap C) : IsNiceMap C.swap where
  comm x hx := (hC.comm x hx).symm
  eq_zero u hu := hC.eq_zero u (isDomain_swap.1 hu)

/-- A marked side of the second line of a gate in an exchanged map. -/
theorem HasMarkedSide.exists_turn {L : LineMap} {t : L.toMap.Dart} {f : Bool}
    (hs : HasMarkedSide f L t) (φ : (swapMap L.toMap).Iso N) :
    ∃ i : ℤ, N.marked ((turn N ^ i) (φ.toEquiv (L.toMap.sA (farEnd L.toMap t f)))) := by
  obtain ⟨y, hy, hm⟩ := hs
  refine exists_marked_turn_zpow (x := φ.toEquiv y) ?_ ((φ.map_marked y).2 hm)
  refine .head (b := φ.toEquiv (farEnd L.toMap t f)) (.inl ?_)
    (Relation.ReflTransGen.lift φ.toEquiv (fun u v huv => ?_) _ _ hy)
  · rw [← φ.map_sB]
    exact congrArg φ.toEquiv (L.toMap.sA_sA _).symm
  · rcases huv with rfl | rfl
    exacts [.inl (φ.map_sB u), .inr (φ.map_fA u)]

end FurtherProofs.BorderedSlides

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H} {ρ : ℝ}

/-- The crossings on an α-circle are in the diagram. -/
theorem mem_free_of_beta_eq {G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation}
    {x : (stageSystem γ b w).swap.Dart} {j : Fin H.alphaCount}
    (hx : (dualCurves G).beta x = .inl (.inr j)) : x ∈ (dualCurves G).free := by
  obtain ⟨s, hs⟩ := (dualCurves_beta_eq_iff G).1 hx
  exact (mem_free_dualCurves G x).2 (hs ▸ ⟨_, notMem_disc H (alpha_notMem H j s)
    (Metric.closedBall_subset_ball (by norm_num)), rfl⟩)

/-- A crossing that an edge of an upper circle joins to an α-circle is in the diagram. -/
theorem IsBased.mem_free_of_beta_sA_eq (h : IsBased γ w b₀ b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    {x : (stageSystem γ b (stageBase C H ρ w)).swap.Dart} {j : Fin H.alphaCount}
    (hx : (dualCurves G).beta ((dualFrame G).toSquareMap.sA x) = .inl (.inr j)) :
    x ∈ (dualCurves G).free := by
  have h1 := (mem_free_dualCurves G _).1 (mem_free_of_beta_eq hx)
  refine (mem_free_dualCurves G x).2 ?_
  rcases hl : (dualCurves G).alpha x with u | u
  · obtain ⟨s, hs⟩ := (dualCurves_alpha_eq_iff G).1 (((dualCurves G).alpha_sA x).trans hl)
    have hs : γ u s = _ := hs
    exact absurd (hs ▸ h1) (h.isFreeSystem.isCapSystem.notMem_outer u s)
  · obtain ⟨s, hs⟩ := (dualCurves_alpha_eq_iff G).1 hl
    have hs : b u s = x.1 := hs
    exact hs ▸ h.isFreeSystem.mem_outer u s

/-- **A gate is a place for a slide** of its first line over the second one, in a stage of bigons
and squares with marked faces on both sides of the second line. -/
theorem IsBased.isTipSite_of_isGate (h : IsBased γ w b₀ b ρ) (hp : IsPolygonal γ w b ρ)
    (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
    {t : (stageSystem γ b (stageBase C H ρ w)).Dart} (hg : IsGate (lineMap G) t)
    (hs : ∀ f, HasMarkedSide f (lineMap G) t) {j : Fin H.alphaCount}
    (hj : (stageCurves G).alpha (G.toSquareMap.sB t) = .inl (.inr j))
    (hne : (stageCurves G).alpha t ≠ .inl (.inr j)) :
    IsTipSite (dualCurves G) (dualEquiv G t)
      (dualEquiv G (G.toSquareMap.sB (G.toSquareMap.sA t))) := by
  have hk := keepsCurves_dualMapIso G
  have hsA : ∀ d, (dualFrame G).toSquareMap.sA (dualEquiv G d) = dualEquiv G (G.toSquareMap.sB d) :=
    fun d => ((dualMapIso G).map_sA d).symm
  have hsB : ∀ d, (dualFrame G).toSquareMap.sB (dualEquiv G d) = dualEquiv G (G.toSquareMap.sA d) :=
    fun d => ((dualMapIso G).map_sB d).symm
  have hfB : ∀ d, (dualFrame G).toSquareMap.fB (dualEquiv G d) = dualEquiv G (G.toSquareMap.fA d) :=
    fun d => ((dualMapIso G).map_fB d).symm
  have hm : ∀ d, (dualFrame G).toSquareMap.marked (dualEquiv G d) ↔ G.toSquareMap.marked d :=
    (dualMapIso G).map_marked
  have hα : ∀ d, (dualCurves G).beta (dualEquiv G d) = (stageCurves G).alpha d := hk.beta
  have hsq : G.toSquareMap.sB (G.toSquareMap.sA t) = G.toSquareMap.sA (G.toSquareMap.sB t) :=
    hg.square
  have htip : G.toSquareMap.fA (G.toSquareMap.sA (G.toSquareMap.sB t)) =
      G.toSquareMap.sA (G.toSquareMap.fA (G.toSquareMap.sB t)) := (G.toSquareMap.sA_fA _).symm
  have he : (dualCurves G).beta (dualEquiv G (G.toSquareMap.sB (G.toSquareMap.sA t))) =
      .inl (.inr j) := by rw [hα, hsq, (stageCurves G).alpha_sA, hj]
  exact {
    nice := hk.isNiceMap (h.isNiceMap G hp hhalf).swap
    eq_sA := by rw [hsB, hsA]
    not_marked := (hm t).not.2 hg.not_marked
    marked_beyond := by rw [hfB, hm]; exact hg.marked
    tip := by
      have h1 : G.toSquareMap.sB (G.toSquareMap.fA (G.toSquareMap.sB t)) =
        G.toSquareMap.sA (G.toSquareMap.fA (G.toSquareMap.sB t)) := hg.tip
      rw [hfB, hsA, hsB, hsq, htip, G.toSquareMap.sA_sA, ← h1, G.toSquareMap.sB_sB]
    not_marked_tip := by
      rw [hfB, hm, hsq, htip, G.toSquareMap.marked_sA]
      exact hg.not_marked_tip
    marked_side := by
      rw [hsq]
      exact (hs false).exists_turn (dualMapIso G)
    marked_side_tip := by
      rw [hfB, hsq, htip]
      exact (hs true).exists_turn (dualMapIso G)
    beta_ne := by rwa [hα, he]
    circle := fun x hx => exists_mem_crossing_turn (dualFrame G) ((lowerIndex C H).injective
      ((dualCurves_beta G x).symm.trans (hx.trans (dualCurves_beta G _))))
    free := fun x hx => mem_free_of_beta_eq (hx.trans he)
    free_sA := fun x _ hx => h.mem_free_of_beta_sA_eq (hx.trans he)
    full := ⟨j, he.symm⟩ }

/-- **A place for the slide with the sign** that the count of the slide wants, in the same region
and on the same curves. -/
theorem IsBased.exists_isTipSite_of_isGate (h : IsBased γ w b₀ b ρ) (hp : IsPolygonal γ w b ρ)
    (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
    {t : (stageSystem γ b (stageBase C H ρ w)).Dart} (hg : IsGate (lineMap G) t)
    (hs : ∀ f, HasMarkedSide f (lineMap G) t) {j : Fin H.alphaCount}
    (hj : (stageCurves G).alpha (G.toSquareMap.sB t) = .inl (.inr j))
    (hne : (stageCurves G).alpha t ≠ .inl (.inr j)) :
    ∃ t' e', IsTipSite (dualCurves G) t' e' ∧
      dartSign (M := (dualFrame G).toSquareMap) e' = -1 ∧
      (dualCurves G).beta t' = (stageCurves G).alpha t ∧
      (dualCurves G).beta e' = .inl (.inr j) ∧
      (stageSystem γ b (stageBase C H ρ w)).swap.regionSet
        (dartRegion (dualFrame G).isTransverse t') =
          (stageSystem γ b (stageBase C H ρ w)).regionSet (dartRegion G.isTransverse t) := by
  have hsite := h.isTipSite_of_isGate hp G hhalf hg hs hj hne
  have hα := (keepsCurves_dualMapIso G).beta
  have he : (dualCurves G).beta (dualEquiv G (G.toSquareMap.sB (G.toSquareMap.sA t))) =
      .inl (.inr j) := by
    rw [show G.toSquareMap.sB (G.toSquareMap.sA t) = G.toSquareMap.sA (G.toSquareMap.sB t) from
      hg.square]
    exact (hα _).trans (((stageCurves G).alpha_sA _).trans hj)
  by_cases hpar : (dualFrame G).toSquareMap.parity
      (dualEquiv G (G.toSquareMap.sB (G.toSquareMap.sA t)))
  · exact ⟨_, _, hsite, if_pos hpar, hα t, he, regionSet_dualDart G t⟩
  · refine ⟨_, _, hsite.symm, (dartSign_sB _).trans (congrArg Neg.neg (if_neg hpar)),
      ((dualCurves G).beta_sB _).trans (hα t), ((dualCurves G).beta_sB _).trans he, ?_⟩
    exact (congrArg _ ((dualFrame G).dartRegion_edgeStep false _)).trans (regionSet_dualDart G t)

end FurtherProofs.BorderedNice
