/-
The curves on the exchanged map of a stage after a slide of a lower circle.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Isos
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Sites
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Counts.Swap
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidAlphaStage
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageCurves

/-!
# The curves of the exchanged stage after a slide

The map of the exchanged system of a stage carries the exchanged curves.  After a slide of a lower
circle over an α-circle these are the slid curves.

## Main definitions

* `FurtherProofs.BorderedNice.dualMapIso`: the map of the exchanged system.
* `FurtherProofs.BorderedNice.dualCurves`: its curves.

## Main results

* `FurtherProofs.BorderedNice.IsBased.exists_slid_alpha_curves`.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedSlides Sutured.Nice
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b : Fin H.genus → Circle → Capped C H} {ρ : ℝ}

section

variable (G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation)

/-- The exchanged map is the map of the exchanged system. -/
def dualMapIso : (swapMap G.toSquareMap).Iso (dualFrame G).toSquareMap where
  toEquiv := dualEquiv G
  map_sA d := (edgeStep_dualDart G false d).symm
  map_sB d := (edgeStep_dualDart G true d).symm
  map_fA d := dualDart_flipDart G false d
  map_fB d := dualDart_flipDart G true d
  map_marked := (dualIso G (fun _ => False) fun _ => False).marked

/-- The curves of the exchanged system. -/
def dualCurves : Curves (dualFrame G).toSquareMap (Fin C.genus ⊕ Fin H.genus)
    ((Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)) :=
  (stageCurves G).swap.map (dualMapIso G)

/-- The exchange keeps the curves. -/
theorem keepsCurves_dualMapIso : KeepsCurves (dualMapIso G) (stageCurves G).swap (dualCurves G) :=
  keepsCurves_map (parity_dualDart G) _

/-- The circles through a dart of the exchanged system. -/
theorem fst_sideOf_dualDart (a : Bool) (d : (stageSystem γ b w).Dart) :
    ((dualFrame G).sideOf (!a) (dualDart G d)).1 = (G.sideOf a d).1 := by
  obtain ⟨i, t, σ, v, hd⟩ := G.exists_dartAt a d
  rw [(dartAt_dualDart hd).sideOf_eq, hd.sideOf_eq]

/-- The upper circle at a dart of the exchanged system. -/
theorem dualCurves_alpha (d : (stageSystem γ b w).swap.Dart) :
    (dualCurves G).alpha d = upperIndex C H ((dualFrame G).sideOf true d).1 := by
  obtain ⟨d, rfl⟩ := (dualEquiv G).surjective d
  refine ((keepsCurves_dualMapIso G).alpha d).trans ?_
  exact congrArg (upperIndex C H) (fst_sideOf_dualDart G false d).symm

/-- The lower circle at a dart of the exchanged system. -/
theorem dualCurves_beta (d : (stageSystem γ b w).swap.Dart) :
    (dualCurves G).beta d = lowerIndex C H ((dualFrame G).sideOf false d).1 := by
  obtain ⟨d, rfl⟩ := (dualEquiv G).surjective d
  refine ((keepsCurves_dualMapIso G).beta d).trans ?_
  exact congrArg (lowerIndex C H) (fst_sideOf_dualDart G true d).symm

/-- The upper circle at a dart of the exchanged system. -/
theorem dualCurves_alpha_eq_iff {d : (stageSystem γ b w).swap.Dart}
    {j : Fin C.genus ⊕ Fin H.genus} :
    (dualCurves G).alpha d = j ↔ (d.1 : Capped C H) ∈ range (Sum.elim γ b j) := by
  obtain ⟨d, rfl⟩ := (dualEquiv G).surjective d
  exact (Eq.congr_left ((keepsCurves_dualMapIso G).alpha d)).trans (stageCurves_beta_eq_iff G)

/-- The lower circle at a dart of the exchanged system. -/
theorem dualCurves_beta_eq_iff {d : (stageSystem γ b w).swap.Dart}
    {i : (Fin C.alphaCount ⊕ Fin H.alphaCount) ⊕ Fin (2 * k)} :
    (dualCurves G).beta d = i ↔ (d.1 : Capped C H) ∈ range (lowerCircle C H i) := by
  obtain ⟨d, rfl⟩ := (dualEquiv G).surjective d
  exact (Eq.congr_left ((keepsCurves_dualMapIso G).beta d)).trans (stageCurves_alpha_eq_iff G)

/-- The free darts of the exchanged system. -/
theorem mem_free_dualCurves (d : (stageSystem γ b w).swap.Dart) :
    d ∈ (dualCurves G).free ↔ (d.1 : Capped C H) ∈ outer C H := by
  obtain ⟨d, rfl⟩ := (dualEquiv G).surjective d
  exact (keepsCurves_dualMapIso G).free d

end

variable {A : AlphaCurves H 1} {B : BetaCurves H 1} (hx : A.Crosses B)

/-- **The curves of the exchanged stage after a slide** over an α-circle are the slid curves, with
the old darts at their crossings. -/
theorem IsBased.exists_slid_alpha_curves (h : IsBased γ w b₀ b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    {site : (stageSystem γ b (stageBase C H ρ w)).swap.SlideSite (-(cappedFrame C H).orientation)}
    {j : Fin H.alphaCount} (hj : lowerIndex C H site.over = .inl (.inr j))
    {t e : (stageSystem γ b (stageBase C H ρ w)).swap.Dart}
    (hs : IsBasedSlide site (dualFrame G) t e (range (stageBase C H ρ w)))
    (hA : ∀ l, range (lowerFamily C (curvesDiagram A B hx) l) = site.slidSystem.beta l) :
    IsBased (H := curvesDiagram A B hx) γ w b b ρ ∧
      IsPolygonal (H := curvesDiagram A B hx) γ w b ρ ∧
      ∃ (G' : (alphaSystem γ b (stageBase C H ρ w) hx).CurveFrame (cappedFrame C H).orientation)
        (φ : (slid (M := (dualFrame G).toSquareMap) hs.canSlide_bare).Iso
          (dualFrame G').toSquareMap),
        (∀ x, ((φ.toEquiv (.inl x)).1 : Capped C H) = x.1) ∧
        KeepsCurves φ (slidCurves (M := (dualFrame G).toSquareMap) hs.canSlide_bare (dualCurves G))
          (dualCurves G') := by
  obtain ⟨hb, hp, G', φ, hφ, hpar, hα, hβ⟩ := h.exists_slid_alpha_map hx hs hA
  have hα' : ∀ X, (dualCurves G').alpha (φ.toEquiv X) =
      (slidCurves (M := (dualFrame G).toSquareMap) hs.canSlide_bare (dualCurves G)).alpha X := by
    refine fun X => (dualCurves_alpha G' _).trans ((congrArg (upperIndex C H) (hα X)).trans ?_)
    rcases X with x | x
    exacts [(dualCurves_alpha G x).symm, (dualCurves_alpha G x.1.1).symm]
  refine ⟨hb, hp, G', φ, hφ, hpar, hα', fun X => ?_, fun X => ?_, rfl, rfl⟩
  · refine (dualCurves_beta G' _).trans ((congrArg (lowerIndex C H) (hβ X)).trans ?_)
    rcases X with x | x
    · exact (dualCurves_beta G x).symm
    · exact ((dualCurves_beta G t).trans
        (congrArg (fun y => lowerIndex C H y.1) hs.ends.onEdge_src.sideOf_eq)).symm
  · refine (mem_free_dualCurves G' _).trans (Iff.trans ?_ (mem_free_dualCurves G _).symm)
    rcases X with x | ⟨x, l⟩
    · exact iff_of_eq (congrArg (· ∈ outer C H) (hφ x))
    · have hxo : (x.1.1 : Capped C H) ∈ outer C H := by
        obtain ⟨s, hs⟩ := (dualCurves_beta_eq_iff G).1 ((dualCurves_beta G x.1).trans
          ((congrArg (lowerIndex C H) ((SlideSite.mem_side_iff hs.ends).1 x.2).fst_eq).trans hj))
        exact hs ▸ ⟨_, notMem_disc H (alpha_notMem H j s)
          (Metric.closedBall_subset_ball (by norm_num)), rfl⟩
      refine iff_of_true ?_ hxo
      rcases hl : (dualCurves G).alpha x.1 with u | u
      · obtain ⟨s, hs⟩ := (dualCurves_alpha_eq_iff G).1 hl
        have hs : γ u s = x.1.1 := hs
        exact absurd (hs ▸ hxo) (h.isFreeSystem.isCapSystem.notMem_outer u s)
      · obtain ⟨s, hs⟩ := (dualCurves_alpha_eq_iff G').1 ((hα' (.inr (x, l))).trans hl)
        have hs : b u s = (φ.toEquiv (.inr (x, l))).1 := hs
        exact hs ▸ h.isFreeSystem.mem_outer u s

end FurtherProofs.BorderedNice
