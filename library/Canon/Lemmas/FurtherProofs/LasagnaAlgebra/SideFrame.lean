/-
Frames and setups that are the same at one ball.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.ToReading

/-!
# Frames that are the same at one ball

Two frames of possibly different diagrams with one view and one chart of a ball see that ball
alike, and setups of one width and one radius map alike the points seen in no other collar.

## Main definitions and results

* `FurtherProofs.LasagnaAlgebra.SameBall`: one view and one chart of a ball;
* `SameBall.coneMap_eq`: setups map alike.
-/

open scoped Manifold ContDiff Topology
open Set Metric
open Lasagna Lasagna.GlTwo

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink} {L' : ι' → SphereLink}
  {T T' : SphereLink} {D : Lasagna.Diagram L T} {D' : Lasagna.Diagram L' T'}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Two frames with one view and one chart of a ball. -/
structure SameBall (F : BallFrame P D) (F' : BallFrame P D') (i : ι) (j : ι') : Prop where
  view : F'.view = F.view
  chart : F'.chart j = F.chart i
  sphereCoord : F'.sphereCoord j = F.sphereCoord i

namespace SameBall

variable {F : BallFrame P D} {F' : BallFrame P D'} {i : ι} {j : ι'} (h : SameBall F F' i j)
include h

theorem coord_eq : F'.coord j = F.coord i :=
  funext fun x => congrArg (fun e => (e x).2) h.chart

theorem coordInv_eq : F'.coordInv j = F.coordInv i :=
  funext fun x => congrArg (fun e : OpenPartialHomeomorph (P × E4) (P × E4) => (e.symm x).2) h.chart

theorem middle_eq : F'.middle j = F.middle i :=
  funext fun p => congrFun h.coord_eq (p, 0)

theorem place_eq : F'.place j = F.place i :=
  funext fun p => by rw [BallFrame.place, BallFrame.place, h.view, h.middle_eq]

theorem seen_eq : F'.seen j = F.seen i :=
  funext fun x => by rw [BallFrame.seen, BallFrame.seen, h.view, h.place_eq]

theorem chartMap_eq : F'.chartMap j = F.chartMap i :=
  funext fun x => by rw [BallFrame.chartMap, BallFrame.chartMap, h.seen_eq, h.coordInv_eq]

theorem chartDom_eq : F'.chartDom j = F.chartDom i := by
  unfold BallFrame.chartDom
  rw [h.seen_eq, h.coordInv_eq, h.chart]

theorem coneDir_eq (p : P) : F'.coneDir j p = F.coneDir i p := by
  have hl : F'.coneLinear j p = F.coneLinear i p := by
    ext v : 2
    show F'.coneMapLinear j p v = F.coneMapLinear i p v
    rw [BallFrame.coneMapLinear, BallFrame.coneMapLinear, h.coordInv_eq, h.middle_eq, h.place_eq,
      h.view]
  rw [BallFrame.coneDir, BallFrame.coneDir, hl, h.sphereCoord]

theorem mem_collarDom_iff {w : P → ℝ} {x : P × E4} :
    x ∈ collarDom F' w j ↔ x ∈ collarDom F w i := by
  simp only [collarDom, mem_ofPred_eq, h.chart, h.coordInv_eq]

theorem offset_eq (q : P × (R3 × ℝ)) :
    ConeSetup.offset F' j q = ConeSetup.offset F i q := by
  rw [ConeSetup.offset, ConeSetup.offset, h.place_eq]

variable {Tw : ι → Twist P} {Tw' : ι' → Twist P} {X : ConeSetup F Tw} {X' : ConeSetup F' Tw'}

/-- **Setups of one width and one radius map alike the points seen in no other collar.** -/
theorem coneMap_eq (hw : X'.width = X.width) (hr : X'.radius j = X.radius i) (hT : Tw' j = Tw i)
    {q : P × (R3 × ℝ)}
    (ho : ∀ k, (q.1, F.view.toFun q) ∈ collarDom F X.width k → k = i)
    (ho' : ∀ k, (q.1, F'.view.toFun q) ∈ collarDom F' X'.width k → k = j) :
    X'.coneMap q = X.coneMap q := by
  have hnear : X'.IsNear j q ↔ X.IsNear i q := by
    rw [ConeSetup.IsNear, ConeSetup.IsNear, h.offset_eq, hr]
  by_cases hn : X.IsNear i q
  · have hs : X'.straightMap j q = X.straightMap i q := by
      rw [ConeSetup.straightMap, ConeSetup.straightMap, h.offset_eq, hr, hT, h.chartMap_eq]
    rw [X.coneMap_of_near hn, X'.coneMap_of_near (hnear.2 hn), hs, h.coord_eq]
  · rw [X.coneMap_of_far fun k hk => hn (ho k (X.view_of_near hk).1 ▸ hk),
      X'.coneMap_of_far fun k hk => hn (hnear.1 (ho' k (X'.view_of_near hk).1 ▸ hk))]
    by_cases hm : (q.1, F.view.toFun q) ∈ collarDom F X.width i
    · have hm' : (q.1, F'.view.toFun q) ∈ collarDom F' X'.width j := by
        rw [h.view, hw]
        exact h.mem_collarDom_iff.2 hm
      rw [X.isWidth'.collapse_eq hm, X'.isWidth'.collapse_eq hm', h.coord_eq, h.coordInv_eq, hw,
        h.view]
    · have hn₀ : ¬ ∃ k, (q.1, F.view.toFun q) ∈ collarDom F X.width k := fun ⟨k, hk⟩ =>
        hm (ho k hk ▸ hk)
      have hn₁ : ¬ ∃ k, (q.1, F'.view.toFun q) ∈ collarDom F' X'.width k := fun ⟨k, hk⟩ => by
        obtain rfl := ho' k hk
        rw [h.view, hw] at hk
        exact hm (h.mem_collarDom_iff.1 hk)
      rw [collapse, collapse, dif_neg hn₀, dif_neg hn₁, h.view]

end SameBall

end FurtherProofs.LasagnaAlgebra

end
