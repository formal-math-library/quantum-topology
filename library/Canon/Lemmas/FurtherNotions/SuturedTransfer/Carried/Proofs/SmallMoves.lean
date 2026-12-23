/-
Lemmas only: small translates and fingers keep the twisted groups of inner pairs.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.SmallMoves
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Carried.Proofs.Shifts
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Finger
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Translate

/-!
# Small moves and twisted groups

Small translates and small fingers of either family of circles of an inner pair have short shifts of
the crossings that keep the twisted groups and the chosen generators.  So they relate inner pairs,
for every set of `Spin^c` structures, when classes of crossings depend on the curves only.

## Main results

* `FurtherNotions.SuturedTransfer.isInnerTranslateInvariant_twistRelatedIn`,
  `FurtherNotions.SuturedTransfer.isInnerFingerInvariant_twistRelatedIn`: moves of the upper circles.
* `FurtherNotions.SuturedTransfer.isInnerTranslateInvariant_swapRel_twistRelatedIn`,
  `FurtherNotions.SuturedTransfer.isInnerFingerInvariant_swapRel_twistRelatedIn`: moves of the lower
  ones.
-/

open Set Function Filter Topology HeegaardFloer FloerAnalysis FarFloer FarFloer.Sutured
open FarFloer.Sutured.Nodes FurtherTheory.SuturedGraded
open _root_.Sutured (SuturedManifold BalancedDiagram)
open FloerAnalysis.Isotopy (bandCurve)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- The upper circles of the diagram itself do not count for the shifts that keep the twisted
groups. -/
theorem ShiftKeepsGroups.of_withCircles {Λ : Type*} {B : BasedDiagram}
    {a b b' e f : Fin B.d → Circle → B.Surface} {ha : IsDiagramFamily B a}
    {hb : IsDiagramFamily B b} {hb' : IsDiagramFamily B b'} {x : CurveFamily.Crosses a b}
    {x' : CurveFamily.Crosses a b'} {T : B.Surface → B.Surface}
    (h : ShiftKeepsGroups (D := withCircles ha hb x) Λ e f T) :
    ShiftKeepsGroups (D := withCircles ha hb' x') Λ e f T := fun he xe hf xf =>
  h ⟨he.1, he.2, he.3, he.4⟩ xe ⟨hf.1, hf.2, hf.3, hf.4⟩ xf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface} {C : D.Capping K}
  {hs : 0 < D.size} {O : Set γ.Spinc}
  (hfield : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
    A.HasClassAt P s → B.HasClassAt P s)

include hfield

/-- **Small translates of the upper circles keep the twisted groups.** -/
theorem isInnerTranslateInvariant_twistRelatedIn :
    IsInnerTranslateInvariant (D := cappedDiagram C hs) C.map.targetᶜ (TwistRelatedIn O) := by
  intro a Q G hp hQ hwit hG hoff
  have hGC := isBandFamily_mono hG subset_union_left
  obtain ⟨e, he, hiff⟩ := exists_realised_iff_bandCurve (hs := hs) (a := a) hGC subset_rfl
  obtain ⟨U, hU, hout⟩ := exists_nhds_pairIn_translate (O := O) hfield hGC subset_rfl hp
  filter_upwards [eventually_shiftKeepsGroups_translate (Character M)
      (D := withCircles hp.lower hp.upper hp.crosses)
      (isDiagramFamily_withCircles hp.upper) hp.crosses hQ hwit
      (isBandFamily_mono hG (union_subset_union_left Q (cap_spec C hs).2.2.1)) hoff hU,
    hout, (eventually_norm_lt 1 he).filter_mono nhdsWithin_le_nhds] with c hc hout' hn hq
  obtain ⟨T, hT, -, hkeep⟩ := hc (isDiagramFamily_withCircles hq.upper) hq.crosses
  exact twistRelatedIn_of_shift hfield hp hq
    (hiff 0 _ (by simpa using he) (by simpa using hn.1) hp hq) hkeep (hout' hq T hT)

/-- **Small translates of the lower circles keep the twisted groups.** -/
theorem isInnerTranslateInvariant_swapRel_twistRelatedIn :
    IsInnerTranslateInvariant (D := cappedDiagram C hs) C.map.targetᶜ
      (swapRel (TwistRelatedIn O)) := by
  intro a Q G hp hQ hwit hG hoff
  have hGC := isBandFamily_mono hG subset_union_left
  obtain ⟨e, he, hiff⟩ := exists_realised_iff_bandCurve_swap (hs := hs) (a := a) hGC subset_rfl
  obtain ⟨U, hU, hout⟩ := exists_nhds_pairIn_translate_swap (O := O) hfield hGC subset_rfl hp.swap
  filter_upwards [eventually_shiftKeepsGroups_translate (Character M)
      (D := withCircles hp.lower hp.upper hp.crosses)
      (isDiagramFamily_withCircles hp.upper) hp.crosses hQ hwit
      (isBandFamily_mono hG (union_subset_union_left Q (cap_spec C hs).2.2.1)) hoff hU,
    hout, (eventually_norm_lt 1 he).filter_mono nhdsWithin_le_nhds] with c hc hout' hn hq
  obtain ⟨T, hT, -, hkeep⟩ := hc (isDiagramFamily_withCircles hq.upper) hq.crosses
  exact twistRelatedIn_of_shift_swap hfield hp.swap hq.swap
    (hiff 0 _ (by simpa using he) (by simpa using hn.1) hp.swap hq.swap) hkeep (hout' hq.swap T hT)

/-- **Small fingers of the upper circles keep the twisted groups.** -/
theorem isInnerFingerInvariant_twistRelatedIn :
    IsInnerFingerInvariant (D := cappedDiagram C hs) C.map.targetᶜ (TwistRelatedIn O) := by
  intro a Q G s i₀ u₀ ρ q _ hc₀ hX hQ hwit hG W
  by_cases hex : ∃ c₁ : ℝ, IsInnerPair (cappedDiagram C hs) C.map.targetᶜ
      (a, bandCurve G (-(c₁ * s), 0))
  swap
  · exact Eventually.of_forall fun c h => absurd ⟨c, h⟩ hex
  obtain ⟨c₁, h₁⟩ := hex
  have hGC := isBandFamily_mono hG subset_union_left
  obtain ⟨e, he, hiff⟩ := exists_realised_iff_bandCurve (hs := hs) (a := a) hGC subset_rfl
  obtain ⟨δ, hδ, hout⟩ :=
    exists_delta_pairIn_finger (hs := hs) (O := O) hfield hGC subset_rfl W
  filter_upwards [eventually_shiftKeepsGroups_finger (Character M)
      (D := withCircles h₁.lower h₁.upper h₁.crosses) (isDiagramFamily_withCircles hc₀) hQ hwit
      (isBandFamily_mono hG (union_subset_union_left Q (cap_spec C hs).2.2.1)) W hδ,
    hout, (eventually_norm_lt s he).filter_mono nhdsWithin_le_nhds] with c hc hout' hn hp hq
  obtain ⟨T, hT, hkeep⟩ := hc (isDiagramFamily_withCircles hp.upper) hp.crosses
    (isDiagramFamily_withCircles hq.upper) hq.crosses
  exact twistRelatedIn_of_shift hfield hp hq (hiff _ _ hn.2 hn.1 hp hq)
    hkeep.of_withCircles (hout' hp hq T hT)

/-- **Small fingers of the lower circles keep the twisted groups.** -/
theorem isInnerFingerInvariant_swapRel_twistRelatedIn :
    IsInnerFingerInvariant (D := cappedDiagram C hs) C.map.targetᶜ
      (swapRel (TwistRelatedIn O)) := by
  intro a Q G s i₀ u₀ ρ q _ hc₀ hX hQ hwit hG W
  by_cases hex : ∃ c₁ : ℝ, IsInnerPair (cappedDiagram C hs) C.map.targetᶜ
      (a, bandCurve G (-(c₁ * s), 0))
  swap
  · exact Eventually.of_forall fun c h => absurd ⟨c, h⟩ hex
  obtain ⟨c₁, h₁⟩ := hex
  have hGC := isBandFamily_mono hG subset_union_left
  obtain ⟨e, he, hiff⟩ := exists_realised_iff_bandCurve_swap (hs := hs) (a := a) hGC subset_rfl
  obtain ⟨δ, hδ, hout⟩ :=
    exists_delta_pairIn_finger_swap (hs := hs) (O := O) hfield hGC subset_rfl W
  filter_upwards [eventually_shiftKeepsGroups_finger (Character M)
      (D := withCircles h₁.lower h₁.upper h₁.crosses) (isDiagramFamily_withCircles hc₀) hQ hwit
      (isBandFamily_mono hG (union_subset_union_left Q (cap_spec C hs).2.2.1)) W hδ,
    hout, (eventually_norm_lt s he).filter_mono nhdsWithin_le_nhds] with c hc hout' hn hp hq
  obtain ⟨T, hT, hkeep⟩ := hc (isDiagramFamily_withCircles hp.upper) hp.crosses
    (isDiagramFamily_withCircles hq.upper) hq.crosses
  exact twistRelatedIn_of_shift_swap hfield hp.swap hq.swap
    (hiff _ _ hn.2 hn.1 hp.swap hq.swap) hkeep.of_withCircles (hout' hp.swap hq.swap T hT)

end FurtherNotions.SuturedTransfer

end
