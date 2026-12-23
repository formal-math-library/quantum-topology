/-
The top corners of a slide have the greatest degree.
-/
import Canon.Lemmas.FloerAnalysis.HS.SlideBaseFiltering
import Canon.Lemmas.FloerAnalysis.HS.SlideLenses
import Canon.Lemmas.FloerAnalysis.HS.SlidePeriodicClasses
import Canon.Lemmas.FloerAnalysis.HS.SlideTopCorners
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.HS.Proofs.SlideTopCycle
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.TopDegree

/-!
# The degree of the top generator of a slide

In the quadruple of a base the cores and the slid family bound one lens in each place whose first
corner is the top crossing and which misses the avoided set.  So classes free of the basepoints and
of index at least zero lead from the generator of the top crossings to every generator of the pair.

## Main results

* `FloerAnalysis.HS.SlideBase.isTopOfDegree_of_isTopCorners`: the degree.
-/

noncomputable section

open Set Function HeegaardFloer
open FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.HS.SlideBase

open _root_.FloerAnalysis _root_.FloerAnalysis.HS _root_.FloerAnalysis.HS.SlideBase
open FurtherProofs.RationalSurgery

variable {D : PointedDiagram} {K : Set D.Surface} (B : SlideBase D K)

open Classical in
/-- **The degree of the top.** -/
theorem isTopOfDegree_of_isTopCorners {η : ℝ} (hη : η ∈ Ioc 0 (1 / 16)) (hw : range D.w ⊆ K)
    {a : Fin D.d → Circle → D.Surface} (hc : ∀ i, IsDiagramFamily D (B.families a η i))
    (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
    (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
      range (B.families a η i m) ∩ range (B.families a η j m') ∩
        range (B.families a η l m'') = ∅)
    {θ : (familiesQuadruple D (B.families a η) hc hx h3).Generator 1 2}
    {top : Fin D.d → D.Surface} (htop : B.IsTopCorners top)
    (hθ : θ.1 = SymmetricProductSpace.mk top) :
    MinusMoves.IsTopOfDegree (familiesQuadruple D (B.families a η) hc hx h3) θ := by
  let M := familiesQuadruple D (B.families a η) hc hx h3
  set S := B.slideModel hη hw hc hx h3
  obtain ⟨p, hp, hout, hold, hslid, hkept⟩ := B.exists_nested_shape hη
  have hfill : S.fill ⊆ S.window := (S.fill_subset hout hold hslid hkept).trans hp
  have hwin : ∀ m, D.w m ∉ B.chart '' B.window := fun m h =>
    disjoint_left.1 B.disjoint_avoid h (hw (mem_range_self m))
  have hwband : ∀ m l, D.w m ∉ B.band l '' bandStrip := fun m l => by
    rintro ⟨q, hq, he⟩
    exact B.isBandFamily.notMem l q (abs_lt.2 hq.2) (he ▸ hw (mem_range_self m))
  have hR : ∀ l, ∃ (R : Set D.Surface) (bot : D.Surface),
      IsLens (SlideModel.modelPair M) l R (top l) bot ∧ ∀ m, D.w m ∉ R := by
    intro l
    obtain ⟨hmem, hband, hpants⟩ := htop l
    have htwo := (B.ncard_core_inter_slidFamily l l).2 rfl
    by_cases hl : l = B.kept ∨ l = B.slid
    · obtain ⟨z, hz, he, him⟩ := hpants hl
      obtain ⟨e1, s1, -⟩ := S.circle_spec (Or.inl rfl) hl
      obtain ⟨e2, s2, -⟩ := S.circle_spec (Or.inr rfl) hl
      have hon : ∀ {C : Set ℂ}, C ⊆ S.window → B.chart z ∈ S.chart '' C → z ∈ C :=
        fun hC ⟨w, hw', h⟩ =>
          B.isDisc.injOn (B.window_subset (hC hw')) (B.window_subset hz) h ▸ hw'
      have horder : S.leftEnd 1 l + S.rightEnd 1 l < S.leftEnd 2 l + S.rightEnd 2 l := by
        have := B.δ_pos; have := B.shape.kept_lt; have := B.shape.oldRight_lt
        have := B.shape.keptRight_lt
        show B.modelLeft η 1 l + B.modelRight η 1 l < B.modelLeft η 2 l + B.modelRight η 2 l
        rcases hl with rfl | rfl <;> simp [modelLeft, modelRight, B.kept_ne.symm] <;> linarith
      obtain ⟨R, hRW, bot, hR⟩ := S.exists_isLens_pants hfill hl horder htwo
        (hon s1 (e1 ▸ he ▸ hmem.1)) (hon s2 (e2 ▸ he ▸ hmem.2)) him
      exact ⟨R, bot, he ▸ hR, fun m hm => hwin m (hRW hm)⟩
    · obtain ⟨R, hRs, bot, hR⟩ := S.exists_isLens_band ⟨l, not_or.1 hl⟩
        (B.isBandFamily.isBand l) (r := 1 / 8) (by norm_num) (fun _ => rfl)
        (fun t => by show wave (1 / 8, 0) t = _; simp [wave]) htwo
      refine ⟨R, bot, ?_, fun m hm => hwband m l (hRs hm)⟩
      rw [hband (not_or.1 hl).1 (not_or.1 hl).2, topPoint, topAngle,
        waveArg_zero_sine (by norm_num), zero_add,
        show wave (0 : ℝ × ℝ) (if IsPositiveAt (B.band l) 0 then 0 else π) = 0 by simp [wave]]
      exact hR
  choose R bot hlens hwR using hR
  have hd : 2 ≤ (SlideModel.modelPair M).d := by
    have : Fintype.card (Fin D.d) > 1 := Fintype.one_lt_card_iff.2 ⟨_, _, B.kept_ne⟩
    rw [Fintype.card_fin] at this
    exact this
  exact exists_class_of_lenses (D := SlideModel.modelPair M) hd
    (fun i j hij => (B.ncard_core_inter_slidFamily i j).1 hij) hlens
    (fun m i => hwR i m) (θ := θ) hθ

end FurtherProofs.RationalSurgery.FloerAnalysis.HS.SlideBase

end
