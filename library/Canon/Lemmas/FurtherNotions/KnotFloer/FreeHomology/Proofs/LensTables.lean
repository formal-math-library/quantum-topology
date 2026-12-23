/-
Lemmas only: the regions of a system of circles with waves about all but one of them.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.ISO.LensFamily
import Canon.Lemmas.FloerAnalysis.MOV.Systems
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands
import Canon.Lemmas.FloerAnalysis.SURG.TriangleTopTable
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.CrossedComplement

/-!
# The lenses of a circle and its wave

Let the upper circles of a pair of systems be waves about the lower ones, but for the last circles,
which cross once.  The surface is connected off the bands of the waves and the last circles, so the
regions without a marked point are the two lenses of every band.

## Main results

* `FurtherNotions.KnotFloer.exists_lensTable`: the table of the regions.
-/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy FloerAnalysis.Surgery
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherNotions.KnotFloer

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {n : ℕ} {W : Set X} {a b : Fin (n + 1) → Circle → X} {G : Fin n → ℝ × ℝ → X}

/-- **The table of lenses.** -/
theorem exists_lensTable (hW : W.Nonempty) (ha : IsSystem W a) (hb : IsSystem W b)
    (hab : Crosses a b) {q : X} (hq : range (a (Fin.last n)) ∩ range (b (Fin.last n)) = {q})
    (hG : IsBandFamily (W ∪ (range (a (Fin.last n)) ∪ range (b (Fin.last n)))) G)
    (hpos : ∀ i, IsPositiveAt (G i) 0)
    (hlow : ∀ i : Fin n, range (a i.castSucc) = range fun u => G i (u, 0))
    (hup : ∀ i : Fin n, range (b i.castSucc) = range fun u => G i (u, lensHeight u)) :
    ∃ T : RegionTable (range ∘ a) (range ∘ b) W (Fin n × Bool) ((Fin n × Bool) ⊕ Unit),
      (∀ c i, T.quarter (.inl c) i = (lensQuarter c.2 i).map (Prod.mk c.1)) ∧
      (∀ i, T.quarter (.inr ()) i = none) ∧
      (∀ c : Fin n × Bool, (T.crossing (.inl c) : X) ∈
        range (a c.1.castSucc) ∩ range (b c.1.castSucc)) ∧
      (T.crossing (.inr ()) : X) ∈ range (a (Fin.last n)) ∩ range (b (Fin.last n)) := by
  have hca := Diag.isCurveFamily_of_isSmoothEmbedding ha.isSmoothEmbedding ha.disjoint
  have hcb := Diag.isCurveFamily_of_isSmoothEmbedding hb.isSmoothEmbedding hb.disjoint
  set D : Set X := range (a (Fin.last n)) ∪ range (b (Fin.last n)) with hD
  have hGD : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ D := fun i p hp h =>
    hG.notMem i p hp (Or.inr h)
  have hcases : ∀ {c : Fin (n + 1) → Circle → X} {x : X}, x ∈ curveUnion (range ∘ c) →
      x ∈ range (c (Fin.last n)) ∨ ∃ i : Fin n, x ∈ range (c i.castSucc) := fun {c x} h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    induction i using Fin.lastCases with
    | last => exact .inl hi
    | cast i => exact .inr ⟨i, hi⟩
  have hlens : IsLensFamily (curveUnion (range ∘ a)) (curveUnion (range ∘ b)) G := by
    refine ⟨hG.isBand, hG.eq_of_apply_eq, hpos, fun i p hp => ?_, fun i p hp => ?_⟩
    · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
      constructor
      · intro hm
        rcases hcases hm with h | ⟨j, h⟩
        · exact absurd (Or.inl h) (hGD i p hp1)
        · rw [hlow] at h
          obtain ⟨v, hv⟩ := h
          obtain rfl := hG.eq_of_apply_eq j i (v, 0) p (by simp) hp1 hv
          exact ((hG.isBand j).injective (v, 0) p (by simp) hp1 hv).1.symm
      · intro hm
        refine mem_iUnion.2 ⟨i.castSucc, ?_⟩
        rw [comp_apply, hlow i]
        exact ⟨p.1, by rw [← hm]⟩
    · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
      constructor
      · intro hm
        rcases hcases hm with h | ⟨j, h⟩
        · exact absurd (Or.inr h) (hGD i p hp1)
        · rw [hup] at h
          obtain ⟨v, hv⟩ := h
          have hlv : |lensHeight v| < 1 := (abs_lensHeight_lt v).trans (by norm_num)
          obtain rfl := hG.eq_of_apply_eq j i (v, lensHeight v) p hlv hp1 hv
          obtain ⟨h2, m, hm⟩ := (hG.isBand j).injective (v, lensHeight v) p hlv hp1 hv
          rw [← h2, show v = p.1 + m * (2 * π) by simp only at hm; linarith, lensHeight,
            lensHeight, Real.sin_add_int_mul_two_pi]
      · intro hm
        refine mem_iUnion.2 ⟨i.castSucc, ?_⟩
        rw [comp_apply, hup i]
        exact ⟨p.1, congrArg (G i) (Prod.ext rfl hm.symm)⟩
  -- everything off the lenses is joined to a marked point
  set Y : Set X := ((⋃ i, G i '' {p | |p.2| < 1 / 2}) ∪ D)ᶜ with hY
  have hYc : IsPreconnected Y := by
    refine isPreconnected_diff_strips hG.isBand hG.eq_of_apply_eq hGD (by norm_num) (by norm_num) ?_
    have hA : ∀ i x, x ∈ range (fun s => G i (s, 0)) → x ∉ D := by
      rintro i _ ⟨s, rfl⟩
      exact hGD i (s, 0) (by simp)
    refine FurtherProofs.ContactClass.isPreconnected_compl_union_crossing (ha.isSmoothEmbedding _)
      (hb.isSmoothEmbedding _) (by rw [hq, ncard_singleton]) (hab _ _)
      (isClosed_iUnion_of_finite fun i => ?_)
      (disjoint_iUnion_right.2 fun i => disjoint_left.2 fun x hx h => hA i x h (.inl hx))
      (disjoint_iUnion_right.2 fun i => disjoint_left.2 fun x hx h => hA i x h (.inr hx)) ?_
    · rw [← hlow i]
      exact (isCompact_range (ha.isSmoothEmbedding _).isEmbedding.continuous).isClosed
    · convert ha.isPreconnected_compl using 2
      ext x
      simp [← hlow, Fin.exists_fin_succ', -mem_range]
  have hYoff : Y ⊆ offCurves (range ∘ a) (range ∘ b) := by
    rintro x hx (hm | hm) <;> rcases hcases hm with h | ⟨i, h⟩
    · exact hx (Or.inr (Or.inl h))
    · obtain ⟨v, rfl⟩ := (hlow i ▸ h : x ∈ range fun u => G i (u, 0))
      exact hx (Or.inl (mem_iUnion.2 ⟨i, (v, 0), by norm_num, rfl⟩))
    · exact hx (Or.inr (Or.inr h))
    · obtain ⟨v, rfl⟩ := (hup i ▸ h : x ∈ range fun u => G i (u, lensHeight u))
      exact hx (Or.inl (mem_iUnion.2 ⟨i, (v, lensHeight v), abs_lensHeight_lt v, rfl⟩))
  have hmemY : ∀ x ∈ offCurves (range ∘ a) (range ∘ b),
      (∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x) → x ∈ Y := by
    rintro x hx hoff (hm | hm | hm)
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hm
      exact hoff i p hp he
    · exact hx (Or.inl (mem_iUnion.2 ⟨_, hm⟩))
    · exact hx (Or.inr (mem_iUnion.2 ⟨_, hm⟩))
  obtain ⟨w, hw⟩ := hW
  have hwoff : w ∈ offCurves (range ∘ a) (range ∘ b) := by
    rintro (hm | hm) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exacts [disjoint_left.1 (ha.disjoint_avoid i) hi hw,
      disjoint_left.1 (hb.disjoint_avoid i) hi hw]
  have hwY : w ∈ Y := hmemY _ hwoff fun i p hp he =>
    hG.notMem i p (hp.trans (by norm_num)) (he ▸ Or.inl hw)
  have hout : ∀ x ∈ offCurves (range ∘ a) (range ∘ b),
      (∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x) →
      ∃ w ∈ W, w ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) x :=
    fun x hx hoff => ⟨w, hw, hYc.subset_connectedComponentIn (hmemY x hx hoff) hYoff hwY⟩
  -- the further crossing
  obtain ⟨hqa, hqb⟩ : q ∈ range (a (Fin.last n)) ∩ range (b (Fin.last n)) := hq ▸ rfl
  have hqG : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → G i p ≠ q := fun i p hp he =>
    hGD i p (hp.trans_lt (by norm_num)) (he ▸ Or.inl hqa)
  have hqmem : ∀ x, (∃ _ : Unit, q = x) ↔
      x ∈ curveUnion (range ∘ a) ∩ curveUnion (range ∘ b) ∧
        ∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x := by
    refine fun x => ⟨?_, fun ⟨⟨hx, hx'⟩, hoff⟩ => ⟨(), ?_⟩⟩
    · rintro ⟨-, rfl⟩
      exact ⟨⟨mem_iUnion.2 ⟨_, hqa⟩, mem_iUnion.2 ⟨_, hqb⟩⟩, fun i p hp => hqG i p hp.le⟩
    · rcases hcases hx with h | ⟨i, h⟩
      · rcases hcases hx' with h' | ⟨i, h'⟩
        · exact (hq.le ⟨h, h'⟩ : x = q).symm
        · obtain ⟨v, rfl⟩ := (hup i ▸ h' : x ∈ range fun u => G i (u, lensHeight u))
          exact absurd rfl (hoff i _ (abs_lensHeight_lt v))
      · obtain ⟨v, rfl⟩ := (hlow i ▸ h : x ∈ range fun u => G i (u, 0))
        exact absurd rfl (hoff i (v, 0) (by norm_num))
  have hU : (⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ ∈ 𝓝 q := by
    refine (isClosed_iUnion_of_finite fun i =>
      (hG.isBand i).isClosed_image_middle).isOpen_compl.mem_nhds ?_
    rintro hm
    obtain ⟨i, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 hm
    exact hqG i p (abs_le.2 hp) he
  obtain ⟨u, hu⟩ := id hqa
  obtain ⟨u', hu'⟩ := id hqb
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective u'
  obtain ⟨_, _, Ψ, -, -, -, -, hΨ, hΨU, -, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero hca hcb hab hca.contMDiff hcb.contMDiff (hu.trans hu'.symm)
    (U := (⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ) (by rw [hu]; exact hU)
  rw [hu] at hΨ
  have hchart : ∀ _ : Unit, ∃ Φ : OpenPartialHomeomorph X ℂ, IsStraightening 1 q Φ ∧
      (∀ z ∈ Φ.source, (z ∈ curveUnion (range ∘ a) ↔ (Φ z).im = 0) ∧
        (z ∈ curveUnion (range ∘ b) ↔ (Φ z).re = 0)) ∧
      ∀ i, ∃ w ∈ W, w ∈ connectedComponentIn
        (offCurves (range ∘ a) (range ∘ b)) (quadrantPoint (CornerChart.onUniv Φ) i) := by
    refine fun _ => ⟨Ψ, hΨ, hax, fun i => hout _ (quadrantPoint_mem_offCurves
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) i)
      fun i' p hp he => ?_⟩
    have hsrc : quadrantPoint (CornerChart.onUniv Ψ) i ∈ Ψ.source := Ψ.map_target (by
      rw [hΨ.target_eq, Metric.mem_ball, dist_zero_right]
      exact (CornerChart.middle_mem_sector i).1)
    exact hΨU hsrc (mem_iUnion.2 ⟨i', p, ⟨trivial, abs_le.1 hp.le⟩, he⟩)
  obtain ⟨T, -, hT0, hTq, hT1, hT2⟩ := hlens.exists_table (W := W)
    (fun i p hp h => hG.notMem i p hp (Or.inl h)) hout (fun _ : Unit => q) (fun _ _ _ => rfl) hqmem
    hchart
  refine ⟨T, hT1, hT2 (), fun c => ?_, hTq () ▸ ⟨hqa, hqb⟩⟩
  have h0 : lensHeight (Isotopy.cornerAngle c.2) = 0 := by
    cases c.2 <;> simp [Isotopy.cornerAngle, lensHeight]
  rw [hT0, hlow, hup]
  exact ⟨mem_range_self _, _, congrArg (fun t => G c.1 (_, t)) h0⟩

end FurtherNotions.KnotFloer

end
