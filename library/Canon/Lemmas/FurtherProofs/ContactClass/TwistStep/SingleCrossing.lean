/-
Two families that bound lenses but for one pair of circles that crosses once.
-/
import Canon.Lemmas.FloerAnalysis.CLS.IndexShift
import Canon.Lemmas.FloerAnalysis.CLS.Straightening
import Canon.Lemmas.FloerAnalysis.ISO.LensFamily
import Canon.Lemmas.FloerAnalysis.ISO.Subdivision
import Canon.Lemmas.FloerAnalysis.SURG.BandShift
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands

/-!
# Lenses and a single crossing

Let two families of circles on a closed surface be, but for one pair, the cores of disjoint bands
and graphs that cross them twice, and let the two circles of the last pair cross once.  If the
surface is connected off the first family and the last circle of the second, the lenses in the
bands are all the regions without the basepoint.

## Main results

* `FurtherProofs.ContactClass.isLensFamily_of_pairing`: the lenses.
* `FurtherProofs.ContactClass.exists_lensTable_of_pairing`: the table of these regions.
* `FurtherProofs.ContactClass.exists_lensTable_of_single`: the same for equal numbers.
-/

open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.Isotopy
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d n : ℕ} {b c : Fin d → Circle → S} {i₀ : Fin d} {em : Fin n → Fin d} {H : Fin n → ℝ × ℝ → S}
  {w q : S}

omit [RiemannSurface S] in
/-- **The bands are lens bands** of two families with a single crossing. -/
theorem isLensFamily_of_pairing (σ : Equiv.Perm (Fin d)) {W : Set S} (hemr : range em = {i₀}ᶜ)
    (hH : IsBandFamily (W ∪ (range (b i₀) ∪ range (c (σ i₀)))) H)
    (hpos : ∀ i, IsPositiveAt (H i) 0)
    (hlow : ∀ i, range (b (em i)) = range fun u => H i (u, 0))
    (hup : ∀ i, range (c (σ (em i))) = range fun u => H i (u, lensHeight u)) :
    IsLensFamily (curveUnion (range ∘ b)) (curveUnion (range ∘ c)) H := by
  have hex : ∀ j, j ≠ i₀ → ∃ i, em i = j := fun j hj =>
    show j ∈ range em from hemr.symm ▸ hj
  refine ⟨hH.isBand, hH.eq_of_apply_eq, hpos, fun i p hp => ?_, fun i p hp => ?_⟩
  · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
    constructor
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne j i₀ with rfl | hj₀
      · exact absurd (Or.inr (Or.inl hj)) (hH.notMem i p hp1)
      · obtain ⟨k, rfl⟩ := hex j hj₀
        rw [comp_apply, hlow k] at hj
        obtain ⟨v, hv⟩ := hj
        obtain rfl := hH.eq_of_apply_eq k i (v, 0) p (by simp) hp1 hv
        exact ((hH.isBand k).injective (v, 0) p (by simp) hp1 hv).1.symm
    · intro h
      refine mem_iUnion.2 ⟨em i, ?_⟩
      rw [comp_apply, hlow i]
      exact ⟨p.1, by rw [← h]⟩
  · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
    constructor
    · intro h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      obtain ⟨j, rfl⟩ := σ.surjective j
      rcases eq_or_ne j i₀ with rfl | hj₀
      · exact absurd (Or.inr (Or.inr hj)) (hH.notMem i p hp1)
      · obtain ⟨k, rfl⟩ := hex j hj₀
        rw [comp_apply, hup k] at hj
        obtain ⟨v, hv⟩ := hj
        have hl : |lensHeight v| < 1 := (abs_lensHeight_lt v).trans (by norm_num)
        obtain rfl := hH.eq_of_apply_eq k i (v, lensHeight v) p hl hp1 hv
        obtain ⟨h2, m, hm⟩ := (hH.isBand k).injective (v, lensHeight v) p hl hp1 hv
        rw [← h2, show v = p.1 + m * (2 * π) by simp only at hm; linarith, lensHeight, lensHeight,
          Real.sin_add_int_mul_two_pi]
    · intro h
      refine mem_iUnion.2 ⟨σ (em i), ?_⟩
      rw [comp_apply, hup i]
      exact ⟨p.1, congrArg (H i) (Prod.ext rfl h.symm)⟩

/-- **The table of two families with a single crossing**, the circle `i` of the first family being
paired with the circle `σ i` of the second. -/
theorem exists_lensTable_of_pairing (σ : Equiv.Perm (Fin d)) {W : Set S} (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hbc : Crosses b c)
    (hnb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b k (Circle.exp θ))
    (hnc : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c k (Circle.exp θ))
    (hemr : range em = {i₀}ᶜ)
    (hH : IsBandFamily (W ∪ (range (b i₀) ∪ range (c (σ i₀)))) H)
    (hpos : ∀ i, IsPositiveAt (H i) 0)
    (hlow : ∀ i, range (b (em i)) = range fun u => H i (u, 0))
    (hup : ∀ i, range (c (σ (em i))) = range fun u => H i (u, lensHeight u))
    (hq : range (b i₀) ∩ range (c (σ i₀)) = {q}) (hwW : w ∈ W) (hw : w ∉ circleSet b ∪ circleSet c)
    (hconn : IsPreconnected (circleSet b ∪ range (c (σ i₀)))ᶜ) :
    ∃ T : RegionTable (range ∘ b) (range ∘ c) W (Fin n × Bool) ((Fin n × Bool) ⊕ Unit),
      (∀ c, T.region c = bandLenses (H c.1) c.2) ∧
      (∀ c, (T.crossing (.inl c) : S) = H c.1 (cornerAngle c.2, 0)) ∧
      (T.crossing (.inr ()) : S) = q ∧
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none := by
  have hne : ∀ i, em i ≠ i₀ := fun i =>
    (show em i ∈ ({i₀}ᶜ : Set (Fin d)) from hemr ▸ mem_range_self i)
  have hex : ∀ j, j ≠ i₀ → ∃ i, em i = j := fun j hj =>
    show j ∈ range em from hemr.symm ▸ hj
  set A : Set S := curveUnion (range ∘ b)
  set B : Set S := curveUnion (range ∘ c)
  -- the lenses
  have hlens : IsLensFamily A B H := isLensFamily_of_pairing σ hemr hH hpos hlow hup
  -- the connected complement
  set X : Set S := ((⋃ i, H i '' {p | |p.2| < 1 / 2}) ∪ (range (b i₀) ∪ range (c (σ i₀))))ᶜ
  have hX : IsPreconnected X := by
    refine Surgery.isPreconnected_diff_strips hH.isBand hH.eq_of_apply_eq
      (fun i p hp h => hH.notMem i p hp (Or.inr h)) (by norm_num) (by norm_num) ?_
    rw [← union_assoc]
    convert hconn using 3
    refine Subset.antisymm (union_subset (iUnion_subset fun i => ?_)
      (subset_iUnion (fun j => range (b j)) i₀)) (iUnion_subset fun j => ?_)
    · rw [← hlow i]
      exact subset_iUnion (fun j => range (b j)) (em i)
    · rcases eq_or_ne j i₀ with rfl | hj
      · exact subset_union_right
      · obtain ⟨k, rfl⟩ := hex j hj
        rw [hlow k]
        exact (subset_iUnion (fun i => range fun u => H i (u, 0)) k).trans subset_union_left
  have hcurves : ∀ z ∈ A ∪ B, (∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → H i p ≠ z) →
      (z ∈ A → z ∈ range (b i₀)) ∧ (z ∈ B → z ∈ range (c (σ i₀))) := by
    refine fun z _ hz => ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
    · rcases eq_or_ne j i₀ with rfl | hj₀
      · exact hj
      obtain ⟨k, rfl⟩ := hex j hj₀
      rw [comp_apply, hlow k] at hj
      obtain ⟨v, hv⟩ := hj
      exact absurd hv (hz k (v, 0) (by norm_num))
    obtain ⟨j, rfl⟩ := σ.surjective j
    rcases eq_or_ne j i₀ with rfl | hj₀
    · exact hj
    · obtain ⟨k, rfl⟩ := hex j hj₀
      rw [comp_apply, hup k] at hj
      obtain ⟨v, hv⟩ := hj
      exact absurd hv (hz k (v, lensHeight v) (abs_lensHeight_lt v))
  have hXoff : X ⊆ offCurves (range ∘ b) (range ∘ c) := by
    intro z hz hzc
    obtain ⟨h1, h2⟩ := hcurves z hzc fun i p hp h => hz (Or.inl (mem_iUnion.2 ⟨i, p, hp, h⟩))
    exact hz (Or.inr (hzc.imp h1 h2))
  have hwX : w ∈ X := by
    rintro (h | h)
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
      exact hH.notMem i p (lt_trans hp (by norm_num)) (Or.inl (he ▸ hwW))
    · exact hw (h.imp (fun h => mem_iUnion.2 ⟨i₀, h⟩) fun h => mem_iUnion.2 ⟨σ i₀, h⟩)
  have hout : ∀ x ∈ offCurves (range ∘ b) (range ∘ c),
      (∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → H i p ≠ x) →
      ∃ v ∈ W,
        v ∈ connectedComponentIn (offCurves (range ∘ b) (range ∘ c)) x := by
    refine fun x hx hb => ⟨w, hwW, hX.subset_connectedComponentIn ?_ hXoff hwX⟩
    rintro (h | h)
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
      exact hb i p hp he
    · exact hx (h.imp (fun h => mem_iUnion.2 ⟨i₀, h⟩) fun h => mem_iUnion.2 ⟨σ i₀, h⟩)
  -- the single crossing
  obtain ⟨hqb, hqc⟩ : q ∈ range (b i₀) ∩ range (c (σ i₀)) := hq ▸ rfl
  have hqband : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → H i p ≠ q := fun i p hp h =>
    hH.notMem i p (hp.trans_lt (by norm_num)) (h ▸ Or.inr (Or.inl hqb))
  have hqA : q ∈ A := mem_iUnion.2 ⟨i₀, hqb⟩
  have hqB : q ∈ B := mem_iUnion.2 ⟨σ i₀, hqc⟩
  have hqmem : ∀ x, (∃ _ : Unit, q = x) ↔ x ∈ A ∩ B ∧
      ∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → H i p ≠ x := by
    refine fun x => ⟨?_, fun ⟨hx, hb⟩ => ⟨(), ?_⟩⟩
    · rintro ⟨-, rfl⟩
      exact ⟨⟨hqA, hqB⟩, fun i p hp => hqband i p hp.le⟩
    · obtain ⟨h1, h2⟩ := hcurves x (Or.inl hx.1) hb
      exact (hq.subset ⟨h1 hx.1, h2 hx.2⟩).symm
  have hU : (⋃ i, H i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ ∈ 𝓝 q := by
    refine (isClosed_iUnion_of_finite fun i =>
      (hH.isBand i).isClosed_image_middle).isOpen_compl.mem_nhds ?_
    rintro h
    obtain ⟨i, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 h
    exact hqband i p (abs_le.2 hp) he
  obtain ⟨u, hu⟩ := hqb
  obtain ⟨v, hv⟩ := hqc
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective v
  obtain ⟨_, _, Ψ, -, -, -, -, hΨ, hΨU, -, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero hb hc hbc hnb hnc (hu.trans hv.symm)
    (U := (⋃ i, H i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ) (hu.symm ▸ hU)
  rw [hu] at hΨ
  have hchart : ∀ _ : Unit, ∃ Φ : OpenPartialHomeomorph S ℂ, IsStraightening 1 q Φ ∧
      (∀ z ∈ Φ.source, (z ∈ A ↔ (Φ z).im = 0) ∧ (z ∈ B ↔ (Φ z).re = 0)) ∧
      ∀ j, ∃ v ∈ W,
        v ∈ connectedComponentIn (offCurves (range ∘ b) (range ∘ c))
          (quadrantPoint (CornerChart.onUniv Φ) j) := by
    refine fun _ => ⟨Ψ, hΨ, hax, fun j => hout _ (quadrantPoint_mem_offCurves
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) j)
      fun i p hp he => ?_⟩
    have hsrc : quadrantPoint (CornerChart.onUniv Ψ) j ∈ Ψ.source := Ψ.map_target (by
      rw [hΨ.target_eq, Metric.mem_ball, dist_zero_right]
      exact (CornerChart.middle_mem_sector j).1)
    exact hΨU hsrc (mem_iUnion.2 ⟨i, p, ⟨trivial, abs_le.1 hp.le⟩, he⟩)
  obtain ⟨T, hreg, hT0, hTq, hT, hT'⟩ := hlens.exists_table (W := W)
    (fun i p hp h => hH.notMem i p hp (Or.inl h)) hout (fun _ : Unit => q) (fun _ _ _ => rfl) hqmem
    hchart
  exact ⟨T, hreg, hT0, hTq (), hT, hT' ()⟩

/-- **The table of two families with a single crossing.** -/
theorem exists_lensTable_of_single (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hbc : Crosses b c) (hnb : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b k (Circle.exp θ))
    (hnc : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c k (Circle.exp θ))
    (hemr : range em = {i₀}ᶜ)
    (hH : IsBandFamily (insert w (range (b i₀) ∪ range (c i₀))) H)
    (hpos : ∀ i, IsPositiveAt (H i) 0)
    (hlow : ∀ i, range (b (em i)) = range fun u => H i (u, 0))
    (hup : ∀ i, range (c (em i)) = range fun u => H i (u, lensHeight u))
    (hq : range (b i₀) ∩ range (c i₀) = {q}) (hw : w ∉ circleSet b ∪ circleSet c)
    (hconn : IsPreconnected (circleSet b ∪ range (c i₀))ᶜ) :
    ∃ T : RegionTable (range ∘ b) (range ∘ c) (range fun _ : Fin 1 => w) (Fin n × Bool)
        ((Fin n × Bool) ⊕ Unit),
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none := by
  obtain ⟨T, -, -, -, hT⟩ := exists_lensTable_of_pairing (Equiv.refl _)
    (W := range fun _ : Fin 1 => w) hb hc hbc hnb hnc hemr
    (by rwa [range_const, singleton_union]) hpos hlow hup hq ⟨0, rfl⟩ hw hconn
  exact ⟨T, hT⟩

end FurtherProofs.ContactClass

end
