/-
The distinguished point of taking one index out of a winding is a cycle.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.LensCycle
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.LensTops
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaComplement
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaTriple
import Canon.Lemmas.FloerAnalysis.ISO.LensClosure
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopCycles

/-!
# The cycle of taking one index out

In each band but that of the index the circles of the winding of `A` and of `A - j` bound two
lenses, and every other region holds the basepoint, since the surface is connected off the lenses,
the wound circle and the dual circle.  For a positive sine the distinguished point has the upper
corner in every band.  So for generic paths the discs of index one from it miss the basepoint and
every point off the bands, such as the turning points, and their twisted count vanishes.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.windBand_ne_turn`: the turning points of a wound index
  are off the bands of the winding.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.exists_lensTable`: the table.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.isAdmissible_pair`: admissibility.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.holdsForGenericPath_thetaCycle`: the cycle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

universe v

namespace FloerTheory.TorsionNonvanishing.WindFrame

open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Surgery
open FloerAnalysis.Degeneration (Disc)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- **The turning points of a wound index are off all bands of the winding.** -/
theorem windBand_ne_turn {A : Finset (Fin k)} (n : ℤ) {i : Fin k} (hi : i ∈ A) {x : ℝ}
    (hx : |x| = F.gap) (l : Fin d) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.windBand A n l p ≠ F.dual i (x, -17 / 20) := by
  intro he
  obtain rfl := F.eq_idx_of_windBand_eq_dual (q := (x, -17 / 20)) hp (by norm_num) he
  rw [F.windBand_of_mem n hi, comp_apply] at he
  have hfix : F.twist n i (F.dual i (x, -17 / 20)) = F.dual i (x, -17 / 20) := by
    rw [F.twist_dual n i (q := (x, -17 / 20)) (by norm_num), turnShift, turns_turn,
      show x + 2 * π * -(n : ℝ) = x + ((-n : ℤ) : ℝ) * (2 * π) by push_cast; ring,
      (F.isBand_dual i).periodic_int]
  obtain ⟨-, m, hm⟩ := F.band_dual i (F.idx i) p (x, -17 / 20) hp (by norm_num)
    (F.twist_injective n i (he.trans hfix.symm))
  rcases eq_or_ne m 0 with rfl | h0
  · simp [hx] at hm
  · have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h2 := abs_sub_abs_le_abs_sub ((m : ℝ) * (2 * π)) x
    rw [abs_sub_comm _ x, hx, abs_mul, abs_of_pos Real.two_pi_pos] at h2
    simp only at hm
    nlinarith [F.gap_lt, Real.two_pi_pos]

variable {F}

namespace IsThetaShift

variable [RiemannSurface X] {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ} {η ψ : ℝ}
  (hs : F.IsThetaShift A j n h η ψ) (hη : 0 < η)

include hs hη

/-- **The table of the two windings**: the lenses of the bands off the index are the regions
without the basepoint, with the distinguished point at the upper corners.  The core and the graph of
a band are the two circles with one number. -/
theorem exists_lensTable :
    ∃ (m : ℕ) (T : RegionTable (range ∘ F.family A n h)
        (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) (range fun _ : Fin 1 => F.z)
        (Fin m × Bool) ((Fin m × Bool) ⊕ Unit)),
      (∀ c i, T.quarter (.inl c) i = (lensQuarter c.2 i).map (Prod.mk c.1)) ∧
      (∀ i, T.quarter (.inr ()) i = none) ∧ (Nonempty (Fin m) → 2 ≤ d) ∧
      (∀ c, Nonempty (closure (T.region c) ≃ₜ Metric.closedBall (0 : ℂ) 1)) ∧
      (∀ x ∈ torus (range ∘ F.family A n h) ∩
          torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)),
        LensTable.IsBandChoice T Sum.inl x) ∧
      LensTable.lowerCount T Sum.inl (F.thetaPoint A j n h ψ) = 0 ∧
      (∀ p ∈ offCurves (range ∘ F.family A n h)
          (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)),
        (∀ l, l ≠ F.idx j → ∀ x : ℝ × ℝ, |x.2| < 1 → F.windBand A n l x ≠ p) →
        F.z ∈ connectedComponentIn (offCurves (range ∘ F.family A n h)
          (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) p) ∧
      ∃ (l : Fin m → Fin d) (G : Fin m → ℝ × ℝ → X),
        IsLensFamily (curveUnion (range ∘ F.family A n h))
          (curveUnion (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) G ∧
        (∀ i, range (F.family A n h (l i)) = range fun u => G i (u, 0)) ∧
        (∀ i, range (F.family (A.erase j) n (F.shiftHeights j h η ψ) (l i)) =
          range fun u => G i (u, lensHeight u)) ∧
        ∀ c, T.region c = bandLenses (G c.1) c.2 := by
  classical
  have := F.isOfType.compactSpace
  have := F.isOfType.t2Space
  have : Nonempty X := ⟨F.z⟩
  have hh := hs.small
  set h' := F.shiftHeights j h η ψ with hh'
  set a := F.family A n h with ha
  set b := F.family (A.erase j) n h' with hb
  set e := Fintype.equivFin {l : Fin d // l ≠ F.idx j}
  set em : Fin (Fintype.card {l : Fin d // l ≠ F.idx j}) → Fin d := fun i => (e.symm i).1
  have hne : ∀ i, em i ≠ F.idx j := fun i => (e.symm i).2
  have hem : Injective em := Subtype.val_injective.comp e.symm.injective
  have hex : ∀ l, l ≠ F.idx j → ∃ i, em i = l := fun l hl => ⟨e ⟨l, hl⟩, by simp [em]⟩
  set N : Set X := {x | ∀ l, l ≠ F.idx j → ∀ p : ℝ × ℝ, |p.2| < 1 → F.windBand A n l p ≠ x}
  have hfam : IsBandFamily N fun i => F.windBand A n (em i) :=
    ⟨fun i => F.isBand_windBand A n _, fun i i' p q hp hq he =>
      hem (F.windBand_disjoint A n hp hq he), fun i p hp hN => hN _ (hne i) p hp rfl⟩
  -- the bands, with the distinguished point at their origins
  have htwo : ∀ i, IsTwoCrossing (fun s => h' (em i) s - h (em i) s) ψ (ψ + π) := fun i => by
    convert isTwoCrossing_mul_sin_sub hη ψ using 2 with s
    rw [hh', F.shiftHeights_of_ne (hne i), add_sub_cancel_left]
  obtain ⟨G, hG, hpos, hlow, hup, htop⟩ := exists_topBands hfam (f := fun i => h (em i))
    (g := fun i => h' (em i)) (fun i => hh.contDiff _) (fun i => hs.small_shift.contDiff _)
    (fun i => hh.periodic _) (fun i => hs.small_shift.periodic _) (fun i => hh.abs_lt _)
    (fun i => hs.small_shift.abs_lt _) (a := fun _ => ψ) (b := fun _ => ψ + π) htwo
  have htop' : ∀ i, G i (0, 0) = F.windBand A n (em i)
      (F.thetaAngle A n ψ (em i), h (em i) (F.thetaAngle A n ψ (em i))) := fun i => by
    rw [htop, thetaAngle]
    split_ifs <;> rfl
  have hlow' : ∀ i, range (a (em i)) = range fun u => G i (u, 0) := fun i => by
    rw [hlow, ← Circle.exp_surjective.range_comp]
    exact congrArg range (funext fun s => F.family_exp A n (hh.periodic _) s)
  have hup' : ∀ i, range (b (em i)) = range fun u => G i (u, lensHeight u) := fun i => by
    rw [hup, ← Circle.exp_surjective.range_comp]
    exact congrArg range (funext fun s => by
      rw [hh', F.shiftHeights_of_ne (hne i)]
      exact hs.erase_exp (hne i) s)
  -- the circles of the index
  set μ : Set X := range fun s => F.dual j (s, -3 / 4)
  have hbj : range (b (F.idx j)) = μ := by
    rw [← Circle.exp_surjective.range_comp]
    exact congrArg range (funext hs.erase_idx_exp)
  have hDN : range (a (F.idx j)) ∪ μ ⊆ N := by
    rintro x (⟨u, rfl⟩ | ⟨s, rfl⟩) l hl p hp he
    · exact hl (F.windBand_disjoint A n hp (hh.abs_lt _ _) (he.trans rfl))
    · exact hl (F.eq_idx_of_windBand_eq_dual (q := (s, -3 / 4)) hp (by norm_num) he)
  set A₁ : Set X := curveUnion (range ∘ a)
  set B₁ : Set X := curveUnion (range ∘ b)
  have hlens : IsLensFamily A₁ B₁ G := by
    refine ⟨hG.isBand, hG.eq_of_apply_eq, hpos, fun i p hp => ?_, fun i p hp => ?_⟩
    · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
      constructor
      · intro hm
        obtain ⟨l, hl⟩ := mem_iUnion.1 hm
        rcases eq_or_ne l (F.idx j) with rfl | hne'
        · exact absurd (hDN (Or.inl hl)) (hG.notMem i p hp1)
        · obtain ⟨i', rfl⟩ := hex l hne'
          obtain ⟨v, hv⟩ := (hlow' i' ▸ hl : G i p ∈ range fun u => G i' (u, 0))
          obtain rfl := hG.eq_of_apply_eq i' i (v, 0) p (by simp) hp1 hv
          exact ((hG.isBand i').injective (v, 0) p (by simp) hp1 hv).1.symm
      · intro hm
        refine mem_iUnion.2 ⟨em i, ?_⟩
        rw [comp_apply, hlow' i]
        exact ⟨p.1, by rw [← hm]⟩
    · have hp1 : |p.2| < 1 := hp.trans_lt (by norm_num)
      constructor
      · intro hm
        obtain ⟨l, hl⟩ := mem_iUnion.1 hm
        rcases eq_or_ne l (F.idx j) with rfl | hne'
        · exact absurd (hDN (Or.inr (hbj ▸ hl))) (hG.notMem i p hp1)
        · obtain ⟨i', rfl⟩ := hex l hne'
          obtain ⟨v, hv⟩ := (hup' i' ▸ hl : G i p ∈ range fun u => G i' (u, lensHeight u))
          have hlv : |lensHeight v| < 1 := (abs_lensHeight_lt v).trans (by norm_num)
          obtain rfl := hG.eq_of_apply_eq i' i (v, lensHeight v) p hlv hp1 hv
          obtain ⟨h2, m, hm⟩ := (hG.isBand i').injective (v, lensHeight v) p hlv hp1 hv
          rw [← h2, show v = p.1 + m * (2 * π) by simp only at hm; linarith, lensHeight,
            lensHeight, Real.sin_add_int_mul_two_pi]
      · intro hm
        refine mem_iUnion.2 ⟨em i, ?_⟩
        rw [comp_apply, hup' i]
        exact ⟨p.1, congrArg (G i) (Prod.ext rfl hm.symm)⟩
  -- everything off the lenses is joined to the basepoint
  set Y : Set X := ((⋃ i, G i '' {p | |p.2| < 1 / 2}) ∪ (range (a (F.idx j)) ∪ μ))ᶜ
  have hY : IsPreconnected Y := by
    refine isPreconnected_diff_strips hG.isBand hG.eq_of_apply_eq
      (fun i p hp hm => hG.notMem i p hp (hDN hm)) (by norm_num) (by norm_num) ?_
    convert hh.isPreconnected_family_union_dual hs.mem (r := -3 / 4) (by norm_num) using 2
    rw [← union_assoc, iUnion_congr fun i => (hlow' i).symm]
    refine congrArg (· ∪ μ) (Subset.antisymm (union_subset (iUnion_subset fun i => ?_) ?_)
      (iUnion_subset fun l => ?_))
    · exact subset_iUnion (fun l => range (a l)) (em i)
    · exact subset_iUnion (fun l => range (a l)) (F.idx j)
    · rcases eq_or_ne l (F.idx j) with rfl | hl
      · exact subset_union_right
      · obtain ⟨i, rfl⟩ := hex l hl
        exact (subset_iUnion (fun i => range (a (em i))) i).trans subset_union_left
  have hYoff : Y ⊆ offCurves (range ∘ a) (range ∘ b) := by
    rintro x hx (hm | hm) <;> obtain ⟨l, hl⟩ := mem_iUnion.1 hm <;>
      rcases eq_or_ne l (F.idx j) with rfl | hne'
    · exact hx (Or.inr (Or.inl hl))
    · obtain ⟨i, rfl⟩ := hex l hne'
      obtain ⟨v, rfl⟩ := (hlow' i ▸ hl : x ∈ range fun u => G i (u, 0))
      exact hx (Or.inl (mem_iUnion.2 ⟨i, (v, 0), by norm_num, rfl⟩))
    · exact hx (Or.inr (Or.inr (hbj ▸ hl)))
    · obtain ⟨i, rfl⟩ := hex l hne'
      obtain ⟨v, rfl⟩ := (hup' i ▸ hl : x ∈ range fun u => G i (u, lensHeight u))
      exact hx (Or.inl (mem_iUnion.2 ⟨i, (v, lensHeight v), abs_lensHeight_lt v, rfl⟩))
  have hmemY : ∀ x ∈ offCurves (range ∘ a) (range ∘ b),
      (∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x) → x ∈ Y := by
    rintro x hx hoff (hm | hm | hm)
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hm
      exact hoff i p hp he
    · exact hx (Or.inl (mem_iUnion.2 ⟨F.idx j, hm⟩))
    · exact hx (Or.inr (mem_iUnion.2 ⟨F.idx j, (hbj.symm ▸ hm : x ∈ range (b (F.idx j)))⟩))
  have hzN : F.z ∈ N := fun l _ p hp => F.windBand_ne_z A n l hp
  have hzoff : F.z ∈ offCurves (range ∘ a) (range ∘ b) := fun hm =>
    hm.elim (F.z_notMem_family hh.abs_lt) (F.z_notMem_family hs.small_shift.abs_lt)
  have hzY : F.z ∈ Y := hmemY _ hzoff fun i p hp he =>
    hG.notMem i p (hp.trans (by norm_num)) (he ▸ hzN)
  have hout : ∀ x ∈ offCurves (range ∘ a) (range ∘ b),
      (∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x) →
      ∃ w ∈ range fun _ : Fin 1 => F.z,
        w ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) x :=
    fun x hx hoff => ⟨F.z, ⟨0, rfl⟩,
      hY.subset_connectedComponentIn (hmemY x hx hoff) hYoff hzY⟩
  -- the crossing at the index
  set q : X := F.dual j (F.windAngle n h j (-3 / 4), -3 / 4)
  have hqa : q ∈ range (a (F.idx j)) := (hh.dual_mem_family_iff hs.mem
    (p := (F.windAngle n h j (-3 / 4), -3 / 4)) (by norm_num)).2 ⟨0, by simp⟩
  have hqb : q ∈ range (b (F.idx j)) := hbj ▸ ⟨_, rfl⟩
  have hqG : ∀ i (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → G i p ≠ q := fun i p hp he =>
    hG.notMem i p (hp.trans_lt (by norm_num)) (he ▸ hDN (Or.inl hqa))
  have hqmem : ∀ x, (∃ _ : Unit, q = x) ↔ x ∈ A₁ ∩ B₁ ∧
      ∀ i (p : ℝ × ℝ), |p.2| < 1 / 2 → G i p ≠ x := by
    refine fun x => ⟨?_, fun ⟨⟨hx, hx'⟩, hoff⟩ => ⟨(), ?_⟩⟩
    · rintro ⟨-, rfl⟩
      exact ⟨⟨mem_iUnion.2 ⟨_, hqa⟩, mem_iUnion.2 ⟨_, hqb⟩⟩, fun i p hp => hqG i p hp.le⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hx
      obtain ⟨l', hl'⟩ := mem_iUnion.1 hx'
      obtain ⟨-, ⟨-, rfl⟩ | ⟨hne', -⟩⟩ := hs.eq_or_eq_of_mem hl hl'
      · rfl
      · obtain ⟨i, rfl⟩ := hex l hne'
        obtain ⟨v, rfl⟩ := (hlow' i ▸ hl : x ∈ range fun u => G i (u, 0))
        exact absurd rfl (hoff i (v, 0) (by norm_num))
  have hU : (⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ ∈ 𝓝 q := by
    refine (isClosed_iUnion_of_finite fun i =>
      (hG.isBand i).isClosed_image_middle).isOpen_compl.mem_nhds ?_
    rintro hm
    obtain ⟨i, p, ⟨-, hp⟩, he⟩ := mem_iUnion.1 hm
    exact hqG i p (abs_le.2 hp) he
  obtain ⟨u, hu⟩ := hqa
  obtain ⟨u', hu'⟩ := hqb
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective u'
  have hsm : ∀ (c : Circle → X), Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) := fun c hc =>
    (hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)
  obtain ⟨_, _, Ψ, -, -, -, -, hΨ, hΨU, -, -, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero (hh.isCurveFamily A) (hs.small_shift.isCurveFamily (A.erase j)) hs.crosses
    (fun l => hsm _ (F.isSmoothEmbedding_family A n (hh.contDiff l) (hh.periodic l) (hh.abs_lt l)))
    (fun l => hsm _ (F.isSmoothEmbedding_family _ n (hs.small_shift.contDiff l)
      (hs.small_shift.periodic l) (hs.small_shift.abs_lt l)))
    (hu.trans hu'.symm) (U := (⋃ i, G i '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ)
    (by rw [← ha, hu]; exact hU)
  rw [← ha, hu] at hΨ
  have hchart : ∀ _ : Unit, ∃ Φ : OpenPartialHomeomorph X ℂ, IsStraightening 1 q Φ ∧
      (∀ z ∈ Φ.source, (z ∈ A₁ ↔ (Φ z).im = 0) ∧ (z ∈ B₁ ↔ (Φ z).re = 0)) ∧
      ∀ i, ∃ w ∈ range fun _ : Fin 1 => F.z, w ∈ connectedComponentIn
        (offCurves (range ∘ a) (range ∘ b)) (quadrantPoint (CornerChart.onUniv Φ) i) := by
    refine fun _ => ⟨Ψ, hΨ, hax, fun i => hout _ (quadrantPoint_mem_offCurves
      (CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax) i)
      fun i' p hp he => ?_⟩
    have hsrc : quadrantPoint (CornerChart.onUniv Ψ) i ∈ Ψ.source := Ψ.map_target (by
      rw [hΨ.target_eq, Metric.mem_ball, dist_zero_right]
      exact (CornerChart.middle_mem_sector i).1)
    exact hΨU hsrc (mem_iUnion.2 ⟨i', p, ⟨trivial, abs_le.1 hp.le⟩, he⟩)
  obtain ⟨T, hreg, hT0, hTq, hT1, hT2⟩ := hlens.exists_table (W := range fun _ : Fin 1 => F.z)
    (fun i p hp => by
      rintro ⟨_, hk⟩
      exact hG.notMem i p hp (hk ▸ hzN))
    hout (fun _ : Unit => q) (fun _ _ _ => rfl) hqmem hchart
  refine ⟨_, T, hT1, hT2 (), fun hm => ?_, fun c => ?_, ?_, ?_, fun p hp hoff => ?_, em, G, hlens,
    hlow', hup', hreg⟩
  · obtain ⟨i⟩ := hm
    by_contra hd
    exact hne i (Fin.ext (by omega))
  · rw [hreg]
    exact (hG.isBand c.1).nonempty_homeomorph_closure_lenses c.2
  rotate_left 2
  · obtain ⟨w, ⟨_, rfl⟩, hw⟩ := hout p hp fun i x hx he =>
      hG.notMem i x (hx.trans (by norm_num)) (he ▸ fun l hl y hy => hoff l hl y hy)
    exact hw
  all_goals
    set circ : (Fin _ × Bool) ⊕ Unit → Fin d := Sum.elim (fun c => em c.1) fun _ => F.idx j
      with hcirc'
    have hcirc : ∀ c, (T.crossing c : X) ∈ range (a (circ c)) := by
      rintro (c | ⟨⟩)
      · simp only [hT0, hcirc', Sum.elim_inl]
        rw [hlow' c.1]
        exact mem_range_self _
      · simp only [hTq, hcirc', Sum.elim_inr]
        exact ⟨_, hu⟩
    have hone : ∀ {x : X} {l l' : Fin d}, x ∈ range (a l) → x ∈ range (a l') → l = l' :=
      fun hl hl' => by
        by_contra hll
        exact disjoint_left.1 ((hh.isCurveFamily A).disjoint hll) hl hl'
    have hcount : ∀ (P : Fin d → X), (∀ l, P l ∈ range (a l)) → ∀ c,
        (SymmetricProductSpace.points (SymmetricProductSpace.mk P)).count (T.crossing c : X) =
          if P (circ c) = (T.crossing c : X) then 1 else 0 := by
      intro P hP c
      refine (DomainBoundary.count_points_mk P _).trans ?_
      have hk : ∀ l, P l = (T.crossing c : X) → l = circ c := fun l hl =>
        hone (hP l) (hl ▸ hcirc c)
      split_ifs with hc
      · exact Finset.card_eq_one.2 ⟨circ c, Finset.eq_singleton_iff_unique_mem.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩,
            fun l hl => hk l (Finset.mem_filter.1 hl).2⟩⟩
      · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun l _ hl => hc (hk l hl ▸ hl))
    have hne' : ∀ i, (T.crossing (.inl (i, true)) : X) ≠ T.crossing (.inl (i, false)) :=
      fun i he => by simpa using T.crossing.injective (Subtype.ext he)
  · rintro _ ⟨⟨P, hP, rfl⟩, Q, hQ, hQP⟩
    obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hQP
    have hc : ∀ l, ∃ c, (T.crossing c : X) = P l := fun l =>
      (T.crossing.surjective ⟨P l, mem_iUnion.2 ⟨l, hP l⟩,
        mem_iUnion.2 ⟨τ l, (congrFun hτ l).symm ▸ hQ (τ l)⟩⟩).imp fun c hc =>
          congrArg Subtype.val hc
    refine ⟨fun p hp => ?_, fun i => ?_⟩
    · rw [SymmetricProductSpace.points_mk] at hp
      obtain ⟨l, rfl⟩ : ∃ l, P l = p := by simpa [List.mem_ofFn] using hp
      exact hc l
    · obtain ⟨c, hci⟩ := hc (em i)
      have hci' : circ c = em i := hone (hcirc c) (hci ▸ hP (em i))
      rw [hcount P hP, hcount P hP]
      simp only [hcirc', Sum.elim_inl, ← hci]
      rcases c with ⟨i', _ | _⟩ | ⟨⟩
      · obtain rfl := hem hci'
        simp [(hne' i').symm]
      · obtain rfl := hem hci'
        simp [hne' i']
      · exact absurd hci'.symm (hne i)
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [thetaPoint]
    refine (hcount _ (fun l => ?_) (.inl (i, false))).trans (if_neg ?_)
    · split_ifs with hl
      · exact hl ▸ ⟨_, hu⟩
      · exact ⟨_, F.family_exp A n (hh.periodic l) _⟩
    · simp only [hcirc', Sum.elim_inl, if_neg (hne i), ← htop']
      intro he
      refine hne' i ?_
      rw [← he, hT0]
      rfl

variable (hd : 0 < d) (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
  (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ)

/-- **The pair of the two windings is admissible.** -/
theorem isAdmissible_pair : ((hs.triple hd hA hA').pair 1 2 (by decide)).IsAdmissible := by
  obtain ⟨m, T, hT, -⟩ := hs.exists_lensTable hη
  exact isAdmissible_of_lensTable (D := (hs.triple hd hA hA').pair 1 2 (by decide)) (T := T) hT

/-- **The distinguished point is a cycle for generic paths**: the discs of index one from it are
finitely many, have multiplicity zero at points off the circles and off the bands of the other
indices, such as the basepoint and the turning points, and their weights there sum to zero. -/
theorem holdsForGenericPath_thetaCycle
    (Δ : AnalyticData ((hs.triple hd hA hA').pair 1 2 (by decide))) :
    Δ.HoldsForGenericPath fun J => ∀ θ : ((hs.triple hd hA hA').pair 1 2 (by decide)).Generator,
      θ.1 = F.thetaPoint A j n h ψ →
      (∀ y, Finite (Disc ((hs.triple hd hA hA').pair 1 2 (by decide)).lower
        ((hs.triple hd hA hA').pair 1 2 (by decide)).upper J θ y)) ∧
      ∀ (l : ℕ) (q : Fin l → X),
        (∀ i, q i ∉ circleSet (F.family A n h)) →
        (∀ i, q i ∉ circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ))) →
        (∀ i l', l' ≠ F.idx j → ∀ x : ℝ × ℝ, |x.2| < 1 → F.windBand A n l' x ≠ q i) →
        (∀ y (t : Disc ((hs.triple hd hA hA').pair 1 2 (by decide)).lower
            ((hs.triple hd hA hA').pair 1 2 (by decide)).upper J θ y) i,
          IsClassMultiplicity (range ∘ ((hs.triple hd hA hA').pair 1 2 (by decide)).lower)
            (range ∘ ((hs.triple hd hA hA').pair 1 2 (by decide)).upper) (q i) t.1.1 0) ∧
        ∀ (R : Type v) [CommRing R] [CharP R 2] (u : Fin l → R) y,
          Weighted.discSum u ((hs.triple hd hA hA').pair 1 2 (by decide)).lower
            ((hs.triple hd hA hA').pair 1 2 (by decide)).upper q J θ y = 0 := by
  obtain ⟨m, T, hT, hT', hm, hclosed, hchoice, htop, hjoin, -⟩ := hs.exists_lensTable hη
  obtain ⟨G, hG, hdense, hP⟩ := holdsForGenericPath_lensCycle.{v}
    (D := (hs.triple hd hA hA').pair 1 2 (by decide)) (T := T) (e := Sum.inl) Sum.inl_injective hT
    (fun c hc i => by
      rcases c with c | ⟨⟩
      exacts [absurd ⟨c, rfl⟩ hc, hT' i])
    rfl (fun x => hchoice x.1 x.2) hm hclosed Δ
  refine ⟨G, hG, hdense, fun J hJ θ hθ => ?_⟩
  obtain ⟨hfin, hsum⟩ := hP J hJ θ (hθ ▸ htop)
  exact ⟨hfin, fun l q hqA hqA' hqband => hsum l q (fun i hm => hm.elim (hqA i) (hqA' i))
    fun i _ => hjoin (q i) (fun hm => hm.elim (hqA i) (hqA' i)) (hqband i)⟩

end IsThetaShift

end FloerTheory.TorsionNonvanishing.WindFrame

end
