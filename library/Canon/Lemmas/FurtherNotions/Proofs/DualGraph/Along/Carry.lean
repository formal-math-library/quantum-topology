/-
Moving the dual lines of a tetrahedron onto the legs of a ribbon graph.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Level
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Line
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Push
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Leg
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Strand

/-!
# Moving the dual lines onto the legs

The legs of a ribbon graph that leave the coupon at the centre of a tetrahedron are the images of
the explicit lines to the faces under a move inside the tetrahedron that fixes the coupon.

## Main results

* `FurtherNotions.DualGraph.exists_isCellMove_dualLine`: the move.
-/

open Set Filter Function RibbonGraphB DefectTQFT FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.DualGraph

/-- The quarter of a face is open. -/
theorem isOpen_inQuarter (i : Fin 4) : IsOpen {z : ℝ × ℝ × ℝ | InQuarter i (bary z)} := by
  have hc : ∀ j, Continuous fun z => bary z j := fun j =>
    (continuous_apply j).comp continuous_bary
  simp only [InQuarter, ofPred_and]
  exact (isOpen_lt ((hc i).add (hc _)) continuous_const).inter
    (isOpen_lt ((hc i).add (hc _)) continuous_const)

/-- The part of the quarter of a face above the level `θ`, away from the other faces. -/
def quarterAbove (i : Fin 4) (θ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {z | (∀ j, j ≠ i → 0 < bary z j) ∧ InQuarter i (bary z) ∧ θ < height i z}

/-- It is open. -/
theorem isOpen_quarterAbove (i : Fin 4) (θ : ℝ) : IsOpen (quarterAbove i θ) := by
  have hc : ∀ j, Continuous fun z => bary z j := fun j =>
    (continuous_apply j).comp continuous_bary
  rw [quarterAbove, ofPred_and, ofPred_and]
  refine IsOpen.inter ?_ ((isOpen_inQuarter i).inter (isOpen_lt continuous_const
    (continuous_const.mul (((hc 0).add (hc 2)).sub continuous_const))))
  rw [ofPred_forall]
  refine isOpen_iInter_of_finite fun j => ?_
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (hc j)

/-- It is convex. -/
theorem convex_quarterAbove (i : Fin 4) (θ : ℝ) : Convex ℝ (quarterAbove i θ) := by
  rintro z ⟨hz, hq, hh⟩ z' ⟨hz', hq', hh'⟩ a b ha hb hab
  have key : ∀ {u v c : ℝ}, u < c → v < c → a * u + b * v < c := fun {u v c} hu hv =>
    mem_Iio.1 (convex_Iio (𝕜 := ℝ) c (mem_Iio.2 hu) (mem_Iio.2 hv) ha hb hab)
  have key' : ∀ {u v c : ℝ}, c < u → c < v → c < a * u + b * v := fun {u v c} hu hv =>
    mem_Ioi.1 (convex_Ioi (𝕜 := ℝ) c (mem_Ioi.2 hu) (mem_Ioi.2 hv) ha hb hab)
  simp only [quarterAbove, mem_ofPred_eq, InQuarter, height, bary_combination z z' hab,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun j hj => key' (hz j hj) (hz' j hj), ⟨?_, ?_⟩, ?_⟩
  · convert key hq.1 hq'.1 using 1; ring
  · convert key hq.2 hq'.2 using 1; ring
  · convert key' hh hh' using 1
    simp only [height]
    obtain rfl : b = 1 - a := by linarith
    ring

/-- The translation of an explicit line onto a curve with the same beginning and end. -/
theorem exists_translation {i : Fin 4} {a b : ℝ} (hab : a < b) {σ γ : ℝ → ℝ × ℝ × ℝ}
    (hσ : ContDiff ℝ 1 σ) (hγ : ContDiff ℝ 1 γ) (hσi : ∀ x, bary (σ x) i = x)
    (hγi : ∀ x, bary (γ x) i = x) (h0 : γ 0 = σ 0) (hab' : ∀ x ∈ Icc a b, γ x = σ x) :
    ∃ w : ℝ → ℝ × ℝ × ℝ, ContDiffOn ℝ 1 w (Ici 0) ∧ (∀ x, rate (w x) i = 0) ∧
      (∀ x, x ∉ Ioo 0 a → w x = 0) ∧ ∀ x ∈ Icc 0 b, σ x + w x = γ x := by
  classical
  let w : ℝ → ℝ × ℝ × ℝ := fun x => if x ∈ Ioo 0 a then γ x - σ x else 0
  have hw : ∀ x ∈ Icc 0 b, w x = γ x - σ x := fun x hx => by
    by_cases h : x ∈ Ioo 0 a
    · exact if_pos h
    · refine (if_neg h).trans (sub_eq_zero.2 ?_).symm
      rcases hx.1.eq_or_lt with rfl | h1
      · exact h0
      · exact hab' x ⟨not_lt.1 fun h2 => h ⟨h1, h2⟩, hx.2⟩
  refine ⟨w, fun x hx => ?_, fun x => ?_, fun x hx => if_neg hx, fun x hx => by
    rw [hw x hx, add_sub_cancel]⟩
  · rcases lt_or_ge x b with h | h
    · refine (hγ.sub hσ).contDiffWithinAt.congr_of_eventuallyEq ?_ (hw x ⟨hx, h.le⟩)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds h)] with y hy hy'
      exact hw y ⟨hy, hy'.le⟩
    · have h1 : ∀ᶠ y in 𝓝 x, w y = 0 := by
        filter_upwards [lt_mem_nhds (hab.trans_le h)] with y hy
        exact if_neg fun h2 => hy.not_gt h2.2
      exact contDiffWithinAt_const.congr_of_eventuallyEq (nhdsWithin_le_nhds h1) h1.self_of_nhds
  · by_cases h : x ∈ Ioo 0 a
    · have h1 : bary (γ x) i - bary (σ x) i = rate (γ x - σ x) i := by
        rw [bary, bary, map_sub]
        simp
      rw [show w x = _ from if_pos h, ← h1, hγi, hσi, sub_self]
    · rw [show w x = _ from if_neg h, map_zero]
      rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] [T2Space M] [CompactSpace M] {T : TriangulationB M}
  {s : T.Simplex 3} {ε : ℤˣ} {r δ : ℝ} {Q : CouponSquare s ((ε : ℤ) : ℝ)} {i : Fin 4}
  {P L : ℝ → TangentBundle (𝓡∂ (2 + 1)) M}

/-- **The explicit line moves onto a leg.** -/
theorem exists_isCellMove_leg (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (hr : 0 < r) (hr4 : r < 1 / 4)
    (hQ : ∀ q ∈ wideSquare, cellCoord T s (Q.square q) = rectangle r ((ε : ℤ) : ℝ) q)
    (hQr : Q.threshold = r / 2) (hg : IsGerm T s i P δ) (hL : IsLeg Q i P L) :
    ∃ (e : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (w : ℝ → ℝ × ℝ × ℝ), IsCellMove e ∧
      (∀ z, z ∉ quarterAbove i (r / 2) → e z = z) ∧ ContDiffOn ℝ 1 w (Ici 0) ∧
      (∀ x, rate (w x) i = 0) ∧
      (∃ δ > 0, ∀ z, ‖z - dualLine ε r i (bary z i)‖ ≤ δ → e z = z + w (bary z i)) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, bary (cellCoord T s (L u).1) i ∈ Icc 0 ((1 - 2 * r) / 4) ∧
        dualLine ε r i (bary (cellCoord T s (L u).1) i) +
          w (bary (cellCoord T s (L u).1) i) = cellCoord T s (L u).1 := by
  have hins : ∀ u ∈ Icc (0 : ℝ) 1, (L u).1 ∈ T.simplex s.1 := fun u hu => hL.mem_simplex hg hu
  have hlev : ContinuousOn (fun u => bary (cellCoord T s (L u).1) i) (Icc 0 1) :=
    ((continuous_apply i).comp (continuous_bary.comp (continuous_cellCoord s))).comp_continuousOn
      (contMDiffOn_proj hL.smooth).continuousOn
  obtain ⟨γ, hγ, hγi, hγL⟩ := exists_levelCurve (i := i)
    (continuousOn_germVelocity hT (contMDiffOn_proj hL.smooth) zero_lt_one hins)
    (fun u hu => hasDerivWithinAt_germ hT hL.smooth hu hins) hL.falls
  -- the beginning
  have hst : ∀ u ∈ Icc (0 : ℝ) (1 / 4),
      cellCoord T s (L u).1 = dualLine ε r i ((1 - 2 * r * (1 + u)) / 4) := fun u hu => by
    rw [hL.stretch u hu, hQ _ (legStart_mem ?_ i ⟨hu.1, hu.2.trans (by norm_num)⟩),
      rectangle_legStart ε hr i (hu.2.trans (by norm_num))]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hst' : ∀ u ∈ Icc (0 : ℝ) (1 / 4),
      bary (cellCoord T s (L u).1) i = (1 - 2 * r * (1 + u)) / 4 := fun u hu => by
    rw [hst u hu, bary_dualLine]
  have hγσ : ∀ x ∈ Icc ((1 - 5 / 2 * r) / 4) ((1 - 2 * r) / 4), γ x = dualLine ε r i x := by
    intro x hx
    have hu : (1 - 4 * x) / (2 * r) - 1 ∈ Icc (0 : ℝ) (1 / 4) := by
      rw [mem_Icc, sub_nonneg, one_le_div (by positivity), sub_le_iff_le_add,
        div_le_iff₀ (by positivity)]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h1 : (1 - 2 * r * (1 + ((1 - 4 * x) / (2 * r) - 1))) / 4 = x := by
      field_simp
      ring
    have h2 := hγL _ ⟨hu.1, hu.2.trans (by norm_num)⟩
    rwa [hst' _ hu, hst _ hu, h1] at h2
  -- the end
  have h1L : cellCoord T s (L 1).1 = dualLine ε r i 0 := by
    obtain ⟨c, hc, hfin⟩ := hL.final
    rw [hfin 1 ⟨hc.le, le_rfl⟩, sub_self, hg.base, cellCoord_facePoint,
      dualLine_zero ε hr (by linarith)]
  have h1i : bary (cellCoord T s (L 1).1) i = 0 := by rw [h1L, bary_dualLine]
  have hγ0 : γ 0 = dualLine ε r i 0 := by
    have h := hγL 1 (right_mem_Icc.2 zero_le_one)
    rwa [h1i, h1L] at h
  obtain ⟨w, hwC, hwi, hwa, hwγ⟩ := exists_translation
    (show (1 - 5 / 2 * r) / 4 < (1 - 2 * r) / 4 by linarith) (contDiff_dualLine ε r i) hγ
    (bary_dualLine ε r i) hγi hγ0 hγσ
  have hσR : ∀ x ∈ Ico 0 ((1 - 2 * r) / 4), dualLine ε r i x ∈ quarterAbove i (r / 2) :=
    fun x hx => ⟨(dualLine_mem ε hr hr4 i hx).1, inQuarter_dualLine ε hr hr4 i ⟨hx.1, hx.2.le⟩,
      (dualLine_mem ε hr hr4 i hx).2⟩
  have hγR : ∀ x ∈ Icc 0 ((1 - 5 / 2 * r) / 4), γ x ∈ quarterAbove i (r / 2) := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      (hlev.mono (Icc_subset_Icc (by norm_num) le_rfl)) (show x ∈ Icc _ _ by
        rw [h1i, hst' _ ⟨by norm_num, le_rfl⟩]
        exact ⟨hx.1, hx.2.trans (le_of_eq (by ring))⟩)
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by norm_num) hu.1, hu.2⟩
    rw [hγL u hu1]
    rcases hu.1.eq_or_lt with rfl | h1
    · rw [hst _ ⟨by norm_num, le_rfl⟩]
      exact hσR _ ⟨by linarith, by linarith⟩
    refine ⟨fun j hj => ?_, hL.quarter u hu1, hQr ▸ hL.above u hu1 h1⟩
    rcases hu.2.eq_or_lt with rfl | h2
    · rw [h1L]
      exact (hσR 0 ⟨le_rfl, by linarith⟩).1 j hj
    · exact cellCoord_mem_openCell (hL.mem u ⟨hu1.1, h2⟩) j
  obtain ⟨e, he, heσ, heR⟩ := exists_isCellMove_add (a := (1 - 5 / 2 * r) / 4)
    (contDiff_dualLine ε r i).contDiffOn hwC hwi hwa (isOpen_quarterAbove i (r / 2))
    (fun z hz hzi j => by
      rcases eq_or_ne j i with rfl | hj
      · exact hzi
      · exact hz.1 j hj) fun t ht x hx => by
      have h1 := convex_quarterAbove i (r / 2) (hσR x ⟨hx.1, by linarith [hx.2]⟩) (hγR x hx)
        (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
      rwa [← hwγ x ⟨hx.1, by linarith [hx.2]⟩, smul_add, ← add_assoc, ← add_smul, sub_add_cancel,
        one_smul] at h1
  have hlevel : ∀ u ∈ Icc (0 : ℝ) 1,
      bary (cellCoord T s (L u).1) i ∈ Icc 0 ((1 - 2 * r) / 4) := fun u hu => by
    have h1 := (hL.strictAntiOn hT hg).antitoneOn hu (right_mem_Icc.2 zero_le_one) hu.2
    have h2 := (hL.strictAntiOn hT hg).antitoneOn (left_mem_Icc.2 zero_le_one) hu hu.1
    have h3 := hst' 0 ⟨le_rfl, by norm_num⟩
    rw [add_zero, mul_one] at h3
    exact ⟨h1i.symm.trans_le h1, h2.trans_eq h3⟩
  exact ⟨e, w, he, heR, hwC, hwi, heσ, fun u hu => ⟨hlevel u hu, by
    rw [hwγ _ (hlevel u hu), hγL u hu]⟩⟩

/-- Of four maps only one moves the point `z`, and none its image. -/
theorem comp_four_eq {α : Type*} {f : Fin 4 → α → α} {z z' : α} (h : f i z = z')
    (hz : ∀ j, j ≠ i → f j z = z) (hz' : ∀ j, j ≠ i → f j z' = z') :
    f 0 (f 1 (f 2 (f 3 z))) = z' := by
  fin_cases i <;> simp_all

/-- **The explicit lines move onto the legs**, by a map that fixes the coupon and whose differential
at the points of a line fixes the directions of the levels. -/
theorem exists_isCellMove_dualLine (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (hr : 0 < r) (hr4 : r < 1 / 4)
    (hQ : ∀ q ∈ wideSquare, cellCoord T s (Q.square q) = rectangle r ((ε : ℤ) : ℝ) q)
    (hQr : Q.threshold = r / 2) {P L : Fin 4 → ℝ → TangentBundle (𝓡∂ (2 + 1)) M} {δ : Fin 4 → ℝ}
    (hg : ∀ i, IsGerm T s i (P i) (δ i)) (hL : ∀ i, IsLeg Q i (P i) (L i)) :
    ∃ e, IsCellMove e ∧
      (∀ q ∈ unitSquare, e (rectangle r ((ε : ℤ) : ℝ) q) = rectangle r ((ε : ℤ) : ℝ) q) ∧
      ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc 0 ((1 - 2 * r) / 4),
        e (dualLine ε r i x) = cellCoord T s (L i u).1 ∧
        (u < 1 → ∃ v, rate v i = 0 ∧ HasFDerivAt e
          (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) + (levelRate i).smulRight v)
          (dualLine ε r i x)) := by
  choose e w he heR hwC hwi heσ hwL using fun i =>
    exists_isCellMove_leg hT hr hr4 hQ hQr (hg i) (hL i)
  have hne : ∀ i j, j ≠ i → ∀ z, InQuarter i (bary z) → e j z = z := fun i j hj z hz =>
    heR j z fun h => hj (eq_of_inQuarter h.2.1 hz (sum_bary z))
  refine ⟨e 0 ∘ e 1 ∘ e 2 ∘ e 3, (he 0).comp ((he 1).comp ((he 2).comp (he 3))), fun q hq => ?_,
    fun i u hu => ?_⟩
  · have h : ∀ i, e i (rectangle r ((ε : ℤ) : ℝ) q) = rectangle r ((ε : ℤ) : ℝ) q := fun i =>
      heR i _ fun h => h.2.2.not_ge (by
        rw [← hQ q (unitSquare_subset_wideSquare hq), ← hQr]
        exact Q.height_le q hq i)
    simp only [comp_apply, h]
  · obtain ⟨hx, hxL⟩ := hwL i u hu
    set x := bary (cellCoord T s (L i u).1) i
    obtain ⟨δ', hδ', heδ⟩ := heσ i
    have hei : e i (dualLine ε r i x) = cellCoord T s (L i u).1 := by
      rw [heδ _ (by rw [bary_dualLine, sub_self, norm_zero]; exact hδ'.le), bary_dualLine, hxL]
    have hq1 : InQuarter i (bary (dualLine ε r i x)) := inQuarter_dualLine ε hr hr4 i hx
    have hq2 : InQuarter i (bary (cellCoord T s (L i u).1)) := (hL i).quarter u hu
    refine ⟨x, hx, comp_four_eq hei (fun j hj => hne i j hj _ hq1) fun j hj => hne i j hj _ hq2,
      fun hu1 => ?_⟩
    have hx0 : 0 < x := cellCoord_mem_openCell ((hL i).mem u ⟨hu.1, hu1⟩) i
    have hw : HasDerivAt (w i) (deriv (w i) x) x :=
      (((hwC i).contDiffAt (Ici_mem_nhds hx0)).differentiableAt one_ne_zero).hasDerivAt
    have hwx : levelRate i (deriv (w i) x) = 0 := by
      have h := (levelRate i).hasFDerivAt.comp_hasDerivAt x hw
      exact h.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall (hwi i)))
    have hd : HasFDerivAt (fun z => z + w i (bary z i)) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) +
        (levelRate i).smulRight (deriv (w i) x)) (dualLine ε r i x) := by
      have h : HasDerivAt (w i) (deriv (w i) x) (bary (dualLine ε r i x) i) := by
        rwa [bary_dualLine]
      refine (hasFDerivAt_id _).add ((h.hasFDerivAt.comp (dualLine ε r i x)
        (hasFDerivAt_level i _)).congr_fderiv ?_)
      ext <;> simp
    refine ⟨_, hwx, hd.congr_of_eventuallyEq ?_⟩
    have h0 : dualLine ε r i x + w i (bary (dualLine ε r i x) i) = cellCoord T s (L i u).1 := by
      rw [bary_dualLine, hxL]
    have h1 : Continuous fun z => ‖z - dualLine ε r i (bary z i)‖ :=
      (continuous_id.sub ((contDiff_dualLine ε r i).continuous.comp
        ((continuous_apply i).comp continuous_bary))).norm
    filter_upwards [(isOpen_inQuarter i).mem_nhds hq1,
      hd.continuousAt.preimage_mem_nhds ((isOpen_inQuarter i).mem_nhds (h0.symm ▸ hq2)),
      h1.continuousAt.preimage_mem_nhds (Iic_mem_nhds (show _ < δ' by
        rwa [bary_dualLine, sub_self, norm_zero]))] with z hz hz' hzδ
    exact comp_four_eq (heδ z hzδ) (fun j hj => hne i j hj z hz) fun j hj => hne i j hj _ hz'

end FurtherNotions.DualGraph

end
