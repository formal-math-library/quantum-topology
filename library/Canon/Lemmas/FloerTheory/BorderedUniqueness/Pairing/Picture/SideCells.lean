/-
The cells beside the crossing of the axes as quarters of its chart.
-/
import Canon.Lemmas.Manifold3.CrossingChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Picture.Cells

/-!
# The cells beside the crossing of the axes

A subgraph over an interval is taken to another one by stretching each line outside a small
interval at the origin, so a homeomorphism fixes a small square at the corner.  This takes a
quarter of the chart at the crossing of the axes onto the cell beside it, keeping small points.

## Main statements

* `FloerTheory.BorderedUniqueness.exists_homeomorph_subGraph`: subgraphs.
* `FloerTheory.BorderedUniqueness.exists_homeomorph_sideCell`: the quarters and their cells.
-/

open Set Metric Topology HeegaardFloer FloerTheory.DiagonalPiece

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The points under a graph over an open interval at the origin. -/
def subGraph (V : ℝ) (w : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | p.2 ∈ Ioo 0 V ∧ p.1 ∈ Ioo 0 (w p.2)}

/-- The line stretched above `m` so that `W` goes to `W'`. -/
def stretchAbove (m W W' u : ℝ) : ℝ :=
  u + max 0 (u - m) * ((W' - W) / (W - m))

theorem stretchAbove_of_le {m W W' u : ℝ} (h : u ≤ m) : stretchAbove m W W' u = u := by
  rw [stretchAbove, max_eq_left (by linarith), zero_mul, add_zero]

theorem stretchAbove_of_ge {m W W' u : ℝ} (hW : m < W) (h : m ≤ u) :
    stretchAbove m W W' u = m + (u - m) * ((W' - m) / (W - m)) := by
  have : W - m ≠ 0 := by linarith
  rw [stretchAbove, max_eq_right (by linarith)]
  field_simp
  ring

theorem stretchAbove_mem {m W W' u : ℝ} (hm : 0 < m) (hW : m < W) (hW' : m < W')
    (hu : u ∈ Ioo 0 W) :
    stretchAbove m W W' u ∈ Ioo 0 W' := by
  rcases le_total u m with h | h
  · rw [stretchAbove_of_le h]
    exact ⟨hu.1, h.trans_lt hW'⟩
  · rw [stretchAbove_of_ge hW h]
    have h0 : 0 ≤ (u - m) * ((W' - m) / (W - m)) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
    refine ⟨by linarith, ?_⟩
    have : (u - m) * ((W' - m) / (W - m)) < W' - m := by
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith), mul_comm (W' - m)]
      exact mul_lt_mul_of_pos_right (by linarith [hu.2]) (by linarith)
    linarith

theorem stretchAbove_stretchAbove {m W W' : ℝ} (hW : m < W) (hW' : m < W') (u : ℝ) :
    stretchAbove m W' W (stretchAbove m W W' u) = u := by
  rcases le_total u m with h | h
  · rw [stretchAbove_of_le h, stretchAbove_of_le h]
  · have h1 : W - m ≠ 0 := by linarith
    have h2 : W' - m ≠ 0 := by linarith
    have h3 : 0 ≤ (u - m) * ((W' - m) / (W - m)) :=
      mul_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))
    rw [stretchAbove_of_ge hW h, stretchAbove_of_ge hW' (by linarith)]
    field_simp
    ring

/-- **Two subgraphs are homeomorphic by a map that fixes a small square at the origin.** -/
theorem exists_homeomorph_subGraph {V V' η : ℝ} {w w' : ℝ → ℝ} (hη : 0 < η) (hV : η < V)
    (hV' : η < V') (hw : ContinuousOn w (Ioo 0 V)) (hw' : ContinuousOn w' (Ioo 0 V'))
    (hpos : ∀ v ∈ Ioo 0 V, 0 < w v) (hpos' : ∀ v ∈ Ioo 0 V', 0 < w' v)
    (hlow : ∀ v ∈ Ioo 0 η, 2 * η ≤ w v ∧ 2 * η ≤ w' v) :
    ∃ h : subGraph V w ≃ₜ subGraph V' w', ∀ p : subGraph V w,
      p.1.1 < η → p.1.2 < η → (h p : ℝ × ℝ) = p := by
  let β : ℝ → ℝ := stretchAbove η V V'
  let β' : ℝ → ℝ := stretchAbove η V' V
  have hβ : ∀ v ∈ Ioo 0 V, β v ∈ Ioo 0 V' := fun v hv => stretchAbove_mem hη hV hV' hv
  have hβ' : ∀ v ∈ Ioo 0 V', β' v ∈ Ioo 0 V := fun v hv => stretchAbove_mem hη hV' hV hv
  let m : ℝ → ℝ := fun v => min η (min (w v / 2) (w' (β v) / 2))
  have hm : ∀ v ∈ Ioo 0 V, 0 < m v ∧ m v < w v ∧ m v < w' (β v) := fun v hv => by
    have h1 := hpos v hv
    have h2 := hpos' _ (hβ v hv)
    refine ⟨lt_min hη (lt_min (by linarith) (by linarith)), ?_, ?_⟩
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hβc : Continuous β := by unfold β stretchAbove; fun_prop
  have hβc' : Continuous β' := by unfold β' stretchAbove; fun_prop
  have hmc : ContinuousOn m (Ioo 0 V) :=
    continuous_min.comp_continuousOn (continuousOn_const.prodMk (continuous_min.comp_continuousOn
      ((hw.div_const 2).prodMk ((hw'.comp hβc.continuousOn hβ).div_const 2))))
  refine ⟨{
    toFun := fun p => ⟨(stretchAbove (m p.1.2) (w p.1.2) (w' (β p.1.2)) p.1.1, β p.1.2), hβ _ p.2.1,
      stretchAbove_mem (hm _ p.2.1).1 (hm _ p.2.1).2.1 (hm _ p.2.1).2.2 p.2.2⟩
    invFun := fun p => ⟨(stretchAbove (m (β' p.1.2)) (w' (β (β' p.1.2))) (w (β' p.1.2)) p.1.1,
        β' p.1.2), hβ' _ p.2.1,
      stretchAbove_mem (hm _ (hβ' _ p.2.1)).1 (hm _ (hβ' _ p.2.1)).2.2 (hm _ (hβ' _ p.2.1)).2.1
        (by rw [show β (β' p.1.2) = p.1.2 from stretchAbove_stretchAbove hV' hV _]; exact p.2.2)⟩
    left_inv := fun p => by
      refine Subtype.ext (Prod.ext ?_ (stretchAbove_stretchAbove hV hV' _))
      simp only [show β' (β p.1.2) = p.1.2 from stretchAbove_stretchAbove hV hV' _]
      exact stretchAbove_stretchAbove (hm _ p.2.1).2.1 (hm _ p.2.1).2.2 _
    right_inv := fun p => by
      refine Subtype.ext (Prod.ext ?_ (stretchAbove_stretchAbove hV' hV _))
      exact stretchAbove_stretchAbove (hm _ (hβ' _ p.2.1)).2.2 (hm _ (hβ' _ p.2.1)).2.1 _
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun p h1 h2 => ?_⟩
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    have hin : ∀ p : subGraph V w, p.1.2 ∈ Ioo 0 V := fun p => p.2.1
    have e1 : Continuous fun p : subGraph V w => m p.1.2 := hmc.comp_continuous (by fun_prop) hin
    have e2 : Continuous fun p : subGraph V w => w p.1.2 := hw.comp_continuous (by fun_prop) hin
    have e3 : Continuous fun p : subGraph V w => w' (β p.1.2) :=
      hw'.comp_continuous (by fun_prop) fun p => hβ _ (hin p)
    unfold stretchAbove
    exact (continuous_fst.comp continuous_subtype_val).add ((continuous_const.max
      ((continuous_fst.comp continuous_subtype_val).sub e1)).mul
        ((e3.sub e2).div (e2.sub e1) fun p => sub_ne_zero.2 (hm _ (hin p)).2.1.ne'))
  · refine Continuous.subtype_mk (Continuous.prodMk ?_ (by fun_prop)) _
    have hin : ∀ p : subGraph V' w', β' p.1.2 ∈ Ioo 0 V := fun p => hβ' _ p.2.1
    have e1 : Continuous fun p : subGraph V' w' => m (β' p.1.2) :=
      hmc.comp_continuous (by fun_prop) hin
    have e2 : Continuous fun p : subGraph V' w' => w (β' p.1.2) :=
      hw.comp_continuous (by fun_prop) hin
    have e3 : Continuous fun p : subGraph V' w' => w' (β (β' p.1.2)) :=
      hw'.comp_continuous (by fun_prop) fun p => hβ _ (hin p)
    unfold stretchAbove
    exact (continuous_fst.comp continuous_subtype_val).add ((continuous_const.max
      ((continuous_fst.comp continuous_subtype_val).sub e1)).mul
        ((e2.sub e3).div (e3.sub e1) fun p => sub_ne_zero.2 (hm _ (hin p)).2.2.ne'))
  · obtain ⟨hp, hp'⟩ := p.2
    have hb : β p.1.2 = p.1.2 := stretchAbove_of_le h2.le
    refine Prod.ext (stretchAbove_of_le ?_) hb
    obtain ⟨l1, l2⟩ := hlow _ ⟨hp.1, h2⟩
    refine le_min h1.le (le_min ?_ ?_) <;> [skip; rw [hb]] <;> linarith

/-- A quarter of the unit disc is a subgraph, up to signs. -/
def quarterSign (j : ZMod 4) : ℝ × ℝ :=
  ((-1 : ℝ) ^ (j.val / 2), (-1 : ℝ) ^ ((j.val + 1) / 2))

/-- The point of the plane with the signs of a quarter. -/
def quarterMap (j : ZMod 4) : ℝ × ℝ ≃ₜ ℂ where
  toFun p := ⟨(quarterSign j).2 * p.2, (quarterSign j).1 * p.1⟩
  invFun z := ((quarterSign j).1 * z.im, (quarterSign j).2 * z.re)
  left_inv p := by ext <;> simp [quarterSign, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  right_inv z := by
    apply Complex.ext <;> simp [quarterSign, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  continuous_toFun := by
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.mul continuous_snd).prodMk (continuous_const.mul continuous_fst))
  continuous_invFun := by fun_prop

/-- A quarter is the subgraph of the circle. -/
theorem quarterMap_mem_sector (j : ZMod 4) (p : ℝ × ℝ) :
    quarterMap j p ∈ sector j ↔ p ∈ subGraph 1 fun v => √(1 - v ^ 2) := by
  have hs : ∀ n : ℕ, ((-1 : ℝ) ^ n) * (-1 : ℝ) ^ n = 1 := fun n => by
    rw [← pow_add, ← two_mul, pow_mul]; simp
  rw [Manifold3.mem_sector_iff]
  have hn : ‖quarterMap j p‖ < 1 ↔ p.1 ^ 2 + p.2 ^ 2 < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp only [quarterMap, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, quarterSign]
    rw [show ∀ a b : ℝ, a * b * (a * b) = a * a * (b * b) from fun a b => by ring,
      show ∀ a b : ℝ, a * b * (a * b) = a * a * (b * b) from fun a b => by ring, hs, hs]
    constructor <;> intro h <;> nlinarith
  rw [hn]
  simp only [quarterMap, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, quarterSign, ← mul_assoc,
    hs, one_mul, subGraph, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨h, h2, h1⟩
    refine ⟨⟨h2, by nlinarith⟩, h1, ?_⟩
    rw [Real.lt_sqrt h1.le]
    linarith
  · rintro ⟨⟨h2, -⟩, h1, h⟩
    rw [Real.lt_sqrt h1.le] at h
    exact ⟨by linarith, h2, h1⟩

/-- The plane with its origin at the corner `(1, 1)` and the unit of the chart there. -/
def cornerShift : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (1 - z.im / 4, 1 - z.re / 4)
  invFun p := ⟨4 * (1 - p.2), 4 * (1 - p.1)⟩
  left_inv z := by apply Complex.ext <;> simp <;> ring
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.mul (continuous_const.sub continuous_snd)).prodMk
      (continuous_const.mul (continuous_const.sub continuous_fst)))

theorem cornerShift_apply (z : ℂ) : cornerShift z = (1 - z.im / 4, 1 - z.re / 4) :=
  rfl

/-- Near the height one `g` is highest. -/
theorem sideways_near_one {y : ℝ} (h : y ∈ Icc (37 / 50 : ℝ) (63 / 50)) :
    sideways y = 7 / 20 := by
  rw [← sideways_sub_int y 1]
  exact sideways_middle ⟨by push_cast; linarith [h.1], by push_cast; linarith [h.2]⟩

/-- **A quarter at the crossing of the axes is the cell beside it, small points staying.** -/
theorem exists_homeomorph_sideCell {j : ZMod 4} (hj : j ≠ 0) :
    ∃ g : sector j ≃ₜ pictureCell (pointCell (Sum.inr 1) j), ∃ η ∈ Ioo (0 : ℝ) 1,
      ∀ z : sector j, ‖(z : ℂ)‖ < η → IsTranslate (g z) (chartMap (Sum.inr 1) z) := by
  suffices ∃ (V : ℝ) (w : ℝ → ℝ), 1 / 10 < V ∧ ContinuousOn w (Ioo 0 V) ∧
      (∀ v ∈ Ioo 0 V, 0 < w v) ∧ (∀ v ∈ Ioo (0 : ℝ) (1 / 10), 2 * (1 / 10) ≤ w v) ∧
      ∀ p, cornerShift (quarterMap j p) ∈ pictureCell (pointCell (Sum.inr 1) j) ↔
        p ∈ subGraph V w by
    obtain ⟨V, w, hV, hw, hpos, hlow, hiff⟩ := this
    have hsq : ∀ v ∈ Ioo (0 : ℝ) 1, 0 < √(1 - v ^ 2) := fun v hv =>
      Real.sqrt_pos.2 (by nlinarith [hv.1, hv.2])
    obtain ⟨h, hh⟩ := exists_homeomorph_subGraph (V := 1) (w := fun v => √(1 - v ^ 2))
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) hV (by fun_prop) hw hsq hpos fun v hv =>
      ⟨(Real.le_sqrt (by norm_num) (by nlinarith [hv.1, hv.2])).2 (by nlinarith [hv.1, hv.2]),
        hlow v hv⟩
    let a : subGraph 1 (fun v => √(1 - v ^ 2)) ≃ₜ sector j :=
      (quarterMap j).subtype fun p => (quarterMap_mem_sector j p).symm
    let b : subGraph V w ≃ₜ pictureCell (pointCell (Sum.inr 1) j) :=
      ((quarterMap j).trans cornerShift).subtype fun p => (hiff p).symm
    refine ⟨(a.symm.trans h).trans b, 1 / 10, ⟨by norm_num, by norm_num⟩, fun z hz => ⟨1, 1, ?_⟩⟩
    set p := a.symm z with hp
    have hz' : quarterMap j p.1 = (z : ℂ) := congrArg Subtype.val (a.apply_symm_apply z)
    have hq : ∀ n : ℕ, |(-1 : ℝ) ^ n| = 1 := fun n => by simp
    have h1 : p.1.1 < 1 / 10 := by
      refine lt_of_le_of_lt ?_ hz
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [← hz']
      simp [quarterMap, quarterSign, abs_mul, hq, le_abs_self]
    have h2 : p.1.2 < 1 / 10 := by
      refine lt_of_le_of_lt ?_ hz
      refine le_trans ?_ (Complex.abs_re_le_norm _)
      rw [← hz']
      simp [quarterMap, quarterSign, abs_mul, hq, le_abs_self]
    show cornerShift (quarterMap j (h p)) = chartMap (Sum.inr 1) z + _
    rw [hh p h1 h2, hz']
    ext <;> norm_num [cornerShift_apply, chartMap, pointScale, pointVector, pointParam, curveOf,
      show curveCoord 3 = Homeomorph.refl (ℝ × ℝ) from rfl] <;> ring
  have hg := continuous_sideways
  obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by
    revert hj j
    decide
  · refine ⟨9 / 5, fun v => 4 * (1 - sideways (1 + v / 4) - risingTime (v / 4)), by norm_num,
      by unfold risingTime; fun_prop, fun v hv => ?_, fun v hv => ?_, fun p => ?_⟩
    · unfold risingTime
      linarith [(sideways_mem (1 + v / 4)).2, hv.2]
    · dsimp only
      rw [risingTime, sideways_near_one ⟨by linarith [hv.1], by linarith [hv.2]⟩]
      linarith [hv.2]
    · rw [mem_pictureCell, show pointCell (Sum.inr 1) 1 = (3, 3) from rfl, mem_flatCell_three_three]
      simp [cornerShift_apply, quarterMap, quarterSign, subGraph,
        show (1 : ZMod 4).val = 1 from rfl]
      ring_nf
      constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine ⟨9 / 5, fun v => 4 * (fallingTime (v / 4) + sideways (1 + v / 4) - 1), by norm_num,
      by unfold fallingTime; fun_prop, fun v hv => ?_, fun v hv => ?_, fun p => ?_⟩
    · have := one_sub_sideways_lt_fallingTime (y := 1 + v / 4)
        ⟨by linarith [hv.1], by linarith [hv.2]⟩
      rw [add_sub_cancel_left] at this
      linarith
    · dsimp only
      rw [fallingTime, sideways_near_one ⟨by linarith [hv.1], by linarith [hv.2]⟩]
      linarith [hv.2]
    · rw [mem_pictureCell, show pointCell (Sum.inr 1) 2 = (2, 3) from rfl, mem_flatCell_two_three]
      simp [cornerShift_apply, quarterMap, quarterSign, subGraph,
        show (2 : ZMod 4).val = 2 from rfl]
      ring_nf
      constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine ⟨6879 / 5150, fun v => 4 * (fallingTime (-v / 4) + sideways (1 - v / 4) - 1),
      by norm_num, by unfold fallingTime; fun_prop, fun v hv => ?_, fun v hv => ?_, fun p => ?_⟩
    · have := one_sub_sideways_lt_fallingTime (y := 1 - v / 4)
        ⟨by linarith [hv.2], by linarith [hv.1]⟩
      rw [show 1 - v / 4 - 1 = -v / 4 by ring] at this
      linarith
    · dsimp only
      rw [fallingTime, sideways_near_one ⟨by linarith [hv.2], by linarith [hv.1]⟩]
      linarith [hv.1, hv.2]
    · rw [mem_pictureCell, show pointCell (Sum.inr 1) 3 = (1, 3) from rfl, mem_flatCell_one_three]
      simp [cornerShift_apply, quarterMap, quarterSign, subGraph,
        show (3 : ZMod 4).val = 3 from rfl,
        pow_succ]
      ring_nf
      constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;>
        exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

end FloerTheory.BorderedUniqueness
