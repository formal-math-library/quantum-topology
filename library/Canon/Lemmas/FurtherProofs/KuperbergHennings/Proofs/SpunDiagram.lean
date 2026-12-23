/-
The Heegaard diagram of the closed 3-manifold of a disc with a cluster of holes.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunCircles
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunComplement
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunSlab
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunSplitting
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TrivialBook

/-!
# The diagram of the pages `0` and `1 / 2`

The surface in the closed 3-manifold of the disc with a cluster of `n` holes on which the last
coordinate vanishes consists of the pages `0` and `1 / 2`.  With the circles over the slits above
and below the holes it is a Heegaard diagram.  In the slab about the page `0` they run downwards
along the vertical lines through the slots.

## Main results

* `FurtherProofs.KuperbergHennings.isHeegaardDiagram_slitCircle`: the Heegaard diagram.
* `FurtherProofs.KuperbergHennings.passesDown_slitCircle_one`,
  `FurtherProofs.KuperbergHennings.passesDown_slitCircle_neg_one`: the circles in the slab.
-/

open Set Manifold.SpunDomain
open scoped ContDiff Real
open Complex (I)
open FarFloer.Contact (spaceCoord)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

theorem apply_slitCircle (σ : ℤˣ) (k : Fin n) (z : Circle) :
    ((isDefining_discFun n).val (slitCircle σ k z)).2 1 = 0 := by
  rw [val_slitCircle]
  rfl

/-- The circles above the holes are disjoint from those below. -/
theorem slitCircle_one_ne_slitCircle_neg_one (i j : Fin n) (z w : Circle) :
    slitCircle 1 i z ≠ slitCircle (-1) j w := fun h => by
  have hy := apply_slitCircle 1 i z
  have h₁ := ((mem_range_slitCircle_iff (σ := 1) (k := i) hy).1 ⟨z, rfl⟩).2
  have h₂ := ((mem_range_slitCircle_iff (σ := -1) (k := j) hy).1 ⟨w, h.symm⟩).2
  simp only [Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one] at h₁ h₂
  linarith

theorem movedPart_subset_slabRegion (n : ℕ) : movedPart n ⊆ slabRegion n := fun q hq =>
  ⟨norm_sub_middle_lt hq.1 hq.2.1 hq.2.2.1, fun k => by nlinarith [hq.2.2.2 k]⟩

theorem circle_exp_eq (t : ℝ) : (Circle.exp t : ℂ) = ⟨Real.cos t, Real.sin t⟩ := by
  rw [Circle.coe_exp]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re t) (Complex.exp_ofReal_mul_I_im t)

/-- The part of a circle over the region of the slab, on the side of the page `0`. -/
theorem slitCircle_exp_eq {σ : ℤˣ} {k : Fin n} {t : ℝ} (ht : 0 < -(σ : ℤ) * Real.sin t)
    (hq : (⟨k.val, (σ : ℤ) * (20 * (n + 1) * slitHeight n k (Real.cos t))⟩ : ℂ) ∈ slabRegion n) :
    slitCircle σ k (Circle.exp t) = spunSlab n (spaceCoord.symm
      (⟨k.val, (σ : ℤ) * (20 * (n + 1) * slitHeight n k (Real.cos t))⟩, 0)) := by
  have h₀ : (20 * (n + 1) : ℝ) ≠ 0 := by positivity
  have h₁ : shrink n ⟨k.val, (σ : ℤ) * (20 * (n + 1) * slitHeight n k (Real.cos t))⟩ =
      ⟨holeCentre n k, (σ : ℤ) * slitHeight n k (Real.cos t)⟩ := by
    rw [shrink_line, mul_left_comm, mul_div_cancel_left₀ _ h₀]
  have h₂ := discFun_of_mem_slabRegion hq
  rw [h₁, discFun_units_mul, discFun_slit k ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩] at h₂
  have hσ : ((σ : ℤ) : ℝ) ^ 2 = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  refine (isDefining_discFun n).val_injective ?_
  rw [val_slitCircle, val_spunSlab ⟨by rwa [spaceCoord.apply_symm_apply], by
    change |(0 : ℝ)| < 1 / 2
    norm_num⟩, slabVal, spaceCoord.apply_symm_apply, h₁]
  have h₃ := slitRadius_pos k (Real.cos t)
  have h₄ : √(9 / 25 - (0 : ℝ) ^ 2) = -(σ : ℤ) * Real.sin t * slitRadius n k (Real.cos t) := by
    rw [← Real.sqrt_sq (mul_pos ht h₃).le]
    rw [mul_pow, mul_pow, neg_sq, hσ, one_mul, Real.sin_sq]
    congr 1
    linarith
  rw [circle_exp_eq]
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
  · simp
  · simp
  · exact h₄.symm
  · rfl

/-- The points of a circle in the slab over the part of the page in which monodromies move
points. -/
theorem slitCircle_exp_mem {σ : ℤˣ} {k : Fin n} {t : ℝ}
    (h : slitCircle σ k (Circle.exp t) ∈ spunSlab n '' slabBox (movedPart n) (1 / 2)) :
    0 < -(σ : ℤ) * Real.sin t ∧
      20 * (n + 1) * slitHeight n k (Real.cos t) ∈ Icc (1 / 15 : ℝ) 1 := by
  obtain ⟨x, hx, h⟩ := h
  replace h := congrArg (isDefining_discFun n).val h
  rw [val_spunSlab ⟨movedPart_subset_slabRegion n hx.1, hx.2⟩, val_slitCircle, slabVal,
    circle_exp_eq] at h
  have h₀ := abs_lt.1 hx.2
  have h₁ : √(9 / 25 - x 2 ^ 2) = -(σ : ℤ) * Real.sin t * slitRadius n k (Real.cos t) :=
    congrArg (fun q : Ambient => q.2 0) h
  have h₂ : 0 < √(9 / 25 - x 2 ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  refine ⟨pos_of_mul_pos_left (h₁ ▸ h₂) (slitRadius_pos k _).le, ?_⟩
  have h₃ : toPlane (shrink n (spaceCoord x).1) =
      !₂[holeCentre n k, (σ : ℤ) * slitHeight n k (Real.cos t)] := congrArg Prod.fst h
  rw [← toPlane.eq_symm_apply, toPlane_symm_apply] at h₃
  have h₄ := slitHeight_pos k (Real.cos_le_one t)
  have h₅ : |(σ : ℤ) * slitHeight n k (Real.cos t)| = slitHeight n k (Real.cos t) := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_pos h₄]
  have h₆ := hx.1.2.2.2 k
  have h₇ := hx.1.2.2.1
  rw [← expand_shrink (n := n) (spaceCoord x).1, h₃] at h₆ h₇
  rw [norm_expand_line, h₅] at h₆
  rw [expand_line, abs_mul, h₅, abs_of_pos (by positivity : (0 : ℝ) < 20 * (n + 1))] at h₇
  exact ⟨h₆, h₇⟩

/-- The points of the lines through the slots which are in the region. -/
theorem mem_slabRegion_of_line (k : Fin n) {y : ℝ} (hy : |y| ∈ Icc (83 / 1250 : ℝ) (5 / 4)) :
    (⟨k.val, y⟩ : ℂ) ∈ slabRegion n := by
  have e (x : ℂ) : (⟨k.val, y⟩ : ℂ) - x = (k.val - x) + y * I := by
    apply Complex.ext <;> simp
    ring
  constructor
  · refine (e ((n - 1) / 2)).symm ▸ (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h₁ := norm_slot_sub_middle_le k
    have h₂ := hy.2
    have h₃ : (0 : ℝ) ≤ n := by positivity
    linarith
  · intro j
    have h₁ := Complex.abs_im_le_norm ((⟨k.val, y⟩ : ℂ) - j.val)
    simp only [Complex.sub_im, Complex.natCast_im, sub_zero] at h₁
    nlinarith [hy.1]

/-- The passage of a circle through the slab. -/
theorem passesDown_slitCircle {σ : ℤˣ} {k : Fin n} {t₀ t₁ a b : ℝ} (h₀ : 0 < t₀) (h₁ : t₀ < t₁)
    (h₂ : t₁ < 2 * π) (ha : a < (σ : ℤ) * (20 * (n + 1) * slitHeight n k (Real.cos t₀)))
    (hb : (σ : ℤ) * (20 * (n + 1) * slitHeight n k (Real.cos t₁)) < b)
    (h : ∀ t ∈ Icc 0 (2 * π), t ∈ Icc t₀ t₁ ↔ 0 < -(σ : ℤ) * Real.sin t ∧
      20 * (n + 1) * slitHeight n k (Real.cos t) ∈ Icc (83 / 1250 : ℝ) (5 / 4)) :
    PassesDown (spunSlab n) (slabRegion n) (movedPart n) (1 / 2) (slitCircle σ k) k.val a b := by
  refine ⟨t₀, t₁, fun t => (σ : ℤ) * (20 * (n + 1) * slitHeight n k (Real.cos t)), h₀, h₁, h₂,
    contDiff_const.mul (contDiff_const.mul ((contDiff_slitHeight k).comp Real.contDiff_cos)), ha,
    hb, fun t ht => ?_, fun t ht ht' => ?_⟩
  · obtain ⟨h₃, h₄⟩ := (h t ⟨h₀.le.trans ht.1, ht.2.trans h₂.le⟩).1 ht
    have h₅ : 0 < (slitEnd n k - holeRadius n) / 2 := by
      linarith [half_lt_slitEnd k, holeRadius_le n]
    have h₆ : |(σ : ℤ) * (20 * (n + 1) * slitHeight n k (Real.cos t))| =
        20 * (n + 1) * slitHeight n k (Real.cos t) := by
      have : 0 < 20 * (n + 1) * slitHeight n k (Real.cos t) := by linarith [h₄.1]
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [abs_of_pos this]
    have h₇ := mem_slabRegion_of_line k (h₆.symm ▸ h₄)
    have e : ((k.val : ℝ) + ((σ : ℤ) * (20 * (n + 1) * slitHeight n k (Real.cos t)) : ℝ) * I : ℂ) =
        ⟨k.val, (σ : ℤ) * (20 * (n + 1) * slitHeight n k (Real.cos t))⟩ := by
      apply Complex.ext <;> simp
    refine ⟨?_, e ▸ h₇, e ▸ slitCircle_exp_eq h₃ h₇⟩
    have hd : HasDerivAt (fun t => (σ : ℤ) * (20 * (n + 1) * slitHeight n k (Real.cos t))) _ t :=
      (((hasDerivAt_slitHeight k (Real.cos t)).comp t (Real.hasDerivAt_cos t)).const_mul
        (20 * (n + 1) : ℝ)).const_mul ((σ : ℤ) : ℝ)
    rw [hd.deriv]
    have h₈ : 0 < 20 * (n + 1) * ((slitEnd n k - holeRadius n) / 2) * (-(σ : ℤ) * Real.sin t) := by
      positivity
    linarith
  · have h₃ := slitCircle_exp_mem ht'
    exact ht.2 ((h t ht.1).2 ⟨h₃.1, by linarith [h₃.2.1], by linarith [h₃.2.2]⟩)

/-- The part of the half circle over the region of the slab. -/
theorem exists_arc_slitHeight (k : Fin n) : ∃ u₀ u₁ : ℝ, 0 < u₀ ∧ u₀ < u₁ ∧ u₁ < π ∧
    20 * (n + 1) * slitHeight n k (Real.cos u₀) = 83 / 1250 ∧
    20 * (n + 1) * slitHeight n k (Real.cos u₁) = 5 / 4 ∧ ∀ u ∈ Icc 0 (2 * π),
      u ∈ Icc u₀ u₁ ↔ 0 < Real.sin u ∧
        20 * (n + 1) * slitHeight n k (Real.cos u) ∈ Icc (83 / 1250 : ℝ) (5 / 4) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun u => 20 * (n + 1) * slitHeight n k (Real.cos u) := ⟨_, rfl⟩
  have h₀ : (0 : ℝ) ≤ n := by positivity
  have h₁ := half_lt_slitEnd k
  have hmono : StrictMonoOn G (Icc 0 π) := fun u hu v hv huv => by
    have h₂ := Real.strictAntiOn_cos hu hv huv
    have h₃ : slitHeight n k (Real.cos u) < slitHeight n k (Real.cos v) := by
      rw [slitHeight_eq, slitHeight_eq]
      have h₄ : 0 < (slitEnd n k - holeRadius n) / 2 := by linarith [holeRadius_le n]
      nlinarith
    rw [hG]
    exact mul_lt_mul_of_pos_left h₃ (by positivity)
  have hcont : ContinuousOn G (Icc 0 π) := by
    rw [hG]
    exact (continuous_const.mul
      ((contDiff_slitHeight k).continuous.comp Real.continuous_cos)).continuousOn
  have hzero : G 0 = 1 / 20 := by
    simp only [hG, Real.cos_zero, slitHeight_eq, sub_self, mul_zero, add_zero, holeRadius]
    field_simp
    norm_num
  have hpi : 5 / 4 < G π := by
    simp only [hG, Real.cos_pi, slitHeight_eq', add_neg_cancel, mul_zero, sub_zero]
    nlinarith
  have hIoo := intermediate_value_Ioo Real.pi_pos.le hcont
  obtain ⟨u₀, hu₀, e₀⟩ := hIoo (show 83 / 1250 ∈ Ioo (G 0) (G π) from ⟨by linarith, by linarith⟩)
  obtain ⟨u₁, hu₁, e₁⟩ := hIoo (show 5 / 4 ∈ Ioo (G 0) (G π) from ⟨by linarith, by linarith⟩)
  have hu₀' := Ioo_subset_Icc_self hu₀
  have hu₁' := Ioo_subset_Icc_self hu₁
  refine ⟨u₀, u₁, hu₀.1, (hmono.lt_iff_lt hu₀' hu₁').1 (by linarith), hu₁.2, by rw [← e₀, hG],
    by rw [← e₁, hG], fun u hu => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hu' : u ∈ Icc 0 π := ⟨hu.1, h.2.trans hu₁.2.le⟩
    have h₂ := (hmono.le_iff_le hu₀' hu').2 h.1
    have h₃ := (hmono.le_iff_le hu' hu₁').2 h.2
    rw [e₀, hG] at h₂
    rw [e₁, hG] at h₃
    exact ⟨Real.sin_pos_of_pos_of_lt_pi (hu₀.1.trans_le h.1) (h.2.trans_lt hu₁.2), h₂, h₃⟩
  · have hu' : u ∈ Icc 0 π := by
      refine ⟨hu.1, le_of_not_gt fun h' => h.1.not_ge ?_⟩
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hu.2]) (by linarith)
    refine ⟨(hmono.le_iff_le hu₀' hu').1 ?_, (hmono.le_iff_le hu' hu₁').1 ?_⟩
    · rw [e₀, hG]
      exact h.2.1
    · rw [e₁, hG]
      exact h.2.2

/-- **The circles above the holes in the slab** run downwards towards the slots. -/
theorem passesDown_slitCircle_one (k : Fin n) :
    PassesDown (spunSlab n) (slabRegion n) (movedPart n) (1 / 2) (slitCircle 1 k) k.val 1
      (1 / 15) := by
  obtain ⟨u₀, u₁, h₀, h₁, h₂, e₀, e₁, h⟩ := exists_arc_slitHeight k
  refine passesDown_slitCircle (t₀ := 2 * π - u₁) (t₁ := 2 * π - u₀) (by linarith) (by linarith)
    (by linarith) ?_ ?_ fun t ht => ?_
  · rw [Real.cos_two_pi_sub, e₁]
    norm_num
  · rw [Real.cos_two_pi_sub, e₀]
    norm_num
  · have h₃ := h (2 * π - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have e : t ∈ Icc (2 * π - u₁) (2 * π - u₀) ↔ 2 * π - t ∈ Icc u₀ u₁ := by
      constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
    rw [e, h₃, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
    simp

/-- **The circles below the holes in the slab** run downwards away from the slots. -/
theorem passesDown_slitCircle_neg_one (k : Fin n) :
    PassesDown (spunSlab n) (slabRegion n) (movedPart n) (1 / 2) (slitCircle (-1) k) k.val
      (-(1 / 15)) (-1) := by
  obtain ⟨u₀, u₁, h₀, h₁, h₂, e₀, e₁, h⟩ := exists_arc_slitHeight k
  refine passesDown_slitCircle h₀ h₁ (by linarith) ?_ ?_ fun t ht => ?_
  · rw [e₀]
    norm_num
  · rw [e₁]
    norm_num
  · simpa using h t ht

/-- The surface without the circles above, or below, the holes is connected. -/
theorem isConnected_diff_iUnion_slitCircle (n : ℕ) (σ : ℤˣ) :
    IsConnected (({y : (isDefining_discFun n).Carrier | ((isDefining_discFun n).val y).2 1 ≤ 0} ∩
      {y | 0 ≤ ((isDefining_discFun n).val y).2 1}) \ ⋃ k, range (slitCircle σ k)) := by
  have hσ : |((σ : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  convert isConnected_surface_diff (n := n) hσ using 1
  ext y
  refine ⟨fun h => ⟨le_antisymm h.1.1 h.1.2, fun k hk => not_lt.1 fun h' => h.2 (mem_iUnion.2
    ⟨k, (mem_range_slitCircle_iff (le_antisymm h.1.1 h.1.2)).2 ⟨hk, h'⟩⟩)⟩,
    fun h => ⟨⟨h.1.le, h.1.ge⟩, fun h' => ?_⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 h'
  obtain ⟨h₁, h₂⟩ := (mem_range_slitCircle_iff h.1).1 hk
  exact (h.2 k h₁).not_gt h₂

/-- The circles lie on the surface. -/
theorem range_slitCircle_subset (σ : ℤˣ) (k : Fin n) : range (slitCircle σ k) ⊆
    {y : (isDefining_discFun n).Carrier | ((isDefining_discFun n).val y).2 1 ≤ 0} ∩
      {y | 0 ≤ ((isDefining_discFun n).val y).2 1} := by
  rintro _ ⟨z, rfl⟩
  exact ⟨(apply_slitCircle σ k z).le, (apply_slitCircle σ k z).ge⟩

/-- The circles over different slits are disjoint. -/
theorem disjoint_range_slitCircle (n : ℕ) (σ : ℤˣ) : Pairwise fun j k : Fin n =>
    Disjoint (range (slitCircle σ j)) (range (slitCircle σ k)) := fun j k h => by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, rfl⟩ h'
  have h₁ := ((mem_range_slitCircle_iff (apply_slitCircle σ j z)).1 h').1
  rw [val_slitCircle] at h₁
  have h₂ : shrink n j.val = shrink n k.val := by
    rw [shrink_slot, shrink_slot]
    exact congrArg _ h₁
  have h₃ := congrArg (expand n) h₂
  rw [expand_shrink, expand_shrink] at h₃
  exact h (Fin.ext (by exact_mod_cast h₃))

/-- **The Heegaard diagram** of the pages `0` and `1 / 2`, with the circles above and below the
holes. -/
theorem isHeegaardDiagram_slitCircle (n : ℕ) : Manifold3.IsHeegaardDiagram n
    {y : (isDefining_discFun n).Carrier | ((isDefining_discFun n).val y).2 1 ≤ 0}
    {y | 0 ≤ ((isDefining_discFun n).val y).2 1} (slitCircle 1) (slitCircle (-1)) where
  isHeegaardSplitting := isHeegaardSplitting_spun n
  lower_isEmbedding := isEmbedding_slitCircle 1
  upper_isEmbedding := isEmbedding_slitCircle (-1)
  lower_subset := range_slitCircle_subset 1
  upper_subset := range_slitCircle_subset (-1)
  lower_disjoint := disjoint_range_slitCircle n 1
  upper_disjoint := disjoint_range_slitCircle n (-1)
  lower_bounds k := by
    obtain ⟨F, h₁, h₂, h₃, h₄⟩ := exists_disc_slitCircle 1 k (by norm_num : (-1 : ℝ) ^ 2 = 1)
    have h₅ (z) : ((isDefining_discFun n).val (F z)).2 1 ≤ 0 := by
      linarith [(h₂.subset (mem_range_self z)).2]
    exact ⟨F, h₁, range_subset_iff.2 h₅, fun z => ⟨fun h => (h₃ z).1 ((h₅ z).antisymm h),
      fun h => ((h₃ z).2 h).ge⟩, h₄⟩
  upper_bounds k := by
    obtain ⟨F, h₁, h₂, h₃, h₄⟩ := exists_disc_slitCircle (-1) k (by norm_num : (1 : ℝ) ^ 2 = 1)
    have h₅ (z) : 0 ≤ ((isDefining_discFun n).val (F z)).2 1 := by
      linarith [(h₂.subset (mem_range_self z)).2]
    exact ⟨F, h₁, range_subset_iff.2 h₅, fun z => ⟨fun h => (h₃ z).1 (le_antisymm h (h₅ z)),
      fun h => ((h₃ z).2 h).le⟩, h₄⟩
  lower_connected := isConnected_diff_iUnion_slitCircle n 1
  upper_connected := isConnected_diff_iUnion_slitCircle n (-1)

end FurtherProofs.KuperbergHennings
