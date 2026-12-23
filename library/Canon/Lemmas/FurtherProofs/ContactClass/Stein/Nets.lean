/-
Nets of the unit ball of `ℂ × ℂ` and of thin neighbourhoods of regular levels.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# Nets with few points

The points of the unit ball of `ℂ × ℂ` whose real coordinates are multiples of `1 / (2 R)` form a
net of mesh `1 / R`, with at most `(8 t) ^ 4` points in each ball of radius `t / R`.  Near a regular
level of a real function one coordinate is determined by the other three up to a small error, so
the number of small balls that cover a piece of it grows with the third power of the quotient of
the radii only.

## Main results

* `FurtherProofs.ContactClass.exists_net`: the net of the unit ball.
* `FurtherProofs.ContactClass.exists_finset_level`: the small balls along a level.
-/

open Set Metric Finset

namespace FurtherProofs.ContactClass

/-- The number of integers in an interval is at most its length plus one. -/
theorem card_Icc_ceil_floor_le {x y : ℝ} (h : 0 ≤ y - x + 1) :
    (#(Finset.Icc ⌈x⌉ ⌊y⌋) : ℝ) ≤ y - x + 1 := by
  have h1 : ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) ≤ y - x + 1 := by
    push_cast
    linarith [Int.floor_le y, Int.le_ceil x]
  rw [Int.card_Icc, ← Int.cast_natCast, Int.ofNat_toNat]
  push_cast at h1 ⊢
  exact max_le h1 h

/-- The four real coordinates of a point of `ℂ × ℂ`. -/
def realCoord (b : ℂ × ℂ) : Fin 4 → ℝ := ![b.1.re, b.1.im, b.2.re, b.2.im]

/-- The point of `ℂ × ℂ` with given real coordinates. -/
def ofRealCoord (x : Fin 4 → ℝ) : ℂ × ℂ := (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)

/-- The coordinates of the point with given coordinates. -/
theorem realCoord_ofRealCoord (x : Fin 4 → ℝ) : realCoord (ofRealCoord x) = x := by
  funext j
  fin_cases j <;> rfl

/-- The coordinates of a difference. -/
theorem realCoord_sub (b b' : ℂ × ℂ) (j : Fin 4) :
    realCoord (b - b') j = realCoord b j - realCoord b' j := by
  fin_cases j <;> rfl

/-- The coordinates are bounded by the norm. -/
theorem abs_realCoord_le (b : ℂ × ℂ) (j : Fin 4) : |realCoord b j| ≤ ‖b‖ := by
  fin_cases j
  · exact (Complex.abs_re_le_norm b.1).trans (norm_fst_le b)
  · exact (Complex.abs_im_le_norm b.1).trans (norm_fst_le b)
  · exact (Complex.abs_re_le_norm b.2).trans (norm_snd_le b)
  · exact (Complex.abs_im_le_norm b.2).trans (norm_snd_le b)

/-- The norm is at most twice the largest coordinate. -/
theorem norm_le_of_forall_abs_realCoord_le {b : ℂ × ℂ} {ε : ℝ} (h : ∀ j, |realCoord b j| ≤ ε) :
    ‖b‖ ≤ 2 * ε := by
  refine norm_prod_le_iff.2 ⟨?_, ?_⟩
  · have h0 : |b.1.re| ≤ ε := h 0
    have h1 : |b.1.im| ≤ ε := h 1
    linarith [Complex.norm_le_abs_re_add_abs_im b.1]
  · have h0 : |b.2.re| ≤ ε := h 2
    have h1 : |b.2.im| ≤ ε := h 3
    linarith [Complex.norm_le_abs_re_add_abs_im b.2]

/-- The norm is monotone in the absolute values of the coordinates. -/
theorem norm_le_norm_of_forall_abs_realCoord_le {b b' : ℂ × ℂ}
    (h : ∀ j, |realCoord b j| ≤ |realCoord b' j|) : ‖b‖ ≤ ‖b'‖ := by
  have key : ∀ z w : ℂ, |z.re| ≤ |w.re| → |z.im| ≤ |w.im| → ‖z‖ ≤ ‖w‖ := fun z w h1 h2 => by
    rw [← sq_le_sq₀ (norm_nonneg z) (norm_nonneg w), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    nlinarith [sq_le_sq.2 h1, sq_le_sq.2 h2]
  exact max_le_max (key _ _ (h 0) (h 1)) (key _ _ (h 2) (h 3))

/-- The unit ball of `ℂ × ℂ` has a net of mesh `1 / R` with few points in each ball. -/
theorem exists_net (R : ℕ) (hR : 0 < R) : ∃ N : Finset (ℂ × ℂ), (∀ a ∈ N, ‖a‖ ≤ 1) ∧
    (∀ b : ℂ × ℂ, ‖b‖ ≤ 1 → ∃ a ∈ N, ‖b - a‖ ≤ 1 / R) ∧
      ∀ (b : ℂ × ℂ) (t : ℝ), 1 ≤ t → (#{a ∈ N | ‖b - a‖ ≤ t / R} : ℝ) ≤ (8 * t) ^ 4 := by
  classical
  have hR' : (0 : ℝ) < 2 * R := by positivity
  let g : (Fin 4 → ℤ) → ℂ × ℂ := fun k => ofRealCoord fun j => k j / (2 * R)
  have hg : ∀ k j, realCoord (g k) j = k j / (2 * R) := fun k j => by
    rw [realCoord_ofRealCoord]
  let N : Finset (ℂ × ℂ) := {a ∈ (Fintype.piFinset fun _ : Fin 4 =>
    Finset.Icc (-(2 * R : ℤ)) (2 * R)).image g | ‖a‖ ≤ 1}
  refine ⟨N, fun a ha => (Finset.mem_filter.1 ha).2, fun b hb => ?_, fun b t ht => ?_⟩
  · -- round the coordinates towards zero
    have hround : ∀ x : ℝ, ∃ m : ℤ, |(m : ℝ)| ≤ |x| ∧ |x - m| ≤ 1 := fun x => by
      rcases le_total 0 x with hx | hx
      · refine ⟨⌊x⌋, ?_, ?_⟩
        · rw [abs_of_nonneg hx, abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.2 hx)]
          exact Int.floor_le x
        · rw [abs_le]
          constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
      · refine ⟨⌈x⌉, ?_, ?_⟩
        · rw [abs_of_nonpos hx, abs_of_nonpos (by exact_mod_cast Int.ceil_nonpos.2 hx)]
          exact neg_le_neg (Int.le_ceil x)
        · rw [abs_le]
          constructor <;> linarith [Int.le_ceil x, Int.ceil_lt_add_one x]
    choose m hm hm' using fun j => hround (2 * R * realCoord b j)
    have hmR : ∀ j, |(m j : ℝ)| ≤ 2 * R := fun j => (hm j).trans (by
      rw [abs_mul, abs_of_pos hR']
      exact mul_le_of_le_one_right hR'.le ((abs_realCoord_le b j).trans hb))
    have hle : ‖g m‖ ≤ ‖b‖ := norm_le_norm_of_forall_abs_realCoord_le fun j => by
      have h := hm j
      rw [abs_mul, abs_of_pos hR', mul_comm] at h
      rwa [hg, abs_div, abs_of_pos hR', div_le_iff₀ hR']
    refine ⟨g m, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _
      (Fintype.mem_piFinset.2 fun j => ?_), hle.trans hb⟩, ?_⟩
    · rw [Finset.mem_Icc, ← abs_le]
      exact_mod_cast hmR j
    · refine (norm_le_of_forall_abs_realCoord_le (ε := 1 / (2 * R)) fun j => ?_).trans (by
        field_simp
        exact le_rfl)
      rw [realCoord_sub, hg, le_div_iff₀ hR', ← abs_of_pos hR', ← abs_mul, abs_of_pos hR',
        sub_mul, div_mul_cancel₀ _ hR'.ne', mul_comm]
      exact hm' j
  · -- count the coordinates
    have hsub : {a ∈ N | ‖b - a‖ ≤ t / R} ⊆
        (Fintype.piFinset fun j => Finset.Icc ⌈2 * R * realCoord b j - 2 * t⌉
          ⌊2 * R * realCoord b j + 2 * t⌋).image g := by
      intro a ha
      obtain ⟨ha, hab⟩ := Finset.mem_filter.1 ha
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ha).1
      refine Finset.mem_image_of_mem _ (Fintype.mem_piFinset.2 fun j => ?_)
      have h := (abs_realCoord_le _ j).trans hab
      rw [realCoord_sub, hg, abs_le, neg_le_sub_iff_le_add, sub_le_iff_le_add] at h
      have e1 : t / R * (2 * R) = 2 * t := by field_simp
      have e2 : (k j : ℝ) / (2 * R) * (2 * R) = k j := div_mul_cancel₀ _ hR'.ne'
      rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      constructor <;> nlinarith [h.1, h.2]
    calc (#{a ∈ N | ‖b - a‖ ≤ t / R} : ℝ)
        ≤ ∏ j : Fin 4, (#(Finset.Icc ⌈2 * R * realCoord b j - 2 * t⌉
            ⌊2 * R * realCoord b j + 2 * t⌋) : ℝ) := by
          rw [← Nat.cast_prod, ← Fintype.card_piFinset]
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
      _ ≤ ∏ _j : Fin 4, (8 * t) := by
          refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
          refine (card_Icc_ceil_floor_le ?_).trans ?_ <;> linarith
      _ = (8 * t) ^ 4 := by simp

/-- A point is the sum of the basis vectors with its coordinates. -/
theorem sum_realCoord_smul (v : ℂ × ℂ) :
    ∑ j, realCoord v j • ofRealCoord (Pi.single j 1) = v := by
  rw [Fin.sum_univ_four]
  refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [realCoord, ofRealCoord]

/-- The basis vectors have norm at most one. -/
theorem norm_ofRealCoord_single_le (j : Fin 4) : ‖ofRealCoord (Pi.single j 1)‖ ≤ 1 := by
  fin_cases j <;> simp [ofRealCoord, Prod.norm_def, Complex.norm_def, Complex.normSq_apply]

/-- A thin neighbourhood of a regular level of a real function on a ball in `ℂ × ℂ` is covered by
few small balls with centres in it. -/
theorem exists_finset_level {f : ℂ × ℂ → ℝ} {a : ℂ × ℂ} {r s c₀ C : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    (hc₀ : 0 < c₀) (hf : ∀ b ∈ closedBall a r, DifferentiableAt ℝ f b)
    (ha : c₀ ≤ ‖fderiv ℝ f a‖) (hC : ‖fderiv ℝ f a‖ ≤ C)
    (hosc : ∀ b ∈ closedBall a r, ‖fderiv ℝ f b - fderiv ℝ f a‖ ≤ c₀ / 16)
    {S : Set (ℂ × ℂ)} (hS : S ⊆ closedBall a r) (hfS : ∀ b ∈ S, |f b| ≤ c₀ * s / 64) :
    ∃ Z : Finset (ℂ × ℂ), ↑Z ⊆ S ∧ (Z.card : ℝ) ≤ (100 * (C / c₀) * (r / s)) ^ 3 ∧
      ∀ b ∈ S, ∃ z ∈ Z, ‖b - z‖ ≤ s := by
  classical
  set L := fderiv ℝ f a
  let e : Fin 4 → ℂ × ℂ := fun j => ofRealCoord (Pi.single j 1)
  have hcC : c₀ ≤ C := ha.trans hC
  have hC0 : 0 < C := hc₀.trans_le hcC
  have hLv : ∀ v, L v = ∑ j, realCoord v j * L (e j) := fun v => by
    conv_lhs => rw [← sum_realCoord_smul v]
    simp [e]
  have hLe : ∀ j, |L (e j)| ≤ C := fun j =>
    (L.le_of_opNorm_le_of_le hC (norm_ofRealCoord_single_le j)).trans_eq (mul_one C)
  -- one of the basis vectors has a large derivative
  obtain ⟨i, hi⟩ : ∃ i, c₀ / 4 ≤ |L (e i)| := by
    by_contra! h
    refine absurd (ha.trans (L.opNorm_le_bound (M := ∑ j, |L (e j)|)
      (Finset.sum_nonneg fun j _ => abs_nonneg _) fun v => ?_)) (not_le.2 ?_)
    · rw [hLv, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_realCoord_le v j) (abs_nonneg _)
    · rw [Fin.sum_univ_four]
      linarith [h 0, h 1, h 2, h 3]
  -- cut the range of the other three coordinates into small intervals
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s * c₀ / (40 * C) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσC : σ * C = s * c₀ / 40 := by rw [hσ]; field_simp
  have hσs : σ ≤ s / 40 := by
    rw [hσ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  let κ : ℂ × ℂ → Fin 4 → ℤ := fun b j => if j = i then 0 else ⌊realCoord (b - a) j / σ⌋
  let T : Finset (Fin 4 → ℤ) := Fintype.piFinset fun j =>
    if j = i then {0} else Finset.Icc ⌈-(r / σ) - 1⌉ ⌊r / σ⌋
  have hκ : ∀ b ∈ S, κ b ∈ T := fun b hb => Fintype.mem_piFinset.2 fun j => by
    by_cases hj : j = i
    · simp [κ, hj]
    · have h := abs_le.1 ((abs_realCoord_le (b - a) j).trans (mem_closedBall_iff_norm.1 (hS hb)))
      simp only [κ, if_neg hj, Finset.mem_Icc, Int.ceil_le]
      refine ⟨?_, Int.floor_le_floor (div_le_div_of_nonneg_right h.2 hσ0.le)⟩
      have h' := div_le_div_of_nonneg_right h.1 hσ0.le
      rw [neg_div] at h'
      linarith [Int.lt_floor_add_one (realCoord (b - a) j / σ)]
  obtain ⟨Z, hZS, hZ⟩ := S.exists_subset_bijOn κ
  have hZT : ∀ z ∈ Z, κ z ∈ T := fun z hz => hκ z (hZS hz)
  have hfin : Z.Finite := Set.Finite.of_finite_image
    (T.finite_toSet.subset (image_subset_iff.2 hZT)) hZ.injOn
  refine ⟨hfin.toFinset, by simpa using hZS, ?_, fun b hb => ?_⟩
  · have hcard : T.card = #(Finset.Icc ⌈-(r / σ) - 1⌉ ⌊r / σ⌋) ^ 3 := by
      rw [Fintype.card_piFinset, Fin.prod_univ_four]
      fin_cases i <;> simp <;> ring
    have h1 : (hfin.toFinset.card : ℝ) ≤ T.card := by
      exact_mod_cast Finset.card_le_card_of_injOn κ (fun z hz => hZT z (hfin.mem_toFinset.1 hz))
        (by simpa using hZ.injOn)
    have h2 : r / σ = 40 * (C / c₀ * (r / s)) := by rw [hσ]; field_simp
    have h3 : 1 ≤ C / c₀ * (r / s) :=
      one_le_mul_of_one_le_of_one_le ((one_le_div hc₀).2 hcC) ((one_le_div hs).2 hsr)
    refine h1.trans ?_
    rw [hcard, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((card_Icc_ceil_floor_le ?_).trans ?_) 3 <;>
      rw [h2] <;> linarith
  · obtain ⟨z, hz, hzb⟩ := hZ.surjOn (mem_image_of_mem κ hb)
    refine ⟨z, hfin.mem_toFinset.2 hz, ?_⟩
    have hx : ∀ j, j ≠ i → |realCoord (b - z) j| ≤ σ := fun j hj => by
      have h := congrFun hzb j
      simp only [κ, if_neg hj] at h
      have h' := Int.abs_sub_lt_one_of_floor_eq_floor h
      rw [← sub_div, abs_div, abs_of_pos hσ0, div_lt_one hσ0, ← realCoord_sub,
        sub_sub_sub_cancel_right, ← abs_neg, realCoord_sub, neg_sub, ← realCoord_sub] at h'
      exact h'.le
    have hmv := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le' hf hosc
      (hS (hZS hz)) (hS hb)
    have hrest : ∀ (w : Fin 4 → ℝ) (ε : ℝ), (∀ j, j ≠ i → |w j| ≤ ε) →
        |∑ j, w j - w i| ≤ 3 * ε := fun w ε hw => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ε fun j hj =>
        hw j (Finset.ne_of_mem_erase hj)).trans_eq ?_)
      simp
    have hn : ‖b - z‖ ≤ |realCoord (b - z) i| + 3 * σ := by
      have h := (abs_le.1 (hrest (fun j => |realCoord (b - z) j|) σ fun j hj => by
        simpa using hx j hj)).2
      refine le_trans ?_ (sub_le_iff_le_add'.1 h)
      conv_lhs => rw [← sum_realCoord_smul (b - z)]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_ofRealCoord_single_le j)
    have hL := hrest (fun j => realCoord (b - z) j * L (e j)) (σ * C) fun j hj => by
      rw [abs_mul]
      exact mul_le_mul (hx j hj) (hLe j) (abs_nonneg _) hσ0.le
    rw [← hLv, hσC] at hL
    have hi' : |realCoord (b - z) i| * (c₀ / 4) ≤ |realCoord (b - z) i * L (e i)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)
    have hfb := abs_le.1 (hfS b hb)
    have hfz := abs_le.1 (hfS z (hZS hz))
    rw [Real.norm_eq_abs] at hmv
    have hσ' := mul_le_mul_of_nonneg_left hσs hc₀.le
    have hn' := mul_le_mul_of_nonneg_left hn hc₀.le
    have hX : |realCoord (b - z) i| ≤ 3 / 5 * s := by
      refine le_of_mul_le_mul_left ?_ hc₀
      rcases abs_cases (realCoord (b - z) i * L (e i)) with h | h <;>
        linarith [abs_le.1 hL, abs_le.1 hmv]
    linarith

end FurtherProofs.ContactClass
