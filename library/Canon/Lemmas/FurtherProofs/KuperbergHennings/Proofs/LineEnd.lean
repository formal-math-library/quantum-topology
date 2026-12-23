/-
The lines of the page with holes do not come back after their ends.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LineGap
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.LineRise
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SlotHole

/-!
# The ends of the lines of the page

A point of a line of the page with holes, at which the line has not ended, is followed by such points
at all greater heights, and the rise increases up to the highest point of the page.

## Main results

* `FurtherProofs.KuperbergHennings.lineGap_pos_of_lt`: the lines do not meet the holes and the slits
  again.
* `FurtherProofs.KuperbergHennings.rise_lt_rise`: the rise increases.
-/

open scoped ContDiff Topology
open Filter Set Manifold.SpunDomain

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- A point of the page beside a hole is outside this hole. -/
theorem one_le_of_near {k : Fin n} {q : ℝ × ℝ} (hq : |slotPos n k (rayPos q)| ≤ 10)
    (hf : discFun n ⟨linePos n q, q.2⟩ ≤ 0) :
    1 ≤ slotRoot (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n) ^ 2 +
      (q.2 / holeRadius n) ^ 2 := by
  have h₁ := norm_expand_sub_eq k (linePos n q) q.2
  rw [slotPos_linePos_of_near hq] at h₁
  have h₂ := slotBend_sq_le (holeRadius n) (slotPos n k (rayPos q)) (q.2 / holeRadius n)
  nlinarith [(discFun_nonpos_iff.1 hf).2 k]

/-- **A line which has not ended does not meet a hole or a slit** at a greater height. -/
theorem lineGap_pos_of_lt {l y t : ℝ} (hyt : y < t) (hg : 0 ≤ lineGap n (l, y))
    (hf : discFun n ⟨linePos n (l, y), y⟩ ≤ 0) : 0 < lineGap n (l, t) ∧
      0 < 1 - ∑ k : Fin n, holeBump (400 * ‖expand n ⟨linePos n (l, t), t⟩ - k.val‖ ^ 2) := by
  rcases near_or_isStraight n (l, t) with ⟨k, hk, ht⟩ | h
  · have hε := holeRadius_pos n
    have ht : t ≤ 1 / 200 := ht
    have hk₁ : |slotPos n k (rayPos (l, t))| ≤ 10 := by linarith
    have hray : rayPos (l, y) = rayPos (l, t) := rayPos_eq_of_near (by linarith) (by linarith)
      (abs_sub_le_of_slotPos hk₁)
    have hk₂ : |slotPos n k (rayPos (l, y))| ≤ 10 := by rwa [hray]
    have h₁ := one_le_of_near hk₂ hf
    have h₂ : -1 ≤ y := by nlinarith [sq_add_sq_le_one hf, sq_nonneg (linePos n (l, y))]
    rw [lineGap_of_near hk₂] at hg
    rw [lineGap_of_near hk₁]
    have h₃ := slotPos_linePos_of_near hk₁
    rw [hray] at hg h₁
    set X := slotPos n k (rayPos (l, t))
    obtain ⟨h₄, h₅⟩ := slot_lt_of_lt hε hg h₁ (by rwa [mul_div_cancel₀ _ hε.ne'])
      (div_lt_div_of_pos_right hyt hε)
    have hp : IsSlotPoint (holeRadius n) X (t / holeRadius n) :=
      ⟨h₄.le, h₅.le, by rw [mul_div_cancel₀ _ hε.ne']; linarith, fun ⟨h₆, h₇⟩ => by
        rw [h₆, h₇] at h₅
        norm_num at h₅⟩
    have h₆ := slotBend_sq (ε := holeRadius n) ((hp.cases hε).symm.imp And.left le_of_lt)
    refine ⟨h₄, ?_⟩
    rw [sum_holeBump_of_slotPos (k := k), h₃, h₆, sub_pos, holeBump_lt_one_iff]
    · exact h₅
    · rw [h₃]
      refine (sq_le_sq.1 h₆.le).trans ?_
      rw [abs_of_nonneg (hp.slotRoot_nonneg hε)]
      exact (slotRoot_le hε).trans hk₁
  · refine ⟨one_pos.trans_le h.one_le_lineGap, ?_⟩
    rw [h.sum_holeBump_eq_zero (q := (l, t)), sub_zero]
    exact one_pos

/-- The lowest points of the holes are on the boundary of the holes. -/
theorem notMem_slitBase {x y : ℝ}
    (h : 0 < 1 - ∑ k : Fin n, holeBump (400 * ‖expand n ⟨x, y⟩ - k.val‖ ^ 2)) :
    (!₂[x, y] : Plane) ∉ slitBase n := by
  rintro ⟨k, hk⟩
  have h₁ : x = holeCentre n k := congrArg (fun p : Plane => p 0) hk
  have h₂ : y = -holeRadius n := congrArg (fun p : Plane => p 1) hk
  have h₃ := one_sub_sum_holeBump_pos_iff.1 h k
  rw [norm_expand_sub_eq, h₁, h₂, slotPos, sub_self, zero_div, neg_div,
    div_self (holeRadius_pos n).ne'] at h₃
  norm_num at h₃

/-- **The rise increases** along a line from any point at which it has not ended. -/
theorem rise_lt_rise {κ : ℝ} (hκ : IsHoleBound κ) {l y y' : ℝ} (hyy' : y < y') (hy' : y' < 1)
    (hg : 0 ≤ lineGap n (l, y)) (hf : discFun n ⟨linePos n (l, y), y⟩ ≤ 0) :
    -discFun n ⟨linePos n (l, y), y⟩ / lineSpread (κ + 1) n (l, y) ^ 2 <
      -discFun n ⟨linePos n (l, y'), y'⟩ / lineSpread (κ + 1) n (l, y') ^ 2 := by
  set R : ℝ → ℝ := fun t => -discFun n ⟨linePos n (l, t), t⟩ / lineSpread (κ + 1) n (l, t) ^ 2
    with hR
  have hgap : ∀ t ∈ Icc y y', 0 ≤ lineGap n (l, t) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · exact hg
    · exact (lineGap_pos_of_lt h hg hf).1.le
  have hline : ∀ t, ContinuousAt (fun t : ℝ => (l, t)) t := fun t => by fun_prop
  have hpos : ∀ t ∈ Icc y y', ContinuousAt (fun t => linePos n (l, t)) t := fun t ht =>
    ContinuousAt.comp (g := linePos n) (f := fun t => (l, t))
      (continuousAt_linePos (hgap t ht)) (hline t)
  have hcont : ∀ t ∈ Icc y y', ContinuousAt R t := fun t ht => by
    have h₁ : ContinuousAt (fun t => lineSpread (κ + 1) n (l, t)) t :=
      ContinuousAt.comp (g := lineSpread (κ + 1) n) (f := fun t => (l, t))
        (continuousAt_lineSpread _ (hgap t ht)) (hline t)
    have h₂ : ContinuousAt (fun t => discFun n ⟨linePos n (l, t), t⟩) t :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ => discFun n ⟨p.1, p.2⟩)
        (f := fun t => (linePos n (l, t), t))
        ((contDiff_discFun n).continuous.comp
          Complex.equivRealProdCLM.symm.continuous).continuousAt ((hpos t ht).prodMk continuousAt_id)
    exact h₂.neg.div (h₁.pow 2) (pow_pos (lineSpread_pos _ (q := (l, t)) (ht.2.trans_lt hy')) 2).ne'
  have hneg : ∀ t ∈ Icc y y', 0 ≤ R t ↔ discFun n ⟨linePos n (l, t), t⟩ ≤ 0 := fun t ht => by
    rw [hR, le_div_iff₀ (pow_pos (lineSpread_pos _ (q := (l, t)) (ht.2.trans_lt hy')) 2), zero_mul,
      neg_nonneg]
  -- the rise is nonnegative
  have hsub : Icc y y' ⊆ {t | 0 ≤ R t} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ((hneg y (left_mem_Icc.2 hyy'.le)).2 hf)
      fun x hx z hz => ?_
    · rw [inter_comm]
      exact ContinuousOn.preimage_isClosed_of_isClosed (fun t ht => (hcont t ht).continuousWithinAt)
        isClosed_Icc isClosed_Ici
    · have hx' : x ∈ Icc y y' := Ico_subset_Icc_self hx.2
      have hfx := (hneg x hx').1 hx.1
      suffices h : ∀ᶠ t in 𝓝[>] x, 0 ≤ R t by
        obtain ⟨t, ht₁, ht₂⟩ := (h.and (Ioc_mem_nhdsGT hz)).exists
        exact ⟨t, ht₁, ht₂⟩
      by_cases hb : (!₂[linePos n (l, x), x] : Plane) ∈ slitBase n
      · obtain ⟨k, hk⟩ := hb
        have h₁ : linePos n (l, x) = holeCentre n k := congrArg (fun p : Plane => p 0) hk
        have h₂ : x = -holeRadius n := congrArg (fun p : Plane => p 1) hk
        have h₃ := abs_le.1 (abs_holeCentre_sub_le k)
        have h₄ := holeRadius_pos n
        have h₅ := holeRadius_le n
        have h₆ : 0 < 1 - linePos n (l, x) ^ 2 - x ^ 2 := by
          rw [h₁, h₂]
          nlinarith
        have h₇ : ContinuousAt (fun t => 1 - linePos n (l, t) ^ 2 - t ^ 2) x :=
          (continuousAt_const.sub ((hpos x hx').pow 2)).sub (continuousAt_id.pow 2)
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h₇.eventually (lt_mem_nhds h₆)),
          Ioo_mem_nhdsGT (hx'.2.trans_lt hy')] with t ht ht₁ ht₂
        change 0 ≤ -discFun n ⟨linePos n (l, t), t⟩ / lineSpread (κ + 1) n (l, t) ^ 2
        rw [rise_eq (q := (l, t)) _ ht₂.2]
        have := (lineGap_pos_of_lt ht (hgap x hx') hfx).2
        positivity
      · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_rise hκ (hx'.2.trans_lt hy') (hgap x hx') hfx hb
        filter_upwards [self_mem_nhdsWithin, ((hasDerivAt_iff_tendsto_slope.1 hd').mono_left
          (nhdsGT_le_nhdsNE x)).eventually (lt_mem_nhds hd)] with t ht ht'
        exact hx.1.trans ((slope_pos_iff_of_le (le_of_lt ht)).1 ht').le
  refine strictMonoOn_of_deriv_pos (convex_Icc y y') (fun t ht => (hcont t ht).continuousWithinAt)
    (fun t ht => ?_) (left_mem_Icc.2 hyy'.le) (right_mem_Icc.2 hyy'.le) hyy'
  rw [interior_Icc] at ht
  have ht' := Ioo_subset_Icc_self ht
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_rise hκ (ht.2.trans hy') (hgap t ht')
    ((hneg t ht').1 (hsub ht')) (notMem_slitBase (lineGap_pos_of_lt ht.1 hg hf).2)
  rwa [hd'.deriv]

end FurtherProofs.KuperbergHennings

end
