/-
Nodes of a closed curve that returns to one height.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.NodesExist
import Mathlib.Topology.Order.T5

/-!
# Nodes of a rose

A rose is a closed curve that returns to the height zero at equally spaced parameters, the
junctions. Its nodes are its crossings with regular levels. The phase is zero between two adjacent
nodes if and only if there is a junction between them.

## Main results

* `FurtherProofs.ContactClass.exists_isNodes_marked`: nodes at given levels;
* `FurtherProofs.ContactClass.exists_isNodes_rose`: nodes near given levels, at which the curve is
  embedded.
-/

open Set Filter Topology
open scoped ContDiff Real

namespace FurtherProofs.ContactClass

/-- **Nodes at regular levels.** The phase is zero between two adjacent nodes if and only if there is
a point of `P` between them, where the height is zero. -/
theorem exists_isNodes_marked {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) (hper : ∀ u, t (u + 2 * π) = t u)
    {N : ℕ} {l : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hl : ∀ i < N, l i + 2 * δ < l (i + 1))
    (hr : ∀ u, t u ∈ Ioo (l 0 + δ) (l N - δ))
    (hd : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → deriv t u ≠ 0) (h0 : ∃ i ≤ N, ∃ u, t u = l i)
    (hl0 : ∀ i ≤ N, δ < |l i|) {P : Set ℝ} (hP : P.Nonempty) (hPp : ∀ u, u + 2 * π ∈ P ↔ u ∈ P)
    (hPt : ∀ u ∈ P, t u = 0) :
    ∃ m b r Θ, IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b r Θ (fun _ => 0) ∧
      (∀ u u' x x', IsNear b r u x → IsNear b r u' x' → ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * t u + θ * Θ u = (1 - θ) * t u' + θ * Θ u' →
          ∃ i < N, t x ∈ Icc (l i - δ) (l (i + 1) + δ) ∧ t x' ∈ Icc (l i - δ) (l (i + 1) + δ)) ∧
      (∀ k, ∃ i < N, ∀ u ∈ Icc (b k - 5 * r k) (b (k + 1) + 5 * r (k + 1)),
        t u ∈ Icc (l i - δ) (l (i + 1) + δ)) ∧ range b = {u | ∃ i ≤ N, t u = l i} ∧
      ∀ k, Θ (b k + r k) = 0 ↔ ∃ u ∈ P, u ∈ Ioo (b k) (b (k + 1)) := by
  classical
  have hp : ∀ u (j : ℤ), t (u - j * (2 * π)) = t u := fun u j =>
    Function.Periodic.sub_int_mul_eq hper j
  obtain ⟨R, hR, -, hRt, hinj, hsep⟩ := exists_radius_levels ht.continuous hper hδ hl hd
  obtain ⟨ρ, hρ, rfl⟩ : ∃ ρ, 0 < ρ ∧ R = 12 * ρ := ⟨R / 12, by positivity, by ring⟩
  -- the levels `l a` and `l (a + 1)` next to zero
  obtain ⟨u₀, hu₀⟩ := hP
  obtain ⟨a, ha, hla, hla'⟩ := exists_adjacent_levels (l := l) (N := N) (y := 0)
    (by linarith [(hr u₀).1, hPt u₀ hu₀])
        ((hPt u₀ hu₀).symm.trans_lt ((hr u₀).2.trans_le (sub_le_self _ hδ.le)))
  have hla : l a < -δ := lt_neg.2 ((hl0 a ha.le).trans_le (abs_of_nonpos hla).le)
  have hla' : δ < l (a + 1) := (hl0 (a + 1) ha).trans_le (abs_of_pos hla').le
  -- bands about the levels
  obtain ⟨w, ⟨hwB, hwδ⟩, hw⟩ := (((eventually_all_finite (finite_Iic N)).2 fun i _ =>
    eventually_forall_exists_near ht.continuous hp (l i) (show 0 < ρ / 4 by positivity)).and
      (eventually_lt_nhds (half_pos hδ)) |>.filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨w, rfl⟩ : ∃ v, w = 2 * v := ⟨w / 2, by ring⟩
  have hw : 0 < w := by simpa using hw
  -- two staircases with two steps at every level, which agree near the levels
  let A : Finset ℝ := (Finset.range (N + 1)).image (fun i => l i - 2 * w) ∪
    (Finset.range (N + 1)).image fun i => l i + w
  have hA : ∀ i ≤ N, l i - 2 * w ∈ A ∧ l i + w ∈ A := fun i hi =>
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))⟩
  obtain ⟨S, hS, hSm, hSa, hS0, hSc, hSs, hSe, hSl⟩ := exists_staircases A hw 0 (hA a ha.le).2
    (hA (a + 1) ha).1 (by linarith)
  have hSc' : ∀ i y y', (∀ j ≤ N, y ≤ l j - 2 * w ∧ y' ≤ l j - 2 * w ∨
      l j + 2 * w ≤ y ∧ l j + 2 * w ≤ y') → S i y = S i y' := fun i y y' h => by
    refine hSc i y y' fun s hs => ?_
    simp only [A, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hs
    rcases hs with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> rcases h j (by omega) with h | h
    · exact .inl h
    · exact .inr ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact .inl ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact .inr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hSs' : ∀ i j, ∀ k ≤ N, ∀ y y', y ≤ l k → l k + 2 * w ≤ y' → S i y < S j y' :=
    fun i j k hk y y' hy hy' => hSs i j _ (hA k hk).2 y y' (le_add_of_le_of_nonneg hy hw.le)
        (by linarith)
  have hSe' : ∀ k ≤ N, ∀ y, |y - l k| < w → ∀ i, S i y = S false y := fun k hk y hy i => by
    have hy := abs_lt.1 hy
    cases i
    · rfl
    · refine hSe y ?_
      rcases lt_trichotomy k a with h | rfl | h
      · exact .inl (by linarith [level_add_lt hδ hl h ha.le])
      · exact .inl (sub_le_iff_le_add'.1 hy.2.le)
      · rcases (show a + 1 ≤ k from h).eq_or_lt with rfl | h
        · exact .inr (by linarith)
        · exact .inr (by linarith [level_add_lt hδ hl h hk])
  -- the nodes
  let B : Set ℝ := {u | ∃ i ≤ N, t u = l i}
  have hBc : IsClosed B := by
    have h : B = ⋃ i ∈ Iic N, t ⁻¹' {l i} := by ext; simp [B]
    exact h ▸ (finite_Iic N).isClosed_biUnion fun i _ => isClosed_singleton.preimage ht.continuous
  have hBp : ∀ x, ∀ n : ℤ, x + n * (2 * π) ∈ B ↔ x ∈ B := fun x n => by
    have h := hp (x + n * (2 * π)) n
    rw [add_sub_cancel_right] at h
    simp only [B, mem_ofPred_eq, h]
  have hB : ∀ x ∈ B, ∀ y ∈ B, x < y → x + 12 * ρ < y := fun x hx y hy h => by
    by_contra h'
    exact h.ne (hsep x y hx hy (abs_le.2 ⟨by linarith, by linarith⟩))
  obtain ⟨i₀, hi₀, x₀, hx₀⟩ := h0
  obtain ⟨m, b, hm, hb, hbm, -, hbB⟩ := exists_sequence_of_separated hBp ⟨i₀, hi₀, hx₀⟩ hρ
    fun x hx y hy h => by linarith [hB x hx y hy h]
  have hbmem : ∀ k, b k ∈ B := fun k => hbB ▸ mem_range_self k
  have hbk : ∀ k, b k + 12 * ρ < b (k + 1) := fun k =>
    hB _ (hbmem k) _ (hbmem _) (hb (lt_add_one k))
  have hno : ∀ k, ∀ x ∈ Ioo (b k) (b (k + 1)), x ∉ B := fun k x hx hxB => by
    obtain ⟨j, rfl⟩ : x ∈ range b := hbB ▸ hxB
    have h1 := hb.lt_iff_lt.1 hx.1
    have h2 := hb.lt_iff_lt.1 hx.2
    omega
  have hside : ∀ k, ∀ x ∈ Ioo (b k) (b (k + 1)), ∀ y ∈ Ioo (b k) (b (k + 1)), ∀ j ≤ N,
      t x < l j → t y < l j := fun k x hx y hy j hj h => by
    by_contra h'
    obtain ⟨z, hz, hzj⟩ := intermediate_value_uIcc ht.continuous.continuousOn
      (mem_uIcc.2 (.inl ⟨h.le, not_lt.1 h'⟩))
    exact hno k z (ordConnected_Ioo.uIcc_subset hx hy hz) ⟨j, hj, hzj⟩
  have hoff : ∀ u, (∀ k, ρ / 4 ≤ |u - b k|) → ∀ i ≤ N, 2 * w < |t u - l i| := fun u hu i hi => by
    by_contra h
    obtain ⟨x, hx, hux⟩ := hwB i hi u (not_lt.1 h)
    obtain ⟨k, rfl⟩ : x ∈ range b := hbB ▸ ⟨i, hi, hx⟩
    exact hux.not_ge (hu k)
  have hself : ∀ k x, |x| = ρ → ∀ j, ρ / 4 ≤ |b k + x - b j| := fun k x hx j => by
    obtain ⟨h1, h2⟩ := abs_le.1 hx.le
    rcases lt_trichotomy j k with h | rfl | h
    · have h3 := hB _ (hbmem j) _ (hbmem k) (hb h)
      exact le_abs.2 (.inl (by linarith))
    · rw [add_sub_cancel_left, hx]
      exact div_le_self hρ.le (by norm_num)
    · have h3 := hB _ (hbmem k) _ (hbmem j) (hb h)
      exact le_abs.2 (.inr (by linarith))
  -- the phase
  let J (u : ℝ) : Prop := ∃ x, x ∈ P ∧ x ∈ ordConnectedComponent Bᶜ u
  have hJ : ∀ k, J (b k + ρ) ↔ ∃ u ∈ P, u ∈ Ioo (b k) (b (k + 1)) := fun k => by
    refine exists_congr fun x => and_congr_right fun _ => ?_
    have h := hbk k
    rw [mem_ordConnectedComponent]
    refine ⟨fun hx => ⟨?_, ?_⟩, fun hx y hy hyB => ?_⟩
    · by_contra h'
      exact hx (mem_uIcc.2 (.inr ⟨not_lt.1 h', le_add_of_nonneg_right hρ.le⟩)) (hbmem k)
    · by_contra h'
      exact hx (mem_uIcc.2 (.inl ⟨by linarith, not_lt.1 h'⟩)) (hbmem (k + 1))
    · exact hno k y (ordConnected_Ioo.uIcc_subset ⟨lt_add_of_pos_right _ hρ,
        (add_le_add le_rfl (le_mul_of_one_le_left hρ.le (by norm_num))).trans_lt h⟩ hx hy) hyB
  have hJp : ∀ u, J (u + 2 * π) ↔ J u := fun u =>
    (Equiv.addRight (2 * π)).surjective.exists.trans <| exists_congr fun x => by
      have h : (fun y => y + 2 * π) ⁻¹' Bᶜ = Bᶜ := by
        ext y
        simpa using (hBp y 1).not
      refine and_congr (hPp x) ?_
      rw [mem_ordConnectedComponent, mem_ordConnectedComponent, Equiv.coe_addRight,
        ← image_add_const_uIcc, image_subset_iff, h]
  let Θ (u : ℝ) : ℝ := S (decide ¬J u) (t u)
  have hΘ : ∀ u, ∃ i, ∀ᶠ x in 𝓝 u, Θ x = S i (t x) := fun u => by
    by_cases hu : u ∈ B
    · obtain ⟨i, hi, hu⟩ := hu
      refine ⟨false, ?_⟩
      filter_upwards [ht.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hw)]
        with x hx using hSe' i hi _ (hu ▸ hx) _
    · refine ⟨decide ¬J u, ?_⟩
      filter_upwards [ordConnectedComponent_mem_nhds.2 (hBc.isOpen_compl.mem_nhds hu)] with x hx
      have h : J x ↔ J u := by simp only [J, ordConnectedComponent_eq hx]
      simp only [Θ, h]
  refine ⟨m, b, fun _ => ρ, Θ, ⟨hm, hbm, fun k => rfl, fun _ => hρ, fun k => by linarith [hbk k],
    fun k u hu => ?_, ?_, fun u => ?_, fun u => ?_, fun u => hSa _ _, fun u hu => ?_, fun k => ?_,
    contDiff_const, fun _ => rfl, fun _ => ⟨le_rfl, zero_le_one⟩, fun _ _ => .of_forall fun _ =>
    rfl, fun _ _ _ => .of_forall fun _ => rfl⟩, ?_, fun k => ?_, hbB, fun k => ?_⟩
  · obtain ⟨i, hi, h⟩ := hbmem k
    exact ⟨i, hi, h ▸ (hRt u (b k)
        (hu.trans (mul_le_mul_of_nonneg_right (by norm_num) hρ.le))).le.trans (by linarith)⟩
  · exact contDiff_iff_contDiffAt.2 fun u =>
      let ⟨i, hi⟩ := hΘ u
      ((hS i).comp ht).contDiffAt.congr_of_eventuallyEq hi
  · simp only [Θ, hJp, hper]
  · obtain ⟨i, hi⟩ := hΘ u
    rw [((((hS i).differentiable (by simp) _).hasDerivAt.comp u
      (ht.differentiable (by simp) u).hasDerivAt).congr_of_eventuallyEq hi).deriv, mul_assoc]
    exact mul_nonneg (hSm i).deriv_nonneg (mul_self_nonneg _)
  · obtain ⟨i, hi⟩ := hΘ u
    have h1 : ∀ᶠ x in 𝓝 u, ∀ j ∈ Iic N, t x ≤ l j - 2 * w ∧ t u ≤ l j - 2 * w ∨
        l j + 2 * w ≤ t x ∧ l j + 2 * w ≤ t u :=
      (eventually_all_finite (finite_Iic N)).2 fun j hj => by
        rcases lt_abs.1 (hoff u hu j hj) with h | h
        · filter_upwards [ht.continuous.continuousAt.eventually_const_lt
            (show l j + 2 * w < t u from lt_sub_iff_add_lt'.1 h)] with x hx using .inr
                ⟨hx.le, le_sub_iff_add_le'.1
                h.le⟩
        · filter_upwards [ht.continuous.continuousAt.eventually_lt_const
            (show t u < l j - 2 * w by linarith)] with x hx using .inl ⟨hx.le, by linarith⟩
    filter_upwards [hi, h1] with x hx hx'
    rw [hx, hi.self_of_nhds]
    exact hSc' i _ _ hx'
  · show Θ (b k - ρ) ≠ Θ (b k + ρ)
    rw [sub_eq_add_neg]
    obtain ⟨i, hi, h⟩ := hbmem k
    have h1 := hoff _ (hself k (-ρ) (by rw [abs_neg, abs_of_pos hρ])) i hi
    have h2 := hoff _ (hself k ρ (abs_of_pos hρ)) i hi
    have hl : b k + -ρ ∈ Icc (b k - 12 * ρ) (b k + 12 * ρ) := ⟨by linarith, by linarith⟩
    have hm : b k ∈ Icc (b k - 12 * ρ) (b k + 12 * ρ) :=
        ⟨sub_le_self _ (mul_nonneg (by norm_num) hρ.le), le_add_of_nonneg_right
        (mul_nonneg (by norm_num) hρ.le)⟩
    have hr : b k + ρ ∈ Icc (b k - 12 * ρ) (b k + 12 * ρ) := ⟨by linarith, add_le_add le_rfl
        (le_mul_of_one_le_left hρ.le (by norm_num))⟩
    rcases ht.continuous.continuousOn.strictMonoOn_of_injOn_Icc' (by linarith) (hinj i hi _ h)
      with h' | h'
    · have h3 := h ▸ h' hl hm (add_lt_of_le_of_neg le_rfl (neg_lt_zero.2 hρ))
      have h4 := h ▸ h' hm hr (lt_add_of_pos_right _ hρ)
      rw [abs_of_pos (sub_pos.2 h4)] at h2
      exact (hSs' _ _ i hi _ _ h3.le (le_sub_iff_add_le'.1 h2.le)).ne
    · have h3 := h ▸ h' hl hm (add_lt_of_le_of_neg le_rfl (neg_lt_zero.2 hρ))
      have h4 := h ▸ h' hm hr (lt_add_of_pos_right _ hρ)
      rw [abs_of_pos (sub_pos.2 h3)] at h1
      exact (hSs' _ _ i hi _ _ h4.le (le_sub_iff_add_le'.1 h1.le)).ne'
  · exact fun u u' x x' hx hx' θ hθ h => exists_common_slab (Θ := Θ) (mul_pos two_pos hw) hwδ hr
      (fun i hi u u' => hSs' _ _ i hi _ _) hRt (fun k => mul_le_mul_of_nonneg_right (by norm_num)
          hρ.le) hx hx' hθ h
  · have hk := hbk k
    have hv : b k + ρ ∈ Ioo (b k) (b (k + 1)) := ⟨lt_add_of_pos_right _ hρ,
        (add_le_add le_rfl (le_mul_of_one_le_left hρ.le (by norm_num))).trans_lt hk⟩
    obtain ⟨i, hi, h1, h2⟩ := exists_adjacent_levels (l := l) (N := N) (y := t (b k + ρ))
      (by linarith [(hr (b k + ρ)).1]) (by linarith [(hr (b k + ρ)).2])
    refine ⟨i, hi, fun u hu => ?_⟩
    obtain ⟨x, hx, hux⟩ : ∃ x ∈ Ioo (b k) (b (k + 1)), |u - x| ≤ 12 * ρ := by
      rcases le_or_gt u (b k) with h | h
      · exact ⟨b k + ρ, hv, abs_le.2 ⟨by linarith [hu.1], by linarith⟩⟩
      · rcases le_or_gt (b (k + 1)) u with h' | h'
        · exact ⟨b (k + 1) - ρ, ⟨by linarith, sub_lt_self _ hρ⟩,
            abs_le.2 ⟨by linarith, by linarith [hu.2]⟩⟩
        · exact ⟨u, ⟨h, h'⟩, by simpa using hR.le⟩
    have h3 := hside k _ hv x hx (i + 1) hi h2
    have h4 := not_lt.1 fun h => h1.not_gt (hside k x hx _ hv i hi.le h)
    have h5 := abs_lt.1 (hRt u x hux)
    exact ⟨by linarith, by linarith⟩
  · have hk := hbk k
    have hv : b k + ρ ∈ Ioo (b k) (b (k + 1)) := ⟨lt_add_of_pos_right _ hρ,
        (add_le_add le_rfl (le_mul_of_one_le_left hρ.le (by norm_num))).trans_lt hk⟩
    have hvl := hoff _ (hself k ρ (abs_of_pos hρ))
    have hzero : (∀ j ≤ N, t (b k + ρ) < l j ↔ 0 < l j) → S false (t (b k + ρ)) = 0 := fun h =>
      hS0 ▸ hSc' false _ 0 fun j hj => by
        have h1 := hl0 j hj
        have h2 := hvl j hj
        by_cases h3 : 0 < l j
        · have h4 := (h j hj).2 h3
          rw [abs_of_pos h3] at h1
          rw [abs_of_neg (sub_neg.2 h4)] at h2
          exact .inl ⟨by linarith, by linarith⟩
        · have h4 := not_lt.1 (mt (h j hj).1 h3)
          rw [abs_of_nonpos (not_lt.1 h3)] at h1
          rw [abs_of_nonneg (sub_nonneg.2 h4)] at h2
          exact .inr ⟨le_sub_iff_add_le'.1 h2.le, by linarith⟩
    refine Iff.trans ?_ (hJ k)
    by_cases h : J (b k + ρ)
    · refine iff_of_true ?_ h
      obtain ⟨x, hx, hxk⟩ := (hJ k).1 h
      simp only [Θ, h, not_true_eq_false, decide_false]
      refine hzero fun j hj => ?_
      rw [← hPt x hx]
      exact ⟨hside k _ hv x hxk j hj, hside k x hxk _ hv j hj⟩
    · refine iff_of_false ?_ h
      simp only [Θ, h, not_false_eq_true, decide_true]
      by_cases h' : ∀ j ≤ N, t (b k + ρ) < l j ↔ 0 < l j
      · have h1 := (h' (a + 1) ha).2 (by linarith)
        have h2 := not_lt.1 (mt (h' a ha.le).1 (by linarith))
        have h3 := hvl (a + 1) ha
        have h4 := hvl a ha.le
        rw [abs_of_neg (sub_neg.2 h1)] at h3
        rw [abs_of_nonneg (sub_nonneg.2 h2)] at h4
        exact (hzero h' ▸ hSl _ (by linarith) (by linarith)).ne'
      · obtain ⟨j, hj, h'⟩ : ∃ j ≤ N, ¬(t (b k + ρ) < l j ↔ 0 < l j) := by simpa using h'
        by_cases h1 : 0 < l j
        · have h2 := not_lt.1 fun h2 => h' (iff_of_true h2 h1)
          have h3 := hvl j hj
          rw [abs_of_nonneg (sub_nonneg.2 h2)] at h3
          exact fun h4 => (hSs' false true j hj _ _ h1.le (le_sub_iff_add_le'.1 h3.le)).ne
              (hS0.trans h4.symm)
        · have h2 := of_not_not fun h2 => h' (iff_of_false h2 h1)
          have h3 := hl0 j hj
          rw [abs_of_nonpos (not_lt.1 h1)] at h3
          exact fun h4 => (hSs' true false j hj _ _ h2.le (by linarith)).ne (h4.trans hS0.symm)

/-- If a regular level above the ends of an interval is reached there, then so are the heights just
above it. -/
theorem exists_eq_of_regular {t : ℝ → ℝ} (ht : Continuous t) {p q c y δ : ℝ}
    (hd : ∀ u, |t u - c| ≤ δ → deriv t u ≠ 0) (hp : t p < c) (hq : t q < c)
    (hu : ∃ u ∈ Ioo p q, t u = c) (hpy : t p < y) (hy : y ≤ c + δ) : ∃ u ∈ Ioo p q, t u = y := by
  obtain ⟨u, hu, rfl⟩ := hu
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (hu.1.trans hu.2).le)
    ht.continuousOn
  have hux : t u ≤ t x := hmax (Ioo_subset_Icc_self hu)
  have hx' : x ∈ Ioo p q := ⟨lt_of_le_of_ne hx.1 fun h => (h ▸ hux).not_gt hp,
    lt_of_le_of_ne hx.2 fun h => (h ▸ hux).not_gt hq⟩
  have h := not_le.1 fun h => hd x h (hmax.isLocalMax (Icc_mem_nhds hx'.1 hx'.2)).deriv_eq_zero
  rw [abs_of_nonneg (sub_nonneg.2 hux)] at h
  obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc hx.1 ht.continuousOn
    (show y ∈ Icc (t p) (t x) from ⟨hpy.le, hy.trans (le_sub_iff_add_le'.1 h.le)⟩)
  exact ⟨v, ⟨lt_of_le_of_ne hv.1 fun h => hpy.ne (h ▸ rfl), hv.2.trans_lt hx'.2⟩, rfl⟩

/-- **Nodes of a rose** with the junctions `2πi/d`. -/
theorem exists_isNodes_rose {X : Type*} [TopologicalSpace X] [T2Space X] {t : ℝ → ℝ}
    (ht : ContDiff ℝ ∞ t) (hper : ∀ u, t (u + 2 * Real.pi) = t u) {N : ℕ} {l : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hl : ∀ i < N, l i + 2 * δ < l (i + 1))
    (hr : ∀ u, t u ∈ Ioo (l 0 + δ) (l N - δ))
    (hd : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → deriv t u ≠ 0) {d : ℕ} [NeZero d]
    (h0 : ∀ i : ℤ, t (2 * Real.pi * i / d) = 0) (hl0 : ∀ i ≤ N, δ < |l i|)
    (hlev : ∀ i : ℤ, ∃ u ∈ Ioo (2 * Real.pi * i / d) (2 * Real.pi * (i + 1) / d),
      ∃ k ≤ N, t u = l k) {f : ℝ → X}
    (hf : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → ContinuousAt f u)
    (hfper : ∀ u, f (u + 2 * Real.pi) = f u)
    (hfi : ∀ i ≤ N, ∀ u u', |t u - l i| ≤ δ → |t u' - l i| ≤ δ → f u = f u' →
      ∃ j : ℤ, u' = u + j * (2 * Real.pi)) {F : Set X} (hF : F.Finite) :
    ∃ m b r Θ, IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b r Θ (fun _ => 0) ∧
      (∀ u u' x x', IsNear b r u x → IsNear b r u' x' → ∀ θ ∈ Icc (0 : ℝ) 1,
        (1 - θ) * t u + θ * Θ u = (1 - θ) * t u' + θ * Θ u' →
          ∃ i < N, t x ∈ Icc (l i - δ) (l (i + 1) + δ) ∧ t x' ∈ Icc (l i - δ) (l (i + 1) + δ)) ∧
      (∀ k k' u u', |u - b k| ≤ 5 * r k → |u' - b k'| ≤ 5 * r k' → f u = f u' →
        ∃ j : ℤ, u' = u + j * (2 * Real.pi)) ∧
      (∀ k u, |u - b k| ≤ 5 * r k → f u ∉ F) ∧
      (∀ k, ∃ i < N, ∀ u ∈ Icc (b k - 5 * r k) (b (k + 1) + 5 * r (k + 1)),
        t u ∈ Icc (l i - δ) (l (i + 1) + δ)) ∧
      (∀ i : ℤ, ∃ k, b k ∈ Ioo (2 * Real.pi * i / d) (2 * Real.pi * (i + 1) / d)) ∧
      ∀ k, Θ (b k + r k) = 0 ↔ ∃ i : ℤ, 2 * Real.pi * i / d ∈ Ioo (b k) (b (k + 1)) := by
  obtain ⟨c, η, hη, hc, hct, hcF, hcf⟩ := exists_levels ht hper hδ hd hf hfper hfi hF
  have hc' : ∀ i ≤ N, l i - δ < c i - η ∧ c i + η < l i + δ := fun i hi => by
    have h := abs_lt.1 (lt_sub_iff_add_lt.2 (hc i hi))
    exact ⟨by linarith, by linarith⟩
  have hcl : ∀ i ≤ N, ∀ u, |t u - c i| ≤ η → |t u - l i| ≤ δ := fun i hi u hu => by
    linarith [abs_sub_le (t u) (c i) (l i), hc i hi]
  have hcb : ∀ i < N, Icc (c i - η) (c (i + 1) + η) ⊆ Icc (l i - δ) (l (i + 1) + δ) := fun i hi =>
    Icc_subset_Icc (hc' i hi.le).1.le (hc' (i + 1) hi).2.le
  -- the moved levels lie between the junctions
  have hlev' : ∀ i : ℤ, ∃ u ∈ Ioo (2 * π * i / d) (2 * π * (i + 1) / d), ∃ k ≤ N, t u = c k := by
    intro i
    obtain ⟨u, hu, k, hk, h⟩ := hlev i
    have h1 := h0 i
    have h2 := h0 (i + 1)
    push_cast at h2
    have h3 := hl0 k hk
    have h4 := hc' k hk
    rcases lt_or_ge 0 (l k) with h5 | h5
    · rw [abs_of_pos h5] at h3
      obtain ⟨v, hv, h⟩ := exists_eq_of_regular ht.continuous (hd k hk) (h1.trans_lt h5)
        (h2.trans_lt h5) ⟨u, hu, h⟩ (h1.trans_lt
            (hη.trans_le (sub_nonneg.1 ((sub_nonneg.2 h3.le).trans h4.1.le)) : 0 < c k))
            ((le_add_of_nonneg_right hη.le).trans h4.2.le)
      exact ⟨v, hv, k, hk, h⟩
    · rw [abs_of_nonpos h5] at h3
      obtain ⟨v, hv, h⟩ := exists_eq_of_regular (t := fun u => -t u) (c := -l k) (y := -c k)
        ht.continuous.neg (fun u hu => by
          rw [neg_sub_neg, abs_sub_comm] at hu
          rw [deriv.fun_neg]
          exact neg_ne_zero.2 (hd k hk u hu)) (by linarith) (by linarith) ⟨u, hu, by rw [h]⟩
        (by linarith) (by linarith)
      exact ⟨v, hv, k, hk, neg_inj.1 h⟩
  have hP : ∀ u, (u + 2 * π ∈ range fun i : ℤ => 2 * π * i / d) ↔
      u ∈ range fun i : ℤ => 2 * π * i / d := fun u => by
    have hd : (d : ℝ) ≠ 0 := NeZero.ne _
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i - d, ?_⟩
      push_cast
      rw [mul_sub, sub_div, mul_div_cancel_right₀ _ hd]
      exact sub_eq_of_eq_add hi
    · rintro ⟨i, rfl⟩
      refine ⟨i + d, ?_⟩
      push_cast
      rw [mul_add, add_div, mul_div_cancel_right₀ _ hd]
  obtain ⟨m, b, r, Θ, hN, hslab, harc, hb, hΘ⟩ := exists_isNodes_marked ht hper (l := c) (N := N) hη
    (fun i hi => by linarith [hl i hi, (hc' i hi.le).2, (hc' (i + 1) hi).1])
    (fun u => ⟨(hc' 0 (by omega)).2.le.trans_lt (hr u).1,
      (hr u).2.trans_le (hc' N le_rfl).1.le⟩) (fun i hi u hu => hd i hi u (hcl i hi u hu))
    (let ⟨u, _, i, hi, h⟩ := hlev' 0; ⟨i, hi, u, h⟩) (fun i hi => by
      linarith [hl0 i hi, hc i hi, abs_sub_abs_le_abs_sub (l i) (c i), abs_sub_comm (l i) (c i)])
    (range_nonempty fun i : ℤ => 2 * π * i / d) hP (forall_mem_range.2 h0)
  refine ⟨m, b, r, Θ, { hN with
    mem := fun k u hu => let ⟨i, hi, h⟩ := hN.mem k u hu; ⟨i, hi, hcl i hi u h⟩
    depth_eq_zero := fun _ _ => .of_forall fun _ => rfl }, fun u u' x x' hx hx' θ hθ h => ?_,
    fun k k' u u' hu hu' h => ?_, fun k u hu => ?_, fun k => ?_, fun i => ?_, fun k => ?_⟩
  · obtain ⟨i, hi, h1, h2⟩ := hslab u u' x x' hx hx' θ hθ h
    exact ⟨i, hi, hcb i hi h1, hcb i hi h2⟩
  · obtain ⟨i, hi, h1⟩ := hN.mem k u hu
    obtain ⟨j, hj, h2⟩ := hN.mem k' u' hu'
    exact hcf i hi j hj u u' h1 h2 h
  · obtain ⟨i, hi, h⟩ := hN.mem k u hu
    exact hcF i hi u h
  · obtain ⟨i, hi, h⟩ := harc k
    exact ⟨i, hi, fun u hu => hcb i hi (h u hu)⟩
  · obtain ⟨u, hu, h⟩ := hlev' i
    obtain ⟨k, rfl⟩ := hb.superset h
    exact ⟨k, hu⟩
  · rw [hΘ, exists_range_iff]

end FurtherProofs.ContactClass
