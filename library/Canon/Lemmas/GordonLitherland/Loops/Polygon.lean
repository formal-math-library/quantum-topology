/-
Closed curves made of chords of pieces.
-/
import Canon.Lemmas.GordonLitherland.Loops.Chords
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Topology.FloorGlue

/-!
# Curves made of chords

A closed curve of period `N` that runs over each unit interval in a piece of the surface is
homotopic in the surface to the smooth curve through any vertices joined to its points at the
integers, made of chords run with all derivatives vanishing near their ends.

## Main results

* `Knot.GordonLitherland.exists_polygon`: the curve and the homotopy.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

/-- The speed along a chord: `0` up to a third of the time and `1` from two thirds on. -/
def chordTime (v : ℝ) : ℝ := Real.smoothTransition (3 * v - 1)

/-- The time along a chord is smooth. -/
theorem contDiff_chordTime : ContDiff ℝ ∞ chordTime :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The time along a chord is in the unit interval. -/
theorem chordTime_mem (v : ℝ) : chordTime v ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The time is zero up to one third. -/
theorem chordTime_of_le {v : ℝ} (h : v ≤ 1 / 3) : chordTime v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The time is one from two thirds. -/
theorem chordTime_of_ge {v : ℝ} (h : 2 / 3 ≤ v) : chordTime v = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The time is strictly between exactly in the middle third. -/
theorem chordTime_mem_Ioo_iff {v : ℝ} : chordTime v ∈ Ioo (0 : ℝ) 1 ↔ 1 / 3 < v ∧ v < 2 / 3 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨Real.smoothTransition.pos_of_pos (by linarith),
    Real.smoothTransition.lt_one_of_lt_one (by linarith)⟩⟩
  · by_contra hv
    exact h.1.ne' (chordTime_of_le (not_lt.1 hv))
  · by_contra hv
    exact h.2.ne (chordTime_of_ge (not_lt.1 hv))

/-- In the middle third the time has non-zero derivative. -/
theorem exists_hasDerivAt_chordTime {v : ℝ} (h : chordTime v ∈ Ioo (0 : ℝ) 1) :
    ∃ r : ℝ, r ≠ 0 ∧ HasDerivAt chordTime r v := by
  obtain ⟨h1, h2⟩ := chordTime_mem_Ioo_iff.1 h
  refine ⟨deriv Real.smoothTransition (3 * v - 1) * 3, mul_ne_zero
    (Real.deriv_smoothTransition_pos (by linarith) (by linarith)).ne' three_ne_zero, ?_⟩
  exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    _).hasDerivAt.comp v
    (by simpa using ((hasDerivAt_id v).const_mul (3 : ℝ)).sub_const 1)

/-- In the middle third the time is injective. -/
theorem chordTime_injOn {v w : ℝ} (hv : chordTime v ∈ Ioo (0 : ℝ) 1)
    (he : chordTime v = chordTime w) : v = w := by
  obtain ⟨h1, h2⟩ := chordTime_mem_Ioo_iff.1 hv
  obtain ⟨h3, h4⟩ := chordTime_mem_Ioo_iff.1 (he ▸ hv)
  have hmono : StrictMonoOn Real.smoothTransition (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) Real.smoothTransition.continuous.continuousOn
      fun x hx => by
        rw [interior_Icc] at hx
        exact Real.deriv_smoothTransition_pos hx.1 hx.2
  have := hmono.injOn
    (show 3 * v - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
    (show 3 * w - 1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩) he
  linarith

variable {F C : Set E3}

/-- **Curves made of chords.**  A curve of period `N` that stays on `[k, k + 1]` in the piece `P k`
is homotopic in the surface to the curve made of the chords between vertices `a k` joined to its
values at the integers inside two neighbouring pieces. -/
theorem exists_polygon {N : ℕ} (P : ℤ → SurfacePiece F C)
    (hP : ∀ k, P (k + N) = P k) {X : ℝ → E3} (hX : Continuous X)
    (hXper : Function.Periodic X N) (hXmem : ∀ (k : ℤ) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
      X (k + v) ∈ (P k).V ∩ F)
    (a : ℤ → E3) (p : ℤ → ℝ → E3) (hper : ∀ k, a (k + N) = a k ∧ p (k + N) = p k)
    (hp : ∀ k, ContinuousOn (p k) (Icc 0 1) ∧ p k 0 = X k ∧ p k 1 = a k ∧
      ∀ r ∈ Icc (0 : ℝ) 1, p k r ∈ (P (k - 1)).V ∩ (P k).V ∩ F) :
    ∃ Y : ℝ → E3, ContDiff ℝ ∞ Y ∧ Function.Periodic Y N ∧ (∀ u, Y u ∈ F) ∧
      (∀ u, Y u = (P ⌊u⌋).param ((P ⌊u⌋).coord (a ⌊u⌋) + chordTime (Int.fract u) •
        ((P ⌊u⌋).coord (a (⌊u⌋ + 1)) - (P ⌊u⌋).coord (a ⌊u⌋)))) ∧
      ∃ H : ℝ × ℝ → E3, Continuous H ∧ (∀ r u, H (r, u + N) = H (r, u)) ∧ (∀ z, H z ∈ F) ∧
        (∀ u, H (0, u) = X u) ∧ ∀ u, H (1, u) = Y u := by
  set A : ℤ → ℝ × ℝ := fun k => (P k).coord (a k) with hA
  set B : ℤ → ℝ × ℝ := fun k => (P k).coord (a (k + 1)) with hB
  set y : ℤ → ℝ → ℝ × ℝ := fun k v => A k + chordTime v • (B k - A k) with hy
  have ha : ∀ k, a k ∈ (P (k - 1)).V ∩ (P k).V ∩ F := fun k => by
    have := (hp k).2.2.2 1 (right_mem_Icc.2 zero_le_one)
    rwa [(hp k).2.2.1] at this
  have ha' : ∀ k, a (k + 1) ∈ (P k).V ∩ F := fun k => by
    have := ha (k + 1)
    rw [add_sub_cancel_right] at this
    exact ⟨this.1.1, this.2⟩
  have hAK : ∀ k, A k ∈ (P k).K := fun k => (P k).coord_mem _ ⟨(ha k).1.2, (ha k).2⟩
  have hBK : ∀ k, B k ∈ (P k).K := fun k => (P k).coord_mem _ (ha' k)
  have hyK : ∀ k v, y k v ∈ (P k).K := fun k v =>
    (P k).convex.add_smul_sub_mem (hAK k) (hBK k) (chordTime_mem v)
  have hy0 : ∀ k v, v ≤ 1 / 3 → (P k).param (y k v) = a k := fun k v hv => by
    rw [hy]
    simp only [chordTime_of_le hv, zero_smul, add_zero]
    exact (P k).param_coord _ ⟨(ha k).1.2, (ha k).2⟩
  have hy1 : ∀ k v, 2 / 3 ≤ v → (P k).param (y k v) = a (k + 1) := fun k v hv => by
    rw [hy]
    simp only [chordTime_of_ge hv, one_smul, add_sub_cancel]
    exact (P k).param_coord _ (ha' k)
  let Y : ℝ → E3 := fun u => (P ⌊u⌋).param (y ⌊u⌋ (Int.fract u))
  have hYsm : ContDiff ℝ ∞ Y := contDiff_iff_contDiffAt.2 fun u => by
    rcases eq_or_lt_of_le (Int.fract_nonneg u) with h0 | h0
    · have hu : (⌊u⌋ : ℝ) = u := by rw [Int.fract] at h0; linarith
      refine (contDiffAt_const (c := a ⌊u⌋)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show u - 1 / 3 < u by linarith)
        (show u < u + 1 / 3 by linarith)]
        with w hw
      rcases le_or_gt u w with h | h
      · have hfl : ⌊w⌋ = ⌊u⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hw.2]⟩
        change (P ⌊w⌋).param (y ⌊w⌋ (Int.fract w)) = a ⌊u⌋
        rw [hy0 _ _ (by rw [Int.fract, hfl]; linarith [hw.2]), hfl]
      · have hfl : ⌊w⌋ = ⌊u⌋ - 1 :=
          Int.floor_eq_iff.2 ⟨by push_cast; linarith [hw.1], by push_cast; linarith⟩
        change (P ⌊w⌋).param (y ⌊w⌋ (Int.fract w)) = a ⌊u⌋
        rw [hy1 _ _ (by rw [Int.fract, hfl]; push_cast; linarith [hw.1]), hfl, sub_add_cancel]
    · have hloc : Y =ᶠ[𝓝 u] fun w => (P ⌊u⌋).param (y ⌊u⌋ (w - ⌊u⌋)) := by
        filter_upwards [Ioo_mem_nhds (show (⌊u⌋ : ℝ) < u by rw [Int.fract] at h0; linarith)
          (Int.lt_floor_add_one u)] with w hw
        have hfl : ⌊w⌋ = ⌊u⌋ := Int.floor_eq_iff.2 ⟨hw.1.le, hw.2⟩
        simp only [Y, Int.fract, hfl]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hloc
      have hin : ContDiff ℝ ∞ fun w : ℝ => y ⌊u⌋ (w - ⌊u⌋) :=
        contDiff_const.add (ContDiff.smul
          (f := fun w : ℝ => chordTime (w - ⌊u⌋)) (g := fun _ : ℝ => B ⌊u⌋ - A ⌊u⌋)
          (contDiff_chordTime.comp (contDiff_id.sub contDiff_const)) contDiff_const)
      exact ContDiffAt.comp (f := fun w : ℝ => y ⌊u⌋ (w - ⌊u⌋)) u
        ((P ⌊u⌋).contDiffAt_param _ (hyK _ _)) hin.contDiffAt
  have hYper : Function.Periodic Y N := fun u => by
    simp only [Y, hy, hA, hB, Int.floor_add_natCast, Int.fract_add_natCast, hP, (hper _).1,
      show ⌊u⌋ + (N : ℤ) + 1 = ⌊u⌋ + 1 + N by ring]
  have hYF : ∀ u, Y u ∈ F := fun u => ((P _).param_mem _ (hyK _ _)).2
  -- the loop waits at the division points and makes an excursion to the vertices
  let cl : ℝ → ℝ := fun r => (projIcc 0 1 zero_le_one r : ℝ)
  have hcl : ∀ r, cl r ∈ Icc (0 : ℝ) 1 := fun r => (projIcc 0 1 zero_le_one r).2
  have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  let q : ℤ → ℝ → ℝ → E3 := fun k r v =>
    if 3 * v ≤ r then p k (cl (r - 3 * v))
    else if 3 * (1 - v) ≤ r then p (k + 1) (cl (r - 3 * (1 - v)))
    else X (k + cl ((3 * v - r) / (3 - 2 * r)))
  have hq : ∀ k r v, q k r v ∈ (P k).V ∩ F := fun k r v => by
    simp only [q]
    split_ifs
    · exact ⟨((hp k).2.2.2 _ (hcl _)).1.2, ((hp k).2.2.2 _ (hcl _)).2⟩
    · have := (hp (k + 1)).2.2.2 _ (hcl (r - 3 * (1 - v)))
      rw [add_sub_cancel_right] at this
      exact ⟨this.1.1, this.2⟩
    · exact hXmem k _ (hcl _)
  have hqc : ∀ k, Continuous fun z : ℝ × ℝ => q k (cl z.1) z.2 := by
    intro k
    have h1 : ∀ (j : ℤ) (g : ℝ × ℝ → ℝ), Continuous g → Continuous fun z => p j (cl (g z)) :=
      fun j g hg => (hp j).1.comp_continuous (hclc.comp hg) fun z => hcl _
    refine Continuous.if_le (h1 _ _ (by fun_prop)) (Continuous.if_le (h1 _ _ (by fun_prop)) ?_
      (by fun_prop) (by fun_prop) ?_) (by fun_prop) (by fun_prop) ?_
    · refine hX.comp (continuous_const.add (hclc.comp (Continuous.div (by fun_prop) (by fun_prop)
        fun z => ?_)))
      linarith [(hcl z.1).2]
    · intro z hz
      have h3 : 3 - 2 * cl z.1 ≠ 0 := by linarith [(hcl z.1).2]
      have e : (3 * z.2 - cl z.1) / (3 - 2 * cl z.1) = 1 := by
        rw [div_eq_one_iff_eq h3]; linarith
      simp only [hz, sub_self, e, cl, projIcc_left, projIcc_right]
      rw [(hp (k + 1)).2.1]
      push_cast
      rfl
    · intro z hz
      have hne : ¬ 3 * (1 - z.2) ≤ cl z.1 := by linarith [(hcl z.1).2]
      simp only [hne, if_false, hz, sub_self, zero_div, cl, projIcc_left, add_zero]
      rw [(hp k).2.1]
  let h : ℤ → ℝ × ℝ → E3 := fun k z => if z.1 ≤ 1 / 2 then q k (cl (2 * z.1)) z.2 else
    (P k).param ((P k).coord (q k 1 z.2) +
      cl (2 * z.1 - 1) • (y k z.2 - (P k).coord (q k 1 z.2)))
  have hhc : ∀ k, Continuous (h k) := by
    intro k
    have h1 : Continuous fun z : ℝ × ℝ => q k (cl (2 * z.1)) z.2 :=
      (hqc k).comp (f := fun z : ℝ × ℝ => (2 * z.1, z.2)) (by fun_prop)
    have h2 : Continuous fun z : ℝ × ℝ => (P k).coord (q k 1 z.2) := by
      refine (P k).continuousOn_coord.comp_continuous ?_ fun z => (hq k 1 z.2).1
      have := (hqc k).comp (f := fun z : ℝ × ℝ => ((1 : ℝ), z.2)) (by fun_prop)
      simpa [cl, Function.comp_def] using this
    have h3 : Continuous fun z : ℝ × ℝ => y k z.2 :=
      continuous_const.add ((contDiff_chordTime.continuous.comp continuous_snd).smul
        continuous_const)
    refine Continuous.if_le h1 ((P k).continuousOn_param.comp_continuous
      (h2.add ((hclc.comp (by fun_prop)).smul (h3.sub h2))) fun z =>
        (P k).convex.add_smul_sub_mem ((P k).coord_mem _ (hq _ _ _)) (hyK _ _) (hcl _))
      continuous_fst continuous_const fun z hz => ?_
    simp [hz, cl, (P k).param_coord _ (hq _ _ _)]
  have hseam : ∀ k r, h k (r, 1) = h (k + 1) (r, 0) := by
    intro k r
    have e0 : ∀ s ∈ Icc (0 : ℝ) 1, q (k + 1) s 0 = p (k + 1) s := fun s hs => by
      simp only [q, mul_zero, sub_zero, if_pos hs.1, cl, projIcc_of_mem _ hs]
    have e1 : ∀ s ∈ Icc (0 : ℝ) 1, q k s 1 = p (k + 1) s := fun s hs => by
      have hne : ¬ (3 : ℝ) * 1 ≤ s := by linarith [hs.2]
      simp only [q, hne, if_false, sub_self, mul_zero, sub_zero, if_pos hs.1, cl,
        projIcc_of_mem _ hs]
    simp only [h]
    split_ifs
    · rw [e0 _ (hcl _), e1 _ (hcl _)]
    · rw [e0 1 (right_mem_Icc.2 zero_le_one), e1 1 (right_mem_Icc.2 zero_le_one),
        (hp (k + 1)).2.2.1]
      simp only [hy, hA, hB, chordTime_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num),
        chordTime_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num), one_smul, zero_smul, add_zero,
        add_sub_cancel, sub_self, smul_zero]
      rw [(P k).param_coord _ (ha' k), (P (k + 1)).param_coord _ ⟨(ha (k + 1)).1.2, (ha _).2⟩]
  refine ⟨Y, hYsm, hYper, hYF, fun u => rfl,
    fun z => h ⌊z.2⌋ (z.1, Int.fract z.2),
    continuous_floor_glue (fun k => (hhc k).continuousOn) hseam, fun r u => ?_, fun z => ?_,
    fun u => ?_, fun u => ?_⟩
  · have e : ⌊u⌋ + (N : ℤ) + 1 = ⌊u⌋ + 1 + N := by ring
    have eX : ∀ w : ℝ, X (((⌊u⌋ + N : ℤ) : ℝ) + w) = X (⌊u⌋ + w) := fun w => by
      rw [← hXper ((⌊u⌋ : ℝ) + w)]; push_cast; ring_nf
    simp only [Int.floor_add_natCast, Int.fract_add_natCast, h, q, hy, hA, hB, hP, (hper _).1,
      (hper _).2, e, eX]
  · simp only [h]
    split_ifs
    · exact (hq _ _ _).2
    · exact ((P _).param_mem _ ((P _).convex.add_smul_sub_mem ((P _).coord_mem _ (hq _ _ _))
        (hyK _ _) (hcl _))).2
  · have hv := Int.fract_nonneg u
    have hv1 := Int.fract_lt_one u
    simp only [h, show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true, mul_zero, q, cl, projIcc_left]
    split_ifs with h1 h2
    · have hz : Int.fract u = 0 := by linarith
      simp only [hz, mul_zero, sub_zero, projIcc_left, (hp _).2.1]
      rw [← sub_eq_zero.1 (show u - ⌊u⌋ = 0 from hz)]
    · linarith
    · rw [show (3 * Int.fract u - 0) / (3 - 0) = Int.fract u by ring, projIcc_of_mem _ ⟨hv, hv1.le⟩,
        Int.floor_add_fract]
  · have h12 : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [h, h12, if_false, Y, show cl (2 * 1 - 1) = 1 by norm_num [cl], one_smul,
      add_sub_cancel]

end Knot.GordonLitherland
