/-
Loops of a planar surface pushed into its interior.
-/
import Canon.GoldmanTuraev.Operations
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Pushing loops into the interior

Near each boundary circle a point of a planar surface is moved radially away from the circle.
So every loop of the surface is freely homotopic to a loop of the interior.

## Main results

* `GoldmanTuraev.exists_push_interior`: the push.
* `GoldmanTuraev.exists_interiorClass_eq`: every free class is the class of a loop of the interior.
-/

open Metric Set

noncomputable section

namespace GoldmanTuraev

/-- A closed ball in an open ball: the centres are closer than the difference of the radii. -/
theorem dist_add_lt_of_closedBall_subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {c C : E} {r R : ℝ} (hr : 0 ≤ r) (h : closedBall c r ⊆ ball C R) :
    dist c C + r < R := by
  obtain ⟨v, hv⟩ : ∃ v : E, ‖v‖ = r ∧ ‖c - C + v‖ = ‖c - C‖ + r := by
    rcases eq_or_ne c C with rfl | hne
    · obtain ⟨v, hv⟩ := exists_norm_eq E hr
      exact ⟨v, hv, by simp [hv]⟩
    · have hpos : 0 < ‖c - C‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      refine ⟨(r / ‖c - C‖) • (c - C), ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hpos.le),
          div_mul_cancel₀ _ hpos.ne']
      · conv_lhs => rw [show c - C + (r / ‖c - C‖) • (c - C) = (1 + r / ‖c - C‖) • (c - C) by
          rw [add_smul, one_smul]]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (add_nonneg zero_le_one
          (div_nonneg hr hpos.le)), add_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
  have h1 : c + v ∈ ball C R := h (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv.1])
  rw [mem_ball, dist_eq_norm, add_sub_right_comm, hv.2, ← dist_eq_norm] at h1
  exact h1

/-- The weight of a push across a collar: it is `0` outside the collar of width `ε` and moves a
point at distance `d` from the centre by at most `ε / 2`. -/
def collarWeight (ε s d m : ℝ) : ℝ :=
  ε / 2 * max 0 (1 - s / ε) / max d m

/-- The weight vanishes beyond the collar. -/
theorem collarWeight_eq_zero {ε s d m : ℝ} (hε : 0 < ε) (h : ε ≤ s) : collarWeight ε s d m = 0 := by
  rw [collarWeight, max_eq_left (by rw [sub_nonpos, one_le_div hε]; exact h), mul_zero, zero_div]

/-- In the collar the point is moved by `ε / 2 * (1 - s / ε)`. -/
theorem collarWeight_mul {ε s d m : ℝ} (hε : 0 < ε) (h : s ≤ ε) (hd : m ≤ d) (h0 : 0 < d) :
    collarWeight ε s d m * d = ε / 2 * (1 - s / ε) := by
  rw [collarWeight, max_eq_right (sub_nonneg.2 ((div_le_one hε).2 h)), max_eq_left hd,
    div_mul_cancel₀ _ h0.ne']

/-- The weight is not negative. -/
theorem collarWeight_nonneg {ε s d m : ℝ} (hε : 0 < ε) (hm : 0 < m) : 0 ≤ collarWeight ε s d m :=
  div_nonneg (mul_nonneg (half_pos hε).le (le_max_left _ _)) (hm.le.trans (le_max_right _ _))

variable {n : ℕ} (P : PlanarSurface n)

/-- **The push.**  The inclusion of the interior in the surface is a homotopy equivalence. -/
theorem exists_push_interior :
    ∃ Ψ : C(P.carrier, P.openPart), (P.inclusion.comp Ψ).Homotopic (ContinuousMap.id P.carrier) ∧
      (Ψ.comp P.inclusion).Homotopic (ContinuousMap.id P.openPart) := by
  -- the width of the collars
  obtain ⟨ε, hε, hεR, hdisj, hball⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < P.radius ∧
      (∀ i j, i ≠ j → P.holeRadius i + P.holeRadius j + 2 * ε <
        dist (P.holeCentre i) (P.holeCentre j)) ∧
      ∀ i, dist (P.holeCentre i) P.centre + P.holeRadius i + 2 * ε < P.radius := by
    have h1 : ∀ i j, i ≠ j → P.holeRadius i + P.holeRadius j <
        dist (P.holeCentre i) (P.holeCentre j) := fun i j hij =>
      (disjoint_closedBall_closedBall_iff (P.holeRadius_pos i).le (P.holeRadius_pos j).le).1
        (P.disjoint hij)
    have h2 : ∀ i, dist (P.holeCentre i) P.centre + P.holeRadius i < P.radius := fun i =>
      dist_add_lt_of_closedBall_subset_ball (P.holeRadius_pos i).le (P.subset_ball i)
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), ε < P.radius ∧
        (∀ i j, i ≠ j → P.holeRadius i + P.holeRadius j + 2 * ε <
          dist (P.holeCentre i) (P.holeCentre j)) ∧
        ∀ i, dist (P.holeCentre i) P.centre + P.holeRadius i + 2 * ε < P.radius := by
      refine (Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)).filter_mono nhdsWithin_le_nhds
      · exact eventually_lt_nhds P.radius_pos
      · refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall fun _ h => absurd hij h
        · exact ((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 _
            (by simp)).eventually_lt_const (h1 i j hij) |>.mono fun _ h _ => h
      · exact Filter.eventually_all.2 fun i => ((continuous_const.add
          (continuous_const.mul continuous_id)).tendsto' 0 _ (by simp)).eventually_lt_const (h2 i)
    obtain ⟨ε, h, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h⟩
  let C := P.centre
  let R := P.radius
  let k : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x =>
    collarWeight ε (dist x (P.holeCentre i) - P.holeRadius i) (dist x (P.holeCentre i))
      (P.holeRadius i)
  let k₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    collarWeight ε (R - dist x C) (dist x C) (R - ε)
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun u x =>
    x + u • ((∑ i, k i x • (x - P.holeCentre i)) - k₀ x • (x - C))
  have hFc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => F p.1 p.2 := by
    have hd : ∀ c : EuclideanSpace ℝ (Fin 2), Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
        dist p.2 c := fun c => continuous_snd.dist continuous_const
    have hw : ∀ (m : ℝ), 0 < m → ∀ f g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ, Continuous f →
        Continuous g → Continuous fun p => collarWeight ε (f p) (g p) m := fun m hm f g hf hg =>
      (continuous_const.mul (continuous_const.max (continuous_const.sub (hf.div_const ε)))).div
        (hg.max continuous_const) fun p => (hm.trans_le (le_max_right _ _)).ne'
    refine continuous_snd.add (continuous_fst.smul ((continuous_finsetSum _ fun i _ => ?_).sub ?_))
    · exact (hw _ (P.holeRadius_pos i) _ _ ((hd _).sub continuous_const) (hd _)).smul
        (continuous_snd.sub continuous_const)
    · exact (hw _ (sub_pos.2 hεR) _ _ (continuous_const.sub (hd _)) (hd _)).smul
        (continuous_snd.sub continuous_const)
  -- the moved point
  have key : ∀ x ∈ P.carrier, ∀ u ∈ Icc (0 : ℝ) 1,
      dist (F u x) C ≤ R ∧ (∀ i, P.holeRadius i ≤ dist (F u x) (P.holeCentre i)) ∧
        (0 < u → dist (F u x) C < R ∧ ∀ i, P.holeRadius i < dist (F u x) (P.holeCentre i)) := by
    intro x hx u hu
    have hxC : dist x C ≤ R := mem_closedBall.1 hx.1
    have hxr : ∀ i, P.holeRadius i ≤ dist x (P.holeCentre i) := fun i =>
      not_lt.1 fun h => hx.2 (mem_iUnion.2 ⟨i, mem_ball.2 h⟩)
    have hscale : ∀ (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ), 0 ≤ 1 + a →
        dist (x + a • (x - c)) c = (1 + a) * dist x c := fun c a ha => by
      rw [dist_eq_norm, dist_eq_norm, show x + a • (x - c) - c = (1 + a) • (x - c) by
        rw [add_smul, one_smul]; abel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    by_cases hin : ∃ i, dist x (P.holeCentre i) < P.holeRadius i + ε
    · -- in the collar of a hole
      obtain ⟨i, hi⟩ := hin
      have hother : ∀ j, j ≠ i → P.holeRadius j + ε < dist x (P.holeCentre j) := fun j hj => by
        have := dist_triangle_left (P.holeCentre i) (P.holeCentre j) x
        linarith [hdisj i j hj.symm]
      have hout : dist x C + ε < R := by
        have := dist_triangle x (P.holeCentre i) C
        linarith [hball i]
      have hF : F u x = x + (u * k i x) • (x - P.holeCentre i) := by
        have h0 : k₀ x = 0 := collarWeight_eq_zero hε (by linarith)
        simp only [F, h0, zero_smul, sub_zero]
        rw [Finset.sum_eq_single i (fun j _ hj => by
          rw [show k j x = 0 from collarWeight_eq_zero hε (by linarith [hother j hj]), zero_smul])
          (fun h => absurd (Finset.mem_univ i) h), smul_smul]
      set d := dist x (P.holeCentre i)
      have hd0 : 0 < d := (P.holeRadius_pos i).trans_le (hxr i)
      have hk : k i x * d = ε / 2 * (1 - (d - P.holeRadius i) / ε) :=
        collarWeight_mul hε (by linarith) (hxr i) hd0
      have hk' : k i x * d = (ε - (d - P.holeRadius i)) / 2 := by rw [hk]; field_simp
      have hk0 : 0 ≤ k i x := collarWeight_nonneg hε (P.holeRadius_pos i)
      have hnew : dist (F u x) (P.holeCentre i) = d + u * (k i x * d) := by
        rw [hF, hscale _ _ (by nlinarith [hu.1, mul_nonneg hu.1 hk0])]
        ring
      have hle : dist (F u x) (P.holeCentre i) < P.holeRadius i + ε := by
        rw [hnew, hk']; nlinarith [hu.2, hu.1]
      have hothers : ∀ j, j ≠ i → P.holeRadius j < dist (F u x) (P.holeCentre j) := fun j hj => by
        have := dist_triangle_left (P.holeCentre i) (P.holeCentre j) (F u x)
        linarith [hdisj i j hj.symm]
      have hFC : dist (F u x) C < R := by
        have := dist_triangle (F u x) (P.holeCentre i) C
        linarith [hball i]
      refine ⟨hFC.le, fun j => ?_, fun hu0 => ⟨hFC, fun j => ?_⟩⟩
      · rcases eq_or_ne j i with rfl | hj
        · rw [hnew, hk']; nlinarith [hu.1, hxr j]
        · exact (hothers j hj).le
      · rcases eq_or_ne j i with rfl | hj
        · rw [hnew, hk']; nlinarith [hxr j]
        · exact hothers j hj
    · push Not at hin
      have hsum : (∑ i, k i x • (x - P.holeCentre i)) = 0 := Finset.sum_eq_zero fun i _ => by
        rw [show k i x = 0 from collarWeight_eq_zero hε (by linarith [hin i]), zero_smul]
      have hF : F u x = x + (-(u * k₀ x)) • (x - C) := by
        simp only [F, hsum, zero_sub, smul_neg, smul_smul, neg_smul]
      by_cases hC : R - ε < dist x C
      · -- in the collar of the outer circle
        have hd0 : 0 < dist x C := (sub_pos.2 hεR).trans hC
        have hk' : k₀ x * dist x C = (ε - (R - dist x C)) / 2 := by
          rw [collarWeight_mul hε (by linarith) hC.le hd0]; field_simp
        have hk0 : 0 ≤ k₀ x := collarWeight_nonneg hε (sub_pos.2 hεR)
        have hnew : dist (F u x) C = dist x C - u * (k₀ x * dist x C) := by
          rw [hF, hscale _ _ (by nlinarith [hu.1, hu.2, hk0, mul_nonneg hu.1 hk0])]
          ring
        have hge : R - ε < dist (F u x) C := by rw [hnew, hk']; nlinarith [hu.1, hu.2]
        have hholes : ∀ i, P.holeRadius i < dist (F u x) (P.holeCentre i) := fun i => by
          have := dist_triangle (F u x) (P.holeCentre i) C
          linarith [hball i]
        refine ⟨?_, fun i => (hholes i).le, fun hu0 => ⟨?_, hholes⟩⟩
        · rw [hnew, hk']; nlinarith [hu.1]
        · rw [hnew, hk']; nlinarith
      · have hF' : F u x = x := by
          rw [hF, show k₀ x = 0 from collarWeight_eq_zero hε (by linarith), mul_zero, neg_zero,
            zero_smul, add_zero]
        rw [hF']
        exact ⟨hxC, hxr, fun _ => ⟨by linarith, fun i => by
          linarith [hin i]⟩⟩
  have hpos : ∀ x ∈ P.carrier, ∀ u ∈ Icc (0 : ℝ) 1, 0 < u → F u x ∈ P.openPart :=
    fun x hx u hu hu0 => by
      obtain ⟨h1, h2⟩ := (key x hx u hu).2.2 hu0
      exact ⟨mem_ball.2 h1, fun hm => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact (h2 i).not_ge (mem_closedBall.1 hi)⟩
  have hF0 : ∀ x, F 0 x = x := fun x => by simp [F]
  have hopen : ∀ x : P.carrier, F 1 x ∈ P.openPart := fun x =>
    hpos x x.2 1 (right_mem_Icc.2 zero_le_one) one_pos
  have hcarrier : ∀ p : unitInterval × P.carrier, F p.1 p.2 ∈ P.carrier := fun p => by
    obtain ⟨h1, h2, -⟩ := key p.2 p.2.2 p.1 p.1.2
    exact ⟨mem_closedBall.2 h1, fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact (h2 i).not_gt (mem_ball.1 hi)⟩
  have hinner : ∀ p : unitInterval × P.openPart, F p.1 p.2 ∈ P.openPart := fun p => by
    rcases p.1.2.1.eq_or_lt with h | h
    · rw [← h, hF0]
      exact p.2.2
    · exact hpos p.2 (P.inclusion p.2).2 p.1 p.1.2 h
  exact ⟨⟨fun x => ⟨F 1 x, hopen x⟩,
      (hFc.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk hopen⟩,
    ContinuousMap.Homotopic.symm ⟨
      { toFun := fun p => ⟨F p.1 p.2, hcarrier p⟩
        continuous_toFun := (hFc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk hcarrier
        map_zero_left := fun x => Subtype.ext (hF0 x)
        map_one_left := fun _ => Subtype.ext rfl }⟩,
    ContinuousMap.Homotopic.symm ⟨
      { toFun := fun p => ⟨F p.1 p.2, hinner p⟩
        continuous_toFun := (hFc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk hinner
        map_zero_left := fun x => Subtype.ext (hF0 x)
        map_one_left := fun _ => Subtype.ext rfl }⟩⟩

/-- Every free class of the surface is the class of a loop of the interior. -/
theorem exists_interiorClass_eq (x : Goldman.FreeLoopClass P.carrier) :
    ∃ c : C(Circle, P.openPart), interiorClass c = x := by
  obtain ⟨c, rfl⟩ := Quotient.exists_rep x
  obtain ⟨Ψ, hΨ, -⟩ := exists_push_interior P
  exact ⟨Ψ.comp c, Quotient.sound (hΨ.comp (ContinuousMap.Homotopic.refl c))⟩

variable {P} in
/-- Loops of the interior that are freely homotopic in the surface are so in the interior. -/
theorem interiorClass_eq_iff {c c' : C(Circle, P.openPart)} :
    interiorClass c = interiorClass c' ↔ c.Homotopic c' := by
  refine ⟨fun h => ?_, fun h => Quotient.sound ((ContinuousMap.Homotopic.refl P.inclusion).comp h)⟩
  obtain ⟨Ψ, -, hΨ⟩ := exists_push_interior P
  have h' : (P.inclusion.comp c).Homotopic (P.inclusion.comp c') := Quotient.exact h
  exact ((hΨ.comp (.refl c)).symm.trans ((ContinuousMap.Homotopic.refl Ψ).comp h')).trans
    (hΨ.comp (.refl c'))

end GoldmanTuraev

end
