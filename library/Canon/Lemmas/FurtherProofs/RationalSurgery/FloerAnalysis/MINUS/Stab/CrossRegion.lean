/-
The cross of the torus, its complement cells and the puncture.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.CrossValues
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# The cross and the cells

A number of the plane gives a point of the torus near the cross exactly when one of its parts is
near a multiple of `2π`.  The complement of the cross and of a square about the puncture consists
of the cells, square frames that are connected and of an area bounded below.  A continuous family
of numbers that avoids all cells and starts near the cross stays near the cross.

## Main definitions

* `FloerAnalysis.Stab.frameCell m n`: the cells.

## Main results

* `FloerAnalysis.Stab.proj_mem_crossNbhd_iff`, `FloerAnalysis.Stab.isOpen_crossNbhd`: the
  neighbourhoods of the cross.
* `FloerAnalysis.Stab.proj_notMem_punctureDisc`: the cells miss the disc about the puncture.
* `FloerAnalysis.Stab.proj_mem_crossNbhd_of_isPreconnected`: families that avoid the cells.
-/

open Set Metric Topology Filter HeegaardFloer Real MeasureTheory
open scoped ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab

/-- Membership in a neighbourhood of the cross, for a lift. -/
theorem proj_mem_crossNbhd_iff {η : ℝ} {w : ℂ} :
    AngleTorus.proj w ∈ crossNbhd η ↔
      (∃ m : ℤ, |w.re - 2 * π * m| < η) ∨ ∃ n : ℤ, |w.im - 2 * π * n| < η := by
  have key : ∀ {z w : ℂ}, AngleTorus.proj z = AngleTorus.proj w →
      (∃ m : ℤ, z.re = w.re - 2 * π * m) ∧ ∃ n : ℤ, z.im = w.im - 2 * π * n := by
    intro z w h
    have h1 : Circle.exp z.re = Circle.exp w.re := congrArg Prod.fst h
    have h2 : Circle.exp z.im = Circle.exp w.im := congrArg Prod.snd h
    rw [Circle.exp_eq_exp] at h1 h2
    obtain ⟨m, hm⟩ := h1
    obtain ⟨n, hn⟩ := h2
    exact ⟨⟨-m, by rw [hm]; push_cast; ring⟩, ⟨-n, by rw [hn]; push_cast; ring⟩⟩
  constructor
  · rintro ⟨z, hz, he⟩
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := key he
    exact hz.imp (fun h => ⟨m, hm ▸ h⟩) fun h => ⟨n, hn ▸ h⟩
  · have hp : ∀ m n : ℤ, AngleTorus.proj (⟨w.re - 2 * π * m, w.im - 2 * π * n⟩ : ℂ) =
        AngleTorus.proj w := fun m n => by
      have hexp : ∀ (x : ℝ) (j : ℤ), Circle.exp (x - 2 * π * j) = Circle.exp x := fun x j =>
        Circle.exp_eq_exp.2 ⟨-j, by push_cast; ring⟩
      show AngleTorus.mk _ _ = AngleTorus.mk _ _
      rw [hexp, hexp]
    rintro (⟨m, hm⟩ | ⟨n, hn⟩)
    · exact ⟨_, Or.inl hm, hp m 0⟩
    · exact ⟨_, Or.inr hn, hp 0 n⟩

/-- The neighbourhoods of the cross are open. -/
theorem isOpen_crossNbhd (η : ℝ) : IsOpen (crossNbhd η) := by
  have heq : crossNbhd η = (fun p : AngleTorus => p.1) ⁻¹' (Circle.exp '' Ioo (-η) η) ∪
      (fun p : AngleTorus => p.2) ⁻¹' (Circle.exp '' Ioo (-η) η) := by
    ext p
    constructor
    · rintro ⟨z, hz | hz, rfl⟩
      · exact Or.inl ⟨z.re, abs_lt.1 hz, rfl⟩
      · exact Or.inr ⟨z.im, abs_lt.1 hz, rfl⟩
    · rintro (⟨a, ha, he⟩ | ⟨a, ha, he⟩)
      · obtain ⟨b, hb⟩ : ∃ b : ℝ, Circle.exp b = p.2 := ⟨_, Circle.exp_arg p.2⟩
        exact ⟨⟨a, b⟩, Or.inl (abs_lt.2 ha), Prod.ext he hb⟩
      · obtain ⟨b, hb⟩ : ∃ b : ℝ, Circle.exp b = p.1 := ⟨_, Circle.exp_arg p.1⟩
        exact ⟨⟨b, a⟩, Or.inr (abs_lt.2 ha), Prod.ext hb he⟩
  rw [heq]
  exact ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).preimage
      AngleTorus.continuous_fst).union
    ((isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).preimage AngleTorus.continuous_snd)

/-- A cell: the square `2πm + 3/4 < re < 2π(m+1) - 3/4`, the same for `im` and `n`, without the
closed square of half side `3/4` about its centre. -/
def frameCell (m n : ℤ) : Set ℂ :=
  Pinch.cell (3 / 4) m n ∩
    {w | 3 / 4 < |w.re - (2 * π * m + π)| ∨ 3 / 4 < |w.im - (2 * π * n + π)|}

/-- The cells are open. -/
theorem isOpen_frameCell (m n : ℤ) : IsOpen (frameCell m n) :=
  (isOpen_Ioo.reProdIm isOpen_Ioo).inter
    ((isOpen_lt (f := fun _ : ℂ => (3 / 4 : ℝ)) (g := fun w => |w.re - (2 * π * m + π)|)
      continuous_const (by fun_prop)).union
    (isOpen_lt (f := fun _ : ℂ => (3 / 4 : ℝ)) (g := fun w => |w.im - (2 * π * n + π)|)
      continuous_const (by fun_prop)))

/-- The cells are connected. -/
theorem isPreconnected_frameCell (m n : ℤ) : IsPreconnected (frameCell m n) := by
  have hπ := Real.pi_gt_three
  set a := 2 * π * m + 3 / 4 with ha
  set b := 2 * π * (m + 1) - 3 / 4 with hb
  set c := 2 * π * n + 3 / 4 with hc
  set d := 2 * π * (n + 1) - 3 / 4 with hd
  set p := 2 * π * m + π with hp
  set q := 2 * π * n + π with hq
  have hconv : ∀ I J : Set ℝ, Convex ℝ I → Convex ℝ J → IsPreconnected (I ×ℂ J) := fun I J hI hJ =>
    ((hI.linear_preimage Complex.reLm).inter (hJ.linear_preimage Complex.imLm)).isPreconnected
  have heq : frameCell m n = ((Ioo a (p - 3 / 4) ×ℂ Ioo c d ∪ Ioo a b ×ℂ Ioo c (q - 3 / 4)) ∪
      Ioo (p + 3 / 4) b ×ℂ Ioo c d) ∪ Ioo a b ×ℂ Ioo (q + 3 / 4) d := by
    ext w
    simp only [frameCell, Pinch.cell, mem_inter_iff, Complex.mem_reProdIm, mem_Ioo, mem_union,
      mem_ofPred_eq, lt_abs]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, (h | h) | (h | h)⟩
      · exact Or.inl (Or.inr ⟨⟨by linarith, h2⟩, h3, h4⟩)
      · exact Or.inl (Or.inl (Or.inl ⟨⟨h1, by linarith⟩, h3, h4⟩))
      · exact Or.inr ⟨⟨h1, h2⟩, by linarith, h4⟩
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h1, h2⟩, h3, by linarith⟩))
    · rintro (((⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩) | ⟨⟨h1, h2⟩, h3, h4⟩) |
        ⟨⟨h1, h2⟩, h3, h4⟩)
      · exact ⟨⟨⟨h1, by linarith⟩, h3, h4⟩, Or.inl (Or.inr (by linarith))⟩
      · exact ⟨⟨⟨h1, h2⟩, h3, by linarith⟩, Or.inr (Or.inr (by linarith))⟩
      · exact ⟨⟨⟨by linarith, h2⟩, h3, h4⟩, Or.inl (Or.inl (by linarith))⟩
      · exact ⟨⟨⟨h1, h2⟩, by linarith, h4⟩, Or.inr (Or.inl (by linarith))⟩
  rw [heq]
  refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_
    (IsPreconnected.union' ?_ (hconv _ _ (convex_Ioo _ _) (convex_Ioo _ _))
      (hconv _ _ (convex_Ioo _ _) (convex_Ioo _ _)))
    (hconv _ _ (convex_Ioo _ _) (convex_Ioo _ _))) (hconv _ _ (convex_Ioo _ _) (convex_Ioo _ _))
  · refine ⟨⟨(a + (p - 3 / 4)) / 2, ((q + 3 / 4) + d) / 2⟩, Or.inl (Or.inl ?_), ?_⟩ <;>
      simp only [Complex.mem_reProdIm, mem_Ioo] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine ⟨⟨((p + 3 / 4) + b) / 2, (c + (q - 3 / 4)) / 2⟩, Or.inr ?_, ?_⟩ <;>
      simp only [Complex.mem_reProdIm, mem_Ioo] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · refine ⟨⟨(a + (p - 3 / 4)) / 2, (c + (q - 3 / 4)) / 2⟩, ?_, ?_⟩ <;>
      simp only [Complex.mem_reProdIm, mem_Ioo] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A disc of radius one half lies in each cell, so the cells have area at least `π / 4`. -/
theorem le_volume_frameCell (m n : ℤ) : ENNReal.ofReal (π / 4) ≤ volume (frameCell m n) := by
  have hπ := Real.pi_gt_three
  set z : ℂ := ⟨2 * π * m + π + 3 / 2, 2 * π * n + π⟩ with hz
  have hsub : ball z (1 / 2) ⊆ frameCell m n := fun w hw => by
    rw [mem_ball_iff_norm] at hw
    have hre := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)
    have him := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hw)
    simp only [Complex.sub_re, Complex.sub_im, hz] at hre him
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, Or.inl (lt_abs.2 (Or.inl ?_))⟩ <;> nlinarith
  refine le_trans (le_of_eq ?_) (measure_mono hsub)
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [NNReal.coe_real_pi]
  ring

/-- A number near the cross is in no cell. -/
theorem notMem_frameCell {w : ℂ} (h : AngleTorus.proj w ∈ crossNbhd (3 / 4)) (m n : ℤ) :
    w ∉ frameCell m n := fun hw => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw.1
  have hπ := Real.pi_gt_three
  rcases proj_mem_crossNbhd_iff.1 h with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rw [abs_lt] at hj
  · rcases le_or_gt j m with hle | hlt
    · have : (j : ℝ) ≤ m := by exact_mod_cast hle
      nlinarith
    · have : (m : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      nlinarith
  · rcases le_or_gt j n with hle | hlt
    · have : (j : ℝ) ≤ n := by exact_mod_cast hle
      nlinarith
    · have : (n : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      nlinarith

/-- The cells miss the disc about the puncture. -/
theorem proj_notMem_punctureDisc {w : ℂ} {m n : ℤ} (hw : w ∈ frameCell m n) :
    AngleTorus.proj w ∉ (torusCoordinates.coord 0).symm '' closedBall 0 3 := by
  rintro ⟨u, hu, he⟩
  rw [mem_closedBall_zero_iff] at hu
  have hπ := Real.pi_gt_three
  have harg : (((Circle.exp π : Circle) : ℂ)).arg = π :=
    Circle.arg_exp (by linarith) le_rfl
  have hval : (torusCoordinates.coord 0).symm u = AngleTorus.proj (u / 4 +
    (π + π * Complex.I)) := by
    show (AngleTorus.chart torusCenter).symm _ = _
    rw [AngleTorus.chart_symm_eq_proj]
    show AngleTorus.proj (((4 : ℂ))⁻¹ * u + 0 +
      ((((Circle.exp π : Circle) : ℂ).arg : ℂ) +
        ((((Circle.exp π : Circle) : ℂ).arg : ℂ)) * Complex.I)) = _
    rw [harg, add_zero, ← div_eq_inv_mul]
  rw [hval] at he
  have h1 : Circle.exp (u / 4 + (π + π * Complex.I)).re = Circle.exp w.re := congrArg Prod.fst he
  have h2 : Circle.exp (u / 4 + (π + π * Complex.I)).im = Circle.exp w.im := congrArg Prod.snd he
  obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 h1
  obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h2
  have hre : |u.re / 4| ≤ 3 / 4 := by
    rw [abs_div]; have := Complex.abs_re_le_norm u; norm_num; linarith
  have him : |u.im / 4| ≤ 3 / 4 := by
    rw [abs_div]; have := Complex.abs_im_le_norm u; norm_num; linarith
  have hi' : u.re / 4 + π = w.re + i * (2 * π) := by simpa [Complex.div_re] using hi
  have hj' : u.im / 4 + π = w.im + j * (2 * π) := by simpa [Complex.div_im] using hj
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, hfr⟩ := hw
  rw [abs_le] at hre him
  have key : ∀ (x v : ℝ) (k i : ℤ), v + π = x + i * (2 * π) → -(3 / 4) ≤ v → v ≤ 3 / 4 →
      2 * π * k + 3 / 4 < x → x < 2 * π * (k + 1) - 3 / 4 → |x - (2 * π * k + π)| ≤ 3 / 4 := by
    intro x v k i hx hv1 hv2 hk1 hk2
    have hik : i + k = 0 := by
      have l1 : (-1 : ℝ) < ((i + k : ℤ) : ℝ) := by push_cast; nlinarith
      have l2 : ((i + k : ℤ) : ℝ) < 1 := by push_cast; nlinarith
      have m1 : (-1 : ℤ) < i + k := by exact_mod_cast l1
      have m2 : i + k < 1 := by exact_mod_cast l2
      omega
    have : (i : ℝ) = -k := by exact_mod_cast (by omega : i = -k)
    rw [abs_le]
    constructor <;> nlinarith
  rcases hfr with h | h
  · exact h.not_ge (key w.re _ m i hi' hre.1 hre.2 a1 a2)
  · exact h.not_ge (key w.im _ n j hj' him.1 him.2 b1 b2)

/-- A number with both parts within `3/4` of odd multiples of `π`, or one part within `3/4` of
an even one: what is left outside the cells. -/
theorem crossNbhd_or_center {w : ℂ} (hw : ∀ m n : ℤ, w ∉ frameCell m n)
    (h : AngleTorus.proj w ∉ crossNbhd 1) :
    (Real.cos w.re ≤ -(7 / 10)) ∧ (Real.cos w.im ≤ -(7 / 10)) := by
  have hπ := Real.pi_gt_three
  simp only [proj_mem_crossNbhd_iff, not_or, not_exists, not_lt] at h
  set m := ⌊w.re / (2 * π)⌋ with hm
  set n := ⌊w.im / (2 * π)⌋ with hn
  have hfl : ∀ x : ℝ, 2 * π * ⌊x / (2 * π)⌋ ≤ x ∧ x < 2 * π * (⌊x / (2 * π)⌋ + 1) := fun x => by
    constructor
    · have := Int.floor_le (x / (2 * π))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    · have := Int.lt_floor_add_one (x / (2 * π))
      rw [div_lt_iff₀ (by positivity)] at this
      linarith
  have hr := hfl w.re
  have hi := hfl w.im
  have r1 := h.1 m
  have r2 := h.1 (m + 1)
  have i1 := h.2 n
  have i2 := h.2 (n + 1)
  rw [abs_of_nonneg (by linarith)] at r1 i1
  push_cast at r2 i2
  rw [abs_of_nonpos (by linarith)] at r2 i2
  have hin : w ∈ Pinch.cell (3 / 4) m n := ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hsq : |w.re - (2 * π * m + π)| ≤ 3 / 4 ∧ |w.im - (2 * π * n + π)| ≤ 3 / 4 := by
    by_contra hh
    rw [not_and_or, not_le, not_le] at hh
    exact hw m n ⟨hin, hh⟩
  have hcos : ∀ (x : ℝ) (j : ℤ), |x - (2 * π * j + π)| ≤ 3 / 4 → Real.cos x ≤ -(7 / 10) := by
    intro x j hx
    have hx' : Real.cos x = -Real.cos (x - (2 * π * j + π)) := by
      have : x = (x - (2 * π * j + π)) + π + j * (2 * π) := by ring
      conv_lhs => rw [this]
      rw [Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := x - (2 * π * j + π))
    have h2 : (x - (2 * π * j + π)) ^ 2 ≤ (3 / 4) ^ 2 := by
      rw [← sq_abs]; gcongr
    nlinarith
  exact ⟨hcos _ m hsq.1, hcos _ n hsq.2⟩

/-- **Families that avoid the cells.**  If a continuous family over a connected set avoids all
cells and one of its values is near the cross, all are. -/
theorem proj_mem_crossNbhd_of_isPreconnected {T : Type*} [TopologicalSpace T] {L : Set T}
    (hL : IsPreconnected L) {F : T → ℂ} (hF : ContinuousOn F L)
    (havoid : ∀ z ∈ L, ∀ m n : ℤ, F z ∉ frameCell m n) {z₀ : T} (hz₀ : z₀ ∈ L)
    (h₀ : AngleTorus.proj (F z₀) ∈ crossNbhd (3 / 4)) {z : T} (hz : z ∈ L) :
    AngleTorus.proj (F z) ∈ crossNbhd 1 := by
  by_contra hbad
  have hhi : 2 < Pinch.crossFunction (F z) := by
    obtain ⟨h1, h2⟩ := crossNbhd_or_center (havoid z hz) hbad
    rw [Pinch.crossFunction]
    nlinarith
  have hlo : ∀ w : ℂ, AngleTorus.proj w ∈ crossNbhd 1 → Pinch.crossFunction w < 2 := by
    intro w hw
    have h : ∀ (x : ℝ) (j : ℤ), |x - 2 * π * j| < 1 → 1 - Real.cos x < 1 / 2 := by
      intro x j hx
      have hx' : Real.cos x = Real.cos (x - 2 * π * j) := by
        rw [← Real.cos_sub_int_mul_two_pi x j]
        ring_nf
      have h1 := Real.one_sub_sq_div_two_le_cos (x := x - 2 * π * j)
      have h2 : (x - 2 * π * j) ^ 2 < 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (x - 2 * π * j)]
      linarith
    rw [Pinch.crossFunction]
    have b1 := Real.neg_one_le_cos w.re
    have b2 := Real.neg_one_le_cos w.im
    have c1 := Real.cos_le_one w.re
    have c2 := Real.cos_le_one w.im
    rcases proj_mem_crossNbhd_iff.1 hw with ⟨j, hj⟩ | ⟨j, hj⟩ <;> nlinarith [h _ j hj]
  have hc : ContinuousOn (fun z => Pinch.crossFunction (F z)) L :=
    (show Continuous Pinch.crossFunction by unfold Pinch.crossFunction; fun_prop).comp_continuousOn
      hF
  obtain ⟨y, hy, hy'⟩ := hL.intermediate_value hz₀ hz hc
    ⟨(hlo _ (crossNbhd_mono (by norm_num) h₀)).le, hhi.le⟩
  by_cases hyN : AngleTorus.proj (F y) ∈ crossNbhd 1
  · exact (hlo _ hyN).ne hy'
  · obtain ⟨h1, h2⟩ := crossNbhd_or_center (havoid y hy) hyN
    have : 2 < Pinch.crossFunction (F y) := by rw [Pinch.crossFunction]; nlinarith
    exact this.ne' hy'

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
