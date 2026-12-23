/-
Coordinates of the plane of the pictures at a banded point which reach the lower edge over a window.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarMatchings
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingPlane

/-!
# A box in the plane of the pictures

Flat pictures of the strands of a banded point run between two edges, and their sticks lie in the
middle.  In suitable coordinates of the half plane `y ≤ 2` a stick is a flat tangle turned upside
down, with straight tails.  Over a window these coordinates reach the lower edge of the pictures at
`y = 2` at unit speed, and elsewhere they end before it.

## Main definitions

* `FurtherTheorems.IntegralForm.boxLevel g u v`: the level of a point of these coordinates.

## Main results

* `FurtherTheorems.IntegralForm.boxPlane_mem_stickSet_iff`: the sticks.
* `FurtherTheorems.IntegralForm.isPlanarTangle_flip_ringRow`: the flat tangles.
-/

noncomputable section

open Set Function
open Canon (PlanarMatching)
open Canon.BHMVPlanar (sectorMap stripRow)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.BoxAlgebra (rowTails)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails stripTails_self)
open GilmerMasbaum FurtherNotions.PointAction
open Real (smoothTransition)
open scoped ContDiff

namespace FurtherTheorems.IntegralForm

/-- The level in the pictures of a point of the half plane: up to `y = 1` that of the function `g`,
from `y = 3 / 2` on the level of the lower edge at `y = 2` over the window from `u` to `v`, and
higher levels elsewhere. -/
def boxLevel (g : ℝ → ℝ) (u v : ℝ) (w : ℝ × ℝ) : ℝ :=
  g (-w.2) + smoothTransition (2 * (w.2 - 1)) *
    (-22 - w.2 + (smoothTransition (u - w.1) + smoothTransition (w.1 - v)) - g (-w.2))

variable {g : ℝ → ℝ} {u v : ℝ}

/-- The level is smooth. -/
theorem contDiff_boxLevel (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (boxLevel g u v) := by
  have hs : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff
  have hgn : ContDiff ℝ ∞ fun w : ℝ × ℝ => g (-w.2) := hg.comp contDiff_snd.neg
  refine hgn.add ((hs.comp ?_).mul (((contDiff_const.sub contDiff_snd).add
    ((hs.comp (contDiff_const.sub contDiff_fst)).add
      (hs.comp (contDiff_fst.sub contDiff_const)))).sub hgn))
  exact contDiff_const.mul (contDiff_snd.sub contDiff_const)

/-- The level up to `y = 1`. -/
theorem boxLevel_of_le {w : ℝ × ℝ} (h : w.2 ≤ 1) : boxLevel g u v w = g (-w.2) := by
  rw [boxLevel, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]

/-- The level near `y = 2` over the window. -/
theorem boxLevel_of_mem {w : ℝ × ℝ} (h : 3 / 2 ≤ w.2) (hw : w.1 ∈ Icc u v) :
    boxLevel g u v w = -22 - w.2 := by
  rw [boxLevel, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith [hw.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [hw.2])]
  ring

/-- The height of the last level over the lower edge. -/
theorem bump_mem (huv : u ≤ v) (x : ℝ) :
    smoothTransition (u - x) + smoothTransition (x - v) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
  rcases le_total x v with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (show x - v ≤ 0 by linarith), add_zero]
    exact Real.smoothTransition.le_one _
  · rw [Real.smoothTransition.zero_of_nonpos (show u - x ≤ 0 by linarith), zero_add]
    exact Real.smoothTransition.le_one _

/-- The level goes down along the second axis. -/
theorem deriv_boxLevel_neg (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y)
    (hgb : ∀ y, |g y| < 11) (huv : u ≤ v) (x y : ℝ) :
    deriv (fun y => boxLevel g u v (x, y)) y < 0 := by
  set B := smoothTransition (u - x) + smoothTransition (x - v)
  have hB := bump_mem huv x
  have h1 : HasDerivAt (fun y => g (-y)) (-deriv g (-y)) y := by
    simpa [comp_def] using
      ((hg.differentiable (by simp) (-y)).hasDerivAt).comp y (hasDerivAt_neg y)
  obtain ⟨d, hd, hd0⟩ : ∃ d, HasDerivAt smoothTransition d (2 * (y - 1)) ∧ 0 ≤ d := by
    have hdd := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) (2 * (y - 1))
    exact ⟨_, hdd.hasDerivAt, Real.smoothTransition.monotone.deriv_nonneg⟩
  have hdy : y ≤ 1 → d = 0 := fun hy => by
    refine IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun z => ?_) hd
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    exact Real.smoothTransition.nonneg z
  have h2 : HasDerivAt (fun y => smoothTransition (2 * (y - 1))) (d * 2) y := by
    simpa [comp_def] using hd.comp y (((hasDerivAt_id y).sub_const 1).const_mul 2)
  have h3 : HasDerivAt (fun y => -22 - y + B - g (-y)) (-1 - -deriv g (-y)) y :=
    (((hasDerivAt_id y).const_sub (-22)).add_const B).sub h1
  have h4 := h1.add (h2.mul h3)
  refine lt_of_eq_of_lt h4.deriv ?_
  set s := smoothTransition (2 * (y - 1))
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  have hgy := hg' (-y)
  have h5 : d * 2 * (-22 - y + B - g (-y)) ≤ 0 := by
    rcases le_or_gt y 1 with h | h
    · rw [hdy h]; simp
    · refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
      linarith [(abs_lt.1 (hgb (-y))).1, hB.2]
  rcases hs1.lt_or_eq with h | h
  · nlinarith [mul_pos (sub_pos.2 h) hgy]
  · rw [h]; linarith

/-- The levels of the half plane. -/
theorem boxLevel_mem (hgb : ∀ y, |g y| < 11) (huv : u ≤ v) {w : ℝ × ℝ} (hw : w.2 ≤ 2) :
    boxLevel g u v w ∈ Ico (-24 : ℝ) 11 ∧
      (w.2 < 2 ∨ w.1 ∉ Icc u v → -24 < boxLevel g u v w) := by
  have hB := bump_mem huv w.1
  have hB' : w.1 ∉ Icc u v → 0 < smoothTransition (u - w.1) + smoothTransition (w.1 - v) := by
    intro h
    rcases lt_or_ge w.1 u with h' | h'
    · exact add_pos_of_pos_of_nonneg (Real.smoothTransition.pos_of_pos (by linarith))
        (Real.smoothTransition.nonneg _)
    · have h2 : v < w.1 := not_le.1 fun h2 => h ⟨h', h2⟩
      exact add_pos_of_nonneg_of_pos (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.pos_of_pos (by linarith))
  have hs0 := Real.smoothTransition.nonneg (2 * (w.2 - 1))
  have hs1 := Real.smoothTransition.le_one (2 * (w.2 - 1))
  obtain ⟨h1, h2⟩ := abs_lt.1 (hgb (-w.2))
  have hy := fun h : w.2 ≤ 1 => boxLevel_of_le (g := g) (u := u) (v := v) h
  rw [boxLevel] at hy ⊢
  set B := smoothTransition (u - w.1) + smoothTransition (w.1 - v)
  set s := smoothTransition (2 * (w.2 - 1))
  set A := g (-w.2)
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · nlinarith [mul_nonneg hs0 (show 0 ≤ -22 - w.2 + B + 24 by linarith [hB.1]),
      mul_nonneg (sub_nonneg.2 hs1) (show 0 ≤ A + 24 by linarith)]
  · rcases le_or_gt w.2 1 with h | h
    · rw [hy h]
      exact h2
    · nlinarith [mul_nonneg hs0 (show 0 ≤ A - (-22 - w.2 + B) by linarith [hB.2])]
  · have hpos : 0 < -22 - w.2 + B + 24 := by
      rcases h with h | h
      · linarith [hB.1]
      · linarith [hB' h]
    rcases hs0.lt_or_eq with h0 | h0
    · nlinarith [mul_pos h0 hpos, mul_nonneg (sub_nonneg.2 hs1) (show 0 ≤ A + 24 by linarith)]
    · rw [← h0]
      linarith

/-- In these coordinates a stick is a flat tangle turned upside down with straight tails. -/
theorem boxPlane_mem_stickSet_iff (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y)
    (hgl : ∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y) (hgb : ∀ y, |g y| < 11) (huv : u ≤ v) {c : ℕ}
    {W : Set (ℝ × ℝ)} (hW : ∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) {w : ℝ × ℝ}
    (hw : w.2 ≤ 2) :
    (3 + 24 * w.1, boxLevel g u v w) ∈ stickSet c W ↔
      w ∈ (fun z : ℝ × ℝ => (z.1 / 12, -z.2)) '' W ∪ stripTails (ringRow c) (ringRow c) := by
  have hgm := strictMono_of_deriv_pos hg'
  rcases le_or_gt w.2 1 with h | h
  · rw [boxLevel_of_le h]
    have key := Set.ext_iff.1 (preimage_stickSet (c := c) hgm hgl hgb hW) (w.1, -w.2)
    refine Iff.trans key ?_
    rw [stripTails_self]
    refine or_congr ?_ ?_
    · simp only [mem_image, Prod.ext_iff]
      exact exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => by
        constructor <;> intro h <;> linarith
    · simp [rowTails]
  · have hlow : boxLevel g u v w < -2 := by
      have hanti : StrictAnti fun y => boxLevel g u v (w.1, y) := strictAnti_of_deriv_neg fun y =>
        deriv_boxLevel_neg hg hg' hgb huv w.1 y
      refine (hanti h).trans_eq ((boxLevel_of_le le_rfl).trans ?_)
      rw [hgl _ (by norm_num)]
      norm_num
    have hmem := (boxLevel_mem hgb huv hw).1.1
    constructor
    · rintro ((⟨z, hz, e⟩ | ⟨-, r, hr⟩) | ⟨⟨h9, -⟩, -⟩)
      · have e2 : 7 / 2 + 11 / 2 * z.2 = boxLevel g u v w := congrArg Prod.snd e
        linarith [(hW z hz).2.1]
      · exact .inr (.inr ⟨h.le, r, eq_ringRow_iff.1 hr⟩)
      · have h9' : 9 ≤ boxLevel g u v w := h9
        linarith
    · rintro (⟨z, hz, rfl⟩ | ⟨h', -⟩ | ⟨-, r, hr⟩)
      · have h' : 1 < -z.2 := h
        linarith [(hW z hz).2.1]
      · linarith
      · exact .inl (.inr ⟨⟨hmem, hlow.le⟩, r, eq_ringRow_iff.2 hr⟩)

/-- Beyond these coordinates all sticks agree. -/
theorem mem_stickSet_of_notMem (hgl : ∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y)
    {c : ℕ} {W W' : Set (ℝ × ℝ)} (hW : ∀ w ∈ W, w.2 ∈ Icc (-1 : ℝ) 1) {z : ℝ × ℝ}
    (hz : z ∈ stickSet c W) (h : ∀ w : ℝ × ℝ, w.2 < 2 → (3 + 24 * w.1, boxLevel g u v w) ≠ z) :
    z ∈ stickSet c W' := by
  rcases hz with (⟨w, hw, rfl⟩ | hz) | hz
  · obtain ⟨h1, h2⟩ := hW w hw
    refine absurd ?_ (h (w.1 / 12, -w.2) (show -w.2 < 2 by linarith))
    rw [boxLevel_of_le (show -w.2 ≤ 1 by linarith), neg_neg, hgl _ (abs_le.2 ⟨h1, h2⟩)]
    exact Prod.ext (by simp only [sectorMap]; ring) rfl
  · exact .inl (.inr hz)
  · exact .inr hz

/-- A flat tangle turned upside down has the pairing turned upside down. -/
theorem isPlanarTangle_turned {m n k : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {T : Set (ℝ × ℝ)}
    {D : PlanarMatching n m} (h : IsPlanarTangle x y (-1) 1 T D.reflect k) :
    IsPlanarTangle y x (-1) 1 (Prod.map id Neg.neg '' T) D k := by
  obtain ⟨K, O, rfl, hK, hO, hKK, hKO, hOO⟩ := h
  set F : ℝ × ℝ → ℝ × ℝ := Prod.map id Neg.neg
  have hF : Continuous F := continuous_id.prodMap continuous_neg
  have hFi : Injective F := injective_id.prodMap neg_injective
  have hend : ∀ z, Canon.Skein.stripEnd y x (-1) 1 z = F (Canon.Skein.stripEnd x y (-1) 1 z.swap) :=
    fun z => by rcases z with i | i <;> simp [F, Canon.Skein.stripEnd]
  have hD : ∀ z, (D.partner z).swap = D.reflect.partner z.swap := fun z =>
    congrArg (fun w => (D.partner w).swap) (Sum.swap_swap z).symm
  refine ⟨fun z => F '' K z.swap, fun i => F '' O i, ?_, fun z => ?_, fun i => ?_,
    fun z w h1 h2 => ?_, fun z i => ?_, fun i j hij => ?_⟩
  · rw [image_union, image_iUnion, image_iUnion]
    exact congrArg (· ∪ _) ((Equiv.sumComm _ _).surjective.iUnion_comp fun z => F '' K z).symm
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hK z.swap
    refine ⟨h1.image hF, h2.image _ hF.continuousOn, ?_, ?_, ?_⟩
    · rw [hend]
      exact mem_image_of_mem F h3
    · exact congrArg (F '' ·) ((congrArg K (hD z)).trans h4)
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨⟨h6, h7⟩, h8⟩ := h5 p hp
      refine ⟨⟨neg_le_neg h7, (neg_le_neg h6).trans_eq (neg_neg _)⟩, fun h => ?_⟩
      rw [hend, hend, hFi.eq_iff, hFi.eq_iff, hD]
      exact h8 (h.symm.imp (fun h => neg_eq_iff_eq_neg.1 h) fun h => neg_inj.1 h)
  · obtain ⟨h1, h2, h3⟩ := hO i
    refine ⟨h1.image hF, h2.image _ hF.continuousOn, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨neg_lt_neg (h3 p hp).2, (neg_lt_neg (h3 p hp).1).trans_eq (neg_neg _)⟩
  · refine (disjoint_image_iff hFi).2 (hKK _ _ ?_ ?_)
    · exact fun h => h1 (Sum.swap_leftInverse.injective h)
    · exact fun h => h2 (Sum.swap_leftInverse.injective (h.trans (hD z).symm))
  · exact (disjoint_image_iff hFi).2 (hKO _ _)
  · exact (disjoint_image_iff hFi).2 (hOO hij)

/-- The flat tangle of a stick turned upside down. -/
theorem isPlanarTangle_flip_ringRow {c : ℕ} {W : Set (ℝ × ℝ)} {D : PlanarMatching c c}
    (h : IsPlanarTangle (stripRow (WRT.cableRow (3 / 2) c)) (stripRow (WRT.cableRow (3 / 2) c))
      (-1) 1 W D.reflect 0) :
    IsPlanarTangle (ringRow c) (ringRow c) (-1) 1 ((fun z : ℝ × ℝ => (z.1 / 12, -z.2)) '' W)
      D 0 := by
  have h' := isPlanarTangle_turned (isPlanarTangle_ringRow h)
  rwa [image_image] at h'

end FurtherTheorems.IntegralForm

end
