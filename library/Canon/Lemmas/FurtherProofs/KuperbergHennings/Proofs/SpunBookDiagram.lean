/-
The framed Heegaard diagram of the spun disc with holes.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookBaseChart
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookFan
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookRotation
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.GluedBook
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunBook
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunDiagram
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.SpunReflection

/-!
# The framed Heegaard diagram of the spun disc with holes

The closed 3-manifold spun from the disc with `n` holes is the open book with trivial monodromy.  It
has a framed Heegaard diagram in which the monodromy can be changed.

## Main results

* `FurtherProofs.KuperbergHennings.nonempty_trivialBookDiagram`: the diagram.
-/

open Set Filter Topology Kuperberg Manifold.SpunDomain
open scoped Manifold ContDiff Real
open FarFloer.Contact (spaceCoord)
open DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-- The slab over the moved part is to the right of the round part. -/
theorem lt_of_mem_image_slabBox {y : (isDefining_discFun n).Carrier}
    (hy : y ∈ spunSlab n '' slabBox (movedPart n) (1 / 2)) :
    13 / 20 < ((isDefining_discFun n).val y).1 0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [val_spunSlab ⟨movedPart_subset_slabRegion n hx.1, hx.2⟩, slabVal, toPlane_apply_zero]
  exact lt_re_shrink hx.1.1

/-- The circles of the diagram are to the right of the round part. -/
theorem lt_val_slitCircle (σ : ℤˣ) (k : Fin n) (z : Circle) :
    13 / 20 < ((isDefining_discFun n).val (slitCircle σ k z)).1 0 := by
  rw [val_slitCircle]
  exact lt_re_shrink (by simpa using (by linarith [k.val.cast_nonneg (α := ℝ)] : (-1 : ℝ) ≤ k.val))

/-- In the round part the framing is the quaternion frame. -/
theorem bookFrame_of_lt {x : (isDefining_discFun n).Carrier}
    (hx : ((isDefining_discFun n).val x).1 0 < 13 / 20) :
    bookFrame n x = spunFrame (isDefining_discFun n) x := by
  refine bookFrame_eq_spunFrame fun k => ?_
  set q := expand n (toPlane.symm ((isDefining_discFun n).val x).1) with hq
  have h₁ : q.re < -1 := by
    by_contra hc
    have := lt_re_shrink (n := n) (not_lt.1 hc)
    rw [hq, shrink_expand, re_toPlane_symm] at this
    exact this.not_gt hx
  have h₂ := Complex.abs_re_le_norm (q - k.val)
  rw [Complex.sub_re, Complex.natCast_re,
    abs_of_neg (by linarith [k.val.cast_nonneg (α := ℝ)])] at h₂
  nlinarith [k.val.cast_nonneg (α := ℝ)]

/-- **The open book with trivial monodromy has a framed Heegaard diagram.** -/
theorem nonempty_trivialBookDiagram (n : ℕ) : Nonempty (TrivialBookDiagram n) := by
  have hF := isFraming_bookFrame n
  obtain ⟨χ, hχ⟩ := exists_isPoleChart (h := isDefining_discFun n) (discFun_of_apply_lt n)
    fun x hx => bookFrame_of_lt hx
  have hfan := exists_isFan_bookFrame hχ
  obtain ⟨Φ, hΦ, hval⟩ := exists_spunBook n
  have hlevel : ∀ q ∈ page n, ∀ t, height (isDefining_discFun n) (Φ (q, t)) =
      √(-discFun n (spread n q)) * pageDirection t 1 := fun q hq t => by
    rw [height, hval q hq]
    rfl
  have hpos : ∀ q ∈ pageInterior n, 0 < √(-discFun n (spread n q)) := fun q hq =>
    Real.sqrt_pos.2 (neg_pos.2 (discFun_spread_neg_iff.2 hq))
  have hχ' : ∀ v, χ v ∉ spunSlab n '' slabBox (movedPart n) (1 / 2) := fun v hv =>
    (lt_of_mem_image_slabBox hv).not_gt (hχ.apply_lt v)
  exact ⟨{
    space := (isDefining_discFun n).closedManifold
    level := height (isDefining_discFun n)
    frame := bookFrame n
    lower := slitCircle 1
    upper := slitCircle (-1)
    contMDiff_level := contMDiff_height (isDefining_discFun n)
    isFraming := hF
    isHeegaardDiagram := isHeegaardDiagram_slitCircle n
    regular := fun y hy => exists_frameGradient_bookFrame_ne_zero hy
    disjoint := slitCircle_one_ne_slitCircle_neg_one
    slabChart := spunSlab n
    region := slabRegion n
    height := 1 / 2
    height_pos := by norm_num
    movedPart_subset := movedPart_subset_slabRegion n
    isSlabChart := isSlabChart_spunSlab n
    direction := slabDirection n
    length := fun t => √(9 / 25 - t ^ 2)
    continuous_direction := by
      refine (continuous_const.mul (Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk ?_ continuous_id))).neg
      fun_prop
    continuous_length := by fun_prop
    direction_ne_zero := fun t h => by
      have h₁ : (20 * (n + 1) : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_add_one_ne_zero n)
      have h₂ := (mul_eq_zero.1 (neg_eq_zero.1 h)).resolve_left h₁
      obtain ⟨h₃, rfl⟩ : √(9 / 25 - t ^ 2) = 0 ∧ t = 0 := Complex.ext_iff.1 h₂
      norm_num [Real.sqrt_eq_zero'] at h₃
    length_pos := fun t ht => Real.sqrt_pos.2 (by nlinarith [abs_lt.1 ht])
    frame_slabChart := fun x hx v => bookFrame_spunSlab ⟨movedPart_subset_slabRegion n hx.1, hx.2⟩ v
    lower_passesDown := passesDown_slitCircle_one
    upper_passesDown := passesDown_slitCircle_neg_one
    lower_rotation := fun i => by
      have h := exists_isCircleRotation_slitCircle 1 i
      rw [show (-((1 : ℤˣ) : ℤ) : ℝ) = -1 by simp] at h
      exact h
    upper_rotation := fun j => by
      have h := exists_isCircleRotation_slitCircle (-1) j
      rw [show (-((-1 : ℤˣ) : ℤ) : ℝ) = 1 by simp] at h
      exact h
    lower_baseChart := exists_isBaseChart_slitCircle 1
    upper_baseChart := exists_isBaseChart_slitCircle (-1)
    chart := χ
    isIndexTwoChart := hχ.isIndexTwoChart hF
    chart_notMem := hχ'
    exists_pair := by
      obtain ⟨χu, χl, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hχ.exists_pair hF
      refine ⟨χu, χl, h₁, h₂, h₃, h₄, h₅, fun v => ?_⟩
      obtain ⟨⟨u, hu⟩, w, hw⟩ := h₆ v
      exact ⟨hu ▸ hχ' u, hw ▸ hχ' w⟩
    chart_ne := fun v _ i z => ⟨fun e => (lt_val_slitCircle 1 i z).not_gt (e ▸ hχ.apply_lt v),
      fun e => (lt_val_slitCircle (-1) i z).not_gt (e ▸ hχ.apply_lt v)⟩
    combing_zero := fun y hy hz => by
      obtain ⟨h₁, h₂ | ⟨k, h₂, h₃⟩⟩ := val_of_isCombingZero_bookFrame hy hz
      · exact .inr (.inr (hχ.mem_image_unitDisc (discFun_of_apply_lt n) h₂ h₁))
      · rcases abs_choice (((isDefining_discFun n).val y).1 1) with h₄ | h₄ <;> rw [h₄] at h₃
        · exact .inl ⟨k, eq_slitCircle_one h₂ (by simpa [holeRadius] using h₃)⟩
        · exact .inr (.inl ⟨k, eq_slitCircle_one h₂ (by
            simpa [holeRadius] using neg_eq_iff_eq_neg.1 h₃)⟩)
    frame_chart := fun v hv => ⟨1, one_pos, by
      rw [one_smul]
      exact hχ.frame_single_zero (hv.trans_lt (by norm_num))⟩
    upper_fan := hfan
    lower_fan := exists_lower_fan_bookFrame hχ hfan
    book := Φ
    isBookMap := hΦ
    book_zero := fun p hp => by
      have h₁ := movedPart_subset_slabRegion n hp
      have h₀ : spaceCoord.symm (p, (0 : ℝ)) 2 = 0 :=
        congrArg Prod.snd (spaceCoord.apply_symm_apply (p, (0 : ℝ)))
      have h₂ : spaceCoord.symm (p, (0 : ℝ)) ∈ slabBox (slabRegion n) (1 / 2) :=
        ⟨by simpa using h₁, by rw [h₀]; norm_num⟩
      refine (isDefining_discFun n).val_injective ?_
      rw [hval p (pageInterior_subset_page n (movedPart_subset_pageInterior n hp)), val_spunSlab h₂,
        spread_of_le (norm_add_nine_le_of_box hp.1 hp.2.1 hp.2.2.1), discFun_of_mem_slabRegion h₁,
        slabVal, h₀, spaceCoord.apply_symm_apply]
      refine Prod.ext rfl (PiLp.ext fun i => ?_)
      fin_cases i <;> simp [pageDirection]
    level_book_neg := fun p hp t ht => by
      rw [hlevel p (pageInterior_subset_page n hp) t]
      exact mul_neg_of_pos_of_neg (hpos p hp) (pageDirection_one_neg ht)
    level_book_pos := fun p hp t ht => by
      rw [hlevel p (pageInterior_subset_page n hp) t]
      exact mul_pos (hpos p hp) (pageDirection_one_pos ht)
    level_book_eq_zero := fun p hp t _ h => by
      rw [hlevel p hp t]
      rcases h with rfl | rfl | h
      · rw [pageDirection_zero_one, mul_zero]
      · rw [pageDirection_half_one, mul_zero]
      · rw [Real.sqrt_eq_zero_of_nonpos, zero_mul]
        exact neg_nonpos.2 (not_lt.1 (discFun_spread_neg_iff.not.2 h))
    exists_preservesAt_book := exists_preservesAt_spunBook hval }⟩

end FurtherProofs.KuperbergHennings

end
