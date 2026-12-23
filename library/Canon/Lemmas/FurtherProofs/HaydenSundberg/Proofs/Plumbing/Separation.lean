/-
The two discs of the plumbing model moved apart.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.SpaceMove
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.ComplementGroup

/-!
# The two discs of the plumbing model moved apart

The two discs of the plumbing model meet in one point of the sheet and in two further points, which
are joined by a straight arc in the first disc and by a parabola in the second one.  The complement
of the sheet and the discs has cyclic fundamental groups, so a flat Whitney move removes the two
further points.

## Main results

* `firstDisc_inter_secondDisc`: the three common points of the discs.
* `exists_homeomorph_separation`: the move.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.HaydenSundberg.Plumbing

/-- **The common points of the two discs.** -/
theorem firstDisc_inter_secondDisc : firstDisc ∩ secondDisc =
    {((0 : ℂ), (0 : ℝ), (1 : ℝ)), (0, 1 / 2, 7 / 4), (0, 3 / 2, 7 / 4)} := by
  ext ⟨w, z, t⟩
  simp only [mem_inter_iff, firstDisc, secondDisc, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
    have hd : firstDepth (w, z) = secondDepth (w, z) := by linarith
    have hc : firstCoord (w, z) = w := by
      rcases le_or_gt z (3 / 4) with hz | hz
      · exact firstCoord_of_le hz
      rcases le_or_gt (5 / 4) z with hz' | hz'
      · exact firstCoord_of_ge hz'
      exfalso
      have ha : |(firstCoord (w, z)).re| = |w.im| := by
        rw [Complex.abs_re_eq_norm.2 h1, Complex.abs_im_eq_norm.2 h4, norm_firstCoord]
      have hb : firstDepth (w, z) ≤ 3 / 4 := (min_le_left _ _).trans (min_le_right _ _)
      have hb' : firstDepth (w, z) ≤ 2 - |(firstCoord (w, z)).re| := min_le_right _ _
      have hs : 3 / 4 < secondDepth (w, z) :=
        lt_min (by dsimp only; nlinarith) (by dsimp only; linarith)
      linarith
    obtain rfl : w = 0 := Complex.ext h4 (hc ▸ h1)
    have hs : secondDepth (0, z) = z * (2 - z) :=
      min_eq_left (by dsimp only; rw [Complex.zero_im, abs_zero]; nlinarith [sq_nonneg (z - 1)])
    have hf : firstDepth (0, z) = min (z * (3 - z)) (3 / 4) := by
      refine min_eq_left ((min_le_right _ _).trans ?_)
      rw [hc, Complex.zero_re, abs_zero]
      norm_num
    rw [hf, hs] at hd
    rw [hs] at h6
    rcases min_choice (z * (3 - z)) (3 / 4) with h | h <;> rw [h] at hd
    · obtain rfl : z = 0 := by linarith
      exact Or.inl ⟨rfl, rfl, by rw [h6]; norm_num⟩
    · have h7 : (z - 1 / 2) * (z - 3 / 2) = 0 := by linarith
      rcases mul_eq_zero.1 h7 with h8 | h8
      · exact Or.inr (Or.inl ⟨rfl, by linarith, by linarith⟩)
      · exact Or.inr (Or.inr ⟨rfl, by linarith, by linarith⟩)
  · have hc : ∀ z : ℝ, firstCoord (0, z) = 0 := fun z => mul_zero _
    rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
      norm_num [firstDepth, secondDepth, hc, min_def]

/-- The coordinates near the two arcs, where the planes are turned by `a`. -/
private def arcDiffeomorph (a : ℝ → Circle) (ha : ContDiff ℝ ∞ fun z => (a z : ℂ)) :
    (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℝ × ℝ)⟯ (ℂ × ℝ × ℝ) where
  toFun q := (a (1 + q.1.re / 2) * q.2, 1 + q.1.re / 2, 7 / 4 + q.1.im / 4)
  invFun p := (⟨2 * (p.2.1 - 1), 4 * (p.2.2 - 7 / 4)⟩, ((a p.2.1)⁻¹ : Circle) * p.1)
  left_inv q := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_
    · dsimp only
      ring
    · dsimp only
      ring
    · dsimp only
      rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  right_inv p := by
    have h : 1 + 2 * (p.2.1 - 1) / 2 = p.2.1 := by ring
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp only
      rw [h, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
    · exact h
    · dsimp only
      ring
  contMDiff_toFun := by
    have h : ContDiff ℝ ∞ fun q : ℂ × ℂ => 1 + q.1.re / 2 :=
      contDiff_const.add ((Complex.reCLM.contDiff.comp contDiff_fst).div_const 2)
    exact (((ha.comp h).mul contDiff_snd).prodMk (h.prodMk
      (contDiff_const.add ((Complex.imCLM.contDiff.comp contDiff_fst).div_const 4)))).contMDiff
  contMDiff_invFun := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ × ℝ => 2 * (p.2.1 - 1) :=
      contDiff_const.mul ((contDiff_fst.comp contDiff_snd).sub contDiff_const)
    have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ × ℝ => 4 * (p.2.2 - 7 / 4) :=
      contDiff_const.mul ((contDiff_snd.comp contDiff_snd).sub contDiff_const)
    simp only [Circle.coe_inv_eq_conj]
    exact ((Complex.equivRealProdCLM.symm.contDiff.comp (h1.prodMk h2)).prodMk
      (((Complex.conjCLE.contDiff.comp ha).comp (contDiff_fst.comp contDiff_snd)).mul
        contDiff_fst)).contMDiff

/-- The turn of the planes near the two arcs: that of the first disc near the straight arc. -/
private def arcTurn (x : ℂ) : Circle := if x.im < 1 / 2 then turn (1 + x.re / 2) else 1

/-- The coordinates near the two arcs. -/
private def arcModel (q : ℂ × ℂ) : ℂ × ℝ × ℝ :=
  (arcTurn q.1 * q.2, 1 + q.1.re / 2, 7 / 4 + q.1.im / 4)

/-- The points near the two arcs. -/
private def arcNhd : Set (ℂ × ℂ) :=
  {q | ‖q.2‖ < 1 ∧ |q.1.re| < 5 / 4 ∧ -1 < q.1.im ∧ (q.1.im ≠ 1 / 2 ∨ 1 / 2 < |q.1.re|)}

/-- There is no turn at the ends of the arcs. -/
private theorem arcTurn_eq_one {x : ℂ} (hx : 1 / 2 < |x.re|) : arcTurn x = 1 := by
  have h : turn (1 + x.re / 2) = 1 := by
    rcases lt_abs.1 hx with h | h
    · exact turn_of_ge (by linarith)
    · exact turn_of_le (by linarith)
  rw [arcTurn, h, ite_self]

/-- The coordinates are local diffeomorphisms. -/
private theorem isLocalDiffeomorphAt_arcModel {q : ℂ × ℂ} (hq : q ∈ arcNhd) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℝ × ℝ) ∞ arcModel q := by
  have him : Continuous fun q : ℂ × ℂ => q.1.im := Complex.continuous_im.comp continuous_fst
  have hre : Continuous fun q : ℂ × ℂ => |q.1.re| :=
    (Complex.continuous_re.comp continuous_fst).abs
  have key : ∀ a : ℝ → Circle, ContDiff ℝ ∞ (fun z => (a z : ℂ)) →
      (∀ᶠ p : ℂ × ℂ in 𝓝 q, arcTurn p.1 = a (1 + p.1.re / 2)) →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℝ × ℝ) ∞ arcModel q := fun a ha h =>
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((arcDiffeomorph a ha).isLocalDiffeomorph q) (h.mono fun p hp => by
        rw [arcModel, hp]
        rfl)
  rcases lt_or_ge q.1.im (1 / 2) with hl | hl
  · refine key turn contDiff_turn ?_
    filter_upwards [(isOpen_lt him continuous_const).mem_nhds hl] with p hp
    exact if_pos hp
  · refine key (fun _ => 1) contDiff_const ?_
    rcases hq.2.2.2 with h | h
    · filter_upwards [(isOpen_lt continuous_const him).mem_nhds (hl.lt_of_ne' h)] with p hp
      exact if_neg (not_lt.2 (le_of_lt hp))
    · filter_upwards [(isOpen_lt continuous_const hre).mem_nhds h] with p hp
      exact arcTurn_eq_one hp

/-- The coordinates are one to one. -/
private theorem injective_arcModel : Injective arcModel := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simp only [arcModel, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  obtain rfl : x = x' := Complex.ext (by linarith) (by linarith)
  rw [mul_right_injective₀ (Circle.coe_ne_zero _) h1]

/-- The first disc in the coordinates. -/
private theorem arcModel_mem_firstDisc {q : ℂ × ℂ} (hq : q ∈ arcNhd) :
    arcModel q ∈ firstDisc ↔ q ∈ HandleCalculus.Wall.sheet := by
  obtain ⟨hy, hx, -, -⟩ := hq
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  let p : ℂ × ℝ := ((arcTurn q.1 : ℂ) * q.2, 1 + q.1.re / 2)
  have hd : firstDepth p = 3 / 4 := by
    have h1 : (3 : ℝ) / 4 ≤ p.2 * (3 - p.2) := by
      show (3 : ℝ) / 4 ≤ (1 + q.1.re / 2) * (3 - (1 + q.1.re / 2))
      nlinarith
    have h2 : |(firstCoord p).re| < 1 := by
      refine (Complex.abs_re_le_norm _).trans_lt ?_
      rwa [norm_firstCoord, norm_mul, Circle.norm_coe, one_mul]
    rw [firstDepth, min_eq_right h1, min_eq_left (by linarith)]
  show (firstCoord p).im = 0 ∧ 0 ≤ firstDepth p ∧ 7 / 4 + q.1.im / 4 = 1 + firstDepth p ↔
    q.1.im = 0 ∧ q.2.im = 0
  rw [hd]
  have hc : q.1.im = 0 → firstCoord p = q.2 := fun h => by
    have ha : arcTurn q.1 = turn p.2 := if_pos (by rw [h]; norm_num)
    show ((turn p.2)⁻¹ : ℂ) * ((arcTurn q.1 : ℂ) * q.2) = q.2
    rw [ha, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]
  refine ⟨fun ⟨h1, _, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have h4 : q.1.im = 0 := by linarith
    exact ⟨h4, hc h4 ▸ h1⟩
  · exact ⟨(hc h1).symm ▸ h2, by norm_num, by rw [h1]; norm_num⟩

/-- The second disc in the coordinates. -/
private theorem arcModel_mem_secondDisc {q : ℂ × ℂ} (hq : q ∈ arcNhd) :
    arcModel q ∈ secondDisc ↔ q ∈ HandleCalculus.Wall.sheet' := by
  obtain ⟨hy, hx, -, hh⟩ := hq
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  let p : ℂ × ℝ := ((arcTurn q.1 : ℂ) * q.2, 1 + q.1.re / 2)
  have hd : secondDepth p = 1 - q.1.re ^ 2 / 4 := by
    have h2 : |p.1.im| < 1 := by
      refine (Complex.abs_im_le_norm _).trans_lt ?_
      rwa [norm_mul, Circle.norm_coe, one_mul]
    have h3 : p.2 * (2 - p.2) = 1 - q.1.re ^ 2 / 4 := by
      show (1 + q.1.re / 2) * (2 - (1 + q.1.re / 2)) = _
      ring
    rw [secondDepth, h3, min_eq_left (by nlinarith)]
  show p.1.re = 0 ∧ 0 ≤ secondDepth p ∧ 7 / 4 + q.1.im / 4 = 1 + secondDepth p ↔
    q.1.im = 1 - q.1.re ^ 2 ∧ q.2.re = 0
  rw [hd]
  have hc : q.1.im = 1 - q.1.re ^ 2 → p.1 = q.2 := fun h => by
    have ha : arcTurn q.1 = 1 := by
      rcases lt_or_ge q.1.im (1 / 2) with hl | hl
      · exact arcTurn_eq_one (lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by rw [sq_abs]; linarith))
      · exact if_neg (not_lt.2 hl)
    show (arcTurn q.1 : ℂ) * q.2 = q.2
    rw [ha, Circle.coe_one, one_mul]
  refine ⟨fun ⟨h1, _, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have h4 : q.1.im = 1 - q.1.re ^ 2 := by linarith
    exact ⟨h4, hc h4 ▸ h1⟩
  · exact ⟨(hc h1).symm ▸ h2, by nlinarith, by rw [h1]; ring⟩

/-- **The two discs moved apart.**  A homeomorphism with compact support after the time `0` and off
the sheet moves the second disc such that it meets the first one only on the sheet. -/
theorem exists_homeomorph_separation :
    ∃ (φ : ℂ × ℝ × ℝ ≃ₜ ℂ × ℝ × ℝ) (C : Set (ℂ × ℝ × ℝ)), IsCompact C ∧
      C ⊆ {p | 0 < p.2.2} \ sheet ∧ (∀ p ∉ C, φ p = p) ∧
      firstDisc ∩ φ '' secondDisc = {(0, 0, 1)} := by
  have htime : ∀ q ∈ arcNhd, 1 < (arcModel q).2.2 := fun q hq => by
    show 1 < 7 / 4 + q.1.im / 4
    linarith [hq.2.2.1]
  have hS : ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ (sheet ∪ firstDisc ∪ secondDisc)) =
      ({p | 0 < p.2.2} \ sheet) \ (firstDisc ∪ secondDisc) := by
    ext p
    simp only [Set.mem_sdiff, mem_union]
    tauto
  have hO : IsOpen ({p : ℂ × ℝ × ℝ | 0 < p.2.2} \ sheet) :=
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).sdiff isClosed_sheet
  have hN : IsOpen arcNhd := by
    have him : Continuous fun q : ℂ × ℂ => q.1.im := Complex.continuous_im.comp continuous_fst
    have hre : Continuous fun q : ℂ × ℂ => |q.1.re| :=
      (Complex.continuous_re.comp continuous_fst).abs
    exact (isOpen_lt continuous_snd.norm continuous_const).inter
      ((isOpen_lt hre continuous_const).inter ((isOpen_lt continuous_const him).inter
        ((isOpen_ne_fun him continuous_const).union (isOpen_lt continuous_const hre))))
  have hedge : HandleCalculus.Wall.whitneyEdge ×ˢ ({0} : Set ℂ) ⊆ arcNhd := by
    rintro ⟨x, y⟩ ⟨⟨⟨h0, h1⟩, h2⟩, rfl : y = 0⟩
    refine ⟨by simp, abs_lt_of_sq_lt_sq (by nlinarith) (by norm_num), by dsimp only; linarith, ?_⟩
    by_cases hx : x.im = 1 / 2
    · refine Or.inr (lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_)
      rw [sq_abs]
      rcases h2 with h2 | h2 <;> dsimp only <;> linarith
    · exact Or.inl hx
  obtain ⟨φ, C, hC, hCO, hfix, hmeet⟩ :=
    CyclicFour.exists_homeomorph_flatWhitneyMove_of_finrank (V := ℂ × ℝ × ℝ)
      (by simp [Complex.finrank_real_complex]) hO
      (hS ▸ hO.sdiff (isClosed_firstDisc.union isClosed_secondDisc)) isPathConnected_compl_discs hS
      isCyclic_fundamentalGroup_compl_discs (Θ := arcModel) hN hedge
      (fun q => isLocalDiffeomorphAt_arcModel) injective_arcModel.injOn
      (fun q hq => ⟨zero_lt_one.trans (htime q hq), fun h =>
        (htime q hq).not_ge (time_le_one_of_mem_sheet h)⟩) (fun q => arcModel_mem_firstDisc)
      (fun q => arcModel_mem_secondDisc) fun c hc => nullhomotopic_of_one_lt_time c fun θ => by
        obtain ⟨q, hq, h⟩ := hc θ
        exact h ▸ htime q hq
  refine ⟨φ, C, hC, hCO, hfix, ?_⟩
  have h1 : arcModel (-1, 0) = (0, 1 / 2, 7 / 4) := by norm_num [arcModel]
  have h2 : arcModel (1, 0) = (0, 3 / 2, 7 / 4) := by norm_num [arcModel]
  rw [hmeet, firstDisc_inter_secondDisc, h1, h2, insert_sdiff_of_notMem _ (by norm_num),
    sdiff_self]
  exact insert_empty_eq _

end FurtherProofs.HaydenSundberg.Plumbing
