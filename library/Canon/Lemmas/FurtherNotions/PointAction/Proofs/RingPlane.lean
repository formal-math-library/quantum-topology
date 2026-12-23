/-
Sticks in coordinates of the plane which are wide round the strands.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.BlackboardFlat
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarRow
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.StickColumns

/-!
# Wide coordinates round the strands of a point

The strands of a banded point run through the strip of pictures.  In coordinates of the plane which
are wide compared with the strands, the strands are a narrow row of lines, and a stick is a flat
tangle of this row with straight tails.

## Main definitions

* `FurtherNotions.PointAction.ringPlane g`: the coordinates.
* `FurtherNotions.PointAction.ringRow c`: the places of the strands in them.

## Main results

* `FurtherNotions.PointAction.preimage_stickSet`
* `FurtherNotions.PointAction.isPlanarTangle_ringRow`
-/

noncomputable section

open Set Function
open Canon (PlanarMatching)
open Canon.BHMVPlanar (isPositiveEmbedding_slabMap sectorMap slabMap stripRow)
open Canon.Skein (IsPlanarTangle)
open Canon.Skein.BoxAlgebra (rowTails)
open Canon.Skein.Encircling (rowLines)
open GilmerMasbaum
open scoped ContDiff

namespace FurtherNotions.PointAction

/-- Coordinates of the plane, wide round the middle of the interval of a point, with the levels
given by a function of the line. -/
def ringPlane (g : ℝ → ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (3 + 24 * q.1, g q.2)

/-- The places of the strands of a cable in the wide coordinates. -/
def ringRow (c : ℕ) (r : Fin c) : ℝ := Skein.cableCentre c r / 16

/-- Levels which run through a bounded window and are those of the sticks in the middle. -/
theorem exists_ringHeight : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 < deriv g y) ∧
    (∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y) ∧ ∀ y, |g y| < 11 := by
  obtain ⟨f, hf, hfd, hfl, hfu⟩ := Canon.exists_bounded_squeeze (show (10 : ℝ) < 11 by norm_num)
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  have hl : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 7 / 2 + 11 / 2 * y) (11 / 2) y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul (11 / 2 : ℝ)).const_add (7 / 2)
  have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable (by simp) x).hasDerivAt
  refine ⟨fun y => -f (-f (7 / 2 + 11 / 2 * y)), ?_, fun y => ?_, fun y hy => ?_, fun y => ?_⟩
  · exact (hf.comp (hf.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).neg).neg
  · have h1 := (hd (-f (7 / 2 + 11 / 2 * y))).comp y ((hd _).comp y (hl y)).neg
    refine lt_of_lt_of_eq ?_ h1.neg.deriv.symm
    have := hfd (7 / 2 + 11 / 2 * y)
    have := hfd (-f (7 / 2 + 11 / 2 * y))
    have h2 : 0 < deriv f (-f (7 / 2 + 11 / 2 * y)) *
        (deriv f (7 / 2 + 11 / 2 * y) * (11 / 2)) := by positivity
    linarith
  · obtain ⟨h1, h2⟩ := abs_le.1 hy
    beta_reduce
    rw [hfl (7 / 2 + 11 / 2 * y) (by linarith), hfl _ (by linarith), neg_neg]
  · rw [abs_neg, abs_lt]
    refine ⟨?_, hfu _⟩
    have h3 : f (-11) < f (-f (7 / 2 + 11 / 2 * y)) := hfm (neg_lt_neg (hfu _))
    rwa [hfl _ (by norm_num)] at h3

/-- The wide coordinates give positive coordinates of space. -/
theorem isPositiveEmbedding_ringPlane {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ y, 0 < deriv g y) :
    Canon.Skein.IsPositiveEmbedding (Canon.standardOrientation 3) (slabMap (ringPlane g)) := by
  have hH : ContDiff ℝ ∞ (ringPlane g) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (hg.comp contDiff_snd)
  refine isPositiveEmbedding_slabMap hH (fun p q h => ?_) fun x => ?_
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [ringPlane] at h1 h2
    exact Prod.ext (by linarith) ((strictMono_of_deriv_pos hg').injective h2)
  · have h1 : HasFDerivAt (ringPlane g) (((24 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv g x.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
      ((hasFDerivAt_fst.const_mul (24 : ℝ)).const_add 3).prodMk
        ((hg.differentiable (by simp) x.2).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_snd)
    rw [h1.fderiv]
    simpa using hg' x.2

/-- The strands are a narrow row. -/
theorem ringRow_spec (c : ℕ) : StrictMono (ringRow c) ∧ ∀ r, |ringRow c r| < 1 / 16 := by
  refine ⟨fun r r' h => ?_, fun r => ?_⟩
  · have hc : (0 : ℝ) < c := Nat.cast_pos.2 r.pos
    have : (r : ℝ) < r' := by exact_mod_cast h
    simp only [ringRow, Skein.cableCentre]
    gcongr
  · have hc : (0 : ℝ) < c := Nat.cast_pos.2 r.pos
    have hr : (r : ℝ) + 1 ≤ c := by exact_mod_cast r.isLt
    have h0 : 0 < (2 * (r : ℝ) + 1) / c := by positivity
    have h2 : (2 * (r : ℝ) + 1) / c < 2 := by rw [div_lt_iff₀ hc]; linarith
    rw [ringRow, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16), Skein.cableCentre]
    gcongr
    exact abs_lt.2 ⟨by linarith, by linarith⟩

variable {c : ℕ} {g : ℝ → ℝ} {W : Set (ℝ × ℝ)}

/-- The place of a strand in the wide coordinates. -/
theorem eq_ringRow_iff {x : ℝ} {r : Fin c} : 3 + 24 * x = strandPlace c r 0 ↔ x = ringRow c r := by
  simp only [strandPlace, ringRow, Skein.cableStrand, zero_div, add_zero]
  constructor <;> intro h <;> linarith

/-- In the wide coordinates a stick is a tangle in the middle with straight tails. -/
theorem preimage_stickSet (hg : StrictMono g) (hgl : ∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y)
    (hgb : ∀ y, |g y| < 11) (hW : ∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) :
    ringPlane g ⁻¹' stickSet c W =
      (fun u : ℝ × ℝ => (u.1 / 12, u.2)) '' W ∪ rowTails (ringRow c) := by
  have hlo : g (-1) = -2 := by rw [hgl _ (by norm_num)]; norm_num
  have hhi : g 1 = 9 := by rw [hgl _ (by norm_num)]; norm_num
  ext q
  simp only [stickSet, mem_preimage, mem_union, union_assoc]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨u, hu, e⟩
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [sectorMap, ringPlane] at e1 e2
    refine ⟨u, hu, Prod.ext ?_ (hg.injective ?_)⟩
    · show u.1 / 12 = q.1
      linarith
    · rw [← e2, hgl _ (abs_le.2 (hW u hu).2)]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, Prod.ext ?_ ?_⟩
    · simp only [sectorMap, ringPlane]
      ring
    · simp only [sectorMap, ringPlane]
      rw [hgl _ (abs_le.2 (hW u hu).2)]
  · rintro (⟨⟨-, h⟩, r, hr⟩ | ⟨⟨h, -⟩, r, hr⟩)
    · exact ⟨le_abs.2 (Or.inr (by linarith [hg.le_iff_le.1 (h.trans hlo.ge)])), r,
        eq_ringRow_iff.1 hr⟩
    · exact ⟨le_abs.2 (Or.inl (hg.le_iff_le.1 (hhi.le.trans h))), r, eq_ringRow_iff.1 hr⟩
  · rintro ⟨h, r, hr⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 (hgb q.2)
    rcases le_abs.1 h with h | h
    · exact Or.inr ⟨⟨hhi.ge.trans (hg.monotone h), by show g q.2 ≤ 24; linarith⟩, r,
        eq_ringRow_iff.2 hr⟩
    · exact Or.inl ⟨⟨by show -24 ≤ g q.2; linarith,
        (hg.monotone (show q.2 ≤ -1 by linarith)).trans hlo.le⟩, r, eq_ringRow_iff.2 hr⟩

/-- In the wide coordinates the strands are straight lines. -/
theorem preimage_strandLines (hgb : ∀ y, |g y| < 11) :
    ringPlane g ⁻¹' strandLines c (Icc (-24) 24) = rowLines (ringRow c) := by
  ext q
  obtain ⟨h1, h2⟩ := abs_lt.1 (hgb q.2)
  exact ⟨fun ⟨_, r, hr⟩ => ⟨r, eq_ringRow_iff.1 hr⟩, fun ⟨r, hr⟩ => ⟨⟨by show -24 ≤ g q.2; linarith,
    by show g q.2 ≤ 24; linarith⟩, r, eq_ringRow_iff.2 hr⟩⟩

/-- Beyond the wide coordinates a stick consists of the lines of the strands. -/
theorem stickSet_off (hgl : ∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y)
    (hW : ∀ w ∈ W, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) :
    {w ∈ stickSet c W | w ∉ range (ringPlane g)} =
      {w ∈ strandLines c (Icc (-24) (-2)) ∪ strandLines c (Icc 9 24) |
        w ∉ range (ringPlane g)} := by
  ext w
  simp only [stickSet, union_assoc, mem_ofPred_eq, and_congr_left_iff]
  refine fun h => or_iff_right ?_
  rintro ⟨u, hu, rfl⟩
  refine h ⟨(u.1 / 12, u.2), Prod.ext ?_ ?_⟩
  · simp only [sectorMap, ringPlane]
    ring
  · simp only [sectorMap, ringPlane]
    rw [hgl _ (abs_le.2 (hW u hu).2)]

/-- The tangle of a stick in the wide coordinates. -/
theorem isPlanarTangle_ringRow {v : PlanarMatching c c}
    (h : IsPlanarTangle (stripRow (WRT.cableRow (3 / 2) c)) (stripRow (WRT.cableRow (3 / 2) c))
      (-1) 1 W v 0) :
    IsPlanarTangle (ringRow c) (ringRow c) (-1) 1 ((fun u : ℝ × ℝ => (u.1 / 12, u.2)) '' W)
      v 0 := by
  have hrow : ∀ r, stripRow (WRT.cableRow (3 / 2) c) r / 12 = ringRow c r := fun r => by
    simp only [stripRow, WRT.cableRow, ringRow]
    ring
  refine h.image (by fun_prop) (fun p q e => ?_) (fun i => Prod.ext (hrow i) rfl)
    (fun i => Prod.ext (hrow i) rfl) fun p hp => ⟨hp, id, id⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  exact Prod.ext (by simpa using e1) e2

end FurtherNotions.PointAction

end
