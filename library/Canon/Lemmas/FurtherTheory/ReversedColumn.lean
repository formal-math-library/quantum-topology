/-
The column with the intervals of the lower band of the crossing reversed.
-/
import Canon.Lemmas.Skein.SlabBand
import Canon.Lemmas.Skein.HalfPlaneBand

/-!
# The column with two reversed intervals

Reversing both intervals at the ends of the lower band of the standard crossing in the column
leaves the crossing a pair of rectangles respecting the directions.  The turn from the face `x = 4`
to the face `y = -4` then joins two intervals which no flat rectangle can join.

## Main results

* `FurtherTheory.ReversedColumn.underBand_ends`, `injective_mfderivWithin_underBand`,
  `injOn_underBand`, `overBand_ne_underBand`, `mem_frontier_overBand_iff`,
  `mem_frontier_underBand_iff`: the crossing.
* `FurtherTheory.ReversedColumn.no_flat_turn`: no immersed rectangle in the turn joins the two
  intervals respecting their directions.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ReversedColumn

open Skein (smoothAbs bandRect)
open Skein.HalfPlaneBand (uniqueDiffOn_bandRect)
open Skein.ColumnBand (xPoint yPoint column columnArc facePoints)

/-- The four intervals on the faces of the column, the two on `y = ±4` reversed. -/
def points : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 3) :=
  ![xPoint 1, fun t => yPoint 1 (-t), xPoint (-1), fun t => yPoint (-1) (-t)]

/-- The lower band of the crossing, run across in the opposite direction. -/
def underBand (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Skein.ColumnBand.underBand (q.1, -q.2)

/-- The reversed lower band is smooth. -/
theorem contDiff_underBand : ContDiff ℝ ∞ underBand :=
  Skein.ColumnBand.contDiff_underBand.comp (contDiff_fst.prodMk contDiff_snd.neg)

/-- The reversed lower band is immersed. -/
theorem injective_mfderivWithin_underBand {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) underBand
      bandRect p) :=
  Skein.ColumnBand.injective_mfderivWithin_of_coordInverse contDiff_underBand 1 0 4 8 4
    (fun q => by
      simp only [underBand, Skein.ColumnBand.underBand_apply_zero,
        Skein.ColumnBand.underBand_apply_one]
      exact Prod.ext (by simp) (by simp; ring)) (p := p) hp

/-- The reversed lower band is injective on its rectangle. -/
theorem injOn_underBand : InjOn underBand bandRect := fun p _ q _ h => by
  have h' := Prod.ext_iff.1 (Skein.ColumnBand.underBand_injective h)
  exact Prod.ext h'.1 (neg_injective h'.2)

/-- The lower band runs from the interval `3` against its direction to the interval `1` along it. -/
theorem underBand_ends (t : ℝ) :
    underBand (0, t) = points 3 (-t) ∧ underBand (1, t) = points 1 t := by
  obtain ⟨h0, h1⟩ := Skein.ColumnBand.underBand_ends (-t)
  exact ⟨h0, h1⟩

/-- The two bands of the crossing are disjoint. -/
theorem overBand_ne_underBand {p q : ℝ × ℝ} (hp : p ∈ bandRect) :
    Skein.ColumnBand.overBand p ≠ underBand q :=
  Skein.ColumnBand.overBand_ne_underBand hp.2

/-- The reversed lower band sweeps the same set as the lower band. -/
theorem image_underBand :
    underBand '' bandRect = Skein.ColumnBand.underBand '' bandRect := by
  have key : ∀ p ∈ bandRect, (p.1, -p.2) ∈ bandRect := fun p hp =>
    ⟨hp.1, by linarith [hp.2.2], by linarith [hp.2.1]⟩
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, key p hp, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1, -p.2), key p hp, by simp [underBand]⟩

/-- The lower band lies in the column, its interior off the side faces. -/
theorem underBand_mem_column {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    underBand q ∈ column ∧
      (0 < q.1 → q.1 < 1 → |underBand q 0| < 4 ∧ |underBand q 1| < 4) :=
  Skein.ColumnBand.underBand_mem_column
    (q := (q.1, -q.2)) ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩

/-- A band with ends on the faces and interior off them meets the frontier in its ends. -/
theorem mem_frontier_iff_of_ends {a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hcol : ∀ q ∈ bandRect, a q ∈ column ∧ (0 < q.1 → q.1 < 1 → |a q 0| < 4 ∧ |a q 1| < 4))
    (hend : ∀ q ∈ bandRect, q.1 = 0 ∨ q.1 = 1 → |a q 0| = 4 ∨ |a q 1| = 4) {p : ℝ × ℝ}
    (hp : p ∈ bandRect) : a p ∈ frontier column ↔ p.1 = 0 ∨ p.1 = 1 := by
  refine ⟨fun h => ?_, fun h => Skein.ColumnBand.mem_frontier_column (hcol p hp).1 (hend p hp h)⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨h0, h1⟩ :=
    (hcol p hp).2 (lt_of_le_of_ne hp.1.1 (Ne.symm hne.1)) (lt_of_le_of_ne hp.1.2 hne.2)
  exact Skein.ColumnBand.notMem_frontier_column h0 h1 h

/-- The upper band meets the frontier of the column exactly in its two ends. -/
theorem mem_frontier_overBand_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    Skein.ColumnBand.overBand p ∈ frontier column ↔ p.1 = 0 ∨ p.1 = 1 :=
  mem_frontier_iff_of_ends (fun _ => Skein.ColumnBand.overBand_mem_column)
    (fun q _ h => Or.inl (by rcases h with h | h <;> norm_num [h])) hp

/-- The lower band meets the frontier of the column exactly in its two ends. -/
theorem mem_frontier_underBand_iff {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    underBand p ∈ frontier column ↔ p.1 = 0 ∨ p.1 = 1 :=
  mem_frontier_iff_of_ends (fun _ => underBand_mem_column)
    (fun q _ h => Or.inr (by rcases h with h | h <;> norm_num [underBand, h])) hp

/-- No immersed rectangle in the turn from `x = 4` to `y = -4` runs from one of the two intervals
against its direction to the other along its direction. -/
theorem no_flat_turn {a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ a bandRect)
    (hinj : ∀ p ∈ bandRect, Function.Injective
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) a bandRect p))
    (hsub : ∀ p ∈ bandRect, a p ∈ columnArc 1 (-1))
    (hend : (∀ t ∈ Icc (-1 : ℝ) 1, a (0, t) = points 0 (-t) ∧ a (1, t) = points 3 t) ∨
      ∀ t ∈ Icc (-1 : ℝ) 1, a (0, t) = points 3 (-t) ∧ a (1, t) = points 0 t) : False := by
  have hc : ContDiffOn ℝ 1 a bandRect := (contMDiffOn_iff_contDiffOn.1 hsm).of_le (by simp)
  have hc0 : ContDiffOn ℝ 1 (fun q => a q 0) bandRect := contDiffOn_euclidean.1 hc 0
  have hc1 : ContDiffOn ℝ 1 (fun q => a q 1) bandRect := contDiffOn_euclidean.1 hc 1
  have hX : ContDiffOn ℝ 1 (fun q => (4 - a q 0) * (4 + a q 1)) bandRect :=
    (contDiffOn_const.sub hc0).mul (contDiffOn_const.add hc1)
  have hX0 : ∀ p ∈ bandRect, 0 ≤ (4 - a p 0) * (4 + a p 1) := fun p hp => by
    obtain ⟨h0, h1⟩ := (hsub p hp).1
    exact mul_nonneg (by linarith [le_abs_self (a p 0)]) (by linarith [neg_abs_le (a p 1)])
  have ends : ∃ y0 y1 d : ℝ, d ≠ 0 ∧
      (∀ p ∈ bandRect, p.1 = 0 →
        (4 - a p 0) * (4 + a p 1) = 0 ∧ a p 0 + a p 1 = y0 + d * p.2) ∧
      ∀ p ∈ bandRect, p.1 = 1 →
        (4 - a p 0) * (4 + a p 1) = 0 ∧ a p 0 + a p 1 = y1 + d * p.2 := by
    rcases hend with h | h
    · refine ⟨4, -4, -1 / 4, by norm_num, fun p hp e => ?_, fun p hp e => ?_⟩
      · have he := (h p.2 hp.2).1
        rw [← e, Prod.mk.eta] at he
        rw [he]
        simp [points]
        ring
      · have he := (h p.2 hp.2).2
        rw [← e, Prod.mk.eta] at he
        rw [he]
        simp [points]
        ring
    · refine ⟨-4, 4, 1 / 4, by norm_num, fun p hp e => ?_, fun p hp e => ?_⟩
      · have he := (h p.2 hp.2).1
        rw [← e, Prod.mk.eta] at he
        rw [he]
        simp [points]
        ring
      · have he := (h p.2 hp.2).2
        rw [← e, Prod.mk.eta] at he
        rw [he]
        simp [points]
        ring
  obtain ⟨y0, y1, d, hd, h0, h1⟩ := ends
  obtain ⟨p, hp, hdet⟩ := Skein.HalfPlaneBand.exists_det_eq_zero_of_codirected_ends hX
    (hc0.add hc1) hX0
    (fun q hq h => h.elim (fun e => (h0 q hq e).1) fun e => (h1 q hq e).1) hd
    (fun q hq e => (h0 q hq e).2) (fun q hq e => (h1 q hq e).2)
  have hu := uniqueDiffOn_bandRect p hp
  have ha : HasFDerivWithinAt a (fderivWithin ℝ a bandRect p) bandRect p :=
    (hc.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  set L := fderivWithin ℝ a bandRect p with hL
  have hi : ∀ i : Fin 3, HasFDerivWithinAt (fun q => a q i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp L) bandRect p := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasFDerivWithinAt p ha
  have eX := (((hi 0).const_sub (4 : ℝ)).mul ((hi 1).const_add (4 : ℝ))).fderivWithin hu
  have eY := ((hi 0).add (hi 1)).fderivWithin hu
  have hflat : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp L = 0 := by
    rw [← (hi 2).fderivWithin hu]
    exact ((hasFDerivWithinAt_const (0 : ℝ) p bandRect).congr (fun q hq => (hsub q hq).2.1)
      (hsub p hp).2.1).fderivWithin hu
  replace hdet : (-(4 + a p 1) - (4 - a p 0)) *
      (L (1, 0) 0 * L (0, 1) 1 - L (0, 1) 0 * L (1, 0) 1) = 0 := by
    erw [eX, eY] at hdet
    simp at hdet
    linear_combination hdet
  obtain ⟨⟨hb0, hb1⟩, -, harc⟩ := hsub p hp
  have hk : -(4 + a p 1) - (4 - a p 0) ≠ 0 := by
    intro hk
    have e0 : a p 0 = 4 := by linarith [le_abs_self (a p 0), neg_abs_le (a p 1)]
    have e1 : a p 1 = -4 := by linarith [le_abs_self (a p 0), neg_abs_le (a p 1)]
    rw [e0, e1] at harc
    have hs := Skein.smoothAbs_le (-1 * -4 - 1 * 4)
    rw [show ((-1 : ℝ) * -4 - 1 * 4) = 0 by norm_num, abs_zero] at hs
    rw [show ((-1 : ℝ) * -4 - 1 * 4) = 0 by norm_num, abs_le] at harc
    linarith
  obtain ⟨v, hv, hv0, hv1⟩ := Skein.HalfPlaneBand.exists_ne_zero_of_det_eq_zero
    (x' := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp L)
    (y' := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp L)
    ((mul_eq_zero.1 hdet).resolve_left hk)
  have hLv : L v = 0 := by
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T v) hflat
  refine hv ((hinj p hp) ?_)
  rw [mfderivWithin_eq_fderivWithin]
  exact hLv.trans (map_zero L).symm

end FurtherTheory.ReversedColumn
