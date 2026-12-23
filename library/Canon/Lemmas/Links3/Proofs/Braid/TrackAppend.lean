import Canon.Braid.PlaneBraid
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Track

/-!
# Tracks run one after the other and stacked braids

A track (`Canon.StrandSystem.Track`) is a smooth motion of `n` points of a plane that starts and
ends at the standard positions `1, …, n` of a line. Run through in the unit interval of time it is
a geometric braid in `ℂ × [0, 1]` (`Braid.PlaneBraid`), whose class does not depend on the speed.
Running a track `S` after a track `T` (`Track.appendAt`) then is the official stacking of braids.

## Main definitions

* `Published3.Links.trackBraid T L h`: the geometric braid swept out by `T` up to the time `L`.

## Main results

* `Published3.Links.trackBraid_appendAt`: if both tracks get the same time, the braid of the
  appended track is equal to the stack of the two braids.
* `Published3.Links.mk_trackBraid_appendAt`: for all times, the class of the appended track is the
  product of the classes in the group of geometric braids.
-/

noncomputable section

open Canon.StrandSystem Set unitInterval
open Braid (IsStrandFamily strandGraph PlaneBraid PlaneBraidGroup)

namespace Published3.Links

variable {n : ℕ} {T S : Track n}

/-- The strands of a track, its points seen in `ℂ` and the time from `0` to `L` run through in the
unit interval. -/
def trackStrand (T : Track n) (L : ℝ) (p : Fin n) (t : I) : ℂ :=
  Complex.equivRealProdCLM.symm (T.point p (t * L))

/-- The standard position with number `p` is the point `p + 1` of `ℂ`. -/
private theorem equivRealProdCLM_symm_base (p : Fin n) :
    Complex.equivRealProdCLM.symm (base p) = ((p : ℕ) : ℂ) + 1 := by
  apply Complex.ext <;> simp [base]

/-- The strands of a track that has come to rest at the time `L` are those of a geometric
braid. -/
theorem isStrandFamily_trackStrand (T : Track n) {L : ℝ} (h : T.len ≤ L) :
    IsStrandFamily (trackStrand T L) where
  continuous p := Complex.equivRealProdCLM.symm.continuous.comp
    ((T.contDiff p).continuous.comp (by fun_prop))
  injective t := Complex.equivRealProdCLM.symm.injective.comp (T.injective _)
  range_zero := by
    simp only [trackStrand, Icc.coe_zero, zero_mul, T.before _ 0 le_rfl,
      equivRealProdCLM_symm_base]
    rfl
  range_one := by
    simp only [trackStrand, Icc.coe_one, one_mul, T.after _ L h, equivRealProdCLM_symm_base]
    exact T.perm.surjective.range_comp fun k : Fin n => ((k : ℕ) : ℂ) + 1

/-- The geometric braid swept out by a track up to a time `L` at which it has come to rest. -/
def trackBraid (T : Track n) (L : ℝ) (h : T.len ≤ L) : PlaneBraid n :=
  PlaneBraid.ofStrands (isStrandFamily_trackStrand T h)

/-- **Running one track after another is stacking.** If the two tracks get the same time `d`, the
braid of the appended track is the stack of the braids of the two tracks. -/
theorem trackBraid_appendAt {d : ℝ} (hT : T.len ≤ d) (hS : S.len ≤ d) :
    trackBraid (T.appendAt S d hT) (2 * d) (by show d + S.len ≤ 2 * d; linarith) =
      (trackBraid T d hT).stack (trackBraid S d hS) := by
  have hd : 0 ≤ d := T.len_nonneg.trans hT
  refine PlaneBraid.ext (Set.ext fun ⟨z, t⟩ => ?_)
  simp only [trackBraid, PlaneBraid.stack, PlaneBraid.ofStrands, strandGraph, mem_ofPred_eq]
  split_ifs with ht
  · refine exists_congr fun p => ?_
    have h₁ : (PlaneBraid.firstHalf t : ℝ) = 2 * t := by
      rw [PlaneBraid.firstHalf, projIcc_of_mem _ ((mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩)]
    rw [trackStrand, trackStrand, T.appendAt_point_of_le S hT (by nlinarith), h₁,
      show (t : ℝ) * (2 * d) = 2 * t * d by ring]
  · have h₁ : (PlaneBraid.secondHalf t : ℝ) = 2 * t - 1 := by
      rw [PlaneBraid.secondHalf,
        projIcc_of_mem _ (two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩)]
    refine T.perm.exists_congr fun p => ?_
    rw [trackStrand, trackStrand, T.appendAt_point_of_ge S hT (by nlinarith [not_le.1 ht]), h₁,
      show (t : ℝ) * (2 * d) - d = (2 * t - 1) * d by ring]

/-- The class of the braid of a track does not depend on the speed. -/
theorem mk_trackBraid_eq (T : Track n) {L L' : ℝ} (h : T.len ≤ L) (h' : T.len ≤ L') :
    PlaneBraidGroup.mk (trackBraid T L h) = PlaneBraidGroup.mk (trackBraid T L' h') := by
  refine PlaneBraidGroup.mk_eq_mk_iff.2 ⟨fun p x => Complex.equivRealProdCLM.symm
    (T.point p (x.2 * ((1 - x.1) * L + x.1 * L'))), fun p => ?_, fun s => ?_, ?_, ?_⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp
      ((T.contDiff p).continuous.comp (by fun_prop))
  · exact isStrandFamily_trackStrand T
      (show T.len ≤ (1 - s) * L + s * L' by nlinarith [s.2.1, s.2.2])
  · simp only [Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · simp only [Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
    rfl

/-- The class of two tracks in a row does not depend on the time at which the second starts. -/
private theorem mk_trackBraid_appendAt_eq {d d' L : ℝ} (hd : T.len ≤ d) (hd' : T.len ≤ d')
    (h : d + S.len ≤ L) (h' : d' + S.len ≤ L) :
    PlaneBraidGroup.mk (trackBraid (T.appendAt S d hd) L h) =
      PlaneBraidGroup.mk (trackBraid (T.appendAt S d' hd') L h') := by
  have hs : ∀ s : I, T.len ≤ (1 - s) * d + s * d' := fun s => by nlinarith [s.2.1, s.2.2]
  refine PlaneBraidGroup.mk_eq_mk_iff.2 ⟨fun p x => Complex.equivRealProdCLM.symm
    ((T.appendAt S _ (hs x.1)).point p (x.2 * L)), fun p => ?_, fun s => ?_, ?_, ?_⟩
  · have hT := (T.contDiff p).continuous
    have hS := (S.contDiff (T.perm p)).continuous
    simp only [Track.appendAt]
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  · exact isStrandFamily_trackStrand (T.appendAt S _ (hs s))
      (show (1 - s) * d + s * d' + S.len ≤ L by nlinarith [s.2.1, s.2.2])
  · simp only [Track.appendAt, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    rfl
  · simp only [Track.appendAt, Icc.coe_one, sub_self, one_mul, zero_mul, zero_add]
    rfl

/-- In the group of geometric braids, the class of the track that runs `S` after `T` is the
product of the class of `T` and the class of `S`, whatever the times given to them. -/
theorem mk_trackBraid_appendAt {d L a b : ℝ} (hd : T.len ≤ d) (h : d + S.len ≤ L)
    (ha : T.len ≤ a) (hb : S.len ≤ b) :
    PlaneBraidGroup.mk (trackBraid (T.appendAt S d hd) L h) =
      PlaneBraidGroup.mk (trackBraid T a ha) * PlaneBraidGroup.mk (trackBraid S b hb) := by
  set D := max d S.len with hD
  have hdD : d ≤ D := le_max_left _ _
  have hSD : S.len ≤ D := le_max_right _ _
  rw [mk_trackBraid_eq T ha (hd.trans hdD), mk_trackBraid_eq S hb hSD, PlaneBraidGroup.mk_mul_mk,
    ← trackBraid_appendAt (hd.trans hdD) hSD,
    mk_trackBraid_eq (T.appendAt S d hd) h (show d + S.len ≤ 2 * D by linarith)]
  exact mk_trackBraid_appendAt_eq _ _ _ _

end Published3.Links

end
