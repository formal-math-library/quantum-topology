/-
Framed points in general position are determined by their signs.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Frames
import Canon.FurtherTheorems.NormalTangle.Monoid
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The signs of framed points

Up to isotopy the last coordinates of the points of a framed `0`-tangle are distinct.  Then the
points have an order, and the tangle is determined up to isotopy by the sequence of the signs of
its points, the orientations of their bases.

## Main definitions

* `FurtherTheorems.FramedPoints.HasSigns`: the signs of a framed `0`-tangle whose points have distinct
  last coordinates.

## Main results

* `FurtherTheorems.FramedPoints.exists_hasSigns`: every framed `0`-tangle is isotopic to such a one.
* `FurtherTheorems.FramedPoints.HasSigns.isIsotopic`: tangles with the same signs are isotopic.
* `FurtherTheorems.FramedPoints.HasSigns.exists_equiv`: isotopic tangles have the same signs up to
  order, and on the line in the same order.
-/

open Set

namespace FurtherTheorems.FramedPoints

variable {k n m : ℕ} {S T : FramedPoints k} {c : Fin n → Bool} {d : Fin m → Bool}

/-- The points of `S`, in the order of their last coordinates, which are distinct, are positive or
negative as `c` says. -/
def HasSigns (S : FramedPoints k) (c : Fin n → Bool) : Prop :=
  ∃ p f, S.IsFamily p f ∧ StrictMono (fun a => p a (Fin.last k)) ∧ ∀ a, c a ↔ 0 < frameDet (f a)

/-- Up to isotopy the points of a framed `0`-tangle have distinct last coordinates. -/
theorem exists_hasSigns (S : FramedPoints k) :
    ∃ (n : ℕ) (c : Fin n → Bool) (T : FramedPoints k), S.IsIsotopic T ∧ T.HasSigns c := by
  classical
  have := Fintype.ofFinite S.carrier
  let e := (Fintype.equivFin S.carrier).symm
  let σ := Tuple.sort fun a => (e a).1 (Fin.last k)
  have hS := (isFamily_self S).comp_equiv (σ.trans e)
  have hp : Monotone fun a => (e (σ a)).1 (Fin.last k) :=
    Tuple.monotone_sort fun a => (e a).1 (Fin.last k)
  let h (a : Fin (Fintype.card S.carrier)) : ℝ := (a + 1) / (Fintype.card S.carrier + 1)
  have hh : StrictMono h := fun a b hab => by
    have : (a : ℝ) < b := by exact_mod_cast hab
    simp only [h]
    gcongr
  have hT := isFamily_ofFamily
    (p := fun a => mapCoord (Fin.last k) (fun _ => h a) (e (σ a)).1)
    (f := fun a => S.framing.frame (e (σ a))) (fun a b hab => hh.injective ?_)
    (fun a => mapCoord_mem_Ioo (fun _ _ => ?_) (hS.mem_Ioo a)) hS.linearIndependent
  · refine ⟨_, fun a => decide (0 < frameDet (S.framing.frame (e (σ a)))), _,
      hS.isIsotopic_slide hT (fun _ => rfl) (Fin.last k) (fun a j hj => mapCoord_of_ne hj _)
        fun a b _ hab => ?_, _, _, hT, fun a b hab => ?_, fun a => by simp⟩
    · simpa using hh (not_le.1 fun hba => (hp hba).not_gt hab)
    · simpa using hh hab
  · simpa using congrArg (fun x : EuclideanSpace ℝ (Fin (k + 1)) => x (Fin.last k)) hab
  · have : (a : ℝ) + 1 < Fintype.card S.carrier + 1 := by exact_mod_cast Nat.succ_lt_succ a.2
    exact ⟨by positivity, (div_lt_one (by positivity)).2 this⟩

namespace HasSigns

/-- Framed `0`-tangles with the same signs are isotopic. -/
theorem isIsotopic {c : Fin n → Bool} (hS : S.HasSigns c) (hT : T.HasSigns c) :
    S.IsIsotopic T := by
  obtain ⟨p, f, hS, hp, hf⟩ := hS
  obtain ⟨q, g, hT, hq, hg⟩ := hT
  have h : ∀ a, 0 < frameDet (f a) * frameDet (g a) := fun a => by
    have h1 := linearIndependent_iff_frameDet.1 (hS.linearIndependent a)
    have h2 := linearIndependent_iff_frameDet.1 (hT.linearIndependent a)
    have h3 : 0 < frameDet (f a) ↔ 0 < frameDet (g a) := by rw [← hf, ← hg]
    rcases h1.lt_or_gt with h1 | h1
    · exact mul_pos_of_neg_of_neg h1 ((not_lt.1 fun h2 => h1.not_gt (h3.2 h2)).lt_of_ne h2)
    · exact mul_pos h1 (h3.1 h1)
  choose γ hγ using fun a => exists_framePath (h a)
  refine IsFamily.isIsotopic (P := fun a t => (1 - (t : ℝ)) • p a + (t : ℝ) • q a)
    (F := fun a => γ a) (by simpa using hS) (by simpa using hT) (fun a => by fun_prop)
    (fun a => (γ a).continuous) fun t => ⟨_, isFamily_ofFamily
      (Function.Injective.of_comp (f := fun x => x (Fin.last k)) (StrictMono.injective ?_))
      (fun a j => ?_) fun a => hγ a t⟩
  · intro a b hab
    rcases eq_or_lt_of_le t.2.1 with h0 | h0
    · simpa [← h0] using hp hab
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hp hab).le (sub_nonneg.2 t.2.2))
        (mul_lt_mul_of_pos_left (hq hab) h0)
  · exact (convex_Ioo (0 : ℝ) 1) (hS.mem_Ioo a j) (hT.mem_Ioo a j) (sub_nonneg.2 t.2.2) t.2.1
      (sub_add_cancel _ _)

theorem empty (c : Fin 0 → Bool) : (empty k).HasSigns c :=
  ⟨_, _, (isFamily_empty _).comp_equiv finZeroEquiv, nofun, nofun⟩

theorem beside (hS : S.HasSigns c) (hT : T.HasSigns d) :
    (S.beside (Fin.last k) T).HasSigns (Fin.append c d) := by
  obtain ⟨p, f, hS, hp, hf⟩ := hS
  obtain ⟨q, g, hT, hq, hg⟩ := hT
  refine ⟨_, _, (hS.beside (Fin.last k) hT).comp_equiv finSumFinEquiv.symm, fun a b hab => ?_,
    fun a => ?_⟩
  · cases a using Fin.addCases with
    | left a =>
      cases b using Fin.addCases with
      | left b => simpa using div_lt_div_of_pos_right (hp (show a < b from hab)) two_pos
      | right b =>
        have h1 := (hS.mem_Ioo a (Fin.last k)).2
        have h2 := (hT.mem_Ioo b (Fin.last k)).1
        simp
        linarith
    | right a =>
      cases b using Fin.addCases with
      | left b =>
        have : n + (a : ℕ) < b := hab
        omega
      | right b =>
        have := hq (show a < b by simpa using hab)
        simp
        linarith
  · cases a using Fin.addCases <;> simp [hf, hg]

/-- Isotopic framed `0`-tangles have the same signs up to order, and in one dimension in the same
order. -/
theorem exists_equiv (hS : S.HasSigns c) (hT : T.HasSigns d) (h : S.IsIsotopic T) :
    ∃ σ : Fin n ≃ Fin m, (∀ a, d (σ a) = c a) ∧ (k = 0 → StrictMono σ) := by
  obtain ⟨p, f, ⟨e, he, hf'⟩, hp, hf⟩ := hS
  obtain ⟨q, g, ⟨l, hl, hg'⟩, hq, hg⟩ := hT
  obtain ⟨H⟩ := h
  refine ⟨e.trans (H.equiv.trans l.symm), fun a => ?_, ?_⟩
  · have h := frameDet_mul_pos (H.framePath (e a)) (H.linearIndependent_framePath _)
    rw [hf', ← l.apply_symm_apply (H.equiv (e a)), hg'] at h
    rw [Bool.eq_iff_iff, hf, hg]
    exact (pos_iff_pos_of_mul_pos h).symm
  · rintro rfl a b hab
    have h := mul_pos_of_continuous
      (g := fun t => H.path (e b) t (Fin.last 0) - H.path (e a) t (Fin.last 0)) (by fun_prop)
      fun t h0 => hab.ne' (e.injective (H.injective_path t (PiLp.ext fun j => by
        rw [show j = Fin.last 0 from Fin.fin_one_eq_zero j]
        exact sub_eq_zero.1 h0)))
    have h1 := hp hab
    simp only [Path.source, Path.target, he] at h h1
    refine hq.lt_iff_lt.1 ?_
    simp only [← hl, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact sub_pos.1 (pos_of_mul_pos_right h (sub_nonneg.2 h1.le))

end HasSigns

end FurtherTheorems.FramedPoints
