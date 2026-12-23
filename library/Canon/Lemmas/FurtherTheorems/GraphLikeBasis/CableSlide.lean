/-
The strands of a cable slid apart into two cables.
-/
import Canon.Lemmas.Analysis.IncreasingPieces
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Flat

/-!
# Two cables side by side

## Main definitions

* `FurtherTheorems.GraphLikeBasis.IsCableSlide`: an increasing map of the line which carries the
  strands of a cable to those of two cables side by side.

## Main statements

* `FurtherTheorems.GraphLikeBasis.exists_isCableSlide`: it exists.
-/

open Set Skein
open FurtherTheory.ColouredRelUnique (cableStrand_mem_Ioo)
open scoped ContDiff

namespace FurtherTheorems.GraphLikeBasis

/-- The strands of a cable are ordered. -/
theorem cableStrand_lt {n : ℕ} {k k' : Fin n} (h : k < k') :
    cableStrand n k 1 < cableStrand n k' (-1) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 k.pos
  have hk : ((k : ℕ) : ℝ) + 1 ≤ (k' : ℕ) := by exact_mod_cast h
  have e : cableStrand n k' (-1) - cableStrand n k 1 = (2 * ((k' : ℕ) - (k : ℕ) : ℝ) - 1) / n := by
    simp only [cableStrand, cableCentre]
    field_simp
    ring
  rw [← sub_pos, e]
  exact div_pos (by linarith) hn

/-- The increasing map `φ` of the line slides the strands of a cable on the left quarter of the
interval apart: the first `a` of them become a cable there, and the last `b` one on the right. -/
structure IsCableSlide (a b : ℕ) (φ : ℝ → ℝ) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- Its derivative is positive. -/
  deriv_pos : ∀ t, 0 < deriv φ t
  /-- It is the identity to the left of the cable. -/
  eq_self : ∀ t ≤ -(3 / 4), φ t = t
  /-- The places of the cable go to those of the two. -/
  eq_quarter : φ (-(1 / 4)) = 3 / 4
  /-- The end of the interval is fixed. -/
  eq_one : φ 1 = 1
  /-- The first strands become a cable on the left. -/
  left : ∀ (k : Fin a), ∀ t ∈ Icc (-1 : ℝ) 1,
    φ ((cableStrand (a + b) (k.castAdd b) t - 2) / 4) = (cableStrand a k t - 2) / 4
  /-- The last strands become a cable on the right. -/
  right : ∀ (k : Fin b), ∀ t ∈ Icc (-1 : ℝ) 1,
    φ ((cableStrand (a + b) (k.natAdd a) t - 2) / 4) = (cableStrand b k t + 2) / 4

/-- **Two cables side by side** are a cable slid along the line. -/
theorem exists_isCableSlide (a b : ℕ) : ∃ φ, IsCableSlide a b φ := by
  -- the new places of the strands
  let y : Fin (a + b) → ℝ → ℝ := Fin.addCases (fun k t => (cableStrand a k t - 2) / 4)
    fun k t => (cableStrand b k t + 2) / 4
  let w : Fin (a + b) → ℝ := Fin.addCases (fun _ => (1 / a : ℝ)) fun _ => 1 / b
  have hy : ∀ i t, y i t = y i 0 + t * w i / 8 := fun i t => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [y, w, Fin.addCases_left, cableStrand]
      ring
    · simp only [y, w, Fin.addCases_right, cableStrand]
      ring
  have hw : ∀ i, 0 < w i := fun i => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [w, Fin.addCases_left]
      exact one_div_pos.2 (Nat.cast_pos.2 k.pos)
    · simp only [w, Fin.addCases_right]
      exact one_div_pos.2 (Nat.cast_pos.2 k.pos)
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have h1' : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hymem : ∀ i, ∀ t, |t| ≤ 1 → y i t ∈ Ioo (-(3 / 4) : ℝ) (3 / 4) := fun i t ht => by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [y, Fin.addCases_left]
      have := cableStrand_mem_Ioo k ht
      constructor <;> linarith [this.1, this.2]
    · simp only [y, Fin.addCases_right]
      have := cableStrand_mem_Ioo k ht
      constructor <;> linarith [this.1, this.2]
  have hylt : ∀ i i', i < i' → y i 1 < y i' (-1) := fun i i' h => by
    induction i using Fin.addCases with
    | left k => induction i' using Fin.addCases with
      | left k' =>
        simp only [y, Fin.addCases_left]
        linarith [cableStrand_lt (show k < k' from h)]
      | right k' =>
        simp only [y, Fin.addCases_left, Fin.addCases_right]
        linarith [(cableStrand_mem_Ioo k h1).2, (cableStrand_mem_Ioo k' h1').1]
    | right k => induction i' using Fin.addCases with
      | left k' =>
        have h2 : a + (k : ℕ) < k' := h
        omega
      | right k' =>
        simp only [y, Fin.addCases_right]
        have h2 : a + (k : ℕ) < a + k' := h
        linarith [cableStrand_lt (show k < k' from Fin.lt_def.2 (by omega))]
  -- the old places
  let x : Fin (a + b) → ℝ → ℝ := fun i t => (cableStrand (a + b) i t - 2) / 4
  have hn : ∀ i : Fin (a + b), (0 : ℝ) < (a + b : ℕ) := fun i => Nat.cast_pos.2 i.pos
  have hx : ∀ i, ∀ t, |t| ≤ 1 → x i t ∈ Ioo (-(3 / 4) : ℝ) (-(1 / 4)) := fun i t ht => by
    have := cableStrand_mem_Ioo i ht
    constructor <;> simp only [x] <;> linarith [this.1, this.2]
  let A : Fin (a + b) → ℝ → ℝ := fun i s => y i 0 + (s - x i 0) * ((a + b : ℕ) * w i)
  have hA : ∀ i t, A i (x i t) = y i t := fun i t => by
    have := (hn i).ne'
    rw [hy i t]
    simp only [A, x, cableStrand]
    field_simp
    ring
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 + (t - 1) / 5) (1 / 5) t := fun t =>
    (((hasDerivAt_id t).sub_const _).div_const _).const_add _
  obtain ⟨φ, hφ, hφ', h₀, h₁, hval⟩ := Real.exists_increasing_pieces (A := A)
    (fun i => by fun_prop) (fun i t => by
      have h : HasDerivAt (A i) (1 * ((a + b : ℕ) * w i)) t :=
        (((hasDerivAt_id t).sub_const _).mul_const _).const_add _
      rw [h.deriv, one_mul]
      exact mul_pos (hn i) (hw i))
    (l := id) (r := fun t => 1 + (t - 1) / 5) contDiff_id (fun t => by simp) (by fun_prop)
    (fun t => by rw [(hd t).deriv]; norm_num)
    (u := fun i => x i (-1)) (v := fun i => x i 1) (c := -(3 / 4)) (d := -(1 / 4)) (by norm_num)
    (by norm_num)
    (fun i => by
      have := hn i
      simp only [x, cableStrand]
      gcongr
      norm_num)
    (fun i => ⟨(hx i _ h1').1, by rw [hA]; exact (hymem i _ h1').1⟩)
    (fun i => ⟨(hx i _ h1).2, by rw [hA]; exact (hymem i _ h1).2.trans_eq (by norm_num)⟩)
    (fun i i' h => ⟨by simp only [x]; linarith [cableStrand_lt h], by
      rw [hA, hA]; exact hylt i i' h⟩)
  have key : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, φ (x i t) = y i t := fun i t ht => by
    have := hn i
    rw [hval i _ ⟨?_, ?_⟩, hA]
    · simp only [x, cableStrand]
      gcongr
      exact ht.1
    · simp only [x, cableStrand]
      gcongr
      exact ht.2
  exact ⟨φ, hφ, hφ', h₀, (h₁ _ le_rfl).trans (by norm_num),
    (h₁ 1 (by norm_num)).trans (by norm_num),
    fun k t ht => (key _ t ht).trans (by simp only [y, Fin.addCases_left]),
    fun k t ht => (key _ t ht).trans (by simp only [y, Fin.addCases_right])⟩

end FurtherTheorems.GraphLikeBasis
