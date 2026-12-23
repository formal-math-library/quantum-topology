import Canon.Bridge.Proofs.Braid.Pure
import Canon.Bridge.Proofs.Knot.BrunnianBox
import Canon.Lemmas.Braid.ShortCircuitArc.Isotopic
import Canon.Lemmas.Braid.ShortCircuitGamma
import Canon.Lemmas.Braid.ShortCircuitStabilise
import Canon.Lemmas.Braid.ShortCircuitWord
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.ClosureReplacement
import Canon.Other.Proofs.Lemmas.FiniteType.ShortCircuit.LongWords

/-!
# Two forms of the short-circuit closure

The short-circuit closure of a pure braid on `2k + 1` strands is read off from a Gauss diagram in
one form, and in the other it is a knot that meets the box of the braid in the geometric braid and
runs outside the box in the plane of the picture. The knot through the strands in turn, which the
diagram represents, is in this position for straight strands; putting the braid in the place of the
straight strands keeps the position.

## Main results

* `Published3.Links.ShortCircuitClosure.exists_inPosition`: the knot through the strands of a pure
  word is isotopic to one in short-circuit position for the word.
* `Published3.Links.ShortCircuitClosure.isKnotShortCircuitClosure_iff`: the two forms agree.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Real

namespace Published3.Links.ShortCircuitClosure

open Canon (SnakeCurve.x SnakeCurve.z BraidWord)
open Canon.BraidGroup (toPerm ofWord)
open Canon.BraidWord.Snake
open Braid (braidBox geometricBraid)
open Braid.IsShortCircuitClosure (InPosition RunsOutside)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ}

/-- The empty word is pure. -/
private theorem pure_nil : toPerm (ofWord ([] : BraidWord (2 * k + 1))) = 1 := by
  simp [ofWord]

/-- The knot through the strands of a pure word, in period `2π` and moved by one to the left. -/
theorem exists_snake (w : BraidWord (2 * k + 1)) (hw : toPerm (ofWord w) = 1) :
    ∃ L : Knot.Link 𝓘(ℝ, V) V 1, L.toPeriodOneKnot.type = (knot w hw).type ∧
      ∀ t, L 0 t = loop w ((2 * π)⁻¹ * t) + !₂[-1, 0, 0] := by
  obtain ⟨L, hL, hLc⟩ := Knot.Link.exists_type_toPeriodOneKnot (knot w hw)
  refine ⟨L.translateBy !₂[-1, 0, 0] 1, ?_, fun t => ?_⟩
  · rw [← hL]
    exact Knot.Link.type_toPeriodOneKnot_eq_iff.2 (L.isotopicB_translateBy _).symm
  · change L 0 t + (1 : ℝ) • _ = _
    rw [hLc, one_smul]
    rfl

/-! ### Straight strands -/

/-- The curve through straight strands lies in the plane of the picture. -/
theorem point_nil {T : ℝ} (h₀ : -3 / 10 ≤ T) (h₁ : T < 2 * k + 2 - 3 / 10) :
    point ([] : BraidWord (2 * k + 1)) T = !₂[SnakeCurve.x k T, 0, SnakeCurve.z k T] := by
  rcases point_cases [] pure_nil h₀ h₁ with ⟨p, hp, -, e⟩ | ⟨e, -, -⟩
  · have hp' := abs_lt.1 hp
    rw [e, BraidWord.strand_nil, Canon.SnakeCurve.x_pass (j := (p : ℕ)) (by omega) (by linarith)
      (Or.inl (by linarith))]
  · exact e

/-- The parameter, in period `2π`, at the time `T` of the curve through the strands. -/
def clock (k : ℕ) (T : ℝ) : ℝ := 2 * π * ((T + 3 / 10) / (2 * k + 2))

/-- Every parameter is that of a time. -/
theorem exists_clock_eq (k : ℕ) (t : ℝ) : ∃ T, clock k T = t :=
  ⟨(2 * π)⁻¹ * t * (2 * k + 2) - 3 / 10, by
    have : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    rw [clock, sub_add_cancel, mul_div_cancel_right₀ _ this, mul_inv_cancel_left₀ (by positivity)]⟩

/-- The parameter increases with the time. -/
theorem clock_lt_clock {T T' : ℝ} : clock k T < clock k T' ↔ T < T' := by
  have h₁ : (0 : ℝ) < 2 * π := by positivity
  have h₂ : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  rw [clock, clock, mul_lt_mul_iff_right₀ h₁, div_lt_div_iff_of_pos_right h₂, add_lt_add_iff_right]

variable {L : Knot.Link 𝓘(ℝ, V) V 1}

/-- A knot runs outside a set between two times. -/
theorem runsOutside_of_clock {B : Set V} {P Q : V} {T₁ T₂ : ℝ} (h : T₁ < T₂)
    (h₁ : L 0 (clock k T₁) = P) (h₂ : L 0 (clock k T₂) = Q)
    (hB : ∀ T, T₁ < T → T < T₂ → L 0 (clock k T) ∉ B) : RunsOutside L B P Q :=
  ⟨_, _, clock_lt_clock.2 h, h₁, h₂, fun u hu => by
    obtain ⟨T, rfl⟩ := exists_clock_eq k u
    exact hB T (clock_lt_clock.1 hu.1) (clock_lt_clock.1 hu.2)⟩

/-- The height at which the strand `p` is joined to the next one. -/
theorem z_notMem_turn {p : ℕ} (hp : p < 2 * k) {e T : ℝ} (he : e = if Even p then 0 else 1)
    (h₁ : passTime (⟨p, by omega⟩ : Fin (2 * k + 1)) e < T)
    (h₂ : T < passTime (⟨p + 1, by omega⟩ : Fin (2 * k + 1)) e) :
    SnakeCurve.z k T ∉ Icc (0 : ℝ) 1 := by
  have he' : e ∈ Icc (0 : ℝ) 1 := by rw [he]; split_ifs <;> simp
  intro hz
  have hb₁ := abs_lt.1 (abs_passTime_sub_lt (⟨p, by omega⟩ : Fin (2 * k + 1)) he')
  have hb₂ := abs_lt.1 (abs_passTime_sub_lt (⟨p + 1, by omega⟩ : Fin (2 * k + 1)) he')
  have hz₁ := z_passTime (⟨p, by omega⟩ : Fin (2 * k + 1)) he'
  have hz₂ := z_passTime (⟨p + 1, by omega⟩ : Fin (2 * k + 1)) he'
  simp only [Nat.cast_add, Nat.cast_one] at hb₁ hb₂
  have hpk : (p : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  obtain ⟨j, -, hT⟩ := Canon.SnakeCurve.mem_pass_of_z_mem (k := k) (T := T) (by linarith)
    (by linarith) hz
  rw [abs_lt] at hT
  have hj₁ : (p : ℝ) < j + 1 := by linarith
  have hj₂ : (j : ℝ) < p + 2 := by linarith
  have hj : j = p ∨ j = p + 1 := by
    have := (by exact_mod_cast hj₁ : p < j + 1)
    have := (by exact_mod_cast hj₂ : j < p + 2)
    omega
  have hpow : (-1 : ℝ) ^ p = if Even p then 1 else -1 := by
    split_ifs with h
    · exact h.neg_one_pow
    · exact (Nat.not_even_iff_odd.1 h).neg_one_pow
  rcases hj with rfl | rfl
  · have h := Canon.SnakeCurve.z_lt_z_pass (k := k) (j := j) hp.le (by linarith) h₁
      (Or.inl (by linarith))
    rw [hz₁, hpow, he] at h
    split_ifs at h <;> linarith [hz.1, hz.2]
  · push_cast at hT
    have h := Canon.SnakeCurve.z_lt_z_pass (k := k) (j := p + 1) hp (by push_cast; linarith) h₂
      (Or.inl (by push_cast; linarith))
    rw [hz₂, pow_succ, hpow, he] at h
    split_ifs at h <;> linarith [hz.1, hz.2]

section Straight

variable (hL : ∀ t, L 0 t = loop ([] : BraidWord (2 * k + 1)) ((2 * π)⁻¹ * t) + !₂[-1, 0, 0])
include hL

/-- The knot through straight strands at a time. -/
theorem apply_clock {T : ℝ} (h₀ : -3 / 10 ≤ T) (h₁ : T < 2 * k + 2 - 3 / 10) :
    L 0 (clock k T) = !₂[SnakeCurve.x k T - 1, 0, SnakeCurve.z k T] := by
  rw [hL, clock, inv_mul_cancel_left₀ (by positivity), loop, exists_time_eq ⟨h₀, h₁⟩,
    point_nil h₀ h₁]
  ext i
  fin_cases i <;> simp [sub_eq_add_neg]

/-- The knot through straight strands at a time of the next period. -/
theorem apply_clock_add {T : ℝ} (h₀ : -3 / 10 ≤ T) (h₁ : T < 2 * k + 2 - 3 / 10) :
    L 0 (clock k (T + (2 * k + 2))) = !₂[SnakeCurve.x k T - 1, 0, SnakeCurve.z k T] := by
  rw [← apply_clock hL h₀ h₁, ← L.periodic 0 (clock k T)]
  congr 1
  have : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  rw [clock, clock]
  field_simp
  ring

/-- The knot through straight strands is somewhere within the first period. -/
theorem exists_time (t : ℝ) : ∃ T : ℝ, -3 / 10 ≤ T ∧ T < 2 * k + 2 - 3 / 10 ∧
    L 0 t = !₂[SnakeCurve.x k T - 1, 0, SnakeCurve.z k T] := by
  have h := time_mem k ((2 * π)⁻¹ * t)
  refine ⟨_, h.1, h.2, ?_⟩
  rw [hL, loop, point_nil h.1 h.2]
  ext i
  fin_cases i <;> simp [sub_eq_add_neg]

/-- At a height of the box the knot through straight strands is on a strand. -/
theorem apply_passTime (p : Fin (2 * k + 1)) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    L 0 (clock k (passTime p h)) = !₂[(p : ℝ), 0, h] := by
  have hb := abs_lt.1 (abs_passTime_sub_lt p hh)
  obtain ⟨h₀, h₁⟩ := passTime_mem p hh
  rw [apply_clock hL h₀ h₁, z_passTime p hh, Canon.SnakeCurve.x_pass (j := (p : ℕ)) (by omega)
    (by linarith) (Or.inl (by linarith)), add_sub_cancel_right]

/-- The knot through straight strands is in short-circuit position for the empty word. -/
theorem inPosition_nil : InPosition ([] : BraidWord (2 * k + 1)) L := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨Subset.antisymm ?_ ?_, ?_, fun j hj => ?_, fun j hj => ?_, ?_⟩
  · rintro _ ⟨hp, hb⟩
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨T, h₀, h₁, e⟩ := exists_time hL t
    rw [e] at hb ⊢
    obtain ⟨hx, -, -, -, hz₀, hz₁⟩ := hb
    simp only [Matrix.cons_val_zero, Matrix.cons_val] at hx hz₀ hz₁
    obtain ⟨j, hj, hT⟩ := Canon.SnakeCurve.mem_pass_of_z_mem h₀ h₁ ⟨hz₀, hz₁⟩
    rw [abs_lt] at hT
    rcases hj.lt_or_eq with hlt | rfl
    · refine ⟨⟨j, hlt⟩, 1 - SnakeCurve.z k T, by linarith, by linarith, ?_⟩
      rw [Canon.SnakeCurve.x_pass (j := j) (by omega) (by linarith) (Or.inl (by linarith)),
        Braid.strand_nil]
      simp
    · push_cast at hT
      rw [Canon.SnakeCurve.x_right (by linarith)] at hx
      norm_num at hx
  · rintro _ ⟨p, s, hs₀, hs₁, rfl⟩
    have hp : ((p : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast Nat.lt_succ_iff.1 p.isLt
    have hp0 : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg _
    have hs : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [Braid.strand_nil]
    refine ⟨Knot.Link.mem_carrier.2 ⟨0, _, (apply_passTime hL p hs).trans (by simp)⟩, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  · intro p hp _
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain ⟨T, -, -, e⟩ := exists_time hL t
    rw [e]
    simp
  · have e : (1 : ℝ) = if Even (2 * j + 1) then 0 else 1 := by simp
    have hb₁ := abs_lt.1 (abs_passTime_sub_lt (⟨2 * j + 1, by omega⟩ : Fin (2 * k + 1)) h1)
    have hb₂ := abs_lt.1 (abs_passTime_sub_lt (⟨2 * j + 1 + 1, by omega⟩ : Fin (2 * k + 1)) h1)
    push_cast at hb₁ hb₂
    have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine runsOutside_of_clock (k := k)
      (T₁ := passTime (⟨2 * j + 1, by omega⟩ : Fin (2 * k + 1)) 1)
      (T₂ := passTime (⟨2 * j + 1 + 1, by omega⟩ : Fin (2 * k + 1)) 1) (by linarith)
      ((apply_passTime hL ⟨2 * j + 1, by omega⟩ h1).trans (by simp))
      ((apply_passTime hL ⟨2 * j + 1 + 1, by omega⟩ h1).trans (by push_cast; ring_nf))
      fun T hT₁ hT₂ hb => z_notMem_turn (by omega) e hT₁ hT₂ ?_
    rw [apply_clock hL (by linarith) (by linarith)] at hb
    exact ⟨by simpa using hb.2.2.2.2.1, by simpa using hb.2.2.2.2.2⟩
  · have e : (0 : ℝ) = if Even (2 * j) then 0 else 1 := by simp
    have hb₁ := abs_lt.1 (abs_passTime_sub_lt (⟨2 * j, by omega⟩ : Fin (2 * k + 1)) h0)
    have hb₂ := abs_lt.1 (abs_passTime_sub_lt (⟨2 * j + 1, by omega⟩ : Fin (2 * k + 1)) h0)
    push_cast at hb₁ hb₂
    have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine runsOutside_of_clock (k := k)
      (T₁ := passTime (⟨2 * j, by omega⟩ : Fin (2 * k + 1)) 0)
      (T₂ := passTime (⟨2 * j + 1, by omega⟩ : Fin (2 * k + 1)) 0) (by linarith)
      ((apply_passTime hL ⟨2 * j, by omega⟩ h0).trans (by simp))
      ((apply_passTime hL ⟨2 * j + 1, by omega⟩ h0).trans (by simp))
      fun T hT₁ hT₂ hb => z_notMem_turn (by omega) e hT₁ hT₂ ?_
    rw [apply_clock hL (by linarith) (by linarith)] at hb
    exact ⟨by simpa using hb.2.2.2.2.1, by simpa using hb.2.2.2.2.2⟩
  · have hb₁ := abs_lt.1 (abs_passTime_sub_lt (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) h0)
    have hb₂ := abs_lt.1 (abs_passTime_sub_lt (⟨0, by omega⟩ : Fin (2 * k + 1)) h1)
    have hm := passTime_mem (⟨0, by omega⟩ : Fin (2 * k + 1)) h1
    push_cast at hb₁ hb₂
    refine runsOutside_of_clock (k := k)
      (T₁ := passTime (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) 0)
      (T₂ := passTime (⟨0, by omega⟩ : Fin (2 * k + 1)) 1 + (2 * k + 2)) (by linarith)
      ((apply_passTime hL ⟨2 * k, by omega⟩ h0).trans (by simp)) ?_ fun T hT₁ hT₂ hb => ?_
    · rw [apply_clock_add hL hm.1 hm.2, ← apply_clock hL hm.1 hm.2, apply_passTime hL _ h1]
      simp
    · rcases lt_or_ge T (2 * k + 2 - 3 / 10) with hlt | hge
      · rw [apply_clock hL (by linarith) hlt] at hb
        obtain ⟨hx, -, -, -, hz₀, hz₁⟩ := hb
        simp only [Matrix.cons_val_zero, Matrix.cons_val] at hx hz₀ hz₁
        obtain ⟨j, hj, hT⟩ := Canon.SnakeCurve.mem_pass_of_z_mem (by linarith) hlt ⟨hz₀, hz₁⟩
        rw [abs_lt] at hT
        have hj₁ : (2 * k : ℝ) < j + 1 := by linarith
        have hj₂ : 2 * k < j + 1 := by exact_mod_cast hj₁
        rcases (by omega : j = 2 * k ∨ j = 2 * k + 1) with rfl | rfl
        · push_cast at hT
          have h := Canon.SnakeCurve.z_lt_z_pass (k := k) (j := 2 * k) le_rfl
            (by push_cast; linarith) hT₁ (Or.inl (by push_cast; linarith))
          rw [z_passTime _ h0] at h
          simp only [even_two_mul, Even.neg_pow, one_pow, mul_zero, one_mul] at h
          linarith
        · push_cast at hT
          rw [Canon.SnakeCurve.x_right (by linarith)] at hx
          norm_num at hx
      · obtain ⟨S, rfl⟩ : ∃ S, T = S + (2 * k + 2) := ⟨T - (2 * k + 2), by ring⟩
        rw [apply_clock_add hL (by linarith) (by linarith)] at hb
        obtain ⟨-, -, -, -, hz₀, hz₁⟩ := hb
        simp only [Matrix.cons_val] at hz₀ hz₁
        obtain ⟨j, hj, hT⟩ := Canon.SnakeCurve.mem_pass_of_z_mem (k := k) (T := S) (by linarith)
          (by linarith) ⟨hz₀, hz₁⟩
        rw [abs_lt] at hT
        have hj₁ : (j : ℝ) < 1 := by linarith
        obtain rfl : j = 0 := by
          have : j < 1 := by exact_mod_cast hj₁
          omega
        push_cast at hT
        have h := Canon.SnakeCurve.z_lt_z_pass (k := k) (j := 0) (Nat.zero_le _)
          (by push_cast; linarith)
          (show S < passTime (⟨0, by omega⟩ : Fin (2 * k + 1)) 1 by linarith)
          (Or.inl (by push_cast; linarith))
        rw [z_passTime _ h1] at h
        simp only [pow_zero, one_mul] at h
        linarith

end Straight

/-! ### Any pure braid -/

open Knot.IsGoussarovMove (drawingHomotopy) in
/-- The knot through the strands of a pure word is isotopic to a knot in short-circuit position for
the word. -/
theorem exists_inPosition {w : BraidWord (2 * k + 1)} (hw : toPerm (ofWord w) = 1) :
    ∃ K : Knot.Link 𝓘(ℝ, V) V 1, InPosition w K ∧ K.toPeriodOneKnot.type = (knot w hw).type := by
  obtain ⟨L₀, -, h₀⟩ := exists_snake ([] : BraidWord (2 * k + 1)) pure_nil
  obtain ⟨L, hL, hLc⟩ := exists_snake w hw
  have hpos := inPosition_nil h₀
  have hsp : Braid.strandPerm w = 1 := Equiv.ext fun p => by
    rw [Knot.IsGoussarovMove.strandPerm_apply_eq, hw, inv_one]
  have hperm : Braid.strandPerm w = Braid.strandPerm ([] : BraidWord (2 * k + 1)) := by
    rw [hsp, Braid.strandPerm_nil]
  have hΓ := Knot.IsGoussarovMove.isBraidFamily_drawingHomotopy hsp
  have hemb : ∀ u, Vassiliev.IsEmbCurve (Braid.BoxFamily.curve L₀ [] (drawingHomotopy w) u) :=
    fun u => Braid.BoxFamily.isEmbCurve_curve hpos.1 hΓ (mem_univ u) fun s p q h =>
      Knot.IsGoussarovMove.eq_of_mix_eq w (smoothTransition.nonneg u) (smoothTransition.le_one u)
        _ h
  have hW := Braid.BoxFamily.isEmbCurve_wordCurve hpos.1 hperm
  refine ⟨hW.link, (hpos.of_wordCurve Braid.strandPerm_nil hsp fun t =>
    Vassiliev.IsEmbCurve.link_apply hW 0 t).1, ?_⟩
  rw [← hL, Knot.Link.type_toPeriodOneKnot_eq_iff]
  refine ⟨fun u => (hemb u).link, fun i => ?_, Knot.Link.ext fun i t => ?_,
    Knot.Link.ext fun i t => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (Braid.BoxFamily.contDiff_curve hpos.1 hΓ).contMDiff
  · change Braid.BoxFamily.curve L₀ _ (drawingHomotopy w) 0 t = Braid.BoxFamily.wordCurve L₀ _ w t
    exact congrFun (Braid.BoxFamily.curve_congr fun k s => by
      simp [drawingHomotopy, smoothTransition.zero_of_nonpos le_rfl]) t
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    change Braid.BoxFamily.curve L₀ _ (drawingHomotopy w) 1 t = L 0 t
    obtain ⟨hT₀, hT₁⟩ := time_mem k ((2 * π)⁻¹ * t)
    have e₀ := h₀ t
    rw [loop, point_nil hT₀ hT₁] at e₀
    rw [hLc, loop]
    rcases point_cases w hw hT₀ hT₁ with ⟨p, hp, hz, e⟩ | ⟨e, hn, -⟩
    · have hp' := abs_lt.1 hp
      rw [Canon.SnakeCurve.x_pass (j := (p : ℕ)) (by omega) (by linarith)
        (Or.inl (by linarith))] at e₀
      have e₂ : L₀ 0 t 2 = SnakeCurve.z k (time k ((2 * π)⁻¹ * t)) := by rw [e₀]; simp
      have hpt : L₀ 0 t = Braid.Traversal.point ([] : BraidWord (2 * k + 1)) p (1 - L₀ 0 t 2) := by
        rw [e₂, e₀]
        ext i
        fin_cases i <;> simp [Braid.Traversal.point]
      rw [Braid.BoxFamily.curve_of_eq_point _ _ hpt, e₂, e]
      ext i
      fin_cases i <;> simp [drawingHomotopy, smoothTransition.one_of_one_le le_rfl,
        Knot.IsGoussarovMove.bumpStrand, BraidWord.strand, sub_eq_add_neg]
    · rw [Braid.BoxFamily.curve_of_notMem hΓ, e₀, e]
      intro hb
      rw [e₀] at hb
      refine hn ?_
      rw [e]
      obtain ⟨h1, h2, -, -, h5, h6⟩ := hb
      simp at h1 h2 h5 h6
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith

open Braid.InfinitePureBraidGroup Braid.IsShortCircuitClosure in
/-- Two closures of one element of the union of the pure braid groups are isotopic. -/
theorem isotopicB_of_isShortCircuitClosure {x : Braid.InfinitePureBraidGroup}
    {K₁ K₂ : Knot.Link 𝓘(ℝ, V) V 1} (h₁ : Braid.IsShortCircuitClosure x K₁)
    (h₂ : Braid.IsShortCircuitClosure x K₂) : K₁.IsotopicB K₂ := by
  obtain ⟨a, w₁, hw₁, e₁, k₁, hi₁, hp₁⟩ := h₁
  obtain ⟨b, w₂, hw₂, e₂, k₂, hi₂, hp₂⟩ := h₂
  wlog hab : a ≤ b generalizing a b w₁ w₂ k₁ k₂ K₁ K₂
  · exact (this b w₂ hw₂ e₂ k₂ hi₂ hp₂ a w₁ hw₁ e₁ k₁ hi₁ hp₁ (le_of_not_ge hab)).symm
  have e : stabiliseLE hab ⟨_, hw₁⟩ = ⟨_, hw₂⟩ :=
    DirectLimit.mk_injective (f := fun _ _ h => stabiliseLE h)
      (fun _ _ h => injective_stabiliseLE h) b
      ((of_apply_stabiliseLE hab _).trans (e₁.trans e₂.symm))
  obtain ⟨u, hnat, hu⟩ := exists_word_stabiliseLE hab w₁ hw₁
  rw [e] at hu
  obtain ⟨K', hiso, hK'⟩ := hp₂.exists_isotopic_of_mk_eq hu.symm
  exact (hi₁.symm.trans (hp₁.isotopic hw₁ (hK'.of_natWord_eq hab hnat))).trans
    (hiso.symm.trans hi₂)

open Braid.InfinitePureBraidGroup Canon.BraidGroup Canon.SlicedTangle in
/-- A knot is a closure of the trivial braid exactly when it has the word of one circle. -/
theorem isKnotShortCircuitClosure_one_iff (k : ℕ) {K : Canon.Knot} :
    IsKnotShortCircuitClosure (1 : Canon.BraidGroup (2 * k + 1)) K ↔ K.HasWord (closeLong []) := by
  rw [Canon.BraidGroup.isKnotShortCircuitClosure_iff (one_mem _)]
  constructor
  · rintro ⟨w, hw, hK⟩
    exact hK.congr (plainIsotopic_closeLong ((plainIsotopic_shortCircuitWord_congr
      (hw ▸ one_mem _) (hw.trans ofWord_nil.symm)).trans (plainIsotopic_shortCircuitWord_nil k)))
  · exact fun hK => ⟨[], ofWord_nil,
      hK.congr (plainIsotopic_closeLong (plainIsotopic_shortCircuitWord_nil k)).symm⟩

open Braid.InfinitePureBraidGroup Canon.BraidGroup in
/-- The two forms of the short-circuit closure agree: a knot is the closure of a pure braid on
`2k + 1` strands by its Gauss diagram exactly when it is the closure of the braid in the union of
the pure braid groups. -/
theorem isKnotShortCircuitClosure_iff (β : ↥(Braid.PureBraidGroup (2 * k + 1)))
    (L : Knot.Link 𝓘(ℝ, V) V 1) :
    IsKnotShortCircuitClosure (Bridge.Braid.groupEquiv (2 * k + 1) β) L.toPeriodOneKnot ↔
      Braid.IsShortCircuitClosure (of k β) L := by
  -- more than one strand
  have key : ∀ (k : ℕ) (β : ↥(Braid.PureBraidGroup (2 * k + 1))), 0 < k →
      (IsKnotShortCircuitClosure (Bridge.Braid.groupEquiv (2 * k + 1) β) L.toPeriodOneKnot ↔
        Braid.IsShortCircuitClosure (of k β) L) := by
    intro k β hk
    obtain ⟨w, hne, hw⟩ := Canon.GammaEquiv.exists_ne_nil_ofWord_eq
      (Bridge.Braid.groupEquiv (2 * k + 1) β) ⟨0, by omega⟩
    have hβ : Braid.BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) = β :=
      (Bridge.Braid.groupEquiv (2 * k + 1)).injective ((Braid.groupEquiv_mk w).trans hw)
    have hpure : toPerm (ofWord w) = 1 := by
      rw [hw, Braid.toPerm_groupEquiv]
      exact β.2
    obtain ⟨K, hpos, hK⟩ := exists_inPosition hpure
    have hcl : Braid.IsShortCircuitClosure (of k β) K :=
      ⟨k, w, hβ ▸ β.2, congrArg (of k) (Subtype.ext hβ), K, .refl K, hpos⟩
    have hiff : Braid.IsShortCircuitClosure (of k β) L ↔ K.IsotopicB L := by
      refine ⟨isotopicB_of_isShortCircuitClosure hcl, fun h => ?_⟩
      obtain ⟨j, u, hu, e, K₀, h₀, hpos₀⟩ := hcl
      exact ⟨j, u, hu, e, K₀, h₀.trans h, hpos₀⟩
    rw [hiff, ← Knot.Link.type_toPeriodOneKnot_eq_iff, hK, ← hw]
    refine ⟨fun h => (type_eq_of_isKnotShortCircuitClosure hne hpure h).symm, fun h =>
      ⟨hpure, w, rfl, ?_⟩⟩
    exact (Canon.LinkDiagram.represents_iff_of_isIsotopic (Canon.Knot.type_eq_iff.1 h)).1
      (represents_knot w hpure hne)
  rcases k.eq_zero_or_pos with rfl | hk
  · have : Subsingleton (Braid.BraidGroup (2 * 0 + 1)) :=
      Braid.BraidGroup.subsingleton_of_le_one (by norm_num)
    have hβ : β = 1 := Subtype.ext (Subsingleton.elim _ _)
    rw [hβ, map_one, ← map_one (of 1), ← key 1 1 one_pos]
    simp only [Subgroup.coe_one, map_one]
    rw [isKnotShortCircuitClosure_one_iff, isKnotShortCircuitClosure_one_iff]
  · exact key k β hk

end Published3.Links.ShortCircuitClosure
