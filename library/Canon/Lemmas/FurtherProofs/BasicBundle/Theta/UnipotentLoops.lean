/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Theta.SlotExponential
import Canon.Lemmas.FurtherProofs.LaszloTheta.Fermions.Action
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Exponentials of nilpotent loops on frames

A linear map of the vectors of Laurent series which raises the weights of the coordinates, like the
loops of a root vector in a representation, is nilpotent.  The exponential of its action on the
forms on frames evaluates a form on the frame whose vectors, up to some power, are moved by the
exponential of the map.

## Main definitions

* `LaszloTheta.highPart`: the vectors without coordinates of small weight.
* `LaszloTheta.IsRaisingLoop`: the linear maps that raise weights.

## Main results

* `LaszloTheta.IsRaisingLoop.sum_frameAction_pow`: the exponential of the action.
-/

noncomputable section

open Function Module.End

namespace LaszloTheta

variable {b : Type*} {wt : b → ℕ}

/-- The vectors of Laurent series whose coordinates of weight less than `a` vanish. -/
def highPart (wt : b → ℕ) (a : ℕ) : Submodule ℂ (b → LaurentSeries ℂ) where
  carrier := {v | ∀ i, wt i < a → v i = 0}
  zero_mem' _ _ := rfl
  add_mem' hv hw i hi := by rw [Pi.add_apply, hv i hi, hw i hi, add_zero]
  smul_mem' c _ hv i hi := by rw [Pi.smul_apply, hv i hi, smul_zero]

theorem standardFrame_mem_highPart [DecidableEq b] (k : ℕ × b) :
    standardFrame k ∈ highPart wt (wt k.2) := fun i hi => by
  rw [standardFrame, Pi.single_apply, if_neg (by rintro rfl; exact lt_irrefl _ hi)]

/-- The linear map lowers orders by at most `q`, and raises the weights of the coordinates. -/
structure IsRaisingLoop (wt : b → ℕ) (q : ℕ)
    (X : Module.End ℂ (b → LaurentSeries ℂ)) : Prop where
  map_mem : ∀ n : ℤ, ∀ v ∈ regularSeries b n, X v ∈ regularSeries b (n - q)
  raises : ∀ a, ∀ v ∈ highPart wt a, X v ∈ highPart wt (a + 1)

namespace IsRaisingLoop

variable {q d : ℕ} {X : Module.End ℂ (b → LaurentSeries ℂ)} (hX : IsRaisingLoop wt q X)

include hX

theorem smul (c : ℂ) : IsRaisingLoop wt q (c • X) where
  map_mem n v hv := Submodule.smul_mem _ c (hX.map_mem n v hv)
  raises a v hv := Submodule.smul_mem _ c (hX.raises a v hv)

theorem pow_mem (j : ℕ) {a : ℕ} {v : b → LaurentSeries ℂ} (hv : v ∈ highPart wt a) :
    (X ^ j) v ∈ highPart wt (a + j) := by
  induction j with
  | zero => exact hv
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hX.raises _ _ ih

theorem pow_mem_regular (j : ℕ) {n : ℤ} {v : b → LaurentSeries ℂ} (hv : v ∈ regularSeries b n) :
    (X ^ j) v ∈ regularSeries b (n - j * q) := by
  induction j with
  | zero => simpa using hv
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    have := hX.map_mem _ _ ih
    rwa [sub_sub, ← add_one_mul, ← Nat.cast_succ] at this

/-- The linear map is nilpotent. -/
theorem pow_eq_zero (hd : ∀ i, wt i < d) : X ^ d = 0 :=
  LinearMap.ext fun v => funext fun i =>
    hX.pow_mem d (a := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) i (by simpa using hd i)

/-- The exponential less the identity raises weights. -/
theorem truncExp_sub_mem (hd : 0 < d) {a : ℕ} {v : b → LaurentSeries ℂ} (hv : v ∈ highPart wt a) :
    truncExp X d v - v ∈ highPart wt (a + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [truncExp_apply, Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, Module.End.one_apply, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ fun i hi => ?_
  exact hX.pow_mem (j + 1) hv i (by omega)

theorem truncExp_mem (hd : 0 < d) {a : ℕ} {v : b → LaurentSeries ℂ} (hv : v ∈ highPart wt a) :
    truncExp X d v ∈ highPart wt a := by
  rw [← sub_add_cancel (truncExp X d v) v]
  exact add_mem (fun i hi => hX.truncExp_sub_mem hd hv i (by omega)) hv

theorem truncExp_mem_regular {n : ℤ} {v : b → LaurentSeries ℂ} (hv : v ∈ regularSeries b n) :
    truncExp X d v ∈ regularSeries b (n - d * q) := by
  rw [truncExp_apply]
  refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ fun i k hk => ?_
  refine hX.pow_mem_regular j hv i k (hk.trans_le ?_)
  have h : (j * q : ℤ) ≤ d * q := by
    exact_mod_cast Nat.mul_le_mul_right q (Finset.mem_range.1 hj).le
  linarith

theorem neg : IsRaisingLoop wt q (-X) := by
  rw [← neg_one_smul ℂ X]
  exact hX.smul (-1)

theorem truncExp_truncExp_neg (hd : ∀ i, wt i < d) (v : b → LaurentSeries ℂ) :
    truncExp X d (truncExp (-X) d v) = v := by
  have h (Y : Module.End ℂ (b → LaurentSeries ℂ)) (hY : IsRaisingLoop wt q Y) (v) :
      (Y ^ d) v = 0 := by rw [hY.pow_eq_zero hd]; rfl
  have key := locExp_locExp_neg (fun v => ⟨d, h X hX v⟩) (fun v => ⟨d, h _ hX.neg v⟩) v
  rwa [locExp_apply_eq_truncExp _ (h _ hX.neg v) le_rfl,
    locExp_apply_eq_truncExp _ (h X hX _) le_rfl] at key

variable [Fintype b] [DecidableEq b]

/-- A linear map that raises weights has trace zero. -/
theorem isLoopMap : IsLoopMap q X where
  map_mem := hX.map_mem
  sum_eq_zero j := Finset.sum_eq_zero fun c _ => by
    have h : X (standardFrame (j, c)) c = 0 :=
      hX.raises (wt c) _ (standardFrame_mem_highPart (j, c)) c (Nat.lt_succ_self _)
    change (X (standardFrame (j, c)) c).coeff j = 0
    rw [h]
    rfl

/-- A frame, moved by the exponential up to the power `m`. -/
def _root_.LaszloTheta.movedFrame (X : Module.End ℂ (b → LaurentSeries ℂ)) (d m : ℕ)
    (u : ℕ × b → b → LaurentSeries ℂ) : ℕ × b → b → LaurentSeries ℂ :=
  (window b m).piecewise (fun k => truncExp X d (u k)) u

omit hX in
theorem isStandardFrom_movedFrame {u : ℕ × b → b → LaurentSeries ℂ} {n m : ℕ}
    (hu : IsStandardFrom n u) (h : n ≤ m) : IsStandardFrom m (movedFrame X d m u) := fun k hk => by
  rw [movedFrame, Finset.piecewise_eq_of_notMem _ _ _ fun h' => not_lt.2 hk (mem_window.1 h'),
    hu k (h.trans hk)]

/-- A form vanishes on the moved frame when a standard vector is replaced by one of higher
weight. -/
theorem apply_update_movedFrame (hd : ∀ i, wt i < d)
    {α : (b → LaurentSeries ℂ) [⋀^ℕ × b]→ₗ[ℂ] ℂ} (hα : α ∈ frameForms b)
    {u : ℕ × b → b → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u)
    (hm : n + 2 * (d * q) ≤ m) {l : ℕ × b} (hl : m ≤ l.1) {v : b → LaurentSeries ℂ}
    (hv : v ∈ highPart wt (wt l.2 + 1)) (hv' : v ∈ regularSeries b (m - d * q)) :
    α (update (movedFrame X d m u) l v) = 0 := by
  have hd0 : 0 < d := Nat.zero_lt_of_lt (hd l.2)
  have hu' : IsStandardFrom m (movedFrame X d m u) :=
    isStandardFrom_movedFrame hu ((Nat.le_add_right _ _).trans hm)
  have hmz : (n : ℤ) ≤ m - d * q - d * q := by
    zify at hm
    linarith
  suffices key : ∀ t a, d ≤ a + t → wt l.2 < a → ∀ v ∈ highPart wt a,
      v ∈ regularSeries b (m - d * q) → α (update (movedFrame X d m u) l v) = 0 from
    key d _ (Nat.le_add_left _ _) (Nat.lt_succ_self _) v hv hv'
  intro t
  induction t with
  | zero =>
    intro a ha _ v hv _
    refine α.map_coord_zero l ?_
    rw [update_self]
    exact funext fun i => hv i ((hd i).trans_le ha)
  | succ t ih =>
    intro a ha hla v hv hv'
    have hw : truncExp (-X) d v ∈ highPart wt a := hX.neg.truncExp_mem hd0 hv
    have hw' : truncExp (-X) d v ∈ regularSeries b n := fun i k hk =>
      hX.neg.truncExp_mem_regular hv' i k (hk.trans_le hmz)
    have hvw := hX.truncExp_truncExp_neg hd v
    set w := truncExp (-X) d v
    have hz := sub_sum_mem (fun i k hk => hw' i k (by omega)) m
    set z := w - ∑ i ∈ window b m, coordinate i w • standardFrame i with hzw
    have hza : z ∈ highPart wt a := by
      refine sub_mem hw (Submodule.sum_mem _ fun i _ => ?_)
      by_cases h : wt i.2 < a
      · have h0 : coordinate i w = 0 := by
          change (w i.2).coeff i.1 = 0
          rw [hw _ h]
          rfl
        rw [h0, show (0 : ℂ) • standardFrame i = 0 from zero_smul ℂ (standardFrame i)]
        exact zero_mem _
      · exact Submodule.smul_mem _ _ fun j hj =>
          standardFrame_mem_highPart (wt := wt) i j (hj.trans_le (not_lt.1 h))
    let L := α.toMultilinearMap.toLinearMap (movedFrame X d m u) l
    change L v = 0
    have h1 : ∀ i ∈ window b m, L (truncExp X d (coordinate i w • standardFrame i)) = 0 := by
      intro i hi
      rw [map_smul, map_smul]
      rcases eq_or_ne (coordinate i w) 0 with h | h
      · rw [h, zero_smul]
      · have hin : n ≤ i.1 := by
          by_contra h'
          exact h (hw' i.2 i.1 (by exact_mod_cast not_le.1 h'))
        have hil : i ≠ l := by
          rintro rfl
          exact not_lt.2 hl (mem_window.1 hi)
        refine (congrArg _ (α.map_eq_zero_of_eq _ ?_ hil)).trans (smul_zero _)
        rw [update_of_ne hil, update_self, movedFrame, Finset.piecewise_eq_of_mem _ _ _ hi,
          hu i hin]
    have h2 : L (truncExp X d z - z) = 0 := by
      refine ih (a + 1) (by omega) (by omega) _ (hX.truncExp_sub_mem hd0 hza) (sub_mem
        (hX.truncExp_mem_regular hz) fun i k hk => hz i k (hk.trans_le ?_))
      rw [sub_le_self_iff]
      positivity
    have h3 : L z = 0 := by
      refine (frameForms_update_of_mem hα hu' hz l).trans ?_
      rw [show coordinate l z = 0 by
        change (z l.2).coeff l.1 = 0
        rw [hza _ hla]
        rfl, zero_mul]
    rw [← hvw, ← sub_add_cancel w (∑ i ∈ window b m, coordinate i w • standardFrame i), ← hzw,
      map_add, map_add, map_sum, map_sum, Finset.sum_eq_zero h1, add_zero,
      ← sub_add_cancel (truncExp X d z) z, map_add, h2, h3, add_zero]

/-- The action on a moved frame is a sum over the places of the vectors which are moved. -/
theorem frameAction_apply_movedFrame (hd : ∀ i, wt i < d) (α : frameForms b)
    {u : ℕ × b → b → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u)
    (hm : n + 2 * (d * q) ≤ m) (s : ℂ) :
    (frameAction hX.isLoopMap α).1 (movedFrame (s • X) d m u) =
      ∑ l ∈ window b m,
        α.1 (update (movedFrame (s • X) d m u) l (X (movedFrame (s • X) d m u l))) := by
  have hu' : IsStandardFrom m (movedFrame (s • X) d m u) :=
    isStandardFrom_movedFrame hu ((Nat.le_add_right _ _).trans hm)
  rw [frameAction_apply _ α hu' le_rfl]
  refine (Finset.sum_subset (fun l hl => mem_window.2 ((mem_window.1 hl).trans_le
    (Nat.le_add_right m q))) fun l _ hl => ?_).symm
  have hlm : m ≤ l.1 := not_lt.1 fun h => hl (mem_window.2 h)
  have hd0 : 1 ≤ d := Nat.zero_lt_of_lt (hd l.2)
  rw [hu' l hlm]
  refine (hX.smul s).apply_update_movedFrame hd α.2 hu hm hlm
    (hX.raises _ _ (standardFrame_mem_highPart l)) fun i k hk =>
      hX.map_mem _ _ (standardFrame_mem (le_refl (l.1 : ℤ))) i k (hk.trans_le ?_)
  have h1 : (q : ℤ) ≤ d * q := by exact_mod_cast Nat.le_mul_of_pos_left q hd0
  have h2 : (m : ℤ) ≤ l.1 := by exact_mod_cast hlm
  linarith

/-- **The powers of the action** on a frame are those of the sum over finitely many places. -/
theorem frameAction_pow_apply (hd : ∀ i, wt i < d) (α : frameForms b)
    {u : ℕ × b → b → LaurentSeries ℂ} {n m : ℕ} (hu : IsStandardFrom n u)
    (hm : n + 2 * (d * q) ≤ m) (k : ℕ) :
    ((frameAction hX.isLoopMap ^ k) α).1 u =
      ((∑ l ∈ window b m, MultilinearMap.slot ℂ l X) ^ k) α.1.toMultilinearMap u := by
  set D := ∑ l ∈ window b m, MultilinearMap.slot (N := ℂ) l X
  have hXd := hX.pow_eq_zero hd
  obtain ⟨N, hN⟩ := MultilinearMap.isNilpotent_sum_slot (N := ℂ) ⟨d, hXd⟩ (window b m)
  have key (α : frameForms b) (k : ℕ) : (D ^ k) (D α.1.toMultilinearMap) u =
      (D ^ k) (frameAction hX.isLoopMap α).1.toMultilinearMap u := by
    set β := D α.1.toMultilinearMap - (frameAction hX.isLoopMap α).1.toMultilinearMap with hβ
    rw [← sub_eq_zero]
    change ((D ^ k) (D α.1.toMultilinearMap) - (D ^ k) _) u = 0
    rw [← map_sub, ← hβ]
    have hs (s : ℂ) : ∑ j ∈ Finset.range N, ((j.factorial : ℂ)⁻¹ * (D ^ j) β u) * s ^ j = 0 := by
      have hD : ∑ l ∈ window b m, MultilinearMap.slot ℂ l (s • X) = s • D := by
        simp only [MultilinearMap.slot_smul, Finset.smul_sum, D]
      have hN' (γ) : ((∑ l ∈ window b m, MultilinearMap.slot ℂ l (s • X)) ^ N) γ = 0 := by
        rw [hD, smul_pow, hN, smul_zero]
        rfl
      have h0 : β (movedFrame (s • X) d m u) = 0 := by
        refine sub_eq_zero.2 ?_
        refine Eq.trans ?_ (hX.frameAction_apply_movedFrame hd α hu hm s).symm
        rw [LinearMap.sum_apply, _root_.sum_apply]
        exact Finset.sum_congr rfl fun l _ => MultilinearMap.slot_apply l X _ _
      refine Eq.trans ?_ ((MultilinearMap.locExp_sum_slot_apply (N := ℂ)
        ((hX.smul s).pow_eq_zero hd) (window b m) (fun γ => ⟨N, hN' γ⟩) β u).trans h0)
      rw [locExp_apply_eq_truncExp _ (hN' β) le_rfl, truncExp_apply, _root_.sum_apply, hD]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_pow]
      change _ = (j.factorial : ℂ)⁻¹ * (s ^ j * (D ^ j) β u)
      ring
    rcases lt_or_ge k N with hk | hk
    · let P : Polynomial ℂ := ∑ j ∈ Finset.range N,
        Polynomial.C ((j.factorial : ℂ)⁻¹ * (D ^ j) β u) * Polynomial.X ^ j
      have hP : P = 0 := Polynomial.funext fun s => by
        simpa [P, Polynomial.eval_finsetSum] using hs s
      have h1 : P.coeff k = (k.factorial : ℂ)⁻¹ * (D ^ k) β u := by
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
          Finset.mem_range, hk, if_true]
      rw [hP, Polynomial.coeff_zero] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)))
    · rw [pow_eq_zero_of_le hk hN]
      rfl
  induction k generalizing α with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, key]

/-- The action is nilpotent at each frame. -/
theorem exists_frameAction_pow_eq_zero (hd : ∀ i, wt i < d) {u : ℕ × b → b → LaurentSeries ℂ}
    {n : ℕ} (hu : IsStandardFrom n u) :
    ∃ N, ∀ k, N ≤ k → ∀ α, ((frameAction hX.isLoopMap ^ k) α).1 u = 0 := by
  obtain ⟨N, hN⟩ := MultilinearMap.isNilpotent_sum_slot (N := ℂ) ⟨d, hX.pow_eq_zero hd⟩
    (window b (n + 2 * (d * q)))
  refine ⟨N, fun k hk α => ?_⟩
  rw [hX.frameAction_pow_apply hd α hu le_rfl, pow_eq_zero_of_le hk hN]
  rfl

/-- **The exponential of the action** evaluates a form on the moved frame. -/
theorem sum_frameAction_pow (hd : ∀ i, wt i < d) (α : frameForms b)
    {u : ℕ × b → b → LaurentSeries ℂ} {n m N : ℕ} (hu : IsStandardFrom n u)
    (hm : n + 2 * (d * q) ≤ m) (hN : ∀ k, N ≤ k → ((frameAction hX.isLoopMap ^ k) α).1 u = 0) :
    ∑ k ∈ Finset.range N, (k.factorial : ℂ)⁻¹ * ((frameAction hX.isLoopMap ^ k) α).1 u =
      α.1 (movedFrame X d m u) := by
  have hXd := hX.pow_eq_zero hd
  obtain ⟨M, hM⟩ := MultilinearMap.isNilpotent_sum_slot (N := ℂ) ⟨d, hXd⟩ (window b m)
  have h := MultilinearMap.locExp_sum_slot_apply (N := ℂ) hXd (window b m)
    (fun γ => ⟨M, by rw [hM]; rfl⟩) α.1.toMultilinearMap u
  rw [locExp_apply_eq_truncExp _ (N := M) (by rw [hM]; rfl) (le_max_right N M), truncExp_apply,
    _root_.sum_apply] at h
  refine Eq.trans ?_ h
  refine (Finset.sum_subset (Finset.range_mono (le_max_left N M)) fun k _ hk => ?_).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  · rw [hN k (not_lt.1 fun h => hk (Finset.mem_range.2 h)), mul_zero]
  · rw [hX.frameAction_pow_apply hd α hu hm]
    rfl

end IsRaisingLoop

end LaszloTheta

end
