/-
Every configuration on a thin ring lies in a sector.
-/
import Canon.Lemmas.Jacobi.Convergence.Order
import Canon.Lemmas.Jacobi.Ring.Factor
import Mathlib.Algebra.Order.Round

/-!
# The sectors cover the configurations

The order and the partners come from closest pairs, the laps from rounding the differences of the
parameters, and the three cuts are the first places of a scale at most four, at most `ε`, and the
first place after which all scales are below `ε`.

## Main results

* `Jacobi.ThinRing.exists_sector`
-/

open Set

noncomputable section

namespace Jacobi.ThinRing

open Convergence (Config exists_closestPair_order)

variable {R : RingData} {t s : ℕ}

/-- Two points of one lap at the same parameter modulo the laps coincide. -/
theorem ringCurve_add_laps {j : ℤ} (hj : (R.laps : ℤ) ∣ j) (ε θ : ℝ) :
    ringCurve R ε (θ + j * (2 * Real.pi / R.laps)) = ringCurve R ε θ := by
  obtain ⟨k, rfl⟩ := hj
  have hn : (R.laps : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
  rw [show θ + ((R.laps : ℤ) * k : ℤ) * (2 * Real.pi / R.laps) = θ + k * (2 * Real.pi) by
    push_cast; field_simp]
  exact ((periodic_ringCurve R ε).int_mul k) θ

/-- Every configuration with a leg lies in a sector. -/
theorem exists_sector (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {c : Config t s}
    (hIco : ∀ l, c.1 l ∈ Ico (0 : ℝ) (2 * Real.pi))
    (hinj : Function.Injective (Diagram.knotPosition (ringCurve R ε) c)) :
    ∃ S : Sector t s R.laps, S.Valid ∧ S.Region ε c := by
  classical
  have hπ := Real.pi_pos
  have hn : (0 : ℝ) < R.laps := Nat.cast_pos.2 R.laps_pos
  set w := 2 * Real.pi / R.laps with hw
  have hw0 : 0 < w := by positivity
  set x := Diagram.knotPosition (ringCurve R ε) c with hx
  obtain ⟨e, par, hroot, hpar⟩ := exists_closestPair_order (fun a b => ‖x a - x b‖)
    (fun v : Fin t ⊕ Fin s => v.isRight = true) (fun a b => norm_sub_rev _ _)
    ⟨Sum.inr ⟨0, hs⟩, rfl⟩ (n := t + s) (by simp)
  have hne : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → x (e k) - x (e (par k)) ≠ 0 := fun k hk h =>
    (hpar k hk).1.ne' (e.injective (hinj (sub_eq_zero.1 h)))
  set z : Fin t → EuclideanSpace ℝ (Fin 3) := fun v =>
    x (e (e.symm (Sum.inl v))) - x (e (par (e.symm (Sum.inl v)))) with hz
  have hface : ∀ v, ∃ i : Fin 3, ∀ j, |z v j| ≤ |z v i| := fun v => by
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_max_image (fun j => |z v j|) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose face hface using hface
  set Δ : Fin s → ℝ := fun l =>
    c.1 l - Sum.elim (fun _ => 0) c.1 (e (par (e.symm (Sum.inr l)))) with hΔ
  have hround : ∀ l, |round (Δ l / w)| ≤ (R.laps : ℤ) ∧
      |Δ l - round (Δ l / w) * w| ≤ Real.pi / R.laps := fun l => by
    have h := abs_sub_round (Δ l / w)
    have hb : |Δ l| < 2 * Real.pi := by
      have hr : ∀ a : Fin t ⊕ Fin s,
          Sum.elim (fun _ => (0 : ℝ)) c.1 a ∈ Ico (0 : ℝ) (2 * Real.pi) := by
        rintro (v | l')
        · exact ⟨le_rfl, by positivity⟩
        · exact hIco l'
      obtain ⟨h3, h4⟩ := hr (e (par (e.symm (Sum.inr l))))
      obtain ⟨h1, h2⟩ := hIco l
      rw [abs_lt]
      simp only [hΔ]
      constructor <;> linarith
    refine ⟨?_, ?_⟩
    · have h' : |Δ l / w| < R.laps := by
        rw [abs_div, abs_of_pos hw0, div_lt_iff₀ hw0, hw]
        calc |Δ l| < 2 * Real.pi := hb
          _ = _ := by field_simp
      have h'' : (|round (Δ l / w)| : ℝ) < R.laps + 1 := by
        have := abs_sub_abs_le_abs_sub (round (Δ l / w) : ℝ) (Δ l / w)
        rw [abs_sub_comm] at h
        linarith
      exact Int.lt_add_one_iff.1 (by exact_mod_cast h'')
    · rw [show Δ l - round (Δ l / w) * w = (Δ l / w - round (Δ l / w)) * w by field_simp,
        abs_mul, abs_of_pos hw0]
      exact (mul_le_mul_of_nonneg_right h hw0.le).trans (le_of_eq (by rw [hw]; ring))
  set lap : Fin s → Fin (2 * R.laps + 1) := fun l =>
    ⟨(round (Δ l / w) + R.laps).toNat, by
      have := abs_le.1 (hround l).1
      omega⟩
  set δ : Fin s → ℝ := fun l => Δ l - round (Δ l / w) * w with hδ
  set positive : Fin t ⊕ Fin s → Bool :=
    Sum.elim (fun v => decide (0 ≤ z v (face v))) (fun l => decide (0 ≤ δ l))
  -- the scales do not depend on the cuts
  set S₀ : Sector t s R.laps := ⟨e, par, face, positive, lap, 0, 0, 0⟩ with hS₀
  have hwind : ∀ l, S₀.winding l = round (Δ l / w) := fun l => by
    have := abs_le.1 (hround l).1
    change (((round (Δ l / w) + R.laps).toNat : ℕ) : ℤ) - (R.laps : ℤ) = _
    omega
  have hsgn : ∀ r : ℝ, (if decide (0 ≤ r) then (1 : ℝ) else -1) * r = |r| := fun r => by
    by_cases h : 0 ≤ r
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.1 h)]
  have hwl : ∀ k v, e k = Sum.inl v → S₀.width R ε c k = |z v (face v)| ∧
      S₀.point R ε c k - S₀.point R ε c (S₀.par k) = z v := fun k v hv => by
    have hk : e.symm (Sum.inl v) = k := by rw [← hv, Equiv.symm_apply_apply]
    have hzk : S₀.point R ε c k - S₀.point R ε c (S₀.par k) = z v := by
      simp only [hz, hk]
      rfl
    refine ⟨?_, hzk⟩
    rw [Sector.width, show S₀.order k = Sum.inl v from hv, Sum.elim_inl, hzk]
    exact hsgn _
  have hwr : ∀ k l, e k = Sum.inr l → S₀.width R ε c k = |δ l| := fun k l hv => by
    have hk : e.symm (Sum.inr l) = k := by rw [← hv, Equiv.symm_apply_apply]
    have hd : δ l = c.1 l - S₀.angle c (S₀.par k) -
        (S₀.winding l : ℝ) * (2 * Real.pi / R.laps) := by
      rw [hwind]
      simp only [hδ, hΔ, hk]
      rfl
    rw [Sector.width, show S₀.order k = Sum.inr l from hv, Sum.elim_inr, ← hd]
    exact hsgn (δ l)
  have hsize : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → 0 < S₀.size R ε c k := fun k hk => by
    cases hv : e k with
    | inl v =>
      obtain ⟨hwd, hzk⟩ := hwl k v hv
      rw [Sector.size, show S₀.order k = Sum.inl v from hv, Sum.elim_inl, hwd, abs_pos]
      intro h0
      refine hne k hk (show S₀.point R ε c k - S₀.point R ε c (S₀.par k) = 0 from ?_)
      rw [hzk]
      ext i
      simpa [h0] using hface v i
    | inr l =>
      rw [Sector.size, show S₀.order k = Sum.inr l from hv, Sum.elim_inr]
      split_ifs with hd
      · rw [hwr k l hv, abs_pos]
        intro h0
        obtain ⟨l', hl'⟩ := Sum.isRight_iff.1 ((hpar k hk).2.1 (by simp [hv]))
        have hk' : e.symm (Sum.inr l) = k := by rw [← hv, Equiv.symm_apply_apply]
        refine hne k hk ?_
        rw [hx, hv, hl', sub_eq_zero]
        change ringCurve R ε (c.1 l) = ringCurve R ε (c.1 l')
        simp only [hδ, hΔ, hk', hl', Sum.elim_inr, sub_eq_zero] at h0
        rw [hwind l] at hd
        have hk'' : Δ l = c.1 l - c.1 l' := by simp [hΔ, hk', hl']
        rw [← hk''] at h0
        rw [show c.1 l = c.1 l' + round (Δ l / w) * w by rw [← h0, hk'']; ring, hw,
          ringCurve_add_laps hd]
      · exact lt_max_of_lt_right hε
  have hshort : ∀ k : Fin (t + s), (e k).isRight = true →
      S₀.width R ε c k ≤ Real.pi / R.laps ∧ S₀.size R ε c k ≤ 4 := fun k hr => by
    obtain ⟨l, hl⟩ := Sum.isRight_iff.1 hr
    have h : S₀.width R ε c k ≤ Real.pi / R.laps := by
      rw [hwr k l hl]
      exact (hround l).2
    refine ⟨h, ?_⟩
    have h4 : S₀.width R ε c k ≤ 4 :=
      h.trans ((div_le_self hπ.le (Nat.one_le_cast.2 R.laps_pos)).trans Real.pi_le_four)
    rw [Sector.size, show S₀.order k = Sum.inr l from hl, Sum.elim_inr]
    split_ifs
    exacts [h4, max_le h4 (by linarith)]
  -- the three cuts
  set σ := S₀.sizeAt R ε c
  have hex₁ : ∃ m, 1 ≤ m ∧ (t + s ≤ m ∨ σ m ≤ 4) := ⟨t + s, by omega, Or.inl le_rfl⟩
  set m₁ := Nat.find hex₁
  have hm₁ : m₁ ≤ t + s := Nat.find_min' hex₁ ⟨by omega, Or.inl le_rfl⟩
  have hex₂ : ∃ m, m₁ ≤ m ∧ (t + s ≤ m ∨ σ m ≤ ε) := ⟨t + s, hm₁, Or.inl le_rfl⟩
  set m₂ := Nat.find hex₂
  have hm₂ : m₂ ≤ t + s := Nat.find_min' hex₂ ⟨hm₁, Or.inl le_rfl⟩
  have hex₃ : ∃ m, m₂ ≤ m ∧ ∀ k, m ≤ k → k < t + s → σ k < ε :=
    ⟨t + s, hm₂, fun k hk hk' => absurd hk' (by omega)⟩
  set m₃ := Nat.find hex₃
  have hm₃ : m₃ ≤ t + s := Nat.find_min' hex₃ ⟨hm₂, fun k hk hk' => absurd hk' (by omega)⟩
  have hσ : ∀ k : Fin (t + s), σ k = S₀.size R ε c k := fun k => by
    simp [σ, Sector.sizeAt, k.isLt]
  set S : Sector t s R.laps := ⟨e, par, face, positive, lap, ⟨m₁, Nat.lt_succ_of_le hm₁⟩,
    ⟨m₂, Nat.lt_succ_of_le hm₂⟩, ⟨m₃, Nat.lt_succ_of_le hm₃⟩⟩
  have hlarge : ∀ k : Fin (t + s), (k : ℕ) ≠ 0 → (k : ℕ) < m₁ → 4 < S₀.size R ε c k :=
    fun k hk hlt => by
      have h := Nat.find_min hex₁ hlt
      rw [not_and, not_or, not_le, not_le, hσ] at h
      exact (h (Nat.one_le_iff_ne_zero.2 hk)).2
  refine ⟨S, ⟨(Nat.find_spec hex₁).1, (Nat.find_spec hex₂).1, (Nat.find_spec hex₃).1, hroot,
      fun k hk => (hpar k hk).1, fun k hk hr => ⟨(hpar k hk).2.1 hr, not_lt.1 fun hlt => ?_⟩,
      fun k hk l hl => ?_⟩,
    ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => hsize k hk, fun k hk v hv i => ?_,
      fun k hk hr => (hshort k hr).1, hlarge, fun k hk hcut => ?_, fun k hk h1 h2 => ?_,
      fun k hk hpin => ?_, fun k hk hto hfrom => ?_, fun k hk hto => ?_,
      fun k hk i j hij hjk => (hpar k hk).2.2 i j hij hjk⟩⟩
  · linarith [hlarge k hk hlt, (hshort k hr).2]
  · have h := (Nat.find_spec hex₃).2 k hk k.isLt
    rw [hσ, Sector.size, show S₀.order k = Sum.inr l from hl, Sum.elim_inr] at h
    by_contra hd
    rw [if_neg (show ¬ (R.laps : ℤ) ∣ S₀.winding l from hd)] at h
    exact (le_max_right _ ε).not_gt h
  · obtain ⟨l, hl⟩ := Sum.isRight_iff.1 (hroot k hk)
    change Sum.elim (fun _ => 0) c.1 (e k) ∈ _
    rw [hl]
    exact ⟨(hIco l).1, (hIco l).2.le⟩
  · cases hv : e k with
    | inl v =>
      change 0 ≤ S₀.width R ε c k
      rw [(hwl k v hv).1]
      exact abs_nonneg _
    | inr l =>
      change 0 ≤ S₀.width R ε c k
      rw [hwr k l hv]
      exact abs_nonneg _
  · obtain ⟨hwd, hzk⟩ := hwl k v hv
    change |(S₀.point R ε c k - S₀.point R ε c (S₀.par k)) i| ≤ S₀.width R ε c k
    rw [hwd, hzk]
    exact hface v i
  · have hc' : (k : ℕ) = m₁ := hcut
    change S₀.size R ε c k ≤ 4
    rcases (Nat.find_spec hex₁).2 with h | h
    · have := k.isLt
      omega
    · rw [← hσ, hc']
      exact h
  · change ε < S₀.size R ε c k
    have h := Nat.find_min hex₂ h2
    rw [not_and, not_or, not_le, not_le, hσ] at h
    exact (h h1).2
  · have hc' : (k : ℕ) = m₂ := hpin
    change S₀.size R ε c k ≤ ε
    rcases (Nat.find_spec hex₂).2 with h | h
    · have := k.isLt
      omega
    · rw [← hσ, hc']
      exact h
  · change ε ≤ S₀.size R ε c k
    have hto' : (k : ℕ) + 1 = m₃ := hto
    have h := Nat.find_min hex₃ (show (k : ℕ) < Nat.find hex₃ by omega)
    by_contra hlt
    refine h ⟨hfrom, fun j hj hj' => ?_⟩
    rcases eq_or_lt_of_le hj with rfl | hlt'
    · rw [hσ]
      exact not_le.1 hlt
    · exact (Nat.find_spec hex₃).2 j (by omega) hj'
  · change S₀.size R ε c k < ε
    rw [← hσ]
    exact (Nat.find_spec hex₃).2 k hto k.isLt

end Jacobi.ThinRing

end
