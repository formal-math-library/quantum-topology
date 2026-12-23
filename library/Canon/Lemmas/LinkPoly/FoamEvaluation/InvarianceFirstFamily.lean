/-
The splitting of the smoothed curl.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstMaps

/-!
# The splitting at a curl

Over all choices at the other crossings the smoothed curl is the web without the circle and the
thick curl: one copy of the former, by the circle with the extreme number of dots, and all of the
latter, by a section of the step to it or of the step back.  Of the two states of the crossing the
copy of the thick curl cancels, and what is left is the diagram pulled straight.

* `GlFoam.CurlMaps.exists_splitting_up`: the splitting along the step to the thick curl.
* `GlFoam.CurlMaps.exists_splitting_down`: the splitting along the step back.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace CurlMaps

variable {N : ℕ} {O : Type} {X Y Z : O → PlaneWeb}
  {stepX : ∀ o o', StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o')}
  {stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o')}
  {stepZ : ∀ o o', StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o')}
  (m : CurlMaps N stepX stepY stepZ)

/-- Any circle of degree zero has the sign of the circle. -/
theorem cap_cup_eq_circle {j k : ℕ} (h : j + k + 1 = N) (o : O) (x : StateSpace N ℤ (X o)) :
    m.cap k o (m.cup j o x) = m.circle o x := by
  classical
  have e := (m.block_cup j o).comp (m.block_cap k o)
  rw [(m.entries o).cup_mul_cap, show j + k = 0 + (N - 1) by omega,
    ← (m.entries o).cup_mul_cap] at e
  exact LinearMap.congr_fun (e.unique ((m.block_cup 0 o).comp (m.block_cap (N - 1) o))) x

/-- **The splitting along the step to the thick curl.** -/
theorem exists_splitting_up (hN : 2 ≤ N) :
    ∃ (i : ∀ o, StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o))
      (r : ∀ o, StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o))
      (s : ∀ o, StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o)),
      IsShiftedFamily stepX stepY ((N : ℤ) - 1) i ∧ IsShiftedFamily stepY stepX (1 - (N : ℤ)) r ∧
      IsShiftedFamily stepZ stepY (-1) s ∧
      (∀ o x, r o (i o x) = x) ∧ (∀ o z, m.up o (s o z) = z) ∧ (∀ o z, r o (s o z) = 0) ∧
      ∀ o y, s o (m.up o (y - i o (r o y))) + i o (r o y) = y := by
  have h1 : 1 ≤ N := by omega
  refine ⟨m.cup (N - 1), fun o => (m.circle o).comp (m.cap 0 o),
    fun o => ∑ k ∈ Finset.range (N - 1),
      (m.cup k o).comp ((m.thick o).comp (m.quadCapComb k o)),
    (m.shift_cup _).cast (by push_cast [Nat.cast_sub h1]; ring),
    ((m.shift_cap 0).comp (m.shift_circle h1)).cast (by push_cast; ring),
    IsShiftedFamily.sum _ fun k _ =>
      (((m.shift_quadCapComb hN k).comp (m.shift_thick hN)).comp (m.shift_cup k)).cast (by ring),
    fun o x => ?_, fun o z => ?_, fun o z => ?_, fun o y => ?_⟩
  · rw [LinearMap.comp_apply, m.cap_cup_eq_circle (by omega), m.circle_circle h1]
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    exact m.sum_up_cup_quadCapComb hN o z
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [m.cap_cup_eq_zero (by have := Finset.mem_range.1 hk; omega), map_zero]
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    have h := m.sum_cup_capComb h1 o y
    rw [show Finset.range N = Finset.range (N - 1 + 1) by rw [Nat.sub_add_cancel h1],
      Finset.sum_range_succ, m.capComb_top h1] at h
    rw [show y - m.cup (N - 1) o (m.circle o (m.cap 0 o y)) =
        ∑ i ∈ Finset.range (N - 1), m.cup i o (m.circle o (m.capComb i o y)) from
      sub_eq_iff_eq_add.2 h.symm]
    refine Eq.trans (congrArg (· + m.cup (N - 1) o (m.circle o (m.cap 0 o y))) ?_) h
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [map_sum]
    rw [Finset.sum_eq_single k (fun b hb hbk => by
        rw [m.quadCapComb_up_cup hN (Finset.mem_range.1 hb), if_neg (Ne.symm hbk), map_zero])
      (fun hb => absurd hk hb),
      m.quadCapComb_up_cup hN (Finset.mem_range.1 hk), if_pos rfl]

/-- **The splitting along the step back.** -/
theorem exists_splitting_down (hN : 2 ≤ N) :
    ∃ (i : ∀ o, StateSpace N ℤ (X o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o))
      (r : ∀ o, StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (X o))
      (s : ∀ o, StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o)),
      IsShiftedFamily stepX stepY (1 - (N : ℤ)) i ∧ IsShiftedFamily stepY stepX ((N : ℤ) - 1) r ∧
      IsShiftedFamily stepY stepZ (-1) s ∧
      (∀ o x, r o (i o x) = x) ∧ (∀ o z, s o (m.down o z) = z) ∧ (∀ o x, s o (i o x) = 0) ∧
      ∀ o y, i o (r o (y - m.down o (s o y))) + m.down o (s o y) = y := by
  have h1 : 1 ≤ N := by omega
  refine ⟨fun o => (m.cup 0 o).comp (m.circle o), m.cap (N - 1),
    fun o => ∑ k ∈ Finset.range (N - 1),
      (m.quadCupComb k o).comp ((m.thick o).comp (m.cap k o)),
    ((m.shift_circle h1).comp (m.shift_cup 0)).cast (by push_cast; ring),
    (m.shift_cap _).cast (by push_cast [Nat.cast_sub h1]; ring),
    IsShiftedFamily.sum _ fun k _ =>
      (((m.shift_cap k).comp (m.shift_thick hN)).comp (m.shift_quadCupComb hN k)).cast (by ring),
    fun o x => ?_, fun o z => ?_, fun o x => ?_, fun o y => ?_⟩
  · rw [LinearMap.comp_apply, m.cap_cup_eq_circle (by omega), m.circle_circle h1]
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    exact m.sum_quadCupComb_cap_down hN o z
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [m.cap_cup_eq_zero (by have := Finset.mem_range.1 hk; omega), map_zero, map_zero]
  · simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    set w := y - m.down o (∑ k ∈ Finset.range (N - 1),
      m.quadCupComb k o (m.thick o (m.cap k o y))) with hw
    have hz : ∀ k < N - 1, m.cap k o w = 0 := fun k hk => by
      rw [hw, map_sub, map_sum, map_sum, Finset.sum_eq_single k (fun b hb hbk => by
          rw [m.cap_down_quadCupComb hN hk, if_neg hbk])
        (fun hb => absurd (Finset.mem_range.2 hk) hb),
        m.cap_down_quadCupComb hN hk, if_pos rfl, sub_self]
    have h := m.sum_cupComb_cap h1 o w
    rw [Finset.sum_eq_single (N - 1) (fun b hb hbk => by
        rw [hz b (by have := Finset.mem_range.1 hb; omega), map_zero, map_zero])
      (fun hb => absurd (Finset.mem_range.2 (by omega)) hb), m.cupComb_top h1] at h
    rw [h, hw, sub_add_cancel]

end CurlMaps

end GlFoam
