/-
Path transports on the surface of genus two.
-/
import Canon.Lemmas.Covering.TransportPatch
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface

/-!
# Path transports on the surface of genus two

For elements `a`, `b` and `s` of a group, the surface `F_2` has a path transport which is `a` round
the second handle, `b` along it and `s` along the first handle.  It is given by potentials on the
front and back halves of the square and of the handles.

## Main definitions

* `FurtherTheory.HandleTurn.IsHandleTransport a b s ρ`: the path transport `ρ` has the potentials.

## Main results

* `FurtherTheory.HandleTurn.exists_isHandleTransport`: the path transport.
-/

open FiniteTypeFoundations Set Topology

noncomputable section

namespace FurtherTheory.HandleTurn

/-- The points of `F_n` lie outside the open solid tubes. -/
theorem le_coreDistSq {n : ℕ} {q : Space} (hq : q ∈ standardSurface n) (i : Fin n) :
    (1 / 12) ^ 2 ≤ coreDistSq n i q := by
  rcases hq.2.2.2 with ⟨-, h⟩ | ⟨j, hj⟩
  · exact h i
  · rcases eq_or_ne i j with rfl | hij
    · exact hj.ge
    · exact (lt_coreDistSq_of_ne hij
        ((abs_handleCoord_le_of_coreDistSq_le hj.le).trans_lt (by norm_num))).le

/-- Low on the handles no point is over the centre of a handle. -/
theorem handleCoord_ne_zero {n : ℕ} {q : Space} (hq : q ∈ standardSurface n) (h0 : 0 < q 2)
    (h1 : q 2 < 1 / 8) (i : Fin n) : handleCoord n i q ≠ 0 := fun h => by
  obtain ⟨j, hj⟩ := hq.2.2.2.resolve_left fun h' => h0.ne' h'.1
  rcases eq_or_ne i j with rfl | hij
  · have := (bounds_of_coreDistSq_le hj.le).1
    rw [h, zero_pow two_ne_zero, zero_add, Real.sqrt_sq h0.le] at this
    linarith
  · have := one_le_abs_handleCoord_add hij q
    rw [h, abs_zero, zero_add] at this
    linarith [abs_handleCoord_le_of_coreDistSq_le hj.le]

variable {G : Type*} [Group G]

/-- The distance from the axis of the second handle of `F_2`, less that of the core circle. -/
def axisDist (q : Space) : ℝ :=
  √(handleCoord 2 1 q ^ 2 + q 2 ^ 2) - 1 / 4

/-- The potential on the front half of the square. -/
def frontValue (a b : G) (q : Space) : G :=
  if axisDist q ≤ 0 then a else if handleCoord 2 1 q ≤ 0 then 1 else a * b⁻¹ * a⁻¹ * b

/-- The potential on the back half of the handles. -/
def handleValue (b s : G) (q : Space) : G :=
  if handleCoord 2 0 q ≤ 0 then s else if handleCoord 2 1 q ≤ 0 then 1 else b

/-- The change from the back to the front half of the handles. -/
def turnValue (a : G) (q : Space) : G :=
  if axisDist q ≤ 0 then a else 1

theorem handleCoord_two (q : Space) : handleCoord 2 0 q = handleCoord 2 1 q + 1 := by
  simp [handleCoord]
  ring

theorem abs_handleCoord_le_axisDist (q : Space) : |handleCoord 2 1 q| ≤ axisDist q + 1 / 4 :=
  (Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans_eq (sub_add_cancel _ _).symm

/-- The two potentials on the front half differ by a factor that changes only over the centres of
the handles. -/
theorem turnValue_mul (a b s : G) (q : Space) :
    turnValue a q * handleValue b s q * (frontValue a b q)⁻¹ =
      if handleCoord 2 0 q ≤ 0 then s else if handleCoord 2 1 q ≤ 0 then 1 else a * b * a⁻¹ := by
  have h := abs_le.1 (abs_handleCoord_le_axisDist q)
  have h' := handleCoord_two q
  unfold turnValue handleValue frontValue
  split_ifs <;> first | (exfalso; linarith) | group

theorem eventually_nonpos_iff {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {x : X} (h : f x ≠ 0) : ∀ᶠ y in 𝓝 x, (f y ≤ 0 ↔ f x ≤ 0) := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [hf.continuousAt.eventually_lt_const h] with y hy
    exact iff_of_true hy.le h.le
  · filter_upwards [hf.continuousAt.eventually_const_lt h] with y hy
    exact iff_of_false hy.not_ge h.not_ge

/-- The path transport `ρ` on `F_2` is `a` round the second handle, `b` along it and `s` along the
first handle: it has the potentials above on the back and front halves of the square and on the back
half of the handles. -/
def IsHandleTransport (a b s : G) (ρ : PathTransport (standardSurface 2) G) : Prop :=
  ρ.IsPotentialOn {q | (q : Space) 2 < 1 / 8 ∧ -(1 / 12) < (q : Space) 1} (fun _ => 1) ∧
  ρ.IsPotentialOn {q | (q : Space) 2 < 1 / 8 ∧ (q : Space) 1 < 1 / 12} (fun q => frontValue a b q) ∧
  ρ.IsPotentialOn {q | (0 < (q : Space) 2 ∨ ∀ i, handleCoord 2 i q ≠ 0) ∧ -(1 / 12) < (q : Space) 1}
    fun q => handleValue b s q

/-- **The path transport exists.** -/
theorem exists_isHandleTransport (a b s : G) : ∃ ρ, IsHandleTransport a b s ρ := by
  have c0 : ∀ i, Continuous fun q : standardSurface 2 => handleCoord 2 i q := fun i =>
    (continuous_handleCoord i).comp continuous_subtype_val
  have c1 : Continuous fun q : standardSurface 2 => axisDist q := by
    have := c0 1
    unfold axisDist
    fun_prop
  have k1 : ∀ q : standardSurface 2, -(1 / 12) < (q : Space) 1 → (q : Space) 1 < 1 / 12 →
      ∀ᶠ r : standardSurface 2 in 𝓝 q, (axisDist r ≤ 0 ↔ axisDist q ≤ 0) :=
    fun q h h' => eventually_nonpos_iff c1 fun e => by
      have := le_coreDistSq q.2 1
      rw [coreDistSq, show √_ - _ = _ from e] at this
      nlinarith
  have k2 : ∀ q : standardSurface 2, (q : Space) 2 < 1 / 8 →
      (0 < (q : Space) 2 ∨ ∀ i, handleCoord 2 i q ≠ 0) → ∀ i, ∀ᶠ r : standardSurface 2 in 𝓝 q,
        (handleCoord 2 i r ≤ 0 ↔ handleCoord 2 i q ≤ 0) := fun q h h' i =>
    eventually_nonpos_iff (c0 i) (h'.elim (fun h' => handleCoord_ne_zero q.2 h' h i) fun h' => h' i)
  let U : Fin 4 → Set (standardSurface 2) := ![
    {q | (q : Space) 2 < 1 / 8 ∧ -(1 / 12) < (q : Space) 1},
    {q | (q : Space) 2 < 1 / 8 ∧ (q : Space) 1 < 1 / 12},
    {q | (0 < (q : Space) 2 ∨ ∀ i, handleCoord 2 i q ≠ 0) ∧ -(1 / 12) < (q : Space) 1},
    {q | (0 < (q : Space) 2 ∨ ∀ i, handleCoord 2 i q ≠ 0) ∧ (q : Space) 1 < 1 / 12}]
  let u : Fin 4 → standardSurface 2 → G := ![fun _ => 1, fun q => frontValue a b q,
    fun q => handleValue b s q, fun q => turnValue a q * handleValue b s q]
  have hU : ∀ i, IsOpen (U i) := by
    have h0 : ∀ k, Continuous fun q : standardSurface 2 => (q : Space) k := fun k => by fun_prop
    have hb := isOpen_lt continuous_const (h0 1) (f := fun _ => -(1 / 12))
    have hf := isOpen_lt (h0 1) continuous_const (g := fun _ => 1 / 12)
    have hs := isOpen_lt (h0 2) continuous_const (g := fun _ => 1 / 8)
    have hn : IsOpen {q : standardSurface 2 | ∀ i, handleCoord 2 i q ≠ 0} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (c0 i) continuous_const
    have hh := (isOpen_lt continuous_const (h0 2) (f := fun _ => 0)).union hn
    intro i
    fin_cases i
    exacts [hs.inter hb, hs.inter hf, hh.inter hb, hh.inter hf]
  have hcov : ∀ q, ∃ i, q ∈ U i := by
    intro q
    rcases lt_or_ge ((q : Space) 2) (1 / 8) with h | h <;>
      rcases lt_or_ge ((q : Space) 1) (1 / 12) with h' | h'
    exacts [⟨1, h, h'⟩, ⟨0, h, by linarith⟩, ⟨3, Or.inl (by linarith), h'⟩,
      ⟨2, Or.inl (by linarith), by linarith⟩]
  have hc : ∀ i j, i < j → ∀ q ∈ U i ∩ U j,
      ∀ᶠ r in 𝓝 q, u j r * (u i r)⁻¹ = u j q * (u i q)⁻¹ := by
    intro i j hij q ⟨h, h'⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
    · by_cases hq : axisDist q ≤ 0
      · filter_upwards [k1 q h.2 h'.2] with r hr
        simp [u, frontValue, hr, hq]
      · have hz : handleCoord 2 1 q ≠ 0 := fun e => hq (by
          rw [axisDist, e, zero_pow two_ne_zero, zero_add, Real.sqrt_sq q.2.2.2.1]
          linarith [h.1])
        filter_upwards [k1 q h.2 h'.2, eventually_nonpos_iff (c0 1) hz] with r hr h1
        simp [u, frontValue, hr, h1]
    · filter_upwards [k2 q h.1 h'.1 0, k2 q h.1 h'.1 1] with r h0 h1
      simp [u, handleValue, h0, h1]
    · filter_upwards [k1 q h.2 h'.2, k2 q h.1 h'.1 0, k2 q h.1 h'.1 1] with r hr h0 h1
      simp [u, handleValue, turnValue, hr, h0, h1]
    · filter_upwards [k1 q h'.2 h.2, k2 q h.1 h'.1 0, k2 q h.1 h'.1 1] with r hr h0 h1
      simp [u, handleValue, frontValue, hr, h0, h1]
    · filter_upwards [k2 q h.1 h'.1 0, k2 q h.1 h'.1 1] with r h0 h1
      refine (turnValue_mul a b s _).trans (Eq.trans ?_ (turnValue_mul a b s _).symm)
      simp only [h0, h1]
    · filter_upwards [k1 q h.2 h'.2] with r hr
      simp [u, turnValue, hr]
  obtain ⟨ρ, hρ⟩ := PathTransport.exists_forall_isPotentialOn U hU hcov u fun i j q hq => by
    rcases lt_trichotomy i j with h | rfl | h
    · exact hc i j h q hq
    · simp
    · filter_upwards [hc j i h q hq.symm] with r hr
      simpa using congrArg Inv.inv hr
  exact ⟨ρ, hρ 0, hρ 1, hρ 2⟩

end FurtherTheory.HandleTurn

end
