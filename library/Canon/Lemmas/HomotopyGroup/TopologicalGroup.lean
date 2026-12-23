/-
Pointwise products of loops in a topological group.
-/
import Canon.Lemmas.HomotopyGroup.BoxLoop
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Pointwise products of generalized loops in a topological monoid

For generalized loops `p`, `q` at the unit of a topological monoid the concatenation along a
coordinate is homotopic, relative to the boundary of the cube, to the pointwise product
`v ↦ p v * q v`.  Hence in a topological group the class of a pointwise power is the power of
the class.

## Main results

* `GenLoop.homotopic_transAt_of_forall_eq_mul`: the Eckmann–Hilton homotopy.
* `GenLoop.homotopyClass_eq_zpow_of_forall_eq`: the class of a pointwise power.
-/

open Set
open scoped unitInterval Topology Topology.Homotopy

namespace GenLoop

variable {N : Type*} [DecidableEq N] {M : Type*} [TopologicalSpace M]

section Monoid

variable [Monoid M] [ContinuousMul M]

/-- The concatenation of two loops at the unit is homotopic to their pointwise product. -/
theorem homotopic_transAt_of_forall_eq_mul (i : N) {p q r : Ω^ N M (1 : M)}
    (hr : ∀ v, r v = p v * q v) : Homotopic (transAt i p q) r := by
  -- the two reparametrisations of the coordinate `i`
  let α : I × (N → I) → I := fun x => projIcc 0 1 zero_le_one
    ((1 - (x.1 : ℝ)) * min (2 * (x.2 i : ℝ)) 1 + (x.1 : ℝ) * (x.2 i : ℝ))
  let β : I × (N → I) → I := fun x => projIcc 0 1 zero_le_one
    ((1 - (x.1 : ℝ)) * max (2 * (x.2 i : ℝ) - 1) 0 + (x.1 : ℝ) * (x.2 i : ℝ))
  have hα : Continuous α := continuous_projIcc.comp (by fun_prop)
  have hβ : Continuous β := continuous_projIcc.comp (by fun_prop)
  let H : C(I × (N → I), M) :=
    ⟨fun x => p (Function.update x.2 i (α x)) * q (Function.update x.2 i (β x)),
      (p.1.continuous.comp (continuous_snd.update i hα)).mul
        (q.1.continuous.comp (continuous_snd.update i hβ))⟩
  have h0 : ∀ v, H (0, v) = transAt i p q v := by
    intro v
    have e1 : α (0, v) = projIcc 0 1 zero_le_one (min (2 * (v i : ℝ)) 1) := by simp [α]
    have e2 : β (0, v) = projIcc 0 1 zero_le_one (max (2 * (v i : ℝ) - 1) 0) := by simp [β]
    change p (Function.update v i (α (0, v))) * q (Function.update v i (β (0, v))) = _
    rw [e1, e2, transAt, coe_copy]
    by_cases hv : (v i : ℝ) ≤ 1 / 2
    · rw [if_pos hv, min_eq_left (by linarith), max_eq_right (by linarith), projIcc_left]
      exact (congrArg _ (q.2 _ ⟨i, Or.inl (by simp)⟩)).trans (mul_one _)
    · rw [if_neg hv, min_eq_right (by linarith), max_eq_left (by linarith), projIcc_right]
      exact (congrArg (· * _) (p.2 _ ⟨i, Or.inr (by simp)⟩)).trans (one_mul _)
  have h1 : ∀ v, H (1, v) = r v := by
    intro v
    have e1 : α (1, v) = v i := by simp [α]
    have e2 : β (1, v) = v i := by simp [β]
    change p (Function.update v i (α (1, v))) * q (Function.update v i (β (1, v))) = _
    rw [e1, e2, Function.update_eq_self, hr]
  have hb : ∀ s : I, ∀ v ∈ Cube.boundary N, H (s, v) = 1 := by
    rintro s v ⟨j, hj⟩
    have key : Function.update v i (α (s, v)) ∈ Cube.boundary N ∧
        Function.update v i (β (s, v)) ∈ Cube.boundary N := by
      by_cases hji : j = i
      · subst hji
        rcases hj with hj | hj
        · exact ⟨⟨j, Or.inl (by simp [α, hj])⟩, ⟨j, Or.inl (by simp [β, hj])⟩⟩
        · refine ⟨⟨j, Or.inr ?_⟩, ⟨j, Or.inr ?_⟩⟩ <;> norm_num [α, β, hj]
      · exact ⟨⟨j, by rwa [Function.update_of_ne hji]⟩, ⟨j, by rwa [Function.update_of_ne hji]⟩⟩
    exact (congrArg₂ (· * ·) (p.2 _ key.1) (q.2 _ key.2)).trans (one_mul _)
  exact ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := h1,
           prop' := fun s v hv => (hb s v hv).trans ((transAt i p q).2 v hv).symm }⟩

/-- The class of the pointwise product of two loops at the unit is the product of the classes, in
the opposite order. -/
theorem homotopyClass_eq_mul_of_forall_eq [Nonempty N] {p q r : Ω^ N M (1 : M)}
    (hr : ∀ v, r v = p v * q v) :
    homotopyClass r = homotopyClass q * homotopyClass p := by
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  rw [← homotopyClass_transAt i]
  exact (homotopic_transAt_of_forall_eq_mul i hr).homotopyClass_eq.symm

/-- The class of a pointwise natural power of a loop at the unit is the power of its class. -/
theorem homotopyClass_eq_pow_of_forall_eq [Nonempty N] {p : Ω^ N M (1 : M)} :
    ∀ (n : ℕ) {r : Ω^ N M (1 : M)}, (∀ v, r v = p v ^ n) → homotopyClass r = homotopyClass p ^ n
  | 0, r, hr => by
    obtain rfl : r = const := ext _ _ fun v => (hr v).trans (pow_zero _)
    rw [pow_zero, homotopyClass_const]
  | n + 1, r, hr => by
    let s : Ω^ N M (1 : M) := ⟨⟨fun v => p v ^ n, p.1.continuous.pow n⟩,
      fun v hv => (congrArg (· ^ _) (p.2 v hv)).trans (one_pow _)⟩
    have hs : homotopyClass s = homotopyClass p ^ n :=
      homotopyClass_eq_pow_of_forall_eq n fun _ => rfl
    rw [homotopyClass_eq_mul_of_forall_eq (p := s) (q := p) fun v => (hr v).trans (pow_succ _ _),
      hs, pow_succ']

end Monoid

variable [Group M] [IsTopologicalGroup M]

/-- In a topological group the class of a pointwise integral power of a loop at the unit is the
power of its class. -/
theorem homotopyClass_eq_zpow_of_forall_eq [Nonempty N] {p r : Ω^ N M (1 : M)} (n : ℤ)
    (hr : ∀ v, r v = p v ^ n) : homotopyClass r = homotopyClass p ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact homotopyClass_eq_pow_of_forall_eq m fun v => (hr v).trans (zpow_natCast _ _)
  · let s : Ω^ N M (1 : M) := ⟨⟨fun v => p v ^ m, p.1.continuous.pow m⟩,
      fun v hv => (congrArg (· ^ _) (p.2 v hv)).trans (one_pow _)⟩
    have hs : homotopyClass s = homotopyClass p ^ m :=
      homotopyClass_eq_pow_of_forall_eq m fun _ => rfl
    have h1 : homotopyClass (const : Ω^ N M (1 : M)) = homotopyClass r * homotopyClass s :=
      homotopyClass_eq_mul_of_forall_eq fun v => by
        rw [const_apply]
        show (1 : M) = p v ^ m * r v
        rw [hr v, zpow_neg, zpow_natCast, mul_inv_cancel]
    rw [homotopyClass_const, hs] at h1
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left h1.symm

end GenLoop
