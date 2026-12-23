/-
The rotations of the ring lift to its covering.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitTubes
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleAction

/-!
# The rotations of the ring

If the holes of the ring are invariant under the rotations of the first coordinate, then these lift
to an action of the line on the covering.

## Main definitions

* `FurtherProofs.PropertyP.RingHole.IsRound`: the holes are invariant.

## Main results

* `FurtherProofs.PropertyP.RingHole.exists_isRotation`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace Complex

noncomputable section

namespace FurtherProofs.PropertyP.RingHole

variable {F : RingHole} {m : ℕ}

/-- The holes do not change with the rotations along the ring. -/
def IsRound (F : RingHole) : Prop := ∀ (s : ℝ) q, F (exp (s * I) * q.1, q.2) = F q

/-- A point of the covering is given by a point of the ring and square roots. -/
private theorem piece_ext {x y : F.piece m} (h : F.base m x = F.base m y)
    (h₀ : F.root m 0 x = F.root m 0 y) (h₁ : F.root m 1 x = F.root m 1 y) : x = y :=
  IsLabelling.ext (hA := F.isLabelling m) h (Fin.forall_fin_two.2 ⟨h₀, h₁⟩)

private theorem exp_mul_sq (s : ℝ) : exp (Real.pi * s * I) ^ 2 = exp (2 * Real.pi * s * I) := by
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

namespace IsRotation

variable {s t : ℝ} {ρ σ : F.piece m → F.piece m} (h : F.IsRotation m s ρ)
include h

/-- There is only one lift with the given roots. -/
theorem eq (h' : F.IsRotation m s σ) : ρ = σ := funext fun x => piece_ext
  ((h x).1.trans (h' x).1.symm) ((h x).2.1.trans (h' x).2.1.symm) ((h x).2.2.trans (h' x).2.2.symm)

theorem comp (h' : F.IsRotation m t σ) : F.IsRotation m (s + t) (ρ ∘ σ) := fun x => by
  obtain ⟨h1, h2, h3⟩ := h (σ x)
  obtain ⟨h4, h5, h6⟩ := h' x
  have key (a : ℝ → ℂ) (ha : a (s + t) = a s + a t) (z : ℂ) :
      exp (a s) * (exp (a t) * z) = exp (a (s + t)) * z := by
    rw [ha, exp_add, mul_assoc]
  rw [h4] at h1
  rw [h5] at h2
  rw [h6] at h3
  exact ⟨h1.trans (Prod.ext (key (fun s => 2 * Real.pi * s * I) (by push_cast; ring) _) rfl),
    h2.trans (key (fun s => Real.pi * (m * s) * I) (by push_cast; ring) _),
    h3.trans (key (fun s => Real.pi * s * I) (by push_cast; ring) _)⟩

theorem apply_smul (g : Fin 2 → ℤˣ) (x : F.piece m) : ρ (g • x) = g • ρ x := by
  have h1 (y : F.piece m) (i) : F.root m i (g • y) = (g i : ℤ) * F.root m i y :=
    IsLabelling.root_smul g i y
  refine piece_ext ?_ ?_ ?_
  · rw [base_smul, (h _).1, base_smul, (h x).1]
  · rw [h1, (h _).2.1, h1, (h x).2.1, mul_left_comm]
  · rw [h1, (h _).2.2, h1, (h x).2.2, mul_left_comm]

end IsRotation

theorem isRotation_zero : F.IsRotation m 0 id := fun x => by simp

/-- A full turn is an element of the group. -/
theorem isRotation_one : F.IsRotation m 1 fun x => (![(-1) ^ m, -1] : Fin 2 → ℤˣ) • x := fun x => by
  have h1 (g : Fin 2 → ℤˣ) (i) : F.root m i (g • x) = (g i : ℤ) * F.root m i x :=
    IsLabelling.root_smul g i x
  have h2 : exp (Real.pi * (m * (1 : ℝ)) * I) = (-1) ^ m := by
    rw [← exp_pi_mul_I, ← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [base_smul, h1, h1, h2]
  simp

/-- **The rotations of the ring lift to its covering.** -/
theorem exists_isRotation (hF : F.IsRound) :
    ∃ Θ : ℝ → F.piece m → F.piece m, (∀ s, F.IsRotation m s (Θ s)) ∧
      IsCircleAction (𝓡 4) (![(-1) ^ m, -1] : Fin 2 → ℤˣ) Θ
        fun x => (F.base m x).1 / ‖(F.base m x).1‖ := by
  have hexp (s : ℝ) : exp (2 * Real.pi * s * I) = exp ((2 * Real.pi * s : ℝ) * I) := by
    push_cast
    rfl
  have h0 (s : ℝ) (x : F.piece m) : ∃ y, F.base m y =
      (exp (2 * Real.pi * s * I) * (F.base m x).1, (F.base m x).2) ∧ ∀ i, F.root m i y =
        (![exp (Real.pi * (m * s) * I) * F.root m 0 x, exp (Real.pi * s * I) * F.root m 1 x] :
          Fin 2 → ℂ) i := by
    have hx : F.base m x ∈ F.part := base_mem x
    have hr (i : Fin 2) : F.root m i x ^ 2 = F.label m i (F.base m x) := IsLabelling.root_sq i x
    refine IsLabelling.exists_root_eq (F.isLabelling m) finrank_ring isLocalFrameOn_ringFrame
      ⟨mem_ring.2 ⟨mul_ne_zero (exp_ne_zero _) hx.1.1, ?_⟩, ?_⟩ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · show Real.log ‖exp (2 * Real.pi * s * I) * (F.base m x).1‖ ^ 2 + ‖(F.base m x).2‖ ^ 2 < 3 ^ 2
      rw [hexp, norm_mul, norm_exp_ofReal_mul_I, one_mul]
      exact hx.1.2
    · rw [hexp, hF]
      exact hx.2
    · have h1 : exp (Real.pi * (m * s) * I) ^ 2 = exp (2 * Real.pi * s * I) ^ m := by
        rw [← exp_nat_mul, ← exp_nat_mul]
        congr 1
        push_cast
        ring
      refine (mul_pow _ _ 2).trans ?_
      rw [hr, h1]
      show _ * ((F.base m x).1 ^ m * F (F.base m x)) =
        (exp (2 * Real.pi * s * I) * (F.base m x).1) ^ m * F (_, _)
      rw [hexp, hF, mul_pow, ← mul_assoc]
    · refine (mul_pow _ _ 2).trans ?_
      rw [hr, exp_mul_sq]
      rfl
  choose Θ hΘ hΘ' using h0
  have hrot (s) : F.IsRotation m s (Θ s) := fun x => ⟨hΘ s x, hΘ' s x 0, hΘ' s x 1⟩
  have hne (x : F.piece m) : (F.base m x).1 ≠ 0 := (base_mem x).1.1
  refine ⟨Θ, hrot, ?_, fun x => congrFun ((hrot 0).eq isRotation_zero) x,
    fun s t x => congrFun ((hrot _).eq ((hrot s).comp (hrot t))) x,
    fun x => congrFun ((hrot 1).eq isRotation_one) x, fun g s x => (hrot s).apply_smul g x, ?_,
    fun x => ?_, fun g x => ?_, fun s x => ?_⟩
  · refine contMDiffOn_univ.1 (IsLabelling.contMDiffOn_of_root (hA := F.isLabelling m)
      (hE := finrank_ring) (he := isLocalFrameOn_ringFrame) isOpen_univ ?_ fun i => ?_)
    · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ => (exp (2 * Real.pi * p.1 * I) * p.2.1, p.2.2) :=
        ((((contDiff_const.mul (ofRealCLM.contDiff.comp contDiff_fst)).mul
          contDiff_const).cexp).mul contDiff_snd.fst).prodMk contDiff_snd.snd
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × ℂ × ℂ) ∞
          fun z : ℝ × F.piece m => (z.1, F.base m z.2) :=
        contMDiff_fst.prodMk_space (contMDiff_base.comp contMDiff_snd)
      have h3 := h1.contMDiff.comp h2
      exact (h3.congr fun z => hΘ z.1 z.2).contMDiffOn
    · have h1 {a : ℝ → ℂ} (ha : Continuous a) (i) :
          Continuous fun z : ℝ × F.piece m => exp (a z.1) * F.root m i z.2 :=
        (ha.cexp.comp continuous_fst).mul ((F.continuous_root m i).comp continuous_snd)
      have h2 : ∀ i, Continuous fun z : ℝ × F.piece m => F.root m i (Θ z.1 z.2) :=
        Fin.forall_fin_two.2
          ⟨(h1 (a := fun s => Real.pi * (m * s) * I) (by fun_prop) 0).congr fun z =>
            (hΘ' z.1 z.2 0).symm, (h1 (a := fun s => Real.pi * s * I) (by fun_prop) 1).congr
              fun z => (hΘ' z.1 z.2 1).symm⟩
      exact (h2 i).continuousOn
  · have h1 : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => q.1 / ‖q.1‖) {q | q.1 ≠ 0} := by
      simp only [div_eq_inv_mul, ← ofReal_inv, ← real_smul]
      exact ((contDiff_fst.contDiffOn.norm ℝ fun _ hq => hq).inv
        fun q (hq : q.1 ≠ 0) => norm_ne_zero_iff.2 hq).smul contDiff_fst.contDiffOn
    exact h1.contMDiffOn.comp_contMDiff contMDiff_base hne
  · rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne x))]
  · simp only [base_smul]
  · rw [hΘ, norm_mul, hexp, norm_exp_ofReal_mul_I, one_mul, mul_div_assoc]

/-- The lifts of the rotations are an action of the line. -/
theorem isCircleAction_of_isRotation (hF : F.IsRound) {Θ : ℝ → F.piece m → F.piece m}
    (hΘ : ∀ s, F.IsRotation m s (Θ s)) :
    IsCircleAction (𝓡 4) (![(-1) ^ m, -1] : Fin 2 → ℤˣ) Θ
      fun x => (F.base m x).1 / ‖(F.base m x).1‖ := by
  obtain ⟨Θ', h, h'⟩ := exists_isRotation (m := m) hF
  rwa [show Θ = Θ' from funext fun s => (hΘ s).eq (h s)]

end FurtherProofs.PropertyP.RingHole
