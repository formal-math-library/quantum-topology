import Canon.Lemmas.FurtherProofs.SplitCircles.Extension
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# Classes of flat connections off split circles

A flat connection off split circles in a torus times the line has a parallel frame.  Its holonomies
through the discs determine the connection up to a gauge transformation.

## Main results

* `FurtherProofs.SplitCircles.IsFlatFrame.exists_intertwines`
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.SplitCircles

/-- The zero function is twisted. -/
theorem isTwisted_zero (D : Set (ℝ × ℝ)) : IsTwisted D 0 where
  contDiffOn := contDiffOn_const
  add_of_mem _ := rfl
  add_of_notMem _ := show (0 : ℍ[ℝ]) = star unitI * 0 * unitI by rw [mul_zero, zero_mul]
  turn _ := show (0 : ℍ[ℝ]) = star unitJ * 0 * unitJ by rw [mul_zero, zero_mul]

theorem norm_turnUnit (D : Set (ℝ × ℝ)) (x : ℝ × ℝ) : ‖turnUnit D x‖ = 1 := by
  have h := congrArg norm (star_turnUnit_mul D x)
  rw [norm_mul, norm_star, norm_one, ← sq] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_twistedExtension (D : Set (ℝ × ℝ)) (f : ℝ × ℝ × ℝ → ℍ[ℝ]) (p : ℝ × ℝ × ℝ) :
    ‖twistedExtension D f p‖ = ‖f (toIcoMod Real.two_pi_pos 0 p.1, p.2)‖ := by
  simp [twistedExtension, norm_turnUnit]

variable {D : Set (ℝ × ℝ)} {A B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} {u w : ℝ × ℝ × ℝ → ℍ[ℝ]}

theorem IsFrame.mul_star_self (hu : IsFrame A u) {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi))
    (x : ℝ × ℝ) : u (t, x) * star (u (t, x)) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu.norm x ht, one_mul,
    Quaternion.coe_one]

theorem IsFrame.star_mul_self (hu : IsFrame A u) {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi))
    (x : ℝ × ℝ) : star (u (t, x)) * u (t, x) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu.norm x ht, one_mul,
    Quaternion.coe_one]

theorem IsFrame.eq_mul_holonomy (hu : IsFrame A u) (x : ℝ × ℝ) :
    u (2 * Real.pi, x) = u (0, x) * holonomy u x := by
  rw [holonomy, ← mul_assoc, hu.mul_star_self (left_mem_Icc.2 Real.two_pi_pos.le), one_mul]

theorem IsFrame.holonomy_mul_star (hu : IsFrame A u) (x : ℝ × ℝ) :
    holonomy u x * star (holonomy u x) = 1 := by
  rw [holonomy, star_mul, star_star, mul_assoc, ← mul_assoc (u (2 * Real.pi, x)),
    hu.mul_star_self (right_mem_Icc.2 Real.two_pi_pos.le), one_mul,
    hu.star_mul_self (left_mem_Icc.2 Real.two_pi_pos.le)]

theorem IsFlatFrame.eq_of_notMem (hu : IsFlatFrame D A u) {x : ℝ × ℝ} (hx : x ∉ closure D) :
    u (2 * Real.pi, x) = star unitI * u (0, x) * unitI := by
  have h : star (u (0, x)) * unitI * u (2 * Real.pi, x) = unitI := hu.twistedHolonomy_eq hx
  have h' := congrArg (star unitI * u (0, x) * ·) h
  rw [mul_assoc (star unitI), ← mul_assoc (u (0, x)), ← mul_assoc (u (0, x)),
    hu.mul_star_self (left_mem_Icc.2 Real.two_pi_pos.le), one_mul, ← mul_assoc, star_unitI_mul,
    one_mul] at h'
  exact h'

/-- **The class of a flat connection** is determined by its holonomies through the discs. -/
theorem IsFlatFrame.exists_intertwines (hD : IsOpen D)
    (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D)
    (hA : IsConnection D A) (hB : IsConnection D B) (hu : IsFlatFrame D A u)
    (hw : IsFlatFrame D B w) (h : ∀ x ∈ D, holonomy u x = holonomy w x) :
    ∃ g, IsTwisted D g ∧ (∀ p ∈ wide D, ‖g p‖ = 1) ∧ Intertwines (wide D) A B g := by
  let f (p : ℝ × ℝ × ℝ) : ℍ[ℝ] := u p * star (w p)
  have hf : ContinuousOn f (closure slab) := by
    rw [closure_slab]
    exact hu.continuousOn.mul hw.continuousOn.star
  have hf' (p : ℝ × ℝ × ℝ) (hp : p ∈ slab) : HasFDerivAt f (mapDeriv A B 0 f p) p := by
    have ha := (hu.intertwines p hp).1.hasFDerivAt
    have hb := (hw.intertwines p hp).1.hasFDerivAt
    have : StarModule ℝ ℍ[ℝ] :=
      ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
    refine (ha.mul' hb.star).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    change u p * star (fderiv ℝ w p v) + fderiv ℝ u p v * star (w p) = _
    have hB' : star (B p v) = -B p v := Quaternion.star_eq_neg.2 (hB.re (Or.inl hp) v)
    rw [(hu.intertwines p hp).2, (hw.intertwines p hp).2, mapDeriv_apply, star_sub, star_mul,
      star_mul, hB']
    simp [f, mul_assoc, sub_eq_add_neg]
  have h₀ (x : ℝ × ℝ) (hx : x ∉ frontier D) :
      f (2 * Real.pi, x) = star (turnUnit D x) * f (0, x) * turnUnit D x := by
    by_cases hxD : x ∈ D
    · rw [turnUnit_of_mem hxD, star_one, one_mul, mul_one]
      simp only [f]
      rw [hu.eq_mul_holonomy, hw.eq_mul_holonomy, h x hxD, star_mul, mul_assoc,
        ← mul_assoc (holonomy w x), hw.holonomy_mul_star, one_mul]
    · rw [turnUnit_of_notMem hxD]
      simp only [f]
      rw [hu.eq_of_notMem (notMem_closure hD hx hxD), hw.eq_of_notMem (notMem_closure hD hx hxD)]
      simp only [star_mul, star_star, mul_assoc]
      rw [← mul_assoc unitI (star unitI), unitI_mul_star, one_mul]
  have hZ := fun _ : ℝ × ℝ × ℝ => isTwisted_zero D
  refine ⟨twistedExtension D f, isTwisted_twistedExtension hD hA.isTwisted hB.isTwisted hZ hD' hf
    hf' h₀ fun t ht y z => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have h₁ : u (t, y + 2 * Real.pi, z) = star unitJ * u (t, y, z) * unitJ :=
      hu.turn y z ⟨ht.1, ht.2.le⟩
    have h₂ : w (t, y + 2 * Real.pi, z) = star unitJ * w (t, y, z) * unitJ :=
      hw.turn y z ⟨ht.1, ht.2.le⟩
    simp only [f]
    rw [h₁, h₂]
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc unitJ (star unitJ), unitJ_mul_star, one_mul]
  · have ht := Ico_subset_Icc_self (zero_add (2 * Real.pi) ▸ toIcoMod_mem_Ico Real.two_pi_pos 0 p.1)
    rw [norm_twistedExtension, norm_mul, norm_star, hu.norm p.2 ht, hw.norm p.2 ht, one_mul]
  · have := hasFDerivAt_twistedExtension hD hA.isTwisted hB.isTwisted hZ hf hf' h₀ hp
    refine ⟨this.differentiableAt, fun v => ?_⟩
    rw [this.fderiv, mapDeriv_apply]
    simp

end FurtherProofs.SplitCircles
