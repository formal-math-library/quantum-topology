/-
Flat connections off split circles are irreducible.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Classes
import Canon.Lemmas.FurtherProofs.SplitCircles.Maps

/-!
# Irreducible flat connections

The holonomies `i` and `j` of a flat connection off split circles have no common centralizer but the
real quaternions.  So the twisted functions which are parallel and imaginary vanish.

## Main result

* `FurtherProofs.SplitCircles.IsFlatFrame.eq_zero`: the theorem.
-/

open scoped Quaternion
open Set

namespace FurtherProofs.SplitCircles

variable {D : Set (ℝ × ℝ)} {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ →L[ℝ] ℍ[ℝ]} {f w : ℝ × ℝ × ℝ → ℍ[ℝ]}

/-- The lines off the boundary of `D`. -/
private theorem continuous_mk_of_notMem (hf : ContinuousOn f (wide D)) {x : ℝ × ℝ}
    (hx : x ∉ frontier D) : Continuous fun t => f (t, x) :=
  hf.comp_continuous (by fun_prop) fun _ => .inr hx

/-- A twisted function which vanishes in the slab is zero. -/
theorem IsTwisted.eq_zero (hf : IsTwisted D f) (hD : IsOpen D) (h : ∀ p ∈ slab, f p = 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ wide D) : f p = 0 := by
  obtain hp | hx : p ∈ slab ∨ p.2 ∉ frontier D := hp
  · exact h p hp
  have h1 : Function.Periodic (fun t => ‖f (t, p.2)‖) (2 * Real.pi) := fun t => by
    simp [hf.add hD t hx, norm_turnUnit]
  obtain ⟨t, ht, h2⟩ := h1.exists_mem_Ico₀ Real.two_pi_pos p.1
  have h3 : EqOn (fun t => f (t, p.2)) 0 (closure (Ioo 0 (2 * Real.pi))) :=
    EqOn.closure (fun t ht => h _ ⟨ht, mem_univ _⟩)
      (continuous_mk_of_notMem hf.contDiffOn.continuousOn hx) continuous_const
  rw [closure_Ioo Real.two_pi_pos.ne] at h3
  refine norm_eq_zero.1 (h2.trans ?_)
  rw [show f (t, p.2) = 0 from h3 (Ico_subset_Icc_self ht), norm_zero]

/-- **Flat connections are irreducible**: a parallel twisted function with imaginary values is
zero. -/
theorem IsFlatFrame.eq_zero (hw : IsFlatFrame D A w) (hD : IsOpen D) {x : ℝ × ℝ}
    (hx : x ∉ closure D) (hA : ∀ p ∈ slab, ∀ v, (A p v).re = 0) (hf : IsTwisted D f)
    (hf0 : ∀ p ∈ slab, (f p).re = 0) (h : Intertwines slab A A f) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ wide D) : f p = 0 := by
  refine hf.eq_zero hD (fun p hp => ?_) hp
  set k : ℝ × ℝ × ℝ → ℍ[ℝ] := fun p => star (w p) * f p * w p
  have hk : Intertwines slab 0 0 k :=
    ((hw.intertwines.star hA fun _ _ _ => rfl).mul h).mul hw.intertwines
  have hk1 {q : ℝ × ℝ × ℝ} (hq : q ∈ slab) : k q = k p :=
    hk.eq isOpen_slab convex_slab.isPreconnected hq hp
  have hconj {e : ℍ[ℝ]} (he : e * star e = 1) (a b : ℍ[ℝ]) :
      star (star e * a * e) * (star e * b * e) * (star e * a * e) =
        star e * (star a * b * a) * e := by
    have h (x : ℍ[ℝ]) : e * (star e * x) = x := by rw [← mul_assoc, he, one_mul]
    simp only [star_mul, star_star, mul_assoc, h]
  have h1 : k p = star unitJ * k p * unitJ := by
    have ht : Real.pi ∈ Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    have h0 : (Real.pi, 0, 0) ∈ slab := ⟨ht, mem_univ _⟩
    rw [← hk1 h0, ← hconj unitJ_mul_star, hk1 h0, ← hk1 (q := (Real.pi, 0 + 2 * Real.pi, 0))
      ⟨ht, mem_univ _⟩]
    simp only [k, hw.turn 0 0 (Ioo_subset_Icc_self ht), hf.turn (.inl h0)]
    rfl
  have h2 : k p = star unitI * k p * unitI := by
    have h3 : EqOn (fun t => k (t, x)) (fun _ => k p) (Icc 0 (2 * Real.pi)) := by
      have h4 : ContinuousOn (fun t => w (t, x)) (Icc 0 (2 * Real.pi)) :=
        hw.continuousOn.comp (by fun_prop) fun t ht => ⟨ht, mem_univ _⟩
      refine EqOn.of_subset_closure (s := Ioo 0 (2 * Real.pi)) (fun t ht => hk1 ⟨ht, mem_univ _⟩)
        ((h4.star.mul (continuous_mk_of_notMem hf.contDiffOn.continuousOn
          fun h => hx h.1).continuousOn).mul h4) continuousOn_const Ioo_subset_Icc_self ?_
      rw [closure_Ioo Real.two_pi_pos.ne]
    have h5 := h3 (left_mem_Icc.2 Real.two_pi_pos.le)
    have h6 := h3 (right_mem_Icc.2 Real.two_pi_pos.le)
    have h7 := hf.add_of_notMem (t := 0) hx
    rw [zero_add] at h7
    simp only at h5 h6
    rw [← h5, ← hconj unitI_mul_star, h5, ← h6]
    simp only [k, hw.eq_of_notMem hx, h7]
    rfl
  have h3 : w p * star (w p) = 1 := hw.mul_star_self (Ioo_subset_Icc_self hp.1) p.2
  have h4 : k p = 0 := by
    have h4 : (k p).re = 0 := by rw [re_mul_comm, ← mul_assoc, h3, one_mul, hf0 p hp]
    have hi := congrArg QuaternionAlgebra.imI h1
    have hj := congrArg QuaternionAlgebra.imJ h2
    have hk := congrArg QuaternionAlgebra.imK h2
    simp at hi hj hk
    ext <;> simp <;> linarith
  calc f p = w p * star (w p) * f p * (w p * star (w p)) := by rw [h3, one_mul, mul_one]
    _ = w p * k p * star (w p) := by simp only [k, mul_assoc]
    _ = 0 := by rw [h4, mul_zero, zero_mul]

end FurtherProofs.SplitCircles
