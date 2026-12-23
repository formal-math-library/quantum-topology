/-
Maps to the circle which turn evenly around the loops of an open set.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionTorusDuals
import Canon.Lemmas.FurtherProofs.Excision.ClassSigns

/-!
# Even windings

A map to the circle has a square root over an open set when it turns evenly around the loops there.
The root which starts at `1` after the map has passed `1` jumps where this happens, so the roots are
read as signs which change there.

## Main result

* `FarTopology.Excision.vanishesOn_windingClass_iff`: even windings and signs.
-/

open scoped Topology
open Set FarTopology.Excision.TorusModel FarTopology.Excision.CircleModel GaugeAnalysis.Excision

namespace FarTopology.Excision

variable {M : Type} [TopologicalSpace M]

/-- Along the paths in a set where a map to the circle turns evenly around the loops, the parity of
the turns depends on the end points alone. -/
theorem exists_parity {F : C(M, Circle)} {N : Set M} (h : VanishesOn (windingClass F) N) :
    ∃ ε : M → ℤˣ, ∀ x y (q : Path x y), range q ⊆ N → ε y = ε x * (-1) ^ turnsAlong F q :=
  exists_potential (fun _ _ _ => turnsAlong_trans F) fun x γ hγ =>
    (turnsAlong_loop F γ).trans (h x γ hγ)

open Classical in
/-- **Even windings.**  A map to the circle turns evenly around the loops in an open set when there
is a sign on the set which changes where the map passes `1`. -/
theorem vanishesOn_windingClass_iff [LocallyPathConnectedSpace M] {F : C(M, Circle)} {N : Set M}
    (hN : IsOpen N) : VanishesOn (windingClass F) N ↔ ∃ ε : M → ℤˣ, ∀ m ∈ N, ∀ᶠ y in 𝓝 m,
      ε y = if F m = 1 ∧ (F y : ℂ).im < 0 then -ε m else ε m := by
  constructor
  · intro h
    obtain ⟨ε, hε⟩ := exists_parity h
    refine ⟨ε, fun m hm => ?_⟩
    by_cases h1 : F m = 1
    · have h2 : N ∩ {y | (F y : ℂ) ∈ Complex.slitPlane} ∈ 𝓝 m :=
        (hN.inter (Complex.isOpen_slitPlane.preimage (by fun_prop))).mem_nhds ⟨hm, by simp [h1]⟩
      obtain ⟨V, ⟨hV, hVc⟩, hVN⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis m).mem_iff.1 h2
      filter_upwards [hV] with y hy
      obtain ⟨q, hq⟩ := hVc.joinedIn m (mem_of_mem_nhds hV) y hy
      rw [hε m y q (by rintro _ ⟨t, rfl⟩; exact (hVN (hq t)).1)]
      let Γ : Path 0 (Complex.arg (F y)) := ⟨⟨fun t => Complex.arg (F (q t)), by
        refine continuous_iff_continuousAt.2 fun t => ?_
        exact (Complex.continuousAt_arg (hVN (hq t)).2).comp
          (f := fun t => (F (q t) : ℂ)) (by fun_prop)⟩, by simp [h1], by simp⟩
      have h4 := Complex.neg_pi_lt_arg (F y)
      have h5 := Complex.arg_le_pi (F y)
      rcases lt_or_ge (F y : ℂ).im 0 with h3 | h3
      · rw [turnsAlong_eq F q ⟨le_rfl, Real.two_pi_pos⟩ (β := Complex.arg (F y) + 2 * Real.pi)
          ⟨by linarith, by linarith [Complex.arg_neg_iff.2 h3]⟩ (-1) (by push_cast; ring) Γ
          fun t => Circle.exp_arg _]
        simp [h1, h3]
      · rw [turnsAlong_eq F q ⟨le_rfl, Real.two_pi_pos⟩ (β := Complex.arg (F y))
          ⟨Complex.arg_nonneg_iff.2 h3, by linarith [Real.pi_pos]⟩ 0 (by simp) Γ
          fun t => Circle.exp_arg _]
        simp [h3.not_gt]
    · have h2 : N ∩ {y | F y ≠ 1} ∈ 𝓝 m :=
        (hN.inter (isOpen_ne.preimage F.continuous)).mem_nhds ⟨hm, h1⟩
      obtain ⟨V, ⟨hV, hVc⟩, hVN⟩ :=
        (LocallyPathConnectedSpace.path_connected_basis m).mem_iff.1 h2
      filter_upwards [hV] with y hy
      obtain ⟨q, hq⟩ := hVc.joinedIn m (mem_of_mem_nhds hV) y hy
      rw [hε m y q (by rintro _ ⟨t, rfl⟩; exact (hVN (hq t)).1),
        turnsAlong_eq_zero F q fun t => (hVN (hq t)).2]
      simp [h1]
  · rintro ⟨ε, hε⟩ x γ hγ
    obtain ⟨a, b, Γ, hΓ, hab⟩ := hasWinding_winding (γ.map F.continuous)
    have h0 := Real.two_pi_pos
    have h1 : IsLocallyConstant fun t => ε (γ t) * ⌊Γ t / (2 * Real.pi)⌋.negOnePow := by
      refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun t₀ => ?_
      have h2 := γ.continuous.continuousAt.eventually (hε (γ t₀) (hγ ⟨t₀, rfl⟩))
      have h3 : Circle.exp (Γ t₀) = F (γ t₀) := hΓ t₀
      by_cases h4 : F (γ t₀) = 1
      · obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 (h3.trans h4)
        have h5 : ∀ᶠ t in 𝓝 t₀, |Γ t - Γ t₀| < Real.pi := by
          have := Γ.continuous.continuousAt (x := t₀)
          exact Metric.continuousAt_iff'.1 this _ Real.pi_pos
        filter_upwards [h2, h5] with t ht ht'
        rw [hk, abs_lt] at ht'
        have h6 : (F (γ t) : ℂ).im = Real.sin (Γ t - k * (2 * Real.pi)) := by
          rw [Real.sin_sub_int_mul_two_pi, ← Complex.exp_ofReal_mul_I_im, ← Circle.coe_exp, hΓ]
          rfl
        rw [ht, hk, mul_div_cancel_right₀ _ h0.ne', Int.floor_intCast]
        rcases lt_or_ge (Γ t - k * (2 * Real.pi)) 0 with h7 | h7
        · have h8 : ⌊Γ t / (2 * Real.pi)⌋ = k - 1 := by
            rw [Int.floor_eq_iff, le_div_iff₀ h0, div_lt_iff₀ h0]
            push_cast
            constructor <;> linarith
          rw [if_pos ⟨h4, h6 ▸ Real.sin_neg_of_neg_of_neg_pi_lt h7 ht'.1⟩, h8, Int.negOnePow_sub]
          simp
        · have h8 : ⌊Γ t / (2 * Real.pi)⌋ = k := by
            rw [Int.floor_eq_iff, le_div_iff₀ h0, div_lt_iff₀ h0]
            constructor <;> linarith
          rw [if_neg fun h => h.2.not_ge (h6 ▸ Real.sin_nonneg_of_nonneg_of_le_pi h7 ht'.2.le), h8]
      · have h5 : (⌊Γ t₀ / (2 * Real.pi)⌋ : ℝ) < Γ t₀ / (2 * Real.pi) :=
          (Int.floor_le _).lt_of_ne fun h => h4 (h3.symm.trans (Circle.exp_eq_one.2
            ⟨_, (div_eq_iff h0.ne').1 h.symm⟩))
        have h6 : ContinuousAt (fun t => Γ t / (2 * Real.pi)) t₀ := by fun_prop
        filter_upwards [h2, h6.eventually (Ioo_mem_nhds h5 (Int.lt_floor_add_one _))] with t ht ht'
        rw [ht, if_neg fun h => h4 h.1, Int.floor_eq_iff.2 ⟨ht'.1.le, ht'.2⟩]
    have h2 := h1.apply_eq_of_preconnectedSpace 0 1
    have h3 : b = a + (winding (γ.map F.continuous) : ℝ) * (2 * Real.pi) := by linarith
    simp only [γ.source, γ.target, Γ.source, Γ.target] at h2
    rw [h3, add_div, mul_div_cancel_right₀ _ h0.ne', Int.floor_add_intCast, Int.negOnePow_add,
      ← mul_assoc, left_eq_mul, Int.negOnePow_eq_one_iff, even_iff_two_dvd] at h2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h2

end FarTopology.Excision
