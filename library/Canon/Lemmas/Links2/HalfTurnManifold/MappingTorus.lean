import Canon.Manifold3.HalfTurnManifold
import Canon.Published2.HalfTurnManifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The half-turn manifold as a mapping torus

## Main results

* `Published2.HalfTurnManifold.isHalfTurnManifold_space`: the half-turn manifold is homeomorphic to
  the mapping torus of the map `-id` of the 2-torus.
-/

open Manifold

namespace Published2.HalfTurnManifold

/-- Two real numbers with the same image in the circle `ℝ / ℤ` differ by an integer. -/
private theorem exists_int_of_coe_eq {a b : ℝ} (h : (a : UnitAddCircle) = b) :
    ∃ n : ℤ, a = b + n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [← sub_eq_iff_eq_add', ← hn, zsmul_one]⟩

/-- The half-turn manifold is the mapping torus of the map `-id` of the 2-torus. -/
theorem isHalfTurnManifold_space : Manifold3.IsHalfTurnManifold Space := by
  let c : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hc (z : Circle) : c.symm z⁻¹ = -c.symm z := by
    rw [c.symm_apply_eq]
    simp only [c, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_neg]
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero, Homeomorph.apply_symm_apply]
  let f (p : (Circle × Circle) × unitInterval) : FlatTorus 3 :=
    ![((p.2 / 2 : ℝ) : UnitAddCircle), c.symm p.1.1, c.symm p.1.2]
  have hf : Continuous f := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (AddCircle.continuous_mk' 1).comp (by fun_prop)
    · exact c.symm.continuous.comp (by fun_prop)
    · exact c.symm.continuous.comp (by fun_prop)
  let F : Homeomorph.MappingTorus (Homeomorph.inv (Circle × Circle)) → Space :=
    Quot.lift (fun p => Quotient.mk _ (f p)) fun ⟨⟨z, w⟩, t⟩ ⟨a, s⟩ h => by
      obtain ⟨rfl, rfl, rfl⟩ : t = 0 ∧ s = 1 ∧ a = (z⁻¹, w⁻¹) := h
      refine mk_eq_mk_iff.2 (.inr (funext fun i => ?_))
      fin_cases i
      · change ((0 / 2 : ℝ) : UnitAddCircle) + ((1 / 2 : ℝ) : UnitAddCircle) = _
        rw [zero_div, AddCircle.coe_zero, zero_add]
        rfl
      · exact (hc z).symm
      · exact (hc w).symm
  have hF : Continuous F :=
    continuous_quot_lift _ (continuous_quotient_mk'.comp hf)
  have hb : Function.Bijective F := by
    constructor
    · rintro ⟨⟨⟨z, w⟩, t⟩⟩ ⟨⟨⟨z', w'⟩, s⟩⟩ h
      have ht := t.2
      have hs := s.2
      obtain h | h := mk_eq_mk_iff.1 h
      · obtain ⟨n, hn⟩ := exists_int_of_coe_eq (congrFun h 0)
        obtain rfl : z = z' := c.symm.injective (congrFun h 1)
        obtain rfl : w = w' := c.symm.injective (congrFun h 2)
        have h1 : (-1 : ℤ) < n := by exact_mod_cast (by linarith [ht.1, hs.2] : (-1 : ℝ) < n)
        have h2 : n < 1 := by exact_mod_cast (by linarith [ht.2, hs.1] : (n : ℝ) < 1)
        obtain rfl : n = 0 := by lia
        obtain rfl : t = s := Subtype.ext (by simpa using hn)
        rfl
      · have h0 : ((t / 2 + 1 / 2 : ℝ) : UnitAddCircle) = ((s / 2 : ℝ) : UnitAddCircle) :=
          congrFun h 0
        obtain ⟨n, hn⟩ := exists_int_of_coe_eq h0
        obtain rfl : z⁻¹ = z' := c.symm.injective ((hc z).trans (congrFun h 1))
        obtain rfl : w⁻¹ = w' := c.symm.injective ((hc w).trans (congrFun h 2))
        have h1 : (-1 : ℤ) < n := by exact_mod_cast (by linarith [ht.1, hs.2] : (-1 : ℝ) < n)
        have h2 : n < 2 := by exact_mod_cast (by linarith [ht.2, hs.1] : (n : ℝ) < 2)
        obtain rfl | rfl : n = 0 ∨ n = 1 := by lia
        · rw [Int.cast_zero] at hn
          exact Quot.sound ⟨Subtype.ext (show (t : ℝ) = 0 by linarith [ht.1, hs.2]),
            Subtype.ext (show (s : ℝ) = 1 by linarith [ht.1, hs.2]), rfl⟩
        · rw [Int.cast_one] at hn
          exact (Quot.sound ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [ht.2, hs.1]),
            Subtype.ext (show (t : ℝ) = 1 by linarith [ht.2, hs.1]), (inv_inv (z, w)).symm⟩).symm
    · intro q
      obtain ⟨q, rfl⟩ := Quotient.mk_surjective q
      have hr := (AddCircle.equivIco (1 : ℝ) 0 (q 0)).2
      have hq : ((AddCircle.equivIco (1 : ℝ) 0 (q 0) : ℝ) : UnitAddCircle) = q 0 :=
        AddCircle.coe_equivIco
      generalize (AddCircle.equivIco (1 : ℝ) 0 (q 0) : ℝ) = r at hr hq
      obtain hr' | hr' := le_total r (1 / 2)
      · refine ⟨Quot.mk _ ((c (q 1), c (q 2)), ⟨2 * r, by linarith [hr.1], by linarith⟩),
          congrArg (Quotient.mk _) (funext fun i => ?_)⟩
        fin_cases i
        · exact (congrArg _ (mul_div_cancel_left₀ r two_ne_zero)).trans hq
        · exact c.symm_apply_apply _
        · exact c.symm_apply_apply _
      · refine ⟨Quot.mk _ ((c (-q 1), c (-q 2)), ⟨2 * r - 1, by linarith, by linarith [hr.2]⟩),
          (mk_eq_mk_iff.2 (.inr (funext fun i => ?_))).symm⟩
        fin_cases i
        · change q 0 + ((1 / 2 : ℝ) : UnitAddCircle) = (((2 * r - 1) / 2 : ℝ) : UnitAddCircle)
          rw [← hq, ← AddCircle.coe_add, ← AddCircle.coe_add_period 1 ((2 * r - 1) / 2)]
          exact congrArg _ (by ring)
        · exact (c.symm_apply_apply _).symm
        · exact (c.symm_apply_apply _).symm
  exact ⟨(hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hb)).symm⟩

end Published2.HalfTurnManifold
