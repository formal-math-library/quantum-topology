/-
Circles of the torus that meet in several points in one direction.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknot
import Canon.Lemmas.Manifold3.HandleslideDegree

/-!
# Circles that cross in one direction

With the first two circles of `FloerAnalysis.FramedUnknot` interchanged, the circle
`y = m x + π / 2` meets `y = 0` in `|m|` points, always in the same direction.  It is a framing for
`m = 1` and `m = -1` only, and never a translate, also when it meets the circle in two points.

## Main results

* `FloerAnalysis.FramedUnknot.isTwoHandleTriple_swap_iff`: the triple has one component and `m` is a
  unit.
-/

open scoped Real
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.FramedUnknot

open TorusCircles

/-- The framing meets the circle `y = 0` once only if it is a unit. -/
theorem isUnit_of_ncard_inter_eq_one {m : ℤ}
    (h : (range (curveA 0) ∩ range (curveC m 0)).ncard = 1) : IsUnit m := by
  obtain ⟨q, hq⟩ := ncard_eq_one.1 h
  have hq' : q ∈ range (curveA 0) ∩ range (curveC m 0) := hq ▸ rfl
  have e : q = AngleTorus.mk q.1 1 := Prod.ext rfl (mem_range_meridianCurve.1 hq'.1)
  rw [e, mem_inter_curveA_curveC] at hq'
  have hm : m ≠ 0 := by
    rintro rfl
    exact exp_half_pi_ne_one (by simpa using hq')
  have h' : AngleTorus.mk (q.1 * Circle.exp (2 * π / m)) 1 ∈ ({q} : Set AngleTorus) := by
    rw [← hq, mem_inter_curveA_curveC, mul_zpow, exp_zpow, mul_div_cancel₀ _ (by exact_mod_cast hm),
      Circle.exp_two_pi, mul_one, hq']
  have h1 : Circle.exp (2 * π / m) = 1 := mul_eq_left.1 (congrArg Prod.fst h')
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h1
  have hpi := Real.pi_pos
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have h2 : (m * k : ℝ) = 1 := by
    field_simp at hk
    linarith
  exact IsUnit.of_mul_eq_one k (by exact_mod_cast h2)

/-- The common point of the circle `y = 0` and a framing that is a unit. -/
theorem inter_curveA_curveC {m : ℤ} (hm : IsUnit m) : range (curveA 0) ∩ range (curveC m 0) =
    {AngleTorus.mk ((Circle.exp (π / 2))⁻¹ ^ m) 1} := by
  have key : ∀ u : Circle, Circle.exp (π / 2) * u ^ m = 1 ↔ u = (Circle.exp (π / 2))⁻¹ ^ m := by
    rcases Int.isUnit_iff.1 hm with rfl | rfl
    · exact fun u => by rw [zpow_one, zpow_one, mul_eq_one_iff_inv_eq, eq_comm]
    · exact fun u => by rw [zpow_neg_one, zpow_neg_one, inv_inv, mul_inv_eq_one, eq_comm]
  ext q
  constructor
  · intro hq
    have e : q = AngleTorus.mk q.1 1 := Prod.ext rfl (mem_range_meridianCurve.1 hq.1)
    rw [e, mem_inter_curveA_curveC, key] at hq
    rw [e, hq]
    rfl
  · rintro rfl
    exact mem_inter_curveA_curveC.2 ((key _).2 rfl)

/-- The framing `m` is a deformation of the circle `y = 0` for `m = 0` only. -/
theorem eq_zero_of_homotopy {m : ℤ} {F : unitInterval × Circle → AngleTorus} (hF : Continuous F)
    (h0 : ∀ u, F (0, u) = curveA 0 u) (hinj : Function.Injective fun u => F (1, u))
    (hr : range (fun u => F (1, u)) = range (curveC m 0)) : m = 0 := by
  have hF2 : Continuous fun p => (F p).2 := AngleTorus.continuous_snd.comp hF
  have h1 : Circle.degree (ContinuousMap.const Circle 1) =
      Circle.degree ⟨fun u => (F (1, u)).2, by fun_prop⟩ :=
    Circle.degree_eq_of_homotopic ⟨⟨⟨fun p => (F p).2, hF2⟩,
      fun u => congrArg Prod.snd (h0 u), fun _ => rfl⟩⟩
  obtain ⟨height, hh, h2⟩ : ∃ g : C(Circle, Circle), (∀ u, g u = Circle.exp (π / 2) * u ^ m) ∧
      Circle.degree g = m :=
    ⟨_, fun u => congrArg (· * u ^ m) (zpow_one (Circle.exp (π / 2))),
      (Circle.degree_zpow_mul_zpow (ContinuousMap.const Circle (Circle.exp (π / 2)))
        (ContinuousMap.id Circle) 1 m).trans (by
          rw [Circle.degree_const, Circle.degree_id, mul_zero, zero_add, mul_one])⟩
  obtain ⟨ε, hε⟩ := Manifold3.exists_unit_degree_of_range_eq
    (Continuous.isClosedEmbedding (by fun_prop) hinj).isEmbedding
    (isSmoothEmbedding_graphCurve (framing_exp m) (by fun_prop) 0).isEmbedding hr
    (φ := fun q => q.2) (a := ⟨fun u => (F (1, u)).2, by fun_prop⟩) (fun _ => rfl) hh
  rw [h2, ← h1, Circle.degree_const] at hε
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using hε.symm

/-- **A circle that crosses in one direction only** is a framing if it crosses once, and never a
translate. -/
theorem isTwoHandleTriple_swap_iff (m : ℤ) (n : ℕ) :
    IsTwoHandleTriple curveB curveA (curveC m) point n ↔ IsUnit m ∧ n = 1 := by
  constructor
  · rintro ⟨-, σ, L, rfl, -, hL, hnot⟩
    have h0 : (0 : Fin 1) ∈ L := by
      by_contra h
      obtain ⟨h2, F, hF, hF0, hinj, hr, -⟩ := hnot 0 h
      rw [Subsingleton.elim (σ 0) 0] at h2 hr
      obtain rfl := eq_zero_of_homotopy hF hF0 hinj hr
      obtain ⟨q, hq⟩ := nonempty_of_ncard_ne_zero (h2.trans_ne two_ne_zero)
      rw [show q = AngleTorus.mk q.1 1 from Prod.ext rfl (mem_range_meridianCurve.1 hq.1),
        mem_inter_curveA_curveC, zpow_zero, mul_one] at hq
      exact exp_half_pi_ne_one hq
    have h1 := hL 0 h0
    rw [Subsingleton.elim (σ 0) 0] at h1
    refine ⟨isUnit_of_ncard_inter_eq_one h1, ?_⟩
    rw [show L = Finset.univ from Finset.eq_univ_of_forall fun i => Subsingleton.elim 0 i ▸ h0]
    rfl
  · rintro ⟨hm, rfl⟩
    refine ⟨(isPointedTriple m).swap, 1, Finset.univ, rfl, fun i j hj =>
      absurd (Subsingleton.elim _ _) hj, fun i _ => ?_, fun i hi => absurd (Finset.mem_univ i) hi⟩
    obtain rfl := Subsingleton.elim 0 i
    rw [Subsingleton.elim ((1 : Equiv.Perm (Fin 1)) 0) 0, inter_curveA_curveC hm, ncard_singleton]

end FloerAnalysis.FramedUnknot

end
