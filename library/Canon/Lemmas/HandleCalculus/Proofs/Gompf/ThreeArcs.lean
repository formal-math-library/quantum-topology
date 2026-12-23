/-
Closed curves that agree off an arc.
-/
import Canon.Bridge.Proofs.Spin.ClosedCurve
import Canon.Lemmas.Covering.Existence

/-!
# Closed curves that agree off an arc

Let two closed curves agree off an arc of the circle.  Then the two curves over the arc form a third
closed curve, and a class modulo two is additive on the three.

## Main results

* `Canon.exists_pathTransport`: a class modulo two on first homology comes from a path transport.
* `Canon.exists_closedCurve_of_eq_off_arc`: the third curve.
-/

open Set Real

noncomputable section

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- A class modulo two on first homology comes from a path transport. -/
theorem exists_pathTransport [PathConnectedSpace X] (w : singularHomology 1 X →+ ZMod 2) :
    ∃ τ : PathTransport X ℤˣ, ∀ γ : C(Circle, X),
      signEquiv (Additive.ofMul (τ.toFun (FundamentalGroup.circleLoop γ))) =
        w (closedCurveClass γ) := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := X)
  refine ⟨.ofMonoidHom (MulOpposite.opMulEquiv.toMonoidHom.comp (signHom x₀ w)), fun γ => ?_⟩
  let q := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ (γ 1))
  let g : FundamentalGroup X x₀ := .fromPath
    (q.trans ((Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop γ)).trans q.symm))
  have hg : g.RepresentsLoop γ := ⟨PathConnectedSpace.somePath x₀ (γ 1), by
    change q.symm.trans ((q.trans ((Path.Homotopic.Quotient.mk _).trans q.symm)).trans q) =
      Path.Homotopic.Quotient.mk _
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]⟩
  rw [closedCurveClass_eq_loopClassHom hg]
  change signEquiv (Additive.ofMul (signHom x₀ w g)) = _
  rw [signHom_apply, ofMul_toMul, AddEquiv.apply_symm_apply]

/-- The value of a path transport on a map of the line, between two times. -/
def lineValue (τ : PathTransport X ℤˣ) (f : C(ℝ, X)) (a b : ℝ) : ℤˣ :=
  τ.toFun ((Path.segment a b).map f.continuous)

section

variable (τ : PathTransport X ℤˣ)

/-- The value of a map of the line along other times. -/
theorem lineValue_comp (f : C(ℝ, X)) (u : C(ℝ, ℝ)) (a b : ℝ) :
    lineValue τ (f.comp u) a b = lineValue τ f (u a) (u b) :=
  τ.map_homotopic <| .map (SimplyConnectedSpace.paths_homotopic
    ((Path.segment a b).map u.continuous) (Path.segment (u a) (u b))) f

/-- The value is multiplicative in the times. -/
theorem lineValue_mul (f : C(ℝ, X)) (a b c : ℝ) :
    lineValue τ f a b * lineValue τ f b c = lineValue τ f a c := by
  rw [lineValue, lineValue, ← τ.map_trans, ← Path.map_trans]
  exact τ.map_homotopic <| .map (SimplyConnectedSpace.paths_homotopic _ _) f

/-- The value depends on the map between the two times only. -/
theorem lineValue_congr {f g : C(ℝ, X)} {a b : ℝ} (h : ∀ s ∈ uIcc a b, f s = g s) :
    lineValue τ f a b = lineValue τ g a b := by
  rw [lineValue, lineValue, ← τ.map_cast _ (h a left_mem_uIcc).symm (h b right_mem_uIcc).symm]
  refine congrArg τ.toFun (Path.ext (funext fun t => h _ ?_))
  rw [← segment_eq_uIcc, ← Path.range_segment]
  exact mem_range_self t

/-- The value along a closed curve, from any point of it. -/
theorem lineValue_circle (γ : C(Circle, X)) (a : ℝ) :
    lineValue τ (γ.comp Circle.exp) a (a + 2 * π) = τ.toFun (FundamentalGroup.circleLoop γ) := by
  have h0 : (γ.comp Circle.exp).comp ⟨(· + 2 * π), by fun_prop⟩ = γ.comp Circle.exp :=
    ContinuousMap.ext fun s => congrArg γ (Circle.exp_add_two_pi s)
  have h1 := lineValue_comp τ (γ.comp Circle.exp) ⟨(· + 2 * π), by fun_prop⟩ 0 a
  rw [h0, ContinuousMap.coe_mk, zero_add] at h1
  have h2 : lineValue τ (γ.comp Circle.exp) 0 (2 * π) =
      τ.toFun (FundamentalGroup.circleLoop γ) := by
    rw [lineValue, ← τ.map_cast (FundamentalGroup.circleLoop γ)
      (congrArg γ Circle.exp_zero) (congrArg γ Circle.exp_two_pi)]
    refine congrArg τ.toFun (Path.ext (funext fun t => congrArg γ (congrArg Circle.exp ?_)))
    simp [AffineMap.lineMap_apply, mul_comm]
  rw [← lineValue_mul τ _ a 0, ← lineValue_mul τ _ 0 (2 * π), ← h1, h2, mul_left_comm,
    lineValue_mul, mul_eq_left]
  exact mul_eq_left.1 (lineValue_mul τ _ a a a)

end

/-- **Closed curves that agree off an arc**: the two curves over the arc form a third closed curve,
and a class modulo two is additive on the three. -/
theorem exists_closedCurve_of_eq_off_arc [PathConnectedSpace X] (w : singularHomology 1 X →+ ZMod 2)
    {F G : C(Circle, X)} {r ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < π)
    (h : ∀ s ∈ Icc ρ (2 * π - ρ), F (Circle.exp (r + s)) = G (Circle.exp (r + s))) :
    ∃ D : C(Circle, X),
      (∀ z : Circle, (z : ℂ).re ≤ 0 → D z = F (Circle.exp (r + ρ * (z : ℂ).im))) ∧
      (∀ z : Circle, 0 ≤ (z : ℂ).re → D z = G (Circle.exp (r + ρ * (z : ℂ).im))) ∧
      w (closedCurveClass F) = w (closedCurveClass G) + w (closedCurveClass D) := by
  let A (f : C(Circle, X)) : C(Circle, X) :=
    ⟨fun z => f (Circle.exp (r + ρ * (z : ℂ).im)), by fun_prop⟩
  have h0 : ∀ z : Circle, (z : ℂ).re = 0 → A F z = A G z := fun z hz => by
    have h1 : (z : ℂ).im = 1 ∨ (z : ℂ).im = -1 := by
      have h2 := Circle.normSq_coe z
      rw [Complex.normSq_apply, hz, zero_mul, zero_add] at h2
      exact mul_self_eq_one_iff.1 h2
    change F (Circle.exp (r + ρ * (z : ℂ).im)) = G (Circle.exp (r + ρ * (z : ℂ).im))
    rcases h1 with h1 | h1
    · rw [h1, mul_one]
      exact h ρ ⟨le_rfl, by linarith⟩
    · have h2 := h (2 * π - ρ) ⟨by linarith, le_rfl⟩
      rw [show r + (2 * π - ρ) = r + ρ * -1 + 2 * π by ring, Circle.exp_add_two_pi] at h2
      rw [h1, h2]
  let D : C(Circle, X) := ⟨fun z => if (z : ℂ).re ≤ 0 then A F z else A G z,
    Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) h0⟩
  have hF : ∀ z : Circle, (z : ℂ).re ≤ 0 → D z = A F z := fun z hz => if_pos hz
  have hG : ∀ z : Circle, 0 ≤ (z : ℂ).re → D z = A G z := fun z hz => by
    rcases hz.eq_or_lt with hz | hz
    · exact (hF z hz.ge).trans (h0 z hz.symm)
    · exact if_neg hz.not_ge
  refine ⟨D, hF, hG, ?_⟩
  obtain ⟨τ, hτ⟩ := exists_pathTransport w
  let u : C(ℝ, ℝ) := ⟨fun s => r + ρ * sin s, by fun_prop⟩
  have hA : ∀ (f : C(Circle, X)) (s : ℝ), A f (Circle.exp s) = (f.comp Circle.exp).comp u s := by
    intro f s
    change f (Circle.exp (r + ρ * _)) = f (Circle.exp (r + ρ * _))
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have h1 : lineValue τ (F.comp Circle.exp) (r + ρ) (r - ρ + 2 * π) =
      lineValue τ (G.comp Circle.exp) (r + ρ) (r - ρ + 2 * π) := lineValue_congr τ fun s hs => by
    rw [uIcc_of_le (by linarith)] at hs
    have h2 := h (s - r) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [add_sub_cancel] at h2
  have h2 : lineValue τ (D.comp Circle.exp) (-(π / 2)) (π / 2) =
      lineValue τ (G.comp Circle.exp) (r - ρ) (r + ρ) := by
    refine (lineValue_congr τ fun s hs => (hG _ ?_).trans (hA G s)).trans ?_
    · rw [uIcc_of_le (by linarith [pi_pos])] at hs
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact cos_nonneg_of_mem_Icc hs
    · rw [lineValue_comp]
      simp [u, sub_eq_add_neg]
  have h3 : lineValue τ (D.comp Circle.exp) (π / 2) (-(π / 2) + 2 * π) =
      lineValue τ (F.comp Circle.exp) (r + ρ) (r - ρ) := by
    refine (lineValue_congr τ fun s hs => (hF _ ?_).trans (hA F s)).trans ?_
    · rw [uIcc_of_le (by linarith [pi_pos])] at hs
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2])
    · rw [lineValue_comp]
      simp [u, sub_eq_add_neg]
  have h4 := lineValue_mul τ (F.comp Circle.exp) (r + ρ) (r - ρ) (r - ρ + 2 * π)
  rw [← hτ, ← hτ, ← hτ, ← lineValue_circle τ F (r - ρ), ← lineValue_circle τ G (r - ρ),
    ← lineValue_circle τ D (-(π / 2)), ← map_add, ← ofMul_mul,
    ← lineValue_mul τ (D.comp _) _ (π / 2), ← lineValue_mul τ (G.comp _) _ (r + ρ), h2, h3, ← h1,
    ← h4]
  have h5 : ∀ a b c : ℤˣ, c = a * (b * c) * (a * b) := by decide
  exact congrArg (signEquiv <| Additive.ofMul ·) (h5 _ _ _)

end Canon
