/-
The turns of a tangent vector seen by a spinor lift near a saddle of index one.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SourceChart

/-!
# Turning on small discs across the stable line

In coordinates in which a field is `(a, b) ↦ (-a, b)` take a loop off the plane `a = 0` and along
it a vector whose second coordinate keeps to one side of the radius.  Shrinking the loop onto the
axis, the normal coordinate of the vector in a spinor lift of the field becomes a linear image of
the second coordinate, so it turns as often as the loop, with the sign of minus the side times
the orientation of the coordinates.

## Main results

* `FloerAnalysis.SpinClass.winds_linear`: the turns of a linear image of a loop.
* `FloerAnalysis.SpinClass.winds_side`: a vector on one side of the radius turns as the loop.
* `FloerAnalysis.SpinClass.winds_normal_saddle`: the turns near a saddle.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function PoleDegree EulerVect ComplexConjugate
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

/-- The coordinates of three-space as a real and a complex number. -/
def axes : (ℝ × ℂ) ≃L[ℝ] R3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1, p.2.re, p.2.im]
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun r p => by ext i; fin_cases i <;> simp
      invFun := fun y => (y 0, ⟨y 1, y 2⟩)
      left_inv := fun p => by simp
      right_inv := fun y => by ext i; fin_cases i <;> simp }

/-- The linear field of a saddle of index one. -/
def saddleField (Y : ℝ × ℂ) : ℝ × ℂ := (-Y.1, Y.2)

/-- The normal coordinate adds. -/
theorem normal_add (s : ℂ × ℂ) (Y Z : ℝ × ℂ) : normal s (Y + Z) = normal s Y + normal s Z := by
  show (spinorRotation _ (Y + Z)).2 = _
  rw [map_add, Prod.snd_add]
  rfl

/-- A real-linear map of the plane with non-zero determinant turns a loop with that sign. -/
theorem winds_linear {Φ : ℂ → ℂ} (hadd : ∀ x y, Φ (x + y) = Φ x + Φ y)
    (hsmul : ∀ (r : ℝ) x, Φ ((r : ℂ) * x) = (r : ℂ) * Φ x) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hdet : 0 < (ε : ℝ) * (conj (Φ 1) * Φ Complex.I).im) {ζ : ℝ → ℂ} (hζ : Continuous ζ)
    (h0 : ∀ θ, ζ θ ≠ 0) (hp : Periodic ζ (2 * π)) {k : ℤ} (h : Winds ζ k) :
    Winds (fun θ => Φ (ζ θ)) (ε * k) := by
  set a := (Φ 1 - Complex.I * Φ Complex.I) / 2
  set b := (Φ 1 + Complex.I * Φ Complex.I) / 2
  have hΦ : ∀ x, Φ x = a * x + b * conj x := fun x => by
    have e : x = (x.re : ℂ) * 1 + (x.im : ℂ) * Complex.I := by simp
    conv_lhs => rw [e, hadd, hsmul, hsmul]
    conv_rhs => rw [← Complex.re_add_im x]
    simp only [a, b, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hn : Complex.normSq a - Complex.normSq b = (conj (Φ 1) * Φ Complex.I).im := by
    simp [a, b, Complex.normSq_apply]
    ring
  have key : ∀ (p q : ℂ) (η : ℝ → ℂ), Continuous η → (∀ θ, η θ ≠ 0) → Periodic η (2 * π) →
      Complex.normSq q < Complex.normSq p → ∀ m, Winds η m →
      Winds (fun θ => p * η θ + q * conj (η θ)) m := by
    intro p q η hη hη0 hηp hlt m hm
    have hp0 : p ≠ 0 := fun e => by
      rw [e, map_zero] at hlt
      linarith [Complex.normSq_nonneg q]
    have hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, p * η θ + τ * (q * conj (η θ)) ≠ 0 := fun τ hτ θ e => by
      have e1 := congrArg Complex.normSq (eq_neg_of_add_eq_zero_left e)
      rw [Complex.normSq_neg, map_mul, map_mul, map_mul, Complex.normSq_conj,
        Complex.normSq_ofReal, ← mul_assoc] at e1
      have h2 := mul_right_cancel₀ (Complex.normSq_pos.2 (hη0 θ)).ne' e1
      have h3 : τ * τ ≤ 1 := by nlinarith [hτ.1, hτ.2]
      nlinarith [Complex.normSq_nonneg q]
    have h1 := winds_of_homotopy (G := fun τ θ => p * η θ + τ * (q * conj (η θ)))
      (by fun_prop) hne (fun τ _ θ => by simp only [hηp θ]) (n := m) (by
        have hc : Winds (fun _ : ℝ => p) 0 :=
          ⟨fun _ => Complex.log p, continuous_const, fun _ => Complex.exp_log hp0, by simp⟩
        simpa using hc.mul hm)
    simpa using h1
  rw [show (fun θ => Φ (ζ θ)) = fun θ => a * ζ θ + b * conj (ζ θ) from funext fun θ => hΦ _]
  rcases hε with rfl | rfl
  · rw [one_mul]
    exact key a b ζ hζ h0 hp (by rw [Int.cast_one, one_mul] at hdet; linarith) k h
  · rw [neg_one_mul]
    have := key b a (fun θ => conj (ζ θ)) (Complex.continuous_conj.comp hζ)
      (fun θ => by simpa using h0 θ) (fun θ => congrArg conj (hp θ))
      (by push_cast at hdet; linarith) (-k) h.conj
    simpa [add_comm] using this

/-- A vector which keeps to one side of the radius turns as the loop. -/
theorem winds_side {z U : ℝ → ℂ} (hz : Continuous z) (hU : Continuous U)
    (hzp : Periodic z (2 * π)) (hUp : Periodic U (2 * π)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hside : ∀ θ, 0 < ρ * (conj (z θ) * U θ).im) {k : ℤ} (h : Winds z k) : Winds U k := by
  have hI : Winds (fun θ => (ρ : ℂ) * Complex.I * z θ) k := by
    have hc : Winds (fun _ : ℝ => (ρ : ℂ) * Complex.I) 0 :=
      ⟨fun _ => Complex.log ((ρ : ℂ) * Complex.I), continuous_const,
        fun _ => Complex.exp_log (by simp [hρ]), by simp⟩
    simpa using hc.mul h
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ,
      ((1 - τ : ℝ) : ℂ) * ((ρ : ℂ) * Complex.I * z θ) + (τ : ℂ) * U θ ≠ 0 := fun τ hτ θ e => by
    have hz0 : z θ ≠ 0 := fun e0 => by simpa [e0] using hside θ
    have e1 := congrArg (fun c => ρ * (conj (z θ) * c).im) e
    simp only [mul_add, mul_zero, Complex.zero_im, Complex.add_im] at e1
    have e2 : (conj (z θ) * (((1 - τ : ℝ) : ℂ) * ((ρ : ℂ) * Complex.I * z θ))).im =
        (1 - τ) * (ρ * Complex.normSq (z θ)) := by
      simp [Complex.normSq_apply]
      ring
    have e3 : (conj (z θ) * ((τ : ℂ) * U θ)).im = τ * (conj (z θ) * U θ).im := by
      simp
      ring
    rw [e2, e3] at e1
    have hρ2 : 0 < ρ * ρ := mul_self_pos.2 hρ
    rcases hτ.1.eq_or_lt with h0 | h0
    · rw [← h0] at e1
      nlinarith [mul_pos hρ2 (Complex.normSq_pos.2 hz0)]
    · nlinarith [mul_pos h0 (hside θ), mul_nonneg (mul_nonneg (sub_nonneg.2 hτ.2) hρ2.le)
        (Complex.normSq_nonneg (z θ))]
  have := winds_of_homotopy
    (G := fun τ θ => ((1 - τ : ℝ) : ℂ) * ((ρ : ℂ) * Complex.I * z θ) + (τ : ℂ) * U θ)
    (by fun_prop) hne (fun τ _ θ => by simp only [hzp θ, hUp θ]) (n := k) (by simpa using hI)
  simpa using this

/-- A vector whose second coordinate is not radial is no multiple of the saddle field. -/
theorem ne_smul_saddleField {Y U : ℝ × ℂ} (h : (conj Y.2 * U.2).im ≠ 0) (r : ℝ) :
    U ≠ r • saddleField Y := fun e => h (by
  have e2 : U.2 = r • Y.2 := congrArg Prod.snd e
  rw [e2, Complex.real_smul]
  simp
  ring)

/-- On the axis the plane part is no multiple of the saddle field. -/
theorem ne_smul_axis {a : ℝ} {u : ℂ} (hu : u ≠ 0) (r : ℝ) :
    ((0 : ℝ), u) ≠ r • saddleField (a, 0) := fun e => hu (by
  simpa [saddleField] using congrArg Prod.snd e)

/-- The normal coordinates of the plane at a point of the axis have the sign of the determinant
times minus the axis coordinate. -/
theorem normal_axis_pos (A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) (hA : LinearMap.det A.toLinearMap ≠ 0) {a : ℝ}
    (ha : a ≠ 0) {s : ℂ × ℂ} (hs : IsSpinor (A (saddleField (a, 0))) s) (hs0 : s ≠ 0) :
    0 < LinearMap.det A.toLinearMap * -a *
      (conj (normal s (A (0, 1))) * normal s (A (0, Complex.I))).im := by
  set d := LinearMap.det A.toLinearMap
  have hv0 : A (saddleField (a, 0)) ≠ 0 := fun e => hA (by
    by_contra hd
    have hinj : Injective A := (LinearMap.equivOfDetNeZero A.toLinearMap hd).injective
    exact ha (by simpa [saddleField] using congrArg Prod.fst (hinj (e.trans (map_zero A).symm))))
  set t := (conj s.1, -s.2) with ht
  have htn : t ≠ 0 := fun e => hs0 (by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp [ht] at e1 e2
    exact Prod.ext e1 e2)
  set c := (Complex.normSq s.1 + Complex.normSq s.2) * len (A (saddleField (a, 0))) with hc
  have hc0 : 0 < c := mul_pos (normSq_add_pos hs0) (len_pos hv0)
  have hp : spinorRotation t (A (saddleField (a, 0))) = (c, 0) := by
    refine injective_spinorRotation hs0 ?_
    have h1 := spinorRotation_conj t (A (saddleField (a, 0)))
    simp only [ht, Complex.conj_conj, neg_neg, Complex.normSq_conj, Complex.normSq_neg] at h1
    rw [h1, show ((c, 0) : ℝ × ℂ) = c • ((1, 0) : ℝ × ℂ) by simp, map_smul, hc, mul_smul,
      spinorRotation_north hs, smul_smul, sq]
  have h3 := triple_map ((spinorRotation t).toLinearMap.comp A.toLinearMap)
    (saddleField (a, 0)) (0, 1) (0, Complex.I)
  rw [LinearMap.det_comp] at h3
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe] at h3
  rw [hp] at h3
  have hleft : ∀ Y Z : ℝ × ℂ, triple (c, 0) (spinorRotation t Y) (spinorRotation t Z) =
      c * (conj (normal s Y) * normal s Z).im := fun Y Z => by
    simp [triple, normal, ht]
  rw [hleft, show triple (saddleField (a, 0)) (0, 1) (0, Complex.I) = -a by
    simp [triple, saddleField]] at h3
  have hr := det_spinorRotation htn
  have h4 : 0 < d * -a * (LinearMap.det (spinorRotation t).toLinearMap * d * -a) := by
    rw [show d * -a * (LinearMap.det (spinorRotation t).toLinearMap * d * -a) =
      LinearMap.det (spinorRotation t).toLinearMap * (d * a) ^ 2 by ring]
    exact mul_pos hr (by positivity)
  rw [← h3] at h4
  by_contra hle
  have h5 := mul_nonpos_iff.2 (Or.inl ⟨hc0.le, not_lt.1 hle⟩)
  linarith

/-- **The turns near a saddle.**  The second coordinate of the vector keeps to one side of the
radius and the loop to one side of the plane; the turns of the normal coordinate are minus the
side of the plane times the orientation times the turns of the loop. -/
theorem winds_normal_saddle {C : Set (ℝ × ℂ)} (hC : Convex ℝ C)
    {A : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hA : ContinuousOn A C) (hinj : ∀ Y ∈ C, Injective (A Y))
    {o σ : ℤ} (ho : o = 1 ∨ o = -1) (hσ : σ = 1 ∨ σ = -1)
    (hdet : ∀ Y ∈ C, 0 < (o : ℝ) * LinearMap.det (A Y).toLinearMap)
    {s : ℝ × ℂ → ℂ × ℂ} (hs : ContinuousOn s C)
    (hsp : ∀ Y ∈ C, IsSpinor (A Y (saddleField Y)) (s Y) ∧ s Y ≠ 0)
    {z U : ℝ → ℝ × ℂ} (hz : Continuous z) (hU : Continuous U) (hzp : Periodic z (2 * π))
    (hUp : Periodic U (2 * π))
    (hshrink : ∀ θ, ∀ τ ∈ Icc (0 : ℝ) 1, ((z θ).1, (τ : ℂ) * (z θ).2) ∈ C)
    (hside : ∀ θ, 0 < (σ : ℝ) * (z θ).1) {ρ : ℝ} (hρ : ρ ≠ 0)
    (hcross : ∀ θ, 0 < ρ * (conj (z θ).2 * (U θ).2).im) {k : ℤ}
    (hk : Winds (fun θ => (z θ).2) k) :
    Winds (fun θ => normal (s (z θ)) (A (z θ) (U θ))) (-(σ * o) * k) := by
  have hne : ∀ Y ∈ C, saddleField Y ≠ 0 → A Y (saddleField Y) ≠ 0 := fun Y hY h e =>
    h (hinj Y hY (e.trans (map_zero _).symm))
  have hz1 : ∀ θ, (z θ).1 ≠ 0 := fun θ e => by simpa [e] using hside θ
  have hU2 : ∀ θ, (U θ).2 ≠ 0 := fun θ e => by simpa [e] using hcross θ
  have hz2c : Continuous fun θ => (z θ).2 := continuous_snd.comp hz
  have hU2c : Continuous fun θ => (U θ).2 := continuous_snd.comp hU
  -- a normal coordinate is not zero off the multiples of the field
  have hnz : ∀ Y ∈ C, Y.1 ≠ 0 → ∀ V, (∀ r : ℝ, V ≠ r • saddleField Y) →
      normal (s Y) (A Y V) ≠ 0 := fun Y hY h1 V hV => by
    refine normal_ne_zero (hne Y hY fun e => h1 ?_) (hsp Y hY).1 (hsp Y hY).2 fun r e => hV r ?_
    · simpa [saddleField] using congrArg Prod.fst e
    · exact hinj Y hY (e.trans (map_smul (A Y) r _).symm)
  set p₀ : ℝ × ℂ := ((z 0).1, 0) with hp₀def
  have hp₀ : p₀ ∈ C := by simpa using hshrink 0 0 (left_mem_Icc.2 zero_le_one)
  have haxis : ∀ θ, ∀ μ ∈ Icc (0 : ℝ) 1,
      ((z 0).1 + μ * ((z θ).1 - (z 0).1), (0 : ℂ)) ∈ C := fun θ μ hμ => by
    have h := hC.add_smul_sub_mem hp₀ (hshrink θ 0 (left_mem_Icc.2 zero_le_one)) hμ
    simpa [hp₀def] using h
  have hsA : ∀ (Q : ℝ × ℝ → ℝ × ℂ), Continuous Q → ∀ (V : ℝ × ℝ → ℝ × ℂ), Continuous V →
      ∀ S : Set (ℝ × ℝ), MapsTo Q S C →
      ContinuousOn (fun q => normal (s (Q q)) (A (Q q) (V q))) S := fun Q hQ V hV S hS =>
    Continuous.comp_continuousOn (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2)
      (f := fun q => (s (Q q), A (Q q) (V q))) continuous_normal
      ((hs.comp hQ.continuousOn hS).prodMk ((hA.comp hQ.continuousOn hS).clm_apply hV.continuousOn))
  -- the linear map at one point of the axis
  set Φ : ℂ → ℂ := fun ζ => normal (s p₀) (A p₀ (0, ζ)) with hΦ
  have hadd : ∀ x y, Φ (x + y) = Φ x + Φ y := fun x y => by
    simp only [hΦ, ← normal_add, ← map_add, Prod.mk_add_mk, add_zero]
  have hsmul : ∀ (r : ℝ) x, Φ ((r : ℂ) * x) = (r : ℂ) * Φ x := fun r x => by
    simp only [hΦ, ← normal_smul, ← map_smul, Prod.smul_mk, smul_zero, Complex.real_smul]
  have hsign : 0 < ((-(σ * o) : ℤ) : ℝ) * (conj (Φ 1) * Φ Complex.I).im := by
    have hd := hdet p₀ hp₀
    have h := normal_axis_pos (A p₀) (fun e => by rw [e, mul_zero] at hd; exact lt_irrefl _ hd)
      (hz1 0) (hsp p₀ hp₀).1 (hsp p₀ hp₀).2
    have h2 := mul_pos (mul_pos (hside 0) hd) h
    by_contra hle
    push_cast at hle
    nlinarith [mul_nonpos_iff.2 (Or.inl ⟨sq_nonneg ((z 0).1 *
      LinearMap.det (A p₀).toLinearMap), not_lt.1 hle⟩)]
  have hε : -(σ * o) = 1 ∨ -(σ * o) = -1 := by
    rcases hσ with rfl | rfl <;> rcases ho with rfl | rfl <;> simp
  have hW := winds_linear hadd hsmul hε hsign hU2c hU2 (fun θ => congrArg Prod.snd (hUp θ))
    (winds_side hz2c hU2c (fun θ => congrArg Prod.snd (hzp θ))
      (fun θ => congrArg Prod.snd (hUp θ)) hρ hcross hk)
  -- along the axis
  have hW' : Winds (fun θ => normal (s ((z θ).1, 0)) (A ((z θ).1, 0) (0, (U θ).2)))
      (-(σ * o) * k) := by
    have hmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ((z 0).1 + q.1 * ((z q.2).1 - (z 0).1), (0 : ℂ)) ∈ C := fun q hq => haxis q.2 q.1 hq.1
    have h := winds_of_homotopy (G := fun μ θ =>
      normal (s ((z 0).1 + μ * ((z θ).1 - (z 0).1), 0))
        (A ((z 0).1 + μ * ((z θ).1 - (z 0).1), 0) (0, (U θ).2)))
      (hsA (fun q => ((z 0).1 + q.1 * ((z q.2).1 - (z 0).1), 0)) (by fun_prop)
        (fun q => (0, (U q.2).2)) (by fun_prop) _ hmem)
      (fun μ hμ θ => hnz _ (haxis θ μ hμ) (fun e => by
        have h1 := mul_nonneg (sub_nonneg.2 hμ.2) (hside 0).le
        have h2 := mul_nonneg hμ.1 (hside θ).le
        rcases hμ.1.eq_or_lt with h0 | h0
        · rw [← h0] at e
          exact hz1 0 (by simpa using e)
        · have h3 := mul_pos h0 (hside θ)
          have e' : (σ : ℝ) * ((z 0).1 + μ * ((z θ).1 - (z 0).1)) =
            0 := by simp only [] at e; simp [e]
          nlinarith) _ (ne_smul_axis (hU2 θ)))
      (fun μ _ θ => by simp only [hzp θ, hUp θ]) (n := -(σ * o) * k)
        (by simpa [hΦ, hp₀def] using hW)
    simpa using h
  -- shrinking onto the axis
  have h := winds_of_homotopy (G := fun τ θ => normal (s ((z θ).1, (τ : ℂ) * (z θ).2))
      (A ((z θ).1, (τ : ℂ) * (z θ).2) (τ * (U θ).1, (U θ).2)))
    (hsA (fun q => ((z q.2).1, (q.1 : ℂ) * (z q.2).2)) (by fun_prop)
      (fun q => (q.1 * (U q.2).1, (U q.2).2)) (by fun_prop) _ fun q hq => hshrink q.2 q.1 hq.1)
    (fun τ hτ θ => hnz _ (hshrink θ τ hτ) (hz1 θ) _ fun r => by
      rcases hτ.1.eq_or_lt with h0 | h0
      · simpa [← h0] using ne_smul_axis (a := (z θ).1) (hU2 θ) r
      · refine ne_smul_saddleField ?_ r
        simp only [map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul]
        exact mul_ne_zero h0.ne' fun e => by simpa [e] using hcross θ)
    (fun τ _ θ => by simp only [hzp θ, hUp θ]) (n := -(σ * o) * k) (by simpa using hW')
  simpa using h

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
