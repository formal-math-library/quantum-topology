/-
The twist of two halves as the difference of the movements of their feet.
-/
import Canon.Lemmas.FurtherTheory.TwistFeet
import Canon.Lemmas.Teichmuller.Penner.PantsSeamAlgebra

/-!
# The twist is the difference of two movements

Thurston moves the curves that cut the pairs of pants into hexagons to the perpendiculars between
the closed geodesics, with their ends sliding along these, and reads the twist off the angles by
which the feet on the two sides move.

## Main statements

* `Teichmuller.FurtherTheory.IsTwistAngle.eq_sub_movement`: the twist is the difference of the
  movements of the feet.
-/

open UpperHalfPlane Topology Filter Set unitInterval
open scoped MatrixGroups

noncomputable section

namespace Teichmuller.FurtherTheory

/-- The equation between a point and its image under a matrix. -/
theorem mul_add_eq_of_smul_eq {δ : SL(2, ℝ)} {z w : ℍ} (h : δ • z = w) :
    (δ 0 0 : ℂ) * z + δ 0 1 = w * (δ 1 0 * z + δ 1 1) := by
  rw [← h, sl2_smul_coe, div_mul_cancel₀ _ (sl2_denom_ne_zero δ z)]

/-- A matrix that acts as a dilation on the imaginary axis is diagonal, with entries in the ratio
of the factor. -/
theorem entries_of_smul_axis {δ : SL(2, ℝ)} {L : ℝ}
    (h : ∀ x : ℝ, δ • radialPoint ⟨Real.exp x, Real.exp_pos x⟩ 0 =
      radialPoint ⟨Real.exp (x + L), Real.exp_pos _⟩ 0) :
    δ 0 1 = 0 ∧ δ 1 0 = 0 ∧ δ 0 0 = Real.exp L * δ 1 1 := by
  have key : ∀ x : ℝ, δ 0 1 = -(Real.exp x * Real.exp x * Real.exp L * δ 1 0) ∧
      δ 0 0 = Real.exp L * δ 1 1 := fun x => by
    have e := mul_add_eq_of_smul_eq (h x)
    have hx := (Real.exp_pos x).ne'
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp [radialPoint, Real.exp_add] at h1 h2
    exact ⟨by linarith, mul_right_cancel₀ hx (by linarith)⟩
  have h0 := (key 0).1
  have h1 := (key 1).1
  have he : Real.exp 1 * Real.exp 1 ≠ 1 := by
    nlinarith [Real.one_lt_exp_iff.2 one_pos]
  have h10 : δ 1 0 = 0 := by
    by_contra hne
    refine he (mul_right_cancel₀ (mul_ne_zero (Real.exp_pos L).ne' hne) ?_)
    simp at h0
    linarith
  exact ⟨by simpa [h10] using h0, h10, (key 0).2⟩

/-- The entries of a matrix that carries the imaginary axis to a line with a common perpendicular
of length `D`, and the unit circle to itself. -/
theorem entries_of_smul_perpendicular {h : SL(2, ℝ)} {R : {R : ℝ // 0 < R}} {D : ℝ} (hD : D ≠ 0)
    (hh : ∀ x, h • radialPoint ⟨1, one_pos⟩ x = radialPoint R (D + x)) :
    h 1 0 * (1 + Real.cosh D) = h 1 1 * Real.sinh D ∧ h 0 0 = R * h 1 1 ∧ h 0 1 = R * h 1 0 := by
  have hS : Real.sinh D ≠ 0 := Real.sinh_ne_zero.2 hD
  have hC := Real.cosh_pos D
  have hCS := Real.cosh_sq D
  have e0 := mul_add_eq_of_smul_eq (hh 0)
  have e1 := mul_add_eq_of_smul_eq (hh (-D))
  have h1 := congrArg Complex.re e0
  have h2 := congrArg Complex.im e0
  have h4 := congrArg Complex.im e1
  simp [radialPoint] at h1 h2 h4
  field_simp at h1 h2 h4
  have k1 : h 1 0 * (1 + Real.cosh D) = h 1 1 * Real.sinh D :=
    mul_left_cancel₀ (mul_ne_zero R.2.ne' hS) (by
      linear_combination Real.cosh D * h4 - h2 + R * h 1 1 * hCS)
  refine ⟨k1, ?_, mul_right_cancel₀ hC.ne' (by linear_combination h1 - R * k1)⟩
  refine mul_right_cancel₀ (b := 1 + Real.cosh D) (by linarith) ?_
  linear_combination (1 + Real.cosh D) * h4 - R * Real.sinh D * k1 + R * h 1 1 * hCS

/-- **The foot of a transformation along a line** with a common perpendicular with the imaginary
axis is the foot of this perpendicular. -/
theorem isFootOf_of_perpendicular {δ h : SL(2, ℝ)} {R : {R : ℝ // 0 < R}} {D L : ℝ} (hD : D ≠ 0)
    (hL : L ≠ 0) (hh : ∀ x, h • radialPoint ⟨1, one_pos⟩ x = radialPoint R (D + x))
    (hδ : ∀ x : ℝ, δ • h • radialPoint ⟨Real.exp x, Real.exp_pos x⟩ 0 =
      h • radialPoint ⟨Real.exp (x + L), Real.exp_pos _⟩ 0) :
    IsFootOf δ (SignType.sign D) R := by
  obtain ⟨k1, k2, k3⟩ := entries_of_smul_perpendicular hD hh
  obtain ⟨K, hK⟩ : ∃ K, K = h⁻¹ * δ * h := ⟨_, rfl⟩
  obtain ⟨l1, l2, l3⟩ := entries_of_smul_axis (δ := K) (L := L) fun x => by
    rw [hK, mul_smul, mul_smul, hδ, inv_smul_smul]
  have hdet := sl2_det h
  have hdetK := sl2_det K
  have hδ' : δ = h * K * h⁻¹ := by rw [hK]; group
  have e10 : δ 1 0 = h 1 0 * h 1 1 * (K 0 0 - K 1 1) := by
    rw [hδ']
    simp [Matrix.mul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, l1, l2]
    ring
  have e01 : δ 0 1 = -(h 0 0 * h 0 1 * (K 0 0 - K 1 1)) := by
    rw [hδ']
    simp [Matrix.mul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, l1, l2]
    ring
  have e : δ 0 0 - δ 1 1 = (h 0 0 * h 1 1 + h 0 1 * h 1 0) * (K 0 0 - K 1 1) := by
    rw [hδ']
    simp [Matrix.mul_apply, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, l1, l2]
    ring
  refine ⟨by rw [e10, e01, k2, k3]; ring, ?_⟩
  have hd : h 1 1 ≠ 0 := fun hz => by
    rw [k2, k3, hz] at hdet
    nlinarith [R.2, mul_nonneg R.2.le (mul_self_nonneg (h 1 0))]
  have hK : K 0 0 - K 1 1 ≠ 0 := fun hz => by
    have h11 : K 1 1 ≠ 0 := fun hz' => by
      rw [l1, hz'] at hdetK
      simp at hdetK
    refine hL (Real.exp_eq_one_iff L |>.1 (mul_right_cancel₀ h11 ?_))
    linarith
  have e2 : (SignType.sign D : ℝ) * (δ 1 0 * (δ 0 0 - δ 1 1)) * (1 + Real.cosh D) =
      (SignType.sign D * Real.sinh D) * (R * (h 1 1 ^ 2 * (h 1 1 ^ 2 + h 1 0 ^ 2) *
        (K 0 0 - K 1 1) ^ 2)) := by
    rw [e10, e, k2, k3]
    linear_combination SignType.sign D * (h 1 1) * (K 0 0 - K 1 1) ^ 2 * R *
      (h 1 1 ^ 2 + h 1 0 ^ 2) * k1
  have hs : 0 < (SignType.sign D : ℝ) * Real.sinh D := by
    rcases hD.lt_or_gt with h | h
    · rw [sign_neg h]
      simpa using h
    · rw [sign_pos h]
      simpa using h
  refine pos_of_mul_pos_left (e2 ▸ mul_pos hs (mul_pos R.2 (by positivity))) ?_
  linarith [Real.cosh_pos D]

/-- The imaginary axis, and its image under a matrix, run through at unit speed. -/
theorem isometry_axis (g : SL(2, ℝ)) :
    Isometry fun x : ℝ => g • radialPoint ⟨Real.exp x, Real.exp_pos x⟩ 0 := by
  refine (isometry_smul ℍ g).comp ?_
  convert isometry_vertical_line 0 using 2 with x
  simp [radialPoint]

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S} {Δ : Subgroup SL(2, ℝ)}

/-- A symmetry of a map that lifts to the hyperbolic plane acts on the lift by an element of the
group. -/
theorem exists_smul_eq_of_lift (hΔ : IsUniformization Δ p) {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (x₀ : X) {L : X → ℍ} (hL : Continuous L) {φ : X → X} (hφ : Continuous φ)
    (h : ∀ x, p (L (φ x)) = p (L x)) : ∃ M ∈ Δ, ∀ x, M • L x = L (φ x) := by
  obtain ⟨M, hM, hMx⟩ := (hΔ.2.2.2 _ _).1 (h x₀).symm
  exact ⟨M, hM, congrFun ((isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2).eq_of_comp_eq
    ((continuous_const_smul M).comp hL) (hL.comp hφ)
    (funext fun x => (hΔ.apply_smul hM _).trans (h x).symm) x₀ hMx)⟩

variable {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {κ : Type*} {c : κ → C(Circle, S)}
  {i : κ}

/-- **The twist is the difference of two movements**, as Thurston reads it. Let the curves of the
pants decomposition move to closed geodesics `γ k` of the metric, and with them the halves `α true`
and `α false` of a curve across `c i`, their ends sliding along the moving curves, until they are
perpendicular to the geodesics at both ends. The feet of the halves on `c i`, one point at first,
have then moved along it by the angles `r true 1` and `r false 1`, and the twist angle is their
difference. The loops of the definition belong to the halves: `a e` follows `α e`, goes round the
curve at its end and comes back. -/
theorem IsTwistAngle.eq_sub_movement {a : Bool → C(Circle, S)} {θ : FiniteAreaSpace S → ℝ}
    (h : IsTwistAngle ι c i (a true) (a false) θ) (hp : IsFiniteAreaUniformization p)
    {γ : κ → C(Circle, S)} (G : ∀ k, (c k).Homotopy (γ k)) {α β : Bool → C(I, S)}
    (F : ∀ e, (α e).Homotopy (β e)) {j : Bool → κ} {r s : Bool → C(I, ℝ)} (hr : ∀ e, r e 0 = 0)
    (hF : ∀ e t, F e (t, 0) = G i (t, Circle.exp (r e t)) ∧
      F e (t, 1) = G (j e) (t, Circle.exp (s e t)))
    {b : Bool → C(Circle, S)} (A : ∀ e, (a e).Homotopy (b e)) (hA : ∀ e t, A e (t, 1) = α e t)
    (hb : ∀ e, ∃ ε : ℤˣ, ∀ x : ℝ, b e (Circle.exp x) = c (j e) (Circle.exp (s e 0 + (ε : ℤ) * x)))
    {g : SL(2, ℝ)} {l : ℝ} (hl : 0 < l)
    (hg : ∀ x : ℝ, γ i (Circle.exp x) = p (g • radialPoint ⟨Real.exp (l * x), Real.exp_pos _⟩ 0))
    (hβ : ∀ e, ∃ (k : SL(2, ℝ)) (m d : ℝ), m ≠ 0 ∧ d ≠ 0 ∧
      (∀ x : I, β e x = p (g • radialPoint ⟨Real.exp (l * r e 1), Real.exp_pos _⟩ (d * x))) ∧
      (∀ x, g • radialPoint ⟨Real.exp (l * r e 1), Real.exp_pos _⟩ (d + x) =
        k • radialPoint ⟨1, one_pos⟩ x) ∧
      ∀ x : ℝ, γ (j e) (Circle.exp (s e 1 + x)) =
        p (k • radialPoint ⟨Real.exp (m * x), Real.exp_pos _⟩ 0)) :
    θ (FiniteAreaSpace.mk p hp) = r false 1 - r true 1 := by
  obtain ⟨g₀, n₀, hS⟩ := h.2.1
  have : T2Space S := hS.isOfType.t2Space
  obtain ⟨Δ, hΔ⟩ := hp.1
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Δ p hΔ.2.1 hΔ.2.2.1 hΔ.2.2.2
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I :=
    (isQuotientMap_projIcc (h := zero_le_one (α := ℝ))).locallyPathConnectedSpace
  -- the moving curve in the hyperbolic plane
  obtain ⟨Γ, ⟨hΓ₀, hΓ⟩, -⟩ := cov.existsUnique_continuousMap_lifts
    (⟨fun y => G i (y.1, Circle.exp y.2), by fun_prop⟩ : C(I × ℝ, S)) (1, 0)
    (g • radialPoint ⟨Real.exp (l * 0), Real.exp_pos _⟩ 0) (by
      rw [← hg]
      simp)
  replace hΓ : ∀ t x, p (Γ (t, x)) = G i (t, Circle.exp x) := fun t x => congrFun hΓ (t, x)
  have hΓ₁ : ∀ x : ℝ, Γ (1, x) = g • radialPoint ⟨Real.exp (l * x), Real.exp_pos _⟩ 0 :=
    congrFun (cov.eq_of_comp_eq (g₁ := fun x : ℝ => Γ (1, x)) (by fun_prop)
      ((isometry_axis g).continuous.comp (continuous_const_mul l))
      (funext fun x => by simp [hΓ, hg]) 0 hΓ₀)
  obtain ⟨M₀, hM₀, hMΓ⟩ := exists_smul_eq_of_lift hΔ (1, 0) Γ.continuous
    (φ := fun y : I × ℝ => (y.1, y.2 + 2 * Real.pi)) (by fun_prop) fun y => by
      rw [← Prod.mk.eta (p := y), hΓ, hΓ, Circle.exp_add_two_pi]
  -- the halves
  have half : ∀ e, ∃ M ∈ Δ,
      IsDeckOfLoop (fun w => p (g • w)) (a e) (g⁻¹ • Γ (0, 0)) (g⁻¹ * M * g) ∧
        ∃ ε, IsFootOf (g⁻¹ * M * g) ε ⟨Real.exp (l * r e 1), Real.exp_pos _⟩ := fun e => by
    obtain ⟨k, m, d, hm, hd, hβ₀, hk, hγ⟩ := hβ e
    obtain ⟨η, hη⟩ := hb e
    obtain ⟨Φ, ⟨hΦ₀, hΦ⟩, -⟩ := cov.existsUnique_continuousMap_lifts (F e).toContinuousMap (0, 0)
      (Γ (0, 0)) (by
        rw [hΓ]
        exact (congrArg (fun x => G i (0, Circle.exp x)) (hr e).symm).trans (hF e 0).1.symm)
    replace hΦ : ∀ t x, p (Φ (t, x)) = F e (t, x) := fun t x => congrFun hΦ (t, x)
    have hΦr : ∀ t, Φ (t, 0) = Γ (t, r e t) :=
      congrFun (cov.eq_of_comp_eq (g₁ := fun t => Φ (t, 0)) (by fun_prop) (by fun_prop)
        (funext fun t => by simp [hΦ, hΓ, hF]) 0 (by simp [hΦ₀, hr]))
    have hΦ₁ : ∀ x : I, Φ (1, x) =
        g • radialPoint ⟨Real.exp (l * r e 1), Real.exp_pos _⟩ (d * x) :=
      congrFun (cov.eq_of_comp_eq (g₁ := fun x => Φ (1, x)) (by fun_prop)
        ((continuous_const_smul g).comp ((continuous_radialPoint _).comp (by fun_prop)))
        (funext fun x => by simp [hΦ, hβ₀]) 0 (by simp [hΦr, hΓ₁]))
    obtain ⟨Ψ, ⟨hΨ₀, hΨ⟩, -⟩ := cov.existsUnique_continuousMap_lifts
      (⟨fun y => G (j e) (y.1, Circle.exp (s e y.1 + y.2)), by fun_prop⟩ : C(I × ℝ, S)) (0, 0)
      (Φ (0, 1)) (by simp [hΦ, hF])
    replace hΨ : ∀ t x, p (Ψ (t, x)) = G (j e) (t, Circle.exp (s e t + x)) :=
      fun t x => congrFun hΨ (t, x)
    have hΨs : ∀ t, Ψ (t, 0) = Φ (t, 1) :=
      congrFun (cov.eq_of_comp_eq (g₁ := fun t => Ψ (t, 0)) (by fun_prop) (by fun_prop)
        (funext fun t => by simp [hΦ, hΨ, hF]) 0 hΨ₀)
    have hΨ₁ : ∀ x : ℝ, Ψ (1, x) = k • radialPoint ⟨Real.exp (m * x), Real.exp_pos _⟩ 0 :=
      congrFun (cov.eq_of_comp_eq (g₁ := fun x : ℝ => Ψ (1, x)) (by fun_prop)
        ((isometry_axis k).continuous.comp (continuous_const_mul m))
        (funext fun x => ((hΨ 1 x).trans ((G (j e)).apply_one _)).trans (hγ x)) 0 (by
          have := hk 0
          simp only [add_zero] at this
          simp [hΨs, hΦ₁, this]))
    obtain ⟨Λ, ⟨hΛ₀, hΛ⟩, -⟩ := cov.existsUnique_continuousMap_lifts
      (⟨fun y => A e (y.1, Circle.exp y.2), by fun_prop⟩ : C(I × ℝ, S)) (0, 0)
      (Γ (0, 0)) (by
        rw [← hΦ₀, hΦ]
        simpa using (hA e 0).symm)
    replace hΛ : ∀ t x, p (Λ (t, x)) = A e (t, Circle.exp x) := fun t x => congrFun hΛ (t, x)
    have hΛα : ∀ t, Λ (t, 0) = Φ (0, t) :=
      congrFun (cov.eq_of_comp_eq (g₁ := fun t => Λ (t, 0)) (by fun_prop) (by fun_prop)
        (funext fun t => by simp [hΦ, hΛ, hA]) 0 (hΛ₀.trans hΦ₀.symm))
    have hΛ₁ : ∀ x : ℝ, Λ (1, x) = Ψ (0, (η : ℤ) * x) :=
      congrFun (cov.eq_of_comp_eq (g₁ := fun x : ℝ => Λ (1, x)) (by fun_prop) (by fun_prop)
        (funext fun x => ((hΛ 1 x).trans ((A e).apply_one _)).trans
          ((hη x).trans (((G (j e)).apply_zero _).symm.trans (hΨ 0 _).symm))) 0
        (by simp [hΛα, hΨ₀]))
    obtain ⟨M, hM, hMΛ⟩ := exists_smul_eq_of_lift hΔ (1, 0) Λ.continuous
      (φ := fun y : I × ℝ => (y.1, y.2 + 2 * Real.pi)) (by fun_prop) fun y => by
        rw [← Prod.mk.eta (p := y), hΛ, hΛ, Circle.exp_add_two_pi]
    obtain ⟨N, hN, hNΨ⟩ := exists_smul_eq_of_lift hΔ (0, 0) Ψ.continuous
      (φ := fun y : I × ℝ => (y.1, y.2 + (η : ℤ) * (2 * Real.pi))) (by fun_prop) fun y => by
        rw [← Prod.mk.eta (p := y), hΨ, hΨ, ← add_assoc]
        rcases Int.units_eq_one_or η with rfl | rfl
        · simp
        · simp [← sub_eq_add_neg]
    have hMN : ∀ w : ℍ, M • w = N • w :=
      congrFun (cov.eq_of_comp_eq (continuous_const_smul M) (continuous_const_smul N)
        (funext fun w => (hΔ.apply_smul hM w).trans (hΔ.apply_smul hN w).symm) (Ψ (0, 0)) (by
          rw [hNΨ]
          have h1 := hMΛ (1, 0)
          simp only [hΛ₁] at h1
          simpa using h1))
    refine ⟨M, hM, ⟨fun w => ?_, ⟨fun x => g⁻¹ • Λ (0, 2 * Real.pi * x), by fun_prop⟩, ?_, ?_,
      fun x => ?_⟩, _, isFootOf_of_perpendicular (h := g⁻¹ * k) hd
      (L := m * ((η : ℤ) * (2 * Real.pi))) ?_ (fun x => ?_) fun x => ?_⟩
    · simp only [mul_smul, smul_inv_smul, hΔ.apply_smul hM]
    · simp [hΛ₀]
    · have h1 := hMΛ (0, 0)
      simp only [hΛ₀, zero_add] at h1
      simp [mul_smul, h1]
    · simp [hΛ]
    · simp [hm, Real.pi_ne_zero]
    · rw [mul_smul, ← hk, inv_smul_smul]
    · have h1 : M • k • radialPoint ⟨Real.exp x, Real.exp_pos x⟩ 0 =
          k • radialPoint ⟨Real.exp (x + m * ((η : ℤ) * (2 * Real.pi))), Real.exp_pos _⟩ 0 := by
        have h2 := hNΨ (1, x / m)
        simp only [hΨ₁, ← hMN, mul_add, mul_div_cancel₀ _ hm] at h2
        exact h2
      simp only [mul_smul, smul_inv_smul, h1]
  choose M hM hdeck ε hfoot using half
  obtain ⟨p₀, hp₀, hmk, ht⟩ := IsTwistAngle.exists_mem h (FiniteAreaSpace.mk p hp)
  obtain ⟨f, φ, hφ⟩ := FiniteAreaSpace.mk_eq_mk_iff.1 hmk
  have hΓM : ∀ x : ℝ, M₀ • g • radialPoint ⟨Real.exp x, Real.exp_pos x⟩ 0 =
      g • radialPoint ⟨Real.exp (x + l * (2 * Real.pi)), Real.exp_pos _⟩ 0 := fun x => by
    have h1 := hMΓ (1, x / l)
    simp only [hΓ₁, mul_add, mul_div_cancel₀ _ hl.ne'] at h1
    exact h1
  obtain ⟨d01, d10, d00⟩ := entries_of_smul_axis (δ := g⁻¹ * M₀ * g) (L := l * (2 * Real.pi))
    fun x => by simp only [mul_smul, hΓM, inv_smul_smul]
  obtain ⟨_, Rr, Rl, -, hRr, hRl, he⟩ := exists_feet_of_deck hS hp₀ hφ ht (a' := g)
    (L' := l * (2 * Real.pi)) (by positivity) (z' := g⁻¹ • Γ (0, 0)) (δ₀' := g⁻¹ * M₀ * g)
    ⟨fun w => by simp only [mul_smul, smul_inv_smul, hΔ.apply_smul hM₀],
      ⟨fun x => g⁻¹ • Γ (0, 2 * Real.pi * x), by fun_prop⟩, by simp, by
        have h1 := hMΓ (0, 0)
        simp only [zero_add] at h1
        simp [mul_smul, h1], fun x => by simp [hΓ]⟩
    (fun w => by
      have h11 := sl2_denom_ne_zero (g⁻¹ * M₀ * g) w
      rw [d10, Complex.ofReal_zero, zero_mul, zero_add] at h11
      rw [sl2_smul_coe, d01, d10, d00, Complex.ofReal_mul]
      simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero]
      rw [mul_right_comm, mul_div_cancel_right₀ _ h11]) (hdeck true) (hdeck false)
  rw [foot_unique hRr (hfoot true), foot_unique hRl (hfoot false), twistLength,
    Checks.GeodesicLength.lengthFunction_eq hp ⟨(G i).symm⟩ (isometry_axis g)
      (a := l * (2 * Real.pi)) (by positivity) fun x => by
        rw [hg]
        ring_nf, Real.log_exp, Real.log_exp] at he
  field_simp at he
  linarith

end Teichmuller.FurtherTheory
