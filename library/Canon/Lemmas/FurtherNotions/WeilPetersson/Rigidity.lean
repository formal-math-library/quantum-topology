/-
Two deformations of a hyperbolic surface that change all lengths alike.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.Cocycle
import Canon.Lemmas.FurtherNotions.WeilPetersson.DeckSpan
import Canon.Lemmas.FurtherNotions.WeilPetersson.Period
import Canon.Lemmas.Teichmuller.Penner.WPClosedGeodesic

/-!
# Deformations with the same velocity

Two vector fields that deform a hyperbolic metric of finite area with the same velocity differ by an
infinitesimal isometry of the half-plane and a vector field of the surface: after subtracting the
isometry, their difference is invariant under the deck transformations.

## Main statements

* `FurtherNotions.WeilPetersson.exists_closed_geodesic`: the closed geodesic of a hyperbolic deck
  transformation.
* `FurtherNotions.WeilPetersson.exists_quadratic_of_isDeformation`: the difference of two deformations.
-/

open UpperHalfPlane Matrix Teichmuller Teichmuller.Penner
open scoped MatrixGroups ModularForm

namespace FurtherNotions.WeilPetersson

/-- A hyperbolic matrix is, up to its sign, conjugate to a dilation. -/
theorem exists_mul_eq_mul_dil {γ : SL(2, ℝ)} (h : 2 < |γ 0 0 + γ 1 1|) :
    ∃ (m : SL(2, ℝ)) (L : ℝ), 0 < L ∧ (γ * m = m * dil (L / 2) ∨ γ * m = -(m * dil (L / 2))) := by
  obtain ⟨ε, c, s, hε, hs, hsc, hcs, hA2, hdec⟩ := exists_hyperbolic_decomp γ.det_coe h
  obtain ⟨m, hm⟩ := exists_conj_eq (axisMat_trace _) hA2
  have hpos : 1 < c + s := by nlinarith
  refine ⟨m, 2 * Real.log (c + s), mul_pos two_pos (Real.log_pos hpos), ?_⟩
  have hdil : (dil (2 * Real.log (c + s) / 2) : Matrix (Fin 2) (Fin 2) ℝ) =
      c • 1 + (2 * s) • dilation := by
    have e : (c + s)⁻¹ = c - s := inv_eq_of_mul_eq_one_right (by linear_combination hcs)
    rw [mul_div_cancel_left₀ _ two_ne_zero, dil_apply, Real.exp_neg,
      Real.exp_log (by linarith), e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dilation] <;> ring
  have key : ε • (γ : Matrix (Fin 2) (Fin 2) ℝ) * m =
      m * (dil (2 * Real.log (c + s) / 2) : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hdec, hdil, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    conv_lhs => rw [hm]
    rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  rcases hε with rfl | rfl
  · left
    exact Subtype.ext (by simpa using key)
  · right
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_mul, ← key, neg_one_smul, Matrix.neg_mul, neg_neg]

variable {S : Type*} [TopologicalSpace S] {p : ℍ → S}

/-- The matrix and the dilation act in the same way. -/
theorem smul_smul_eq_of_mul_eq {γ m : SL(2, ℝ)} {t : ℝ}
    (h : γ * m = m * dil t ∨ γ * m = -(m * dil t)) (w : ℍ) : γ • m • w = m • dil t • w := by
  rw [smul_smul, smul_smul]
  rcases h with h | h <;> rw [h]
  exact neg_smul_eq _ _

/-- **The closed geodesic** of a hyperbolic deck transformation. -/
theorem exists_closed_geodesic (hp : Continuous p) {γ m : SL(2, ℝ)} (hγ : γ ∈ deckGroup p) {L : ℝ}
    (h : γ * m = m * dil (L / 2) ∨ γ * m = -(m * dil (L / 2))) :
    ∃ c : C(Circle, S), ∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
      p (m • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • UpperHalfPlane.I) := by
  let f : Unit × ℝ → S := fun x =>
    p (m • (⟨Real.exp (L * x.2), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • UpperHalfPlane.I)
  have hf : Continuous f := by
    refine hp.comp ((continuous_const_smul m).comp (isEmbedding_coe.continuous_iff.2 ?_))
    have e : UpperHalfPlane.coe ∘ (fun x : Unit × ℝ =>
        (⟨Real.exp (L * x.2), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • UpperHalfPlane.I) =
        fun x => Real.exp (L * x.2) * Complex.I := by
      funext x
      simp
    rw [e]
    fun_prop
  obtain ⟨K, hK⟩ := exists_continuous_descend hf fun x s => by
    have e : (⟨Real.exp (L * (s + 1)), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • UpperHalfPlane.I =
        dil (L / 2) • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) •
          UpperHalfPlane.I := by
      apply UpperHalfPlane.ext
      rw [dil_smul_coe, mul_div_cancel₀ _ two_ne_zero, mul_add, mul_one, add_comm]
      simp [Real.exp_add, mul_assoc]
    simp only [f]
    rw [e, ← smul_smul_eq_of_mul_eq h, hγ]
  exact ⟨⟨fun u => K ((), u), by fun_prop⟩, fun s => hK () s⟩

/-- The field of a difference of matrices. -/
theorem killing_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    killing (A - B) z = killing A z - killing B z := by
  simp only [killing, Matrix.sub_apply]
  push_cast
  ring

/-- The field of a sum of matrices. -/
theorem killing_add (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    killing (A + B) z = killing A z + killing B z := by
  simp only [killing, Matrix.add_apply]
  push_cast
  ring

/-- A vector field in the coordinate of a product. -/
theorem mul_denom_mul (D : ℍ → ℂ) (a b : SL(2, ℝ)) (z : ℍ) :
    D ((a * b) • z) * denom (a * b : SL(2, ℝ)) z ^ 2 =
      D (a • b • z) * denom a (b • z : ℍ) ^ 2 * denom b z ^ 2 := by
  have h := congrFun (SlashAction.slash_mul (-2) (a : GL (Fin 2) ℝ) (b : GL (Fin 2) ℝ) D) z
  rw [← map_mul, slash_coe_apply, slash_coe_apply, slash_coe_apply, neg_neg] at h
  exact_mod_cast h

/-- An infinitesimal isometry in the coordinate of `g`. -/
theorem killing_slash (g : SL(2, ℝ)) (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℍ) :
    killing A (g • z : ℍ) * denom g z ^ 2 = killing ((g⁻¹ : SL(2, ℝ)) * A * g) z := by
  have h := killing_conj g ((g⁻¹ : SL(2, ℝ)) * A * g) z
  have e : (g * ((g⁻¹ : SL(2, ℝ)) * A * g) * (g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = A := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.mul_one]
  rw [e] at h
  rw [h, div_mul_cancel₀ _ (pow_ne_zero 2 (denom_ne_zero _ _))]

/-- A traceless matrix is determined by its field. -/
theorem eq_of_killing_eq {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A 0 0 + A 1 1 = 0)
    (hB : B 0 0 + B 1 1 = 0) (h : ∀ z : ℍ, killing A z = killing B z) : A = B := by
  have h1 := h UpperHalfPlane.I
  have h2 := h ⟨2 * Complex.I, by simp⟩
  simp only [killing, coe_I, mul_pow, Complex.I_sq] at h1 h2
  have r1 := congrArg Complex.re h1
  have i1 := congrArg Complex.im h1
  have r2 := congrArg Complex.re h2
  norm_num at r1 i1 r2
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> linarith

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : V → FiniteAreaSpace S} {y v : V}
  {W₁ W₂ : ℍ → ℂ}

/-- **The difference of two deformations with the same velocity**: after subtracting an
infinitesimal isometry it is a vector field of the surface. -/
theorem exists_quadratic_of_isDeformation (hp : IsFiniteAreaUniformization p)
    (h₁ : IsDeformation X y v p W₁) (h₂ : IsDeformation X y v p W₂) :
    ∃ a b c : ℝ, ∀ γ ∈ deckGroup p,
      (fun z : ℍ => W₁ z - W₂ z - (a * (z : ℂ) ^ 2 + b * z + c)) ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ) =
        fun z => W₁ z - W₂ z - (a * (z : ℂ) ^ 2 + b * z + c) := by
  obtain ⟨-, -, hi₁, hl₁⟩ := h₁
  obtain ⟨-, -, hi₂, hl₂⟩ := h₂
  set D : ℍ → ℂ := fun z => W₁ z - W₂ z with hD
  -- the infinitesimal isometry of a deck transformation
  have hk : ∀ γ ∈ deckGroup p, ∃ k : Matrix (Fin 2) (Fin 2) ℝ, k 0 0 + k 1 1 = 0 ∧
      ∀ z : ℍ, D (γ • z) * denom γ z ^ 2 = D z + killing k z := fun γ hγ => by
    obtain ⟨a₁, b₁, c₁, e₁⟩ := hi₁ γ hγ
    obtain ⟨a₂, b₂, c₂, e₂⟩ := hi₂ γ hγ
    refine ⟨!![(b₁ - b₂) / 2, c₁ - c₂; -(a₁ - a₂), -((b₁ - b₂) / 2)], by simp, fun z => ?_⟩
    have e1 := e₁ z
    have e2 := e₂ z
    rw [slash_coe_apply, neg_neg, zpow_ofNat] at e1 e2
    simp only [hD, killing, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    push_cast
    linear_combination e1 - e2
  choose! k hk0 hk using hk
  -- the cocycle rule
  have hcoc : ∀ γ ∈ deckGroup p, ∀ δ ∈ deckGroup p,
      k (γ * δ) = k δ + (δ⁻¹ : SL(2, ℝ)) * k γ * δ := by
    intro γ hγ δ hδ
    have htr : ((δ⁻¹ : SL(2, ℝ)) * k γ * δ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        ((δ⁻¹ : SL(2, ℝ)) * k γ * δ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 0 := by
      rw [← Matrix.trace_fin_two, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mul, Matrix.trace_fin_two, hk0 γ hγ]
    refine eq_of_killing_eq (hk0 _ ((deckGroup p).mul_mem hγ hδ)) ?_ fun z => ?_
    · rw [Matrix.add_apply, Matrix.add_apply]
      linear_combination hk0 δ hδ + htr
    · have e0 := hk _ ((deckGroup p).mul_mem hγ hδ) z
      have e1 := hk γ hγ (δ • z)
      have e2 := hk δ hδ z
      rw [mul_denom_mul, e1, add_mul, e2, killing_slash] at e0
      rw [killing_add]
      linear_combination -e0
  obtain ⟨⟨Δ, hΔ⟩, -⟩ := id hp
  -- the closed geodesics keep their lengths
  have hlen : ∀ γ ∈ deckGroup p, 2 < |Matrix.trace (γ : Matrix (Fin 2) (Fin 2) ℝ)| →
      Matrix.trace ((γ : Matrix (Fin 2) (Fin 2) ℝ) * k γ) = 0 := by
    intro γ hγ h2
    rw [Matrix.trace_fin_two] at h2
    obtain ⟨m, L, hL, hm⟩ := exists_mul_eq_mul_dil h2
    obtain ⟨c, hc⟩ := exists_closed_geodesic hΔ.2.1.continuous hγ hm
    have h := (hl₁ c m L hL hc).unique (hl₂ c m L hL hc)
    set B : Matrix (Fin 2) (Fin 2) ℝ := (m⁻¹ : SL(2, ℝ)) * k γ * m with hB
    have hB0 : B 0 0 + B 1 1 = 0 := by
      rw [← Matrix.trace_fin_two, hB, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mul, Matrix.trace_fin_two, hk0 γ hγ]
    have hB1 : B 0 0 - B 1 1 = 0 := by
      have hz : (⟨Real.exp L, Real.exp_pos L⟩ : {r : ℝ // 0 < r}) • UpperHalfPlane.I =
          dil (L / 2) • UpperHalfPlane.I := by
        apply UpperHalfPlane.ext
        rw [dil_smul_coe, mul_div_cancel₀ _ two_ne_zero]
        simp
      have hz' : (⟨1, one_pos⟩ : {r : ℝ // 0 < r}) • UpperHalfPlane.I = UpperHalfPlane.I :=
        one_smul _ _
      have e1 := hk γ hγ (m • UpperHalfPlane.I)
      have e2 := mul_denom_mul D γ m UpperHalfPlane.I
      have e3 := mul_denom_mul D m (dil (L / 2)) UpperHalfPlane.I
      have e4 : D ((γ * m) • UpperHalfPlane.I) * denom (γ * m : SL(2, ℝ)) UpperHalfPlane.I ^ 2 =
          D ((m * dil (L / 2)) • UpperHalfPlane.I) *
            denom (m * dil (L / 2) : SL(2, ℝ)) UpperHalfPlane.I ^ 2 := by
        rcases hm with hm | hm
        · rw [hm]
        · rw [hm, neg_smul_eq]
          have e : denom (-(m * dil (L / 2)) : SL(2, ℝ)) UpperHalfPlane.I =
              -denom (m * dil (L / 2) : SL(2, ℝ)) UpperHalfPlane.I := by
            change ((-(m * dil (L / 2)).1 1 0 : ℝ) : ℂ) * _ + ((-(m * dil (L / 2)).1 1 1 : ℝ) : ℂ) =
              -((((m * dil (L / 2)).1 1 0 : ℝ) : ℂ) * _ + (((m * dil (L / 2)).1 1 1 : ℝ) : ℂ))
            push_cast
            ring
          rw [e, neg_sq]
      have e5 : denom (dil (L / 2)) UpperHalfPlane.I ^ 2 = ((Real.exp L)⁻¹ : ℝ) := by
        have e : denom (dil (L / 2)) UpperHalfPlane.I = (Real.exp (-(L / 2)) : ℝ) := by
          change (((dil (L / 2)).1 1 0 : ℝ) : ℂ) * _ + (((dil (L / 2)).1 1 1 : ℝ) : ℂ) = _
          simp [dil_apply]
        rw [e, ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 2
        push_cast
        ring
      simp only [alongGeodesic, slash_coe_apply, hz, hz', neg_neg, zpow_ofNat, div_one] at h
      rw [e4, e3, e1, e5, add_mul, killing_slash, ← hB] at e2
      have e6 := congrArg Complex.im e2
      have e7 : (killing B Complex.I).im = B 0 0 - B 1 1 := by simp [killing]
      simp only [hD, sub_mul, Complex.im_mul_ofReal, Complex.add_im, Complex.sub_im, coe_I] at e6
      rw [e7, ← div_eq_mul_inv, ← div_eq_mul_inv] at e6
      rw [coe_I] at h
      linarith
    have htr : Matrix.trace ((m * dil (L / 2) : SL(2, ℝ)) * (m⁻¹ : SL(2, ℝ)) * k γ :
        Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
      have e : Matrix.trace ((m * dil (L / 2) : SL(2, ℝ)) * (m⁻¹ : SL(2, ℝ)) * k γ :
          Matrix (Fin 2) (Fin 2) ℝ) =
          Matrix.trace ((dil (L / 2) : Matrix (Fin 2) (Fin 2) ℝ) * B) := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.trace_mul_comm, hB, Matrix.mul_assoc]
      rw [e, Matrix.trace_fin_two, dil_apply]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one]
      rw [show B 0 0 = 0 by linarith, show B 1 1 = 0 by linarith]
      ring
    have hγm : γ = m * dil (L / 2) * m⁻¹ ∨ γ = -(m * dil (L / 2) * m⁻¹) := by
      rcases hm with hm | hm
      · exact Or.inl (eq_mul_inv_of_mul_eq hm)
      · exact Or.inr ((eq_mul_inv_of_mul_eq hm).trans (neg_mul _ _))
    rw [← Matrix.SpecialLinearGroup.coe_mul] at htr
    rcases hγm with e | e
    · rw [← e] at htr
      exact htr
    · rw [← neg_eq_iff_eq_neg.2 e, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul,
        Matrix.trace_neg, neg_eq_zero] at htr
      exact htr
  have hx : ∀ γ ∈ deckGroup p, ∀ δ ∈ deckGroup p,
      ((γ * δ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * k (γ * δ) =
        γ * k γ * δ + γ * (δ * k δ) := by
    intro γ hγ δ hδ
    rw [hcoc γ hγ δ hδ, Matrix.mul_add, Matrix.SpecialLinearGroup.coe_mul, add_comm]
    congr 1
    · have e : (δ * (δ⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
      rw [Matrix.mul_assoc, Matrix.mul_assoc (δ⁻¹ : SL(2, ℝ)).1,
        ← Matrix.mul_assoc _ _ (k γ * _), e, Matrix.one_mul, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc]
  have hinv : ∀ γ : SL(2, ℝ), ((γ⁻¹ : SL(2, ℝ)) * (γ * k γ) : Matrix (Fin 2) (Fin 2) ℝ) = k γ :=
    fun γ => by
      rw [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  obtain ⟨δ, hδ, hδ2⟩ := exists_two_lt_abs_trace hp
  obtain ⟨K, hK⟩ := exists_eq_commutator (span_deckGroup hp) hx fun γ hγ =>
    trace_eq_zero (Γ := deckGroup p) hx
      (fun γ hγ => by rw [hinv, Matrix.trace_fin_two, hk0 γ hγ]) hlen hδ
      (by rwa [Matrix.trace_fin_two]) hγ fun h => by
        have := four_le_sq_trace hΔ.2.2.1 hγ
        rw [Matrix.trace_fin_two] at h
        rw [h] at this
        norm_num at this
  refine ⟨-K 1 0, K 0 0 - K 1 1, K 0 1, fun γ hγ => funext fun z => ?_⟩
  have e := hk γ hγ z
  have e' : k γ = (γ⁻¹ : SL(2, ℝ)) * K * γ - K := by
    rw [← hinv γ, hK γ hγ, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_mul]
  have hK' : ∀ z : ℂ, ((-K 1 0 : ℝ) : ℂ) * z ^ 2 + ((K 0 0 - K 1 1 : ℝ) : ℂ) * z + (K 0 1 : ℝ) =
      killing K z := fun z => by
    rw [killing]
    push_cast
    ring
  rw [slash_coe_apply, neg_neg, zpow_ofNat, hK', hK', sub_mul, killing_slash, e, e', killing_sub]
  ring

end FurtherNotions.WeilPetersson
