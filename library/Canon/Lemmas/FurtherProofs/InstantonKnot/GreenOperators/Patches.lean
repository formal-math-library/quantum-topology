/-
Estimates for operators over a line which are known on a part of the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators

/-!
# Estimates on parts of a slice

Two operators over a line agree on a part of the slice, for example since two metrics agree there.
If one of them is bounded below, and if the other one has a large mass elsewhere, then this is bounded
below, too. The same is true while both operators become complex linear.

## Main results

* `FurtherProofs.InstantonKnot.HasCommutator.norm_le_of_part`
* `FurtherProofs.InstantonKnot.HasCommutator.norm_le_linearTerm_of_part`
-/

open MeasureTheory
open AffineMap (lineMap lineMap_apply_module')

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H₀ H₁ H₂ H₃ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

omit [InnerProductSpace ℝ H] in
private theorem exists_norm_path (g : SquarePaths H) :
    ∃ k : SquarePaths ℝ, ‖k‖ = ‖g‖ ∧ ∀ᵐ t, k t = ‖g t‖ := by
  refine ⟨(Lp.memLp g).norm.toLp _, ?_, MemLp.coeFn_toLp _⟩
  rw [Lp.norm_toLp, eLpNorm_norm, Lp.norm_def]

/-- **Estimates of the values** give estimates of paths. -/
theorem norm_compLpL_le_add {X : H →L[ℝ] H₁} {Y : H →L[ℝ] H₂} {Z : H →L[ℝ] H₃} {c : ℝ}
    (h : ∀ x, ‖X x‖ ≤ c * (‖Y x‖ + ‖Z x‖)) (hc : 0 ≤ c) (f : SquarePaths H) :
    ‖X.compLpL 2 volume f‖ ≤ c * (‖Y.compLpL 2 volume f‖ + ‖Z.compLpL 2 volume f‖) := by
  obtain ⟨k, hk, hk'⟩ := exists_norm_path (Y.compLpL 2 volume f)
  obtain ⟨l, hl, hl'⟩ := exists_norm_path (Z.compLpL 2 volume f)
  rw [← hk, ← hl]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := k + l) ?_).trans
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) hc)
  filter_upwards [hk', hl', Lp.coeFn_add k l, X.coeFn_compLpL (p := 2) f,
    Y.coeFn_compLpL (p := 2) f, Z.coeFn_compLpL (p := 2) f] with t e1 e2 e3 e4 e5 e6
  rw [e3, Pi.add_apply, e1, e2, e4, e5, e6, Real.norm_of_nonneg (by positivity)]
  exact h _

variable {R : PathOperator H} {R₀ : PathOperator H₀} {A A' : H →L[ℝ] H₀} {γ : H →L[ℝ] H}
  {γ₀ : H₀ →L[ℝ] H₀} {M : H →L[ℝ] H₁} {c C₀ ε : ℝ}

private theorem id_compLpL (f : SquarePaths H) :
    (ContinuousLinearMap.id ℝ H).compLpL 2 volume f = f :=
  Lp.ext ((ContinuousLinearMap.id ℝ H).coeFn_compLpL f)

private theorem greenOperator_const_apply (R : PathOperator H) (γ : H →L[ℝ] H) (f : SquarePaths H) :
    greenOperator R (.const ℝ γ) f = f + γ.compLpL 2 volume (R f) := by
  refine congrArg (f + ·) (Lp.ext ?_)
  filter_upwards [FloerAnalysis.coeFn_fibreMul (.const ℝ γ) (R f), γ.coeFn_compLpL (p := 2) (R f)]
    with t h1 h2
  exact h1.trans h2.symm

/-- **An estimate on a part of the slice.** The map `A` of the values carries the first operator to
the second one, where `M` is zero. The second operator is bounded below, and so are the values of the
first one that `M` sees. -/
theorem HasCommutator.norm_le_of_part (hA : HasCommutator R R₀ A A') (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀)
    (h1 : ∀ x, ‖x‖ ≤ c * (‖A x‖ + ‖M x‖))
    (h2 : ∀ x, ‖(A' + γ₀ ∘L A - A ∘L γ) x‖ ≤ c * ‖M x‖)
    (h3 : ∀ h, ‖R₀ h‖ ≤ C₀ * ‖greenOperator R₀ (.const ℝ γ₀) h‖) {f : SquarePaths H}
    (h4 : ‖M.compLpL 2 volume (R f)‖ ≤ ε * (‖greenOperator R (.const ℝ γ) f‖ + ‖R f‖))
    (hε : 2 * c * (c * C₀ + 1) * ε ≤ 1) :
    ‖R f‖ ≤ (2 * c * C₀ * ‖A‖ + 1) * ‖greenOperator R (.const ℝ γ) f‖ := by
  have e1 : R₀ (A.compLpL 2 volume f + A'.compLpL 2 volume (R f)) = A.compLpL 2 volume (R f) := by
    rw [map_add, ← hA f]
    abel
  have e2 : greenOperator R₀ (.const ℝ γ₀) (A.compLpL 2 volume f + A'.compLpL 2 volume (R f)) =
      A.compLpL 2 volume (greenOperator R (.const ℝ γ) f) +
        (A' + γ₀ ∘L A - A ∘L γ).compLpL 2 volume (R f) := by
    rw [greenOperator_const_apply, greenOperator_const_apply, e1, sub_eq_add_neg, add_compLpL_apply,
      add_compLpL_apply, neg_compLpL, map_add, compLpL_compLpL, compLpL_compLpL]
    abel
  have e3 := h3 (A.compLpL 2 volume f + A'.compLpL 2 volume (R f))
  rw [e1, e2] at e3
  have e4 := norm_compLpL_le_add (X := .id ℝ H) h1 hc (R f)
  rw [id_compLpL] at e4
  have e5 := norm_compLpL_le_add (X := A' + γ₀ ∘L A - A ∘L γ) (Y := M) (Z := (0 : H →L[ℝ] H))
    (fun x => by simpa using h2 x) hc (R f)
  have e6 : ((0 : H →L[ℝ] H).compLpL 2 volume (R f)) = 0 := by
    simpa using add_compLpL_apply (0 : H →L[ℝ] H) 0 (R f)
  rw [e6, norm_zero, add_zero] at e5
  have e7 : ‖A.compLpL 2 volume (greenOperator R (.const ℝ γ) f)‖ ≤
      ‖A‖ * ‖greenOperator R (.const ℝ γ) f‖ :=
    (A.compLpL 2 volume).le_of_opNorm_le A.norm_compLpL_le _
  have e8 := e3.trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e7 e5)) hC₀)
  have e9 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ c * (c * C₀ + 1) by positivity)
  have e10 := mul_le_mul_of_nonneg_right hε
    (show 0 ≤ ‖greenOperator R (.const ℝ γ) f‖ + ‖R f‖ by positivity)
  have e11 := mul_le_mul_of_nonneg_left e8 hc
  linarith

/-- **The same estimate while the operators become complex linear**, if `A` commutes with the complex
structures, and `M` does not see them. -/
theorem HasCommutator.norm_le_linearTerm_of_part {J C : H →L[ℝ] H} {J₀ C' : H₀ →L[ℝ] H₀}
    (hA : HasCommutator R R₀ A A') (hR : DenseRange R) (hR₀ : Function.Injective R₀)
    (hJ : IsComplexFor R J C) (hJ₀ : IsComplexFor R₀ J₀ C') (hAJ : J₀ ∘L A = A ∘L J)
    (hc : 0 ≤ c) (hC₀ : 0 ≤ C₀) (h1 : ∀ x, ‖x‖ ≤ c * (‖A x‖ + ‖M x‖))
    (h2 : ∀ x, ‖(A' + γ₀ ∘L A - A ∘L γ) x‖ ≤ c * ‖M x‖) (hMJ : ∀ x, ‖M (J x)‖ ≤ ‖M x‖)
    (hJ1 : ‖J₀‖ ≤ 1) {z : unitInterval}
    (h3 : ∀ h, ‖R₀ h‖ ≤ C₀ * ‖greenOperator R₀ (.const ℝ (linearTerm J₀ C' z γ₀)) h‖)
    {f : SquarePaths H} (h4 : ‖M.compLpL 2 volume (R f)‖ ≤
      ε * (‖greenOperator R (.const ℝ (linearTerm J C z γ)) f‖ + ‖R f‖))
    (hε : 2 * c * (c * C₀ + 1) * ε ≤ 1) :
    ‖R f‖ ≤ (2 * c * C₀ * ‖A‖ + 1) * ‖greenOperator R (.const ℝ (linearTerm J C z γ)) f‖ := by
  refine hA.norm_le_of_part hc hC₀ h1 (fun x => ?_) h3 h4 hε
  have e1 := (HasCommutator.comp hJ₀.comm hA).eq hR hR₀ (hAJ ▸ hA.comp hJ.comm)
  have e2 : A' + linearTerm J₀ C' z γ₀ ∘L A - A ∘L linearTerm J C z γ =
      (1 - z / 2 : ℝ) • (A' + γ₀ ∘L A - A ∘L γ) -
        (z / 2 : ℝ) • (J₀ ∘L (A' + γ₀ ∘L A - A ∘L γ) ∘L J) := by
    ext x
    have k1 (x : H) : J₀ (A x) = A (J x) := DFunLike.congr_fun hAJ x
    have k2 (y : H₀) : J₀ (J₀ y) = -y := DFunLike.congr_fun hJ₀.comp_self y
    have k3 : J₀ (C' (A x) + J₀ (A' x)) = J₀ (A' (J x) + A (C x)) :=
      congrArg J₀ (DFunLike.congr_fun e1 x)
    rw [map_add, map_add, k2, k1 (C x)] at k3
    simp only [linearTerm, lineMap_apply_module', conjugateTerm, add_apply, neg_apply, sub_apply,
      smul_apply, ContinuousLinearMap.comp_apply, map_add, map_sub, map_smul, map_neg, k1]
    linear_combination (norm := module) -(z / 2 : ℝ) • k3
  have e3 (x : H) : ‖J₀ ((A' + γ₀ ∘L A - A ∘L γ) (J x))‖ ≤ c * ‖M x‖ :=
    ((J₀.le_of_opNorm_le hJ1 _).trans_eq (one_mul _)).trans ((h2 _).trans
      (mul_le_mul_of_nonneg_left (hMJ x) hc))
  have hz : 0 ≤ (z / 2 : ℝ) := by have := z.2.1; positivity
  have hz' : 0 ≤ (1 - z / 2 : ℝ) := by linarith [z.2.2]
  rw [e2]
  refine (norm_sub_le _ _).trans ?_
  change ‖(1 - z / 2 : ℝ) • (A' + γ₀ ∘L A - A ∘L γ) x‖ +
    ‖(z / 2 : ℝ) • J₀ ((A' + γ₀ ∘L A - A ∘L γ) (J x))‖ ≤ _
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hz, Real.norm_of_nonneg hz']
  exact (add_le_add (mul_le_mul_of_nonneg_left (h2 x) hz') (mul_le_mul_of_nonneg_left (e3 x)
    hz)).trans_eq (by ring)

end FurtherProofs.InstantonKnot
