/-
Connections for `SL(2, ℂ)` pushed forward along a representation by matrices.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.FlatConnectionValue
import Canon.Lemmas.Gauge.SpecialLinearTwo
import Canon.Lemmas.Manifold.DifferentialForm.CompLinear
import Canon.Lemmas.Manifold.Integral.Properties

/-!
# The Cheeger–Chern–Simons value under a representation of `SL(2, ℂ)`

Let `φ` be a multiplicative map of `2 × 2` matrices to `n × n` matrices, differentiable, with
derivative `L` at `1`. Then `L` is a homomorphism of Lie algebras, a flat connection `A` for
`SL(2, ℂ)` gives the flat connection `L ∘ A`, whose holonomy is `φ` of that of `A`, and if
`trace (L X * L Y) = c trace (X * Y)` the Chern–Simons form is multiplied by `c`.

## Main results

* `Gauge.pushLie_bracket`: the derivative at `1` respects brackets.
* `Gauge.IsFlatConnectionValue.pushforward`: the value is multiplied by `c`, if the image
  representation is boundary-unipotent.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Set Matrix

noncomputable section

namespace Gauge

variable {n : ℕ} (φ : Matrix (Fin 2) (Fin 2) ℂ →* Matrix (Fin n) (Fin n) ℂ)

/-- The derivative at `1` of a multiplicative map of matrices. -/
def pushLie : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  fderiv ℝ (φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin n) (Fin n) ℂ) 1

variable {φ}

lemma fderiv_apply_mul (hφ : Differentiable ℝ φ) (a Y b : Matrix (Fin 2) (Fin 2) ℂ) :
    fderiv ℝ φ (a * b) (a * Y * b) = φ a * pushLie φ Y * φ b := by
  have h1 := (hφ (a * 1 * b)).hasFDerivAt.comp (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (((hasFDerivAt_id (1 : Matrix (Fin 2) (Fin 2) ℂ)).const_mul a).mul_const' b)
  have h2 := (((hφ 1).hasFDerivAt.const_mul (φ a)).mul_const' (φ b))
  have he : (φ : _ → _) ∘ (fun z => a * z * b) = fun z => φ a * φ z * φ b :=
    funext fun z => by simp
  rw [show ((φ : _ → _) ∘ fun y => a * id y * b) = fun z => φ a * φ z * φ b from he] at h1
  have := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ => T Y)
    (h1.unique h2)
  simpa [pushLie] using this

/-- The derivative at `1` respects brackets. -/
theorem pushLie_bracket (hφ : Differentiable ℝ φ) (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    pushLie φ (X * Y - Y * X) = pushLie φ X * pushLie φ Y - pushLie φ Y * pushLie φ X := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) := .restrictScalars ℚ ℝ _
  have hexp : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
      HasDerivAt (fun t : ℝ => NormedSpace.exp (t • Z)) Z 0 := fun Z => by
    simpa using hasDerivAt_exp_smul_const Z (0 : ℝ)
  have hpush : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ,
      HasDerivAt (fun t : ℝ => φ (NormedSpace.exp (t • Z))) (pushLie φ Z) 0 := fun Z =>
    (hφ 1).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hexp Z) (by simp)
  have hR := (pushLie φ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hexp X).mul_const Y).mul (hexp (-X)))
  have hL := ((hpush X).mul_const (pushLie φ Y)).mul (hpush (-X))
  have he := hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    show φ (NormedSpace.exp (t • X)) * pushLie φ Y * φ (NormedSpace.exp (t • -X)) =
      pushLie φ (NormedSpace.exp (t • X) * Y * NormedSpace.exp (t • -X))
    have h1 : NormedSpace.exp (t • X) * NormedSpace.exp (t • -X) = 1 := by
      rw [← NormedSpace.exp_add_of_commute (((Commute.refl X).neg_right.smul_left _).smul_right _),
        ← smul_add, add_neg_cancel, smul_zero, NormedSpace.exp_zero]
    have h2 := fderiv_apply_mul hφ (NormedSpace.exp (t • X)) Y (NormedSpace.exp (t • -X))
    rw [h1] at h2
    exact h2.symm))
  simpa [sub_eq_add_neg] using he.symm

/-- The group `SL(m, ℂ)` as a monoid of matrices. -/
abbrev specialLinearMker (m : ℕ) : Submonoid (Matrix (Fin m) (Fin m) ℂ) :=
  MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin m) (Fin m) ℂ →* ℂ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


/-- The connection `L ∘ A`. -/
def Connection.pushforward (hmem : ∀ X, X.trace = 0 → pushLie φ X ∈ lieAlgebra (specialLinearMker n))
    (A : Connection I M (specialLinearMker 2)) : Connection I M (specialLinearMker n) where
  toFun x := (pushLie φ).compContinuousAlternatingMap (A x)
  smooth' x₀ :=
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E _ _ (Fin 1)
      (pushLie φ)).contDiff.comp_contDiffOn (A.smooth' x₀)).congr fun _ _ => rfl
  mem_lieAlgebra' x v := hmem _ ((mem_lieAlgebra_mker_det_fin_two_iff _).1 (A.mem_lieAlgebra' x v))

lemma Connection.trace_apply (A : Connection I M (specialLinearMker 2)) (x : M) (v : Fin 1 → TangentSpace I x) :
    (A x v).trace = 0 :=
  (mem_lieAlgebra_mker_det_fin_two_iff _).1 (A.mem_lieAlgebra' x v)

lemma Connection.wedge_pushforward (hmem : ∀ X, X.trace = 0 → pushLie φ X ∈ lieAlgebra (specialLinearMker n))
    (hφ : Differentiable ℝ φ) (A : Connection I M (specialLinearMker 2)) (x : M)
    (w : Fin 2 → TangentSpace I x) :
    Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) (A.pushforward hmem).toFun
        (A.pushforward hmem).toFun x w =
      pushLie φ (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun A.toFun x w) := by
  rw [show w = ![w 0, w 1] by funext j; fin_cases j <;> rfl, Manifold.wedgeOne_apply_one,
    Manifold.wedgeOne_apply_one]
  exact (pushLie_bracket hφ _ _).symm

lemma Connection.IsFlat.pushforward (hmem : ∀ X, X.trace = 0 → pushLie φ X ∈ lieAlgebra (specialLinearMker n))
    (hφ : Differentiable ℝ φ) {A : Connection I M (specialLinearMker 2)}
    (hA : A.IsFlat) : (A.pushforward hmem).IsFlat := by
  intro x
  refine ContinuousAlternatingMap.ext fun w => ?_
  show Manifold.extDeriv I (fun y => (pushLie φ).compContinuousAlternatingMap (A.toFun y)) x w +
    Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) (A.pushforward hmem).toFun
      (A.pushforward hmem).toFun x w = 0
  rw [Manifold.extDeriv_comp_continuousLinearMap _ A.smooth', A.wedge_pushforward hmem hφ]
  show pushLie φ _ + pushLie φ _ = 0
  rw [← map_add]
  exact (congrArg (pushLie φ) (congrArg (fun T => T w) (hA x))).trans (map_zero _)

lemma Connection.IsFlat.form_pushforward (hmem : ∀ X, X.trace = 0 → pushLie φ X ∈ lieAlgebra (specialLinearMker n))
    (hφ : Differentiable ℝ φ) {c : ℝ}
    (htr : ∀ X Y, X.trace = 0 → Y.trace = 0 →
      (pushLie φ X * pushLie φ Y).trace = c • (X * Y).trace)
    {A : Connection I M (specialLinearMker 2)} (hA : A.IsFlat) :
    chernSimons.form (A.pushforward hmem) = fun x => c • chernSimons.form A x := by
  funext x
  refine ContinuousAlternatingMap.ext fun w => ?_
  have hd : ∀ w, Manifold.extDeriv I (A.pushforward hmem).toFun x w =
      pushLie φ (Manifold.extDeriv I A.toFun x w) := fun w => by
    show Manifold.extDeriv I (fun y => (pushLie φ).compContinuousAlternatingMap (A.toFun y)) x w = _
    rw [Manifold.extDeriv_comp_continuousLinearMap _ A.smooth']
    rfl
  have ht : ∀ w : Fin 2 → TangentSpace I x,
      (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun A.toFun x w).trace = 0 := by
    intro w
    rw [show w = ![w 0, w 1] by funext j; fin_cases j <;> rfl, Manifold.wedgeOne_apply_one]
    show (A x ![w 0] * A x ![w 1] - A x ![w 1] * A x ![w 0]).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
  have htd : ∀ w, (Manifold.extDeriv I A.toFun x w).trace = 0 := fun w => by
    have h : Manifold.extDeriv I A.toFun x w +
        Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun A.toFun x w = 0 :=
      congrArg (fun T => T w) (hA x)
    rw [eq_neg_of_add_eq_zero_left h, Matrix.trace_neg, ht, neg_zero]
  have key : ∀ (β : (y : M) → TangentSpace I y [⋀^Fin 2]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
      (β' : (y : M) → TangentSpace I y [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ),
      (∀ w, β' x w = pushLie φ (β x w)) → (∀ w, (β x w).trace = 0) →
      (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) (A.pushforward hmem).toFun β' x w).trace
        = c • (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun β x w).trace := by
    intro β β' hβ hβ0
    rw [Manifold.wedgeOne_apply, Manifold.wedgeOne_apply, Matrix.trace_sum, Matrix.trace_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_smul, Matrix.trace_smul, smul_comm c]
    congr 1
    show (pushLie φ (A x ![w i]) * β' x _).trace = c • (A x ![w i] * β x _).trace
    rw [hβ, htr _ _ (A.trace_apply x _) (hβ0 _)]
  show (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) (A.pushforward hmem).toFun
        (Manifold.extDeriv I (A.pushforward hmem).toFun) x w +
      (2 / 3 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) (A.pushforward hmem).toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) (A.pushforward hmem).toFun
          (A.pushforward hmem).toFun) x w).trace =
    c • (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun
        (Manifold.extDeriv I A.toFun) x w +
      (2 / 3 : ℝ) • Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun
        (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ _) A.toFun A.toFun) x w).trace
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_add,
    smul_comm c, key _ _ hd htd, key _ _ (A.wedge_pushforward hmem hφ x) ht]

lemma Connection.HasHolonomyAlong.pushforward (hmem : ∀ X, X.trace = 0 → pushLie φ X ∈ lieAlgebra (specialLinearMker n))
    (hφ : Differentiable ℝ φ)
    {A : Connection I M (specialLinearMker 2)} {Γ : ℝ → M} {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : A.HasHolonomyAlong Γ g) : (A.pushforward hmem).HasHolonomyAlong Γ (φ g) := by
  obtain ⟨hsm, h, h0, hder, -, rfl⟩ := hg
  set u : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t =>
    A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)]
  have htr : ∀ t, (u t).trace = 0 := fun t => A.trace_apply _ _
  have hφu : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => φ (h s)) (φ (h t) * pushLie φ (u t)) (Icc 0 1) t := fun t ht => by
    refine ((hφ (h t)).hasFDerivAt.comp_hasDerivWithinAt t (hder t ht)).congr_deriv ?_
    simpa using fderiv_apply_mul hφ (h t) (u t) 1
  -- the adjugate inverts a solution
  let adj : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X
        map_add' := fun X Y => by rw [Matrix.trace_add, add_smul]; abel
        map_smul' := fun r X => by
          rw [RingHom.id_apply, Matrix.trace_smul, smul_assoc, smul_sub] }
  have hadj : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => adj (h s)) (-(u t * adj (h t))) (Icc 0 1) t := fun t ht => by
    refine (adj.hasFDerivAt.comp_hasDerivWithinAt t (hder t ht)).congr_deriv ?_
    show (h t * u t).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - h t * u t = _
    rw [← adjugate_fin_two_eq_trace_smul_one_sub, Matrix.adjugate_mul_distrib,
      adjugate_fin_two_eq_trace_smul_one_sub (u t), htr, zero_smul, zero_sub, neg_mul,
      adjugate_fin_two_eq_trace_smul_one_sub]
    rfl
  have hadj1 : adj 1 = 1 := by
    show (1 : Matrix (Fin 2) (Fin 2) ℂ).trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = 1
    rw [← adjugate_fin_two_eq_trace_smul_one_sub, Matrix.adjugate_one]
  have key : ∀ q : ℝ → Matrix (Fin n) (Fin n) ℂ, q 0 = 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt q (q t * pushLie φ (u t)) (Icc 0 1) t) →
      ∀ t ∈ Icc (0 : ℝ) 1, q t * φ (adj (h t)) = 1 := by
    intro q hq0 hq t ht
    have hz : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => q r * φ (adj (h r))) 0 (Icc 0 1) s := fun s hs => by
      refine ((hq s hs).mul ((hφ _).hasFDerivAt.comp_hasDerivWithinAt s (hadj s hs))).congr_deriv ?_
      have := fderiv_apply_mul hφ 1 (u s) (adj (h s))
      rw [one_mul, one_mul, map_one, one_mul] at this
      rw [map_neg, this]
      simp [mul_assoc]
    have := constant_of_has_deriv_right_zero (fun s hs => (hz s hs).continuousWithinAt)
      (fun s hs => (hz s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)) t ht
    rw [this, h0, hq0, hadj1, map_one, one_mul]
  refine ⟨hsm, fun t => φ (h t), (congrArg φ h0).trans (map_one φ), hφu,
    fun q hq0 hq t ht => ?_, rfl⟩
  have e1 := key q hq0 hq t ht
  have e2 := key _ ((congrArg φ h0).trans (map_one φ)) hφu t ht
  calc q t = q t * (φ (adj (h t)) * φ (h t)) := by rw [mul_eq_one_comm.1 e2, mul_one]
    _ = φ (h t) := by rw [← mul_assoc, e1, one_mul]

section Invariant

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

lemma integral_const_smul (o : Manifold.Orientation (𝓡∂ 3) M) (r : ℝ)
    (α : (x : M) → TangentSpace (𝓡∂ 3) x [⋀^Fin 3]→L[ℝ] ℂ) :
    Manifold.integral (𝓡∂ 3) o (fun x => r • α x) = r • Manifold.integral (𝓡∂ 3) o α := by
  have h : 3 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  unfold Manifold.integral
  rw [dif_pos h, dif_pos h]
  exact Manifold.chartSum_smul _ o r α h _ _ _ id

variable [CompactSpace M] [ConnectedSpace M]

/-- The value of a flat connection is multiplied by `c`, where the image representation is
boundary-unipotent. -/
theorem IsFlatConnectionValue.pushforward (hφ : Differentiable ℝ φ)
    (hmem : ∀ X, X.trace = 0 → pushLie φ X ∈ lieAlgebra (specialLinearMker n))
    (hdet : ∀ a, a.det = 1 → (φ a).det = 1) {c : ℕ}
    (htr : ∀ X Y, X.trace = 0 → Y.trace = 0 →
      (pushLie φ X * pushLie φ Y).trace = (c : ℝ) • (X * Y).trace)
    (hup : ∀ X, (∀ i j, j ≤ i → X i j = 0) → ∀ i j, j ≤ i → pushLie φ X i j = 0)
    {o : Manifold.Orientation (𝓡∂ 3) M} {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin 2) ℂ}
    {ρ' : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ}
    (hρ : ∀ p, (ρ' p : Matrix (Fin n) (Fin n) ℂ) = φ (ρ p : Matrix (Fin 2) (Fin 2) ℂ))
    {v : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)}
    (h : IsFlatConnectionValue o ρ v)
    (hρ' : FundamentalGroup.IsUnipotentOn ((𝓡∂ 3).boundary M) ρ') :
    IsFlatConnectionValue o ρ' (c • v) := by
  obtain ⟨-, A, σ, P, hf, hu, hh, hc, rfl⟩ := h
  let σ' : FundamentalGroup M x₀ →* specialLinearMker n :=
    MonoidHom.codRestrict (φ.comp ((Submonoid.subtype _).comp σ)) _
      fun p => hdet _ (σ p).2
  let P' : SpecialLinearGroup (Fin n) ℂ := ⟨φ P.1, hdet _ P.2⟩
  have hP : (P'⁻¹).1 = φ (P⁻¹).1 := by
    rw [← mul_one (φ (P⁻¹).1), show (1 : Matrix (Fin n) (Fin n) ℂ) = P'.1 * P'⁻¹.1 from
      (congrArg Subtype.val (mul_inv_cancel P')).symm, ← mul_assoc, ← map_mul,
      show (P⁻¹).1 * P.1 = 1 from congrArg Subtype.val (inv_mul_cancel P), map_one, one_mul]
  have hu' : (A.pushforward hmem).IsUnipotentOnBoundary :=
    fun x hx w hw i j hij => hup _ (fun a b hab => hu x hx w hw a b hab) i j hij
  have hh' : (A.pushforward hmem).HasHolonomy x₀ σ' :=
    fun γ hγ => (hh γ hγ).pushforward hmem hφ
  have hc' : ∀ p, (σ' p : Matrix (Fin n) (Fin n) ℂ) = (P' * ρ' p * P'⁻¹).1 := fun p => by
    show φ (σ p : Matrix (Fin 2) (Fin 2) ℂ) = (P' * ρ' p * P'⁻¹).1
    rw [hc, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, map_mul, map_mul,
      SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hρ, hP]
  refine ⟨hρ',
    A.pushforward hmem, σ', P', hf.pushforward hmem hφ, hu', hh', hc', ?_⟩
  rw [cheegerChernSimons, cheegerChernSimons, ← QuotientAddGroup.mk_nsmul]
  congr 1
  rw [chernSimons, chernSimons, hf.form_pushforward hmem hφ htr, integral_const_smul, nsmul_eq_mul,
    Complex.real_smul, Complex.ofReal_natCast]
  ring

end Invariant

end Gauge

end
