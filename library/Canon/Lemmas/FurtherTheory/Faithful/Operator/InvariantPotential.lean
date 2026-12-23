import Canon.Lemmas.FurtherTheory.Faithful.Operator.Data
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Twists

/-!
# Hitchin's operators and symmetries

The equation for the function of order zero of Hitchin's operator is invariant under the symmetries
of the Kähler manifold and of the variation of its complex structure.  So with one solution there is
one that a finite group of symmetries preserves.

## Main results

* `FurtherTheory.Faithful.SolvesPotentialEquation.comp_symmetry`,
  `FurtherTheory.Faithful.solvesPotentialEquation_average`: symmetries and means.
* `FurtherTheory.Faithful.IsPotentialFamily.exists_invariant`: functions that the twists preserve.
-/

open Disproofs
open scoped Manifold Topology ContDiff ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {m r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  {J J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {φ : M → ℝ}
  {c : OpenPartialHomeomorph M (Fin r → ℂ)} {G : Matrix (Fin r) (Fin r) ((Fin r → ℂ) → ℂ)}

/-- The mean of solutions is a solution. -/
theorem solvesPotentialEquation_average {κ : Type*} [Fintype κ] [Nonempty κ] {ψ : κ → M → ℂ}
    (hc : IsHolomorphicChart (𝓡 m) J c) (hψ : ∀ k, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (ψ k))
    (h : ∀ k, SolvesPotentialEquation Ω c G φ (ψ k)) :
    SolvesPotentialEquation Ω c G φ fun x => (Fintype.card κ : ℂ)⁻¹ * ∑ k, ψ k x := by
  intro x hx e
  have h1 : ∀ k, HasFDerivAt (fun x => ψ k (c.symm x)) (fderiv ℝ (fun x => ψ k (c.symm x)) x) x :=
    fun k => ((((hψ k).comp_contMDiffOn hc.contMDiffOn_symm).contMDiffAt
      (c.open_target.mem_nhds hx)).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have h2 := (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => h1 k).const_mul
    (Fintype.card κ : ℂ)⁻¹
  have h3 : typePart Complex.I
      (fderiv ℝ (fun x => (Fintype.card κ : ℂ)⁻¹ * ∑ k, ψ k (c.symm x)) x) (Pi.single e 1) =
        (Fintype.card κ : ℂ)⁻¹ * ∑ k, typePart Complex.I (fderiv ℝ (fun x => ψ k (c.symm x)) x)
          (Pi.single e 1) := by
    rw [h2.fderiv]
    simp only [typePart, smul_apply, sum_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h3, Finset.sum_congr rfl fun k _ => h k x hx e, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]

section Congr

variable {B B' : (Fin r → ℂ) → (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) →L[ℝ] ℝ} {x : Fin r → ℂ}

theorem variationMatrix_congr (h : B x = B' x) :
    variationMatrix B G x = variationMatrix B' G x := by
  unfold variationMatrix metricMatrix
  rw [h]

theorem densityForm_congr {f : (Fin r → ℂ) → ℝ} {a : Fin r} (h : B =ᶠ[𝓝 x] B') :
    densityForm B f a x = densityForm B' f a x := by
  have h1 : metricMatrix B =ᶠ[𝓝 x] metricMatrix B' := h.mono fun y hy => by
    unfold metricMatrix
    rw [hy]
  have h2 : ∀ b c, fderiv ℝ (fun x => metricMatrix B x b c) x =
      fderiv ℝ (fun x => metricMatrix B' x b c) x := fun b c =>
    Filter.EventuallyEq.fderiv_eq (h1.mono fun y hy => congrFun₂ hy b c)
  simp only [densityForm, h2, h1.self_of_nhds]

end Congr

section Symmetry

variable {T : M ≃ₜ M}

/-- A symmetry turns holomorphic charts into such. -/
theorem IsHolomorphicChart.trans_symm (hc : IsHolomorphicChart (𝓡 m) J c)
    (hT : ContMDiff (𝓡 m) (𝓡 m) ∞ T) (hT' : IsHolomorphicSelfMap (𝓡 m) J T.symm) :
    IsHolomorphicChart (𝓡 m) J (T.symm.transOpenPartialHomeomorph c) where
  holomorphic x hx a := (hc.holomorphic (T.symm x) hx a).comp_self hT'
  contMDiffOn_symm := hT.comp_contMDiffOn hc.contMDiffOn_symm

/-- A symmetry does not change the form in charts. -/
theorem chartForm_trans_symm (hT : ContMDiff (𝓡 m) (𝓡 m) ∞ T)
    (hΩ : ∀ x v w, Ω (T x) (dSelf (𝓡 m) T x v) (dSelf (𝓡 m) T x w) = Ω x v w)
    (hc : IsHolomorphicChart (𝓡 m) J c) {x : Fin r → ℂ} (hx : x ∈ c.target) :
    chartForm Ω (T.symm.transOpenPartialHomeomorph c) x = chartForm Ω c x := by
  have h1 : ∀ v, rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) (T.symm.transOpenPartialHomeomorph c).symm x v =
      dSelf (𝓡 m) T (c.symm x) (rawDeriv 𝓘(ℝ, Fin r → ℂ) (𝓡 m) c.symm x v) := fun v =>
    congrArg (fun L : (Fin r → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin m) => L v)
      (mfderiv_comp x (hT.mdifferentiable (by simp) (c.symm x))
        ((hc.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hx)).mdifferentiableAt (by simp)))
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  simp only [chartForm, ContinuousLinearMap.bilinearComp_apply, h1]
  exact hΩ _ _ _

/-- A symmetry that preserves the variation of the complex structure preserves its tensor. -/
theorem IsVariationTensor.trans_symm (hG : IsVariationTensor Ω c G J')
    (hT : ContMDiff (𝓡 m) (𝓡 m) ∞ T) (hT' : ContMDiff (𝓡 m) (𝓡 m) ∞ T.symm)
    (hΩ : ∀ x v w, Ω (T x) (dSelf (𝓡 m) T x v) (dSelf (𝓡 m) T x w) = Ω x v w)
    (hJ' : ∀ x v, dSelf (𝓡 m) T.symm x (J' x v) = J' (T.symm x) (dSelf (𝓡 m) T.symm x v))
    (hc : IsHolomorphicChart (𝓡 m) J c) :
    IsVariationTensor Ω (T.symm.transOpenPartialHomeomorph c) G J' where
  contDiffOn := hG.contDiffOn
  symm := hG.symm
  holomorphic := hG.holomorphic
  variation x hx v d := by
    have h1 : ∀ v, rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) (T.symm.transOpenPartialHomeomorph c) x v =
        rawDeriv (𝓡 m) 𝓘(ℝ, Fin r → ℂ) c (T.symm x) (dSelf (𝓡 m) T.symm x v) := fun v =>
      congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] Fin r → ℂ => L v)
        (mfderiv_comp x ((contMDiffAt_pi_space.2 fun a =>
          (hc.holomorphic (T.symm x) hx a).1).mdifferentiableAt (by simp))
            (hT'.mdifferentiable (by simp) x))
    have h2 : ∀ a,
        variationMatrix (chartForm Ω (T.symm.transOpenPartialHomeomorph c)) G (c (T.symm x)) a d =
          variationMatrix (chartForm Ω c) G (c (T.symm x)) a d := fun a =>
      congrFun₂ (variationMatrix_congr (chartForm_trans_symm hT hΩ hc (c.map_source hx))) a d
    rw [h1, hJ']
    exact (hG.variation _ hx _ d).trans (Finset.sum_congr rfl fun a _ =>
      congrArg₂ (· * ·) (congrArg (fun w : Fin r → ℂ => conj (w a)) (h1 v).symm) (h2 a).symm)

/-- A symmetry turns solutions of the equation into solutions. -/
theorem SolvesPotentialEquation.comp_symmetry {ψ : M → ℂ}
    (h : SolvesPotentialEquation Ω (T.symm.transOpenPartialHomeomorph c) G φ ψ)
    (hT : ContMDiff (𝓡 m) (𝓡 m) ∞ T)
    (hΩ : ∀ x v w, Ω (T x) (dSelf (𝓡 m) T x v) (dSelf (𝓡 m) T x w) = Ω x v w)
    (hφ : ∀ x, φ (T x) = φ x) (hc : IsHolomorphicChart (𝓡 m) J c) :
    SolvesPotentialEquation Ω c G φ fun x => ψ (T x) := by
  intro x hx e
  have h1 : chartForm Ω (T.symm.transOpenPartialHomeomorph c) =ᶠ[𝓝 x] chartForm Ω c := by
    filter_upwards [c.open_target.mem_nhds hx] with y hy
    exact chartForm_trans_symm hT hΩ hc hy
  have h2 : (fun x => φ ((T.symm.transOpenPartialHomeomorph c).symm x)) = fun x => φ (c.symm x) :=
    funext fun x => hφ (c.symm x)
  have h3 : ∀ a, (fun x => variationMatrix (chartForm Ω (T.symm.transOpenPartialHomeomorph c)) G x
      e a) =ᶠ[𝓝 x] fun x => variationMatrix (chartForm Ω c) G x e a := fun a =>
    h1.mono fun y hy => congrFun₂ (variationMatrix_congr hy) e a
  refine (h x hx e).trans ?_
  simp only [h2, densityForm_congr h1, (h3 _).fderiv_eq, (h3 _).self_of_nhds]

end Symmetry

section Moduli

open FlatConnection QuantumRep.SUn

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}

/-- **Functions that the twists preserve.** -/
theorem IsPotentialFamily.exists_invariant (hD : ∀ m v, Differentiable ℝ fun y =>
      Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m v)
    {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
    (hφ : ∀ y χ m, φ y (twistModuli χ m) = φ y m)
    {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
    (hψ : IsPotentialFamily Q C r φ ψ) :
    ∃ ψ', IsPotentialFamily Q C r φ ψ' ∧ ∀ y a χ m, ψ' y a (twistModuli χ m) = ψ' y a m := by
  let := Q.charted
  let := Q.isManifold
  have : NeZero n := ⟨Q.rank_pos.ne'⟩
  have hg := two_pos.trans_le Q.two_le_genus
  have hτ : ∀ χ : Fin g × Fin 2 → ZMod n, ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞
      (twistModuli χ : irreducibleModuli g n d → irreducibleModuli g n d) := fun χ =>
    IsModuliAtlas.contMDiff_twistModuli χ Q.smooth_iff hg
  let T (χ : Fin g × Fin 2 → ZMod n) : irreducibleModuli g n d ≃ₜ irreducibleModuli g n d :=
    { toFun := twistModuli χ
      invFun := twistModuli (-χ)
      left_inv := fun m => by rw [twistModuli_add, neg_add_cancel, twistModuli_zero]
      right_inv := fun m => by rw [twistModuli_add, add_neg_cancel, twistModuli_zero]
      continuous_toFun := (hτ χ).continuous
      continuous_invFun := (hτ (-χ)).continuous }
  refine ⟨fun y a m => (Fintype.card (Fin g × Fin 2 → ZMod n) : ℂ)⁻¹ *
    ∑ χ : Fin g × Fin 2 → ZMod n, ψ y a (twistModuli χ m), ⟨fun a => ?_, fun y a c G hc hG => ?_⟩,
      fun y a χ m => ?_⟩
  · exact (ContinuousLinearMap.mul ℝ ℂ _).contDiff.comp_contMDiff (contMDiff_finsetSum fun χ _ =>
      (hψ.contMDiff a).comp (contMDiff_fst.prodMk ((hτ χ).comp contMDiff_snd)))
  · refine solvesPotentialEquation_average hc (fun χ => ((hψ.contMDiff a).comp
      (contMDiff_const.prodMk contMDiff_id)).comp (hτ χ)) fun χ => ?_
    have hΩ : ∀ x v w, curvatureMap Q (T χ x) (dSelf (𝓡 (moduliDim g n)) (T χ) x v)
        (dSelf (𝓡 (moduliDim g n)) (T χ) x w) = curvatureMap Q x v w := fun m v w =>
      congrArg (fun x : ℝ => 2 * Real.pi * x) (IsAtiyahBottForm.apply_mfderiv_twistModuli χ
        Q.symplecticForm_eq Q.smooth_iff hg m v w)
    refine SolvesPotentialEquation.comp_symmetry (T := T χ) (hψ.solves y a _ G ?_ ?_) (hτ χ) hΩ
      (hφ y χ) hc
    · exact hc.trans_symm (hτ χ) (isHolomorphicSelfMap_twistModuli Q _ (-χ))
    · exact hG.trans_symm (hτ χ) (hτ (-χ)) hΩ (dSelf_coordVariation hD (-χ) y a) hc
  · simp only [twistModuli_add]
    exact congrArg _ (Fintype.sum_equiv (Equiv.addRight χ) _ _ fun _ => rfl)

end Moduli

end FurtherTheory.Faithful
