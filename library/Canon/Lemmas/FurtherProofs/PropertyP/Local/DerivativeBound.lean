/-
The derivatives are bounded by an operator of Dirac type in `Lᵖ`.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.LocalBound
import Canon.Lemmas.FloerAnalysis.LP.DivergenceForm
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Hardy

/-!
# Derivatives and operators of Dirac type

Let `b = ∑ k, γ k ∂ₖ a` with a symbol `γ` of Dirac type and a function `a` with compact support
on `ℝ⁴`.  By the relations of the symbol the Laplacian of a component `⟪p, a⟫` is the divergence of
the field with components `⟪γ j p, b⟫`, so the derivatives of `a` are bounded by `b` in `Lᵖ` for
the powers `p` of two.
-/

open MeasureTheory SchwartzMap LineDeriv Laplacian
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [FiniteDimensional ℝ V] in
/-- The relations of the symbol on a symmetric family. -/
theorem IsDiracSymbol.sum_inner_apply_eq {γ : Fin 4 → V →L[ℝ] W} (hγ : IsDiracSymbol γ) (p : V)
    {q : Fin 4 → Fin 4 → V} (hq : ∀ j k, q j k = q k j) :
    ∑ j, ∑ k, ⟪γ j p, γ k (q j k)⟫ = ∑ j, ⟪p, q j j⟫ := by
  have h : 2 * ∑ j, ∑ k, ⟪γ j p, γ k (q j k)⟫ = 2 * ∑ j, ⟪p, q j j⟫ := by
    rw [two_mul]
    nth_rw 2 [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib, fun j k => hq k j, hγ.inner_add_inner]
    simp [Finset.mul_sum]
  linarith

/-- The derivative of a smooth function followed by a linear map. -/
private theorem fderiv_comp_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : F →L[ℝ] ℂ) {g : EuclideanSpace ℝ (Fin 4) → F} (hg : ContDiff ℝ ∞ g)
    (x y : EuclideanSpace ℝ (Fin 4)) : fderiv ℝ (T ∘ g) x y = T (fderiv ℝ g x y) := by
  rw [(T.hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt).fderiv]
  rfl

/-- **The derivatives are bounded by an operator of Dirac type in `Lᵖ`**, where `p` is a power
of two. -/
theorem IsDiracSymbol.exists_eLpNorm_pd_le {γ : Fin 4 → V →L[ℝ] W} (hγ : IsDiracSymbol γ) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ a : EuclideanSpace ℝ (Fin 4) → V, ContDiff ℝ ∞ a → HasCompactSupport a →
      ∀ j, eLpNorm (Local.pd j a) (2 ^ (m + 1)) volume ≤
        C * eLpNorm (fun x => ∑ k, γ k (Local.pd k a x)) (2 ^ (m + 1)) volume := by
  obtain ⟨C, hC⟩ := FloerAnalysis.exists_eLpNorm_fderiv_le (EuclideanSpace.basisFun (Fin 4) ℝ) m
  set q : ℝ≥0∞ := 2 ^ (m + 1)
  have hq : 1 ≤ q := one_le_pow_of_one_le' one_le_two _
  set v := stdOrthonormalBasis ℝ V
  refine ⟨Module.finrank ℝ V * (4 * C), fun a ha hs l => ?_⟩
  set b : EuclideanSpace ℝ (Fin 4) → W := fun x => ∑ k, γ k (Local.pd k a x) with hb
  have hpd : ∀ k, ContDiff ℝ ∞ (Local.pd k a) := fun k =>
    (ha.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hbc : ContDiff ℝ ∞ b := ContDiff.sum fun k _ => (γ k).contDiff.comp (hpd k)
  have hbs : HasCompactSupport b := HasCompactSupport.intro hs fun x hx => by
    simp [hb, Local.pd_eq_zero_of_notMem hx]
  have key : ∀ p : V, ‖p‖ = 1 → eLpNorm (fun x => ⟪p, Local.pd l a x⟫) q volume ≤
      4 * C * eLpNorm b q volume := by
    intro p hp
    let L : V →L[ℝ] ℂ := Complex.ofRealCLM ∘L innerSL ℝ p
    let M : Fin 4 → W →L[ℝ] ℂ := fun j => Complex.ofRealCLM ∘L innerSL ℝ (γ j p)
    let u : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) :=
      (hs.comp_left (g := L) (map_zero L)).toSchwartzMap (L.contDiff.comp ha)
    let f : Fin 4 → 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) := fun j =>
      (hbs.comp_left (g := M j) (map_zero (M j))).toSchwartzMap ((M j).contDiff.comp hbc)
    have hu1 : ∀ j, ((∂_{EuclideanSpace.single j (1 : ℝ)} u : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
        EuclideanSpace ℝ (Fin 4) → ℂ) = L ∘ Local.pd j a := fun j => by
      funext x
      rw [lineDerivOp_apply_eq_fderiv]
      exact fderiv_comp_apply L ha x _
    have hu : Δ u = ∑ j, ∂_{EuclideanSpace.basisFun (Fin 4) ℝ j} (f j) := by
      ext x
      rw [laplacian_eq_sum (EuclideanSpace.basisFun (Fin 4) ℝ), sum_apply, sum_apply]
      simp only [lineDerivOp_apply_eq_fderiv, EuclideanSpace.basisFun_apply, hu1,
        fderiv_comp_apply L (hpd _)]
      have h1 : ∀ j, fderiv ℝ (f j) x (EuclideanSpace.single j 1) =
          ((∑ k, ⟪γ j p, γ k (Local.pd j (Local.pd k a) x)⟫ : ℝ) : ℂ) := fun j => by
        refine (fderiv_comp_apply (M j) hbc x _).trans ?_
        have h : HasFDerivAt b (∑ k, γ k ∘L fderiv ℝ (Local.pd k a) x) x :=
          HasFDerivAt.fun_sum fun k _ => (γ k).hasFDerivAt.comp x
            ((hpd k).differentiable (by simp) x).hasFDerivAt
        rw [h.fderiv]
        simp [M, Local.pd]
      simp only [h1, ← Complex.ofReal_sum]
      rw [hγ.sum_inner_apply_eq p fun j k => ?_]
      · rw [Complex.ofReal_sum]
        rfl
      · exact DiracSystem.fderiv_fderiv_apply_comm isOpen_univ ha.contDiffOn (Set.mem_univ x) _ _
    have hf : ∀ j, eLpNorm (f j) q volume ≤ eLpNorm b q volume := fun j =>
      eLpNorm_mono fun x => by
        have h := norm_inner_le_norm (𝕜 := ℝ) (γ j p) (b x)
        rw [hγ.norm_map, hp, one_mul] at h
        exact (Complex.norm_real _).trans_le h
    have hl : ∀ x, ‖⟪p, Local.pd l a x⟫‖ = ‖fderiv ℝ u x (EuclideanSpace.single l 1)‖ := fun x => by
      rw [← Complex.norm_real]
      exact congrArg norm (fderiv_comp_apply L ha x _).symm
    have h := hC u f hu (EuclideanSpace.single l 1)
    rw [← eLpNorm_congr_norm_ae (.of_forall hl)] at h
    refine h.trans ((mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => hf j)).trans (le_of_eq ?_))
    have h1 : ‖EuclideanSpace.single l (1 : ℝ)‖ₑ = 1 := by simp [← ofReal_norm]
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hsum : Local.pd l a = ∑ i, fun x => ⟪v i, Local.pd l a x⟫ • v i := by
    funext x
    rw [Finset.sum_apply]
    exact (v.sum_repr' _).symm
  rw [hsum]
  refine (eLpNorm_sum_le (fun i _ => ((continuous_const.inner (hpd l).continuous).smul
    continuous_const).aestronglyMeasurable) hq).trans ?_
  refine (Finset.sum_le_sum fun i _ => (eLpNorm_congr_norm_ae (.of_forall fun x => ?_)).trans_le
    (key (v i) (v.norm_eq_one i))).trans (le_of_eq ?_)
  · exact (norm_smul _ _).trans (by rw [v.norm_eq_one, mul_one])
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **The derivatives are bounded by an operator of Dirac type in `L⁴`.** -/
theorem IsDiracSymbol.exists_eLpNorm_four_le {γ : Fin 4 → V →L[ℝ] W} (hγ : IsDiracSymbol γ) :
    ∃ C : ℝ≥0, ∀ a : EuclideanSpace ℝ (Fin 4) → V, ContDiff ℝ ∞ a → HasCompactSupport a →
      ∀ j, eLpNorm (Local.pd j a) 4 volume ≤
        C * eLpNorm (fun x => ∑ k, γ k (Local.pd k a x)) 4 volume := by
  have h := hγ.exists_eLpNorm_pd_le 1
  rwa [show (2 ^ (1 + 1) : ℝ≥0∞) = 4 by norm_num] at h

end FurtherProofs.PropertyP
