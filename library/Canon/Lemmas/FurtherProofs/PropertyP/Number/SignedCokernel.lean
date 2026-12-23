/-
The cokernel of the linearised equation and double-valued gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.DoubleGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ComplexGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SelfDualDerivative

/-!
# The adjoint equation and double-valued gauge transformations

Conjugation does not see signs.  So a gauge transformation whose values are defined up to sign
carries the solutions of the adjoint equation for a connection to those for its transform.

## Main results

* `FurtherProofs.PropertyP.IsDoubleGauge.deformationAdjointAt_twistForm`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {A B : Fin 4 → M → ℍ[ℝ]} {v : M → FormSpace} {x : M}

/-- The symbol of the adjoint commutes with linear maps of the coefficients. -/
theorem adjoint_symbol_mapForm (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (k : Fin 4) (a : FormSpace) :
    ContinuousLinearMap.adjoint (deformationSymbol k) (mapForm T a) =
      mapForm T (ContinuousLinearMap.adjoint (deformationSymbol k) a) := by
  have h := adjoint_deformationSymbol_mapForm T k a
  rwa [neg_apply, neg_apply, map_neg, neg_inj] at h

/-- The formal adjoint of the connection zero on products with linear maps of the coefficients. -/
theorem deformationAdjointAt_mapForm {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hT : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) T x)
    (hv : MDifferentiableAt I 𝓘(ℝ, FormSpace) v x) :
    deformationAdjointAt he 0 (fun y => mapForm (T y) (v y)) x =
      mapForm (T x) (deformationAdjointAt he 0 v x) - ∑ k, ContinuousLinearMap.adjoint
        (deformationSymbol k) (mapForm (frameDeriv e k T x) (v x)) := by
  have h1 : ∀ k, frameDeriv e k (fun y => mapForm (T y) (v y)) x =
      mapForm (frameDeriv e k T x) (v x) + mapForm (T x) (frameDeriv e k v x) := fun k => by
    obtain ⟨L, hL⟩ : ∃ L : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] FormSpace →L[ℝ] FormSpace,
        ∀ T, L T = mapForm T := ⟨isBoundedLinearMap_mapForm.toContinuousLinearMap, fun _ => rfl⟩
    have h1 := frameDeriv_fun_bilin e k L hT hv
    simpa only [hL] using h1
  have h2 : ContinuousLinearMap.adjoint (deformationPotential he 0 x) (mapForm (T x) (v x)) =
      mapForm (T x) (ContinuousLinearMap.adjoint (deformationPotential he 0 x) (v x)) := by
    ext m : 1
    simp only [mapForm_apply, adjoint_deformationPotential_zero_apply, map_sub, map_smul, map_sum]
  simp only [deformationAdjointAt, h1, map_add, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    smul_apply, adjoint_symbol_mapForm, h2, map_sub, map_sum, map_neg, map_smul,
    neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

/-- **The adjoint equation** for a gauge transform. -/
theorem deformationAdjointAt_twistForm {u : M → ℍ[ℝ]} (hu : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x)
    (h0 : u x ≠ 0) (hA : ∀ k, (A k x).re = 0) (hB : ∀ k, (B k x).re = 0)
    (hAB : ∀ k, B k x = gaugeTransform e u A k x) (hv : MDifferentiableAt I 𝓘(ℝ, FormSpace) v x) :
    deformationAdjointAt he A (fun y => twistForm u y (v y)) x =
      twistForm u x (deformationAdjointAt he B v x) := by
  have hT : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (fun y => ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (u y) (u y)⁻¹) x := by
    have h1 : ContDiffAt ℝ ∞ Inv.inv (u x) := by
      simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (u x) h0)
    exact (((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ]).contDiff.comp_contMDiffAt hu).clm_apply
      (h1.comp_contMDiffAt hu)).mdifferentiableAt (by simp)
  have h1 : deformationAdjointAt he 0 (fun y => twistForm u y (v y)) x = _ :=
    deformationAdjointAt_mapForm (he := he) hT hv
  rw [deformationAdjointAt_eq_sub he hA, deformationAdjointAt_eq_sub he hB, h1, map_sub, map_sum,
    sub_sub, ← Finset.sum_add_distrib]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
  obtain ⟨L, hL⟩ : ∃ L : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →L[ℝ] FormSpace →L[ℝ] FormSpace,
      ∀ T, L T = mapForm T := ⟨isBoundedLinearMap_mapForm.toContinuousLinearMap, fun _ => rfl⟩
  have h2 := frameDeriv_clm_apply (W := FormSpace →L[ℝ] FormSpace) e k L hT
  simp only [hL] at h2
  rw [h2.symm.trans (frameDeriv_twistForm hu h0 k)]
  have h3 : twistForm u x (ContinuousLinearMap.adjoint (deformationSymbol k)
      (mapForm (bracketWith (B k x)) (v x))) = ContinuousLinearMap.adjoint (deformationSymbol k)
        (twistForm u x (mapForm (bracketWith (B k x)) (v x))) :=
    (adjoint_symbol_mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (u x) (u x)⁻¹) k _).symm
  rw [h3, ← map_add]
  refine congrArg _ ?_
  ext i : 1
  simp only [ContinuousLinearMap.comp_apply, PiLp.add_apply, mapForm_apply, twistForm_apply,
    bracketWith_apply, hAB, gaugeTransform]
  have h4 : ∀ a : ℍ[ℝ], u x * ((u x)⁻¹ * a) = a := fun a => mul_inv_cancel_left₀ h0 a
  have h5 : ∀ a : ℍ[ℝ], (u x)⁻¹ * (u x * a) = a := fun a => inv_mul_cancel_left₀ h0 a
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h4, h5, mul_inv_cancel₀ h0, mul_one]
  abel

/-- **The adjoint equation** for the transform by a double-valued gauge transformation. -/
theorem IsDoubleGauge.deformationAdjointAt_twistForm {G : Type*} [Group G] [MulAction G M]
    {q : G → ℍ[ℝ]} {w : M → ℍ[ℝ]} (h : IsDoubleGauge e q w A B) (hA : ∀ k, (A k x).re = 0)
    (hB : ∀ k, (B k x).re = 0) (hv : MDifferentiableAt I 𝓘(ℝ, FormSpace) v x) :
    deformationAdjointAt he A (fun y => twistForm w y (v y)) x =
      twistForm w x (deformationAdjointAt he B v x) := by
  obtain ⟨u, hu, hwu, hAB⟩ := h.exists_contMDiffAt x
  have h0 : u x ≠ 0 := fun h0 => by
    have h1 := hwu.self_of_nhds
    rw [h0, neg_zero, or_self] at h1
    exact h.ne_zero x h1
  have h1 : (fun y => twistForm w y (v y)) =ᶠ[𝓝 x] fun y => twistForm u y (v y) :=
    hwu.mono fun y hy => by
      ext i : 1
      rcases hy with hy | hy <;> simp [hy, inv_neg]
  have h2 : twistForm w x = twistForm u x := by
    ext a i : 2
    rcases hwu.self_of_nhds with hy | hy <;> simp [hy, inv_neg]
  rw [h2, ← PropertyP.deformationAdjointAt_twistForm hu h0 hA hB hAB hv]
  simp only [deformationAdjointAt, frameDeriv_eq_of_eventuallyEq h1, h1.self_of_nhds]

end FurtherProofs.PropertyP
