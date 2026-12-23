/-
Forms orthogonal to the covariant derivatives, as solutions of the deformation equation.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.StrongSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.WeakCurvature

/-!
# Forms in Coulomb gauge

A square integrable twisted form which is orthogonal to the covariant derivatives of twisted test
functions solves `d_A^* b = 0` in the weak sense.  With an equation for the self-dual part of
`d_A b` it is a weak solution for the deformation operator, so of class `L²_1`.

## Main result

* `FurtherProofs.PropertyP.isWeakSolution_of_orthogonal`: the deformation equation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

omit [MeasurableSpace E] [BorelSpace E] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Continuous fields of functionals with compact support on square integrable functions. -/
theorem integrable_clm_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    {f : M → V} (hf : MemLp f 2 μ) {L : M → V →L[ℝ] W} (hL : Continuous L)
    (hc : HasCompactSupport L) : Integrable (fun x => L x (f x)) μ :=
  (ConvergesLocally.tendsto_integral (F := fun _ => f)
    (ConvergesLocally.of_two (ConvergesInMean.const hf).convergesLocally) hL hc).1

/-- The part of degree zero and the self-dual part of a scalar product. -/
theorem inner_eq_add_selfDualPart (a w : FormSpace) :
    ⟪a, w⟫ = ⟪a 0, w 0⟫ + ⟪selfDualPart a, w⟫ := by
  have h : ⟪selfDualPart a, w⟫ = ⟪(0 : ℍ[ℝ]), w 0⟫ + ∑ i : Fin 3, ⟪a i.succ, w i.succ⟫ := by
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    rfl
  rw [h, inner_zero_left, zero_add, PiLp.inner_apply, Fin.sum_univ_succ]

/-- The bracket with an imaginary quaternion is skew. -/
theorem inner_lie_left {a : ℍ[ℝ]} (ha : a.re = 0) (v w : ℍ[ℝ]) : ⟪⁅a, v⁆, w⟫ = -⟪v, ⁅a, w⁆⟫ := by
  simp only [Quaternion.inner_def, Ring.lie_def]
  simp [ha]
  ring

/-- **Forms orthogonal to the covariant derivatives** solve the deformation equation if they solve
its self-dual part. -/
theorem isWeakSolution_of_orthogonal (ht : IsTwist e q) (hA : IsConnection I q A)
    {b g : M → FormSpace} (hb : MemLp b 2 (frameVolume e))
    (hbc : IsCarried (twistForm q) imaginaryForms b)
    (horth : ∀ φ, IsTwistedTest I q φ → ∫ x, ⟪b x, covForm e A φ x⟫ ∂frameVolume e = 0)
    (hg : MemLp g 2 (frameVolume e))
    (h : IsWeakSolution he (fun k => selfDualPart ∘L deformationSymbol k) b fun x =>
      g x - selfDualPart (deformationPotential he A x (b x))) :
    IsWeakSolution he deformationSymbol b fun x => g x - deformationPotential he A x (b x) := by
  refine isWeakSolution_iff.2 fun ψ hψ hψc => ?_
  have h1 := isWeakSolution_iff.1 h ψ hψ hψc
  have hψ0 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ψ x 0 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contDiff.comp_contMDiff hψ
  have hψ0c : HasCompactSupport fun x => ψ x 0 := hψc.comp_left (g := fun a : FormSpace => a 0) rfl
  obtain ⟨φ, hφ, hφψ⟩ := ht.exists_isTwistedTest he hA hψ0 hψ0c
  have h2 := (hφψ b hbc hb).symm.trans (horth φ hφ)
  have key : ∀ x, innerSL ℝ (covForm e A (fun x => ψ x 0) x) (b x) =
      testFunctional he deformationSymbol ψ x (b x) -
        innerSL ℝ (ψ x) (deformationPotential he A x (b x)) -
        (testFunctional he (fun k => selfDualPart ∘L deformationSymbol k) ψ x (b x) -
          innerSL ℝ (ψ x) (selfDualPart (deformationPotential he A x (b x)))) := fun x => by
    have h3 : ∀ k, frameDeriv e k (fun y => ψ y 0) x = frameDeriv e k ψ x 0 := fun k =>
      frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0)
        (hψ.mdifferentiableAt (by simp))
    have h4 : testFunctional he deformationSymbol ψ x (b x) =
        ∑ k, ⟪b x k, frameDeriv e k ψ x 0 + frameDivergence he k x • ψ x 0⟫ +
          testFunctional he (fun k => selfDualPart ∘L deformationSymbol k) ψ x (b x) := by
      rw [testFunctional_apply, testFunctional_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => inner_eq_add_selfDualPart _ _
    have h5 : innerSL ℝ (ψ x) (deformationPotential he A x (b x)) =
        ∑ k, ⟪frameDivergence he k x • b x k + ⁅A k x, b x k⁆, ψ x 0⟫ +
          innerSL ℝ (ψ x) (selfDualPart (deformationPotential he A x (b x))) := by
      rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm, inner_eq_add_selfDualPart,
        deformationPotential_apply_zero, sum_inner, real_inner_comm (ψ x)]
    have h6 : innerSL ℝ (covForm e A (fun x => ψ x 0) x) (b x) =
        ∑ k, ⟪b x k, frameDeriv e k ψ x 0 + ⁅A k x, ψ x 0⁆⟫ := by
      rw [innerSL_apply_apply, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm, covForm_apply, h3]
    rw [h4, h5, h6, add_sub_add_comm, add_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_add_right, inner_add_right, inner_add_left, inner_lie_left ((hA k).2.1 x),
      real_inner_smul_left, real_inner_smul_right]
    ring
  have := isLocallyFiniteMeasure_frameVolume he
  have hc : ∀ {L : M → FormSpace →L[ℝ] FormSpace}, Continuous L →
      Integrable (fun x => innerSL ℝ (ψ x) (L x (b x))) (frameVolume e) := fun {L} hL =>
    integrable_clm_apply hb (L := fun x => innerSL ℝ (ψ x) ∘L L x)
      (((innerSL ℝ).continuous.comp hψ.continuous).clm_comp hL)
      (HasCompactSupport.intro hψc fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, map_zero, ContinuousLinearMap.zero_comp])
  have hZ := continuous_deformationPotential he fun i => (hA i).1.continuous
  have i1 := hc hZ
  have i2 : Integrable (fun x => innerSL ℝ (ψ x) (selfDualPart (deformationPotential he A x (b x))))
      (frameVolume e) :=
    hc (L := fun x => selfDualPart ∘L deformationPotential he A x) (continuous_const.clm_comp hZ)
  have i3 : Integrable (fun x => innerSL ℝ (ψ x) (g x)) (frameVolume e) :=
    integrable_clm_apply hg ((innerSL ℝ).continuous.comp hψ.continuous)
      (hψc.comp_left (map_zero (innerSL ℝ)))
  have i4 : ∀ γ : Fin 4 → FormSpace →L[ℝ] FormSpace,
      Integrable (fun x => testFunctional he γ ψ x (b x)) (frameVolume e) := fun γ =>
    integrable_clm_apply hb (continuous_testFunctional γ hψ)
      (hasCompactSupport_testFunctional γ hψc)
  have h3 : ∫ x, innerSL ℝ (covForm e A (fun x => ψ x 0) x) (b x) ∂frameVolume e = 0 := by
    simpa only [innerSL_apply_apply, real_inner_comm] using h2
  simp only [key] at h3
  have h4 := integral_sub ((i4 deformationSymbol).sub i1)
    ((i4 fun k => selfDualPart ∘L deformationSymbol k).sub i2)
  have h5 := integral_sub (i4 deformationSymbol) i1
  have h6 := integral_sub (i4 fun k => selfDualPart ∘L deformationSymbol k) i2
  simp only [Pi.sub_apply] at h4
  rw [h4, h5, h6] at h3
  simp only [map_sub] at h1 ⊢
  rw [integral_sub i3 i2] at h1
  rw [integral_sub i3 i1]
  linarith

end FurtherProofs.PropertyP
