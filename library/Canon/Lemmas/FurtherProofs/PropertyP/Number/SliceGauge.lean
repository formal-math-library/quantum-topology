/-
Elements of the cokernel on a product of surfaces in a gauge in which the connection vanishes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.HarmonicForm
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SliceField

/-!
# Slices in a gauge in which the connection vanishes at a point

On the product of a flat surface and a surface `R` let `w` be a self-dual form without component
along the Kähler form, in the kernel of the formal adjoint of the deformation operator of the
connection `A`.  In a gauge in which `A` vanishes at a point, the restriction of `w` to the slice
through the point is harmonic there.

## Main results

* `FurtherProofs.PropertyP.exists_frameDeriv_eq`: a function with given derivatives at a point.
* `FurtherProofs.PropertyP.IsNormalFree.isHarmonicAt_add_lie`: the slices.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- There are functions with given derivatives at a point which vanish there. -/
theorem exists_frameDeriv_eq (he : IsLocalFrameOn I E ∞ e univ) (x : M) (A : Fin 4 → M → ℍ[ℝ]) :
    ∃ f : M → ℍ[ℝ], MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x ∧ f x = 0 ∧
      ∀ k, frameDeriv e k f x = A k x := by
  let T : E →L[ℝ] ℍ[ℝ] := (Manifold.ofFrameMap he A x).toContinuousLinearMap
  have h1 : HasMFDerivAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => T (extChartAt I x y - extChartAt I x x)) x T := by
    have h2 := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)).hasMFDerivAt
    rw [mfderiv_extChartAt_self] at h2
    exact (T.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).hasMFDerivAt.comp x h2
  refine ⟨_, h1.mdifferentiableAt, by simp, fun k => ?_⟩
  rw [frameDeriv, h1.mfderiv]
  exact Manifold.ofFrame_apply_frame he A k x

variable {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {w : M → FormSpace} {x : M}
  {f : M → ℍ[ℝ]}

/-- The bracket is a bilinear map. -/
private theorem exists_clm_eq_bracketWith :
    ∃ B : ℍ[ℝ] →L[ℝ] FormSpace →L[ℝ] FormSpace, ∀ b, B b = mapForm (bracketWith b) :=
  ⟨isBoundedLinearMap_mapForm.toContinuousLinearMap.comp
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip), fun _ => rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mdifferentiableAt_add_lie (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) : MDifferentiableAt I 𝓘(ℝ, FormSpace)
      (fun y => w y + mapForm (bracketWith (f y)) (w y)) x := by
  obtain ⟨B, hB⟩ := exists_clm_eq_bracketWith
  simp only [← hB]
  exact hw.add ((B.differentiableAt.comp_mdifferentiableAt hf).clm_apply hw)

omit [FiniteDimensional ℝ E] in
/-- The operator in a gauge in which the connection vanishes. -/
theorem deformationAdjointAt_add_lie (hA : ∀ k, (A k x).re = 0)
    (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w x) (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x)
    (hf0 : f x = 0) (hfA : ∀ k, frameDeriv e k f x = A k x) :
    deformationAdjointAt he 0 (fun y => w y + mapForm (bracketWith (f y)) (w y)) x =
      deformationAdjointAt he A w x := by
  obtain ⟨B, hB⟩ := exists_clm_eq_bracketWith
  have h1 : ∀ k, frameDeriv e k (fun y => w y + mapForm (bracketWith (f y)) (w y)) x =
      frameDeriv e k w x + mapForm (bracketWith (A k x)) (w x) := fun k => by
    have h2 := frameDeriv_fun_bilin e k B hf hw
    rw [hf0, map_zero, zero_apply, add_zero, hfA] at h2
    simp only [← hB]
    rw [← h2]
    exact frameDeriv_fun_add e k hw ((B.differentiableAt.comp_mdifferentiableAt hf).clm_apply hw)
  have h2 : mapForm (bracketWith (f x)) = 0 := by rw [← hB, hf0, map_zero]
  rw [deformationAdjointAt_eq_sub he hA]
  simp only [deformationAdjointAt, h1, h2, zero_apply, add_zero, map_add, neg_add,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

end Gauge

/-- The bracket preserves the forms without component along the Kähler form. -/
theorem IsNormalFree.add_lie {P R : Type*} {n : Fin 3 → R → ℝ} {w : P × R → FormSpace}
    (h : IsNormalFree n w) (f : P × R → ℍ[ℝ]) :
    IsNormalFree n fun y => w y + mapForm (bracketWith (f y)) (w y) where
  apply_zero x := by simp [h.apply_zero]
  sum_smul x := by
    have h1 := congrArg (bracketWith (f x)) (h.sum_smul x)
    rw [map_sum, map_zero] at h1
    simp only [map_smul] at h1
    simp only [PiLp.add_apply, smul_add, Finset.sum_add_distrib, h.sum_smul, zero_add]
    exact h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] [BoundarylessManifold I P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H' R] [IsManifold J ∞ R] [BoundarylessManifold J R]
  {p : Fin 2 → (z : P) → TangentSpace I z} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace J r}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}
  (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) (hφ' : ∀ z, Function.Injective (mfderiv I 𝓘(ℝ, V) φ z))
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ψ : R → V'}
  (hψ : ContMDiff J 𝓘(ℝ, V') ∞ ψ) (hψ' : ∀ r, Function.Injective (mfderiv J 𝓘(ℝ, V') ψ r))
  (hp : IsLocalFrameOn I E ∞ p univ) (hn : IsStableFrame J n u)
  (hpf : ∀ k z, structureFunction hp 0 1 k z = 0) {w : P × R → FormSpace} (h : IsNormalFree n w)
  {A : Fin 4 → P × R → ℍ[ℝ]} {f : P × R → ℍ[ℝ]}

include h hφ hφ' hψ hψ' hpf in
/-- **The slices** of elements of the cokernel are harmonic at a point in a gauge in which the
connection vanishes there. -/
theorem IsNormalFree.isHarmonicAt_add_lie {z : P} {r : R} (hA : ∀ k, (A k (z, r)).re = 0)
    (hw : MDifferentiableAt (I.prod J) 𝓘(ℝ, FormSpace) w (z, r))
    (h0 : deformationAdjointAt (isLocalFrameOn_stableFrame hp hn) A w (z, r) = 0)
    (hf : MDifferentiableAt (I.prod J) 𝓘(ℝ, ℍ[ℝ]) f (z, r)) (hf0 : f (z, r) = 0)
    (hfA : ∀ k, frameDeriv (stableFrame p n u) k f (z, r) = A k (z, r)) :
    IsHarmonicAt u (sliceStructure hp hn (z, r))
      (fun i r => w (z, r) i.succ + ⁅f (z, r), w (z, r) i.succ⁆) r := by
  have hw' := mdifferentiableAt_add_lie hw hf
  have h1 := h.add_lie f
  refine isHarmonicAt_of_deformationAdjointAt hφ hφ' hψ hψ' hp hn hpf
    (W := fun r => w (z, r) + mapForm (bracketWith (f (z, r))) (w (z, r))) ?_
    (fun r => h1.apply_zero (z, r)) (norm_le_zero_iff.1 ?_)
  · exact hw'.comp r ((mdifferentiableAt_const (c := z)).prodMk mdifferentiableAt_id)
  · have h2 := h1.norm_deformationAdjointAt_slice_le hφ hφ' hψ hψ' hp hn hpf (A := 0)
      (fun _ => rfl) hw' ((deformationAdjointAt_add_lie hA hw hf hf0 hfA).trans h0)
    simpa using h2

end FurtherProofs.PropertyP
