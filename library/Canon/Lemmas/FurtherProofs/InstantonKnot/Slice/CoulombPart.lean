/-
The equation for forms in Coulomb gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Regularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.WeakCurvature

/-!
# Forms in Coulomb gauge

A square integrable form `b` with `d_A^* b = 0`, in the weak sense, which solves an equation for the
self-dual part of `d_A b` is a weak solution for the deformation operator, so of class `L²_1`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsCoclosed.isWeakSolution`: the deformation
  equation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace formBracket selfDualPart)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Imaginary

variable {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {f : M → ℍ[ℝ]}

/-- The imaginary part of a section, as a test section. -/
private theorem isTest_im (hf : F.IsSmooth f) (hc : HasCompactSupport f) :
    F.IsTest fun x => (f x).im where
  isSmooth := F.isParallel_im.isSmooth hf
  hasCompactSupport := hc.comp_left (g := Quaternion.im) rfl
  re_eq_zero _ := rfl

/-- An imaginary form and the covariant derivative of the imaginary part of a section. -/
private theorem inner_covForm_im {x : M} (hf : F.IsDiffAt f x) {b : PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hb : ∀ i, (b i).re = 0) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ⟪b, F.covForm A (fun y => (f y).im) x⟫ = ⟪b, F.covForm A f x⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : F.deriv i (fun y => (f y).im) x = (F.deriv i f x).im := F.isParallel_im.deriv hf i
  rw [covForm_apply, covForm_apply, h1]
  simp only [Quaternion.inner_def, Ring.lie_def]
  simp [hb i]
  ring

end Imaginary

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A b g : M → FormSpace}

/-- **Coclosed forms** solve the deformation equation if they solve its self-dual part. -/
theorem IsCoclosed.isWeakSolution (hbc : F.IsCoclosed A b) (hA : F.IsConnection A)
    (hb : MemLp b 2 T.volume) (hb0 : ∀ x i, (b x i).re = 0)
    (hg : ∀ K : Set M, IsCompact K → MemLp g 2 (T.volume.restrict K))
    (h : F.values.IsWeakSolution (fun k => selfDualPart ∘L valueSymbol ℍ[ℝ] k) b fun x =>
      g x - selfDualPart (formBracket (A x) (b x))) :
    F.values.IsWeakSolution (valueSymbol ℍ[ℝ]) b fun x => g x - formBracket (A x) (b x) :=
  fun ψ hψ hc => by
  have h1 := h ψ hψ hc
  have hψ0 : F.IsSmooth fun x => ψ x 0 := F.isParallel_values_proj.isSmooth hψ
  have hψ0c : HasCompactSupport fun x => ψ x 0 := hc.comp_left (g := fun a : FormSpace => a 0) rfl
  have h2 := hbc _ (isTest_im hψ0 hψ0c)
  simp only [inner_covForm_im (hψ0.isDiffAt _) (hb0 _) A] at h2
  have hd : ∀ k x, F.deriv k (fun y => ψ y 0) x = F.values.deriv k ψ x 0 := fun k x =>
    F.isParallel_values_proj.deriv (hψ.isDiffAt x) k
  have key : ∀ x, ⟪b x, F.covForm A (fun y => ψ y 0) x⟫ =
      (∑ k, ⟪valueSymbol ℍ[ℝ] k (b x), F.values.deriv k ψ x⟫ - ⟪formBracket (A x) (b x), ψ x⟫) -
        (∑ k, ⟪(selfDualPart ∘L valueSymbol ℍ[ℝ] k) (b x), F.values.deriv k ψ x⟫ -
          ⟪selfDualPart (formBracket (A x) (b x)), ψ x⟫) := fun x => by
    have h3 : ⟪formBracket (A x) (b x), ψ x⟫ = -∑ k, ⟪b x k, ⁅A x k, ψ x 0⁆⟫ +
        ⟪selfDualPart (formBracket (A x) (b x)), ψ x⟫ := by
      rw [PropertyP.inner_eq_add_selfDualPart, PropertyP.formBracket_apply_zero, sum_inner,
        ← Finset.sum_neg_distrib]
      exact congrArg (· + _) (Finset.sum_congr rfl fun k _ =>
        PropertyP.inner_lie_left (hA.2 x k) _ _)
    have h4 : ∀ k, ⟪valueSymbol ℍ[ℝ] k (b x), F.values.deriv k ψ x⟫ =
        ⟪b x k, F.deriv k (fun y => ψ y 0) x⟫ +
          ⟪(selfDualPart ∘L valueSymbol ℍ[ℝ] k) (b x), F.values.deriv k ψ x⟫ := fun k => by
      rw [PropertyP.inner_eq_add_selfDualPart, hd, valueSymbol_quaternion]
      rfl
    rw [h3, Finset.sum_congr rfl fun k _ => h4 k, Finset.sum_add_distrib, PiLp.inner_apply]
    simp only [covForm_apply, inner_add_right, Finset.sum_add_distrib]
    ring
  have i1 : ∀ {v : M → FormSpace}, (∀ K : Set M, IsCompact K → MemLp v 2 (T.volume.restrict K)) →
      Integrable (fun x => ⟪v x, ψ x⟫) T.volume := fun hv =>
    (integrableOn_iff_integrable_of_support_subset fun x hx => subset_tsupport ψ fun h =>
      hx (by rw [h, inner_zero_right])).1
      (integrable_inner_of_memLp (hv _ hc) ((hψ.memLp 2 hc).restrict _))
  have i2 : ∀ γ : Fin 4 → FormSpace →L[ℝ] FormSpace,
      Integrable (fun x => ∑ k, ⟪γ k (b x), F.values.deriv k ψ x⟫) T.volume := fun γ =>
    integrable_finsetSum _ fun k _ => integrable_inner_of_memLp ((γ k).comp_memLp' hb)
      (hψ.memLp_deriv 2 hc k)
  have i3 := i1 hg
  have i4 : ∀ K : Set M, IsCompact K → MemLp (fun x => formBracket (A x) (b x)) 2
      (T.volume.restrict K) := fun K hK => (convergesInMean_top_bilin formBracket
    (hA.1.memLp_restrict ∞ hK) (.const (hb.restrict K))).2.1
  have i5 := i1 i4
  have i6 : Integrable (fun x => ⟪selfDualPart (formBracket (A x) (b x)), ψ x⟫) T.volume :=
    i1 fun K hK => selfDualPart.comp_memLp' (i4 K hK)
  have h3 := integral_sub ((i2 (valueSymbol ℍ[ℝ])).sub i5)
    ((i2 fun k => selfDualPart ∘L valueSymbol ℍ[ℝ] k).sub i6)
  simp only [key] at h2
  have h4 := integral_sub (i2 (valueSymbol ℍ[ℝ])) i5
  have h5 := integral_sub (i2 fun k => selfDualPart ∘L valueSymbol ℍ[ℝ] k) i6
  simp only [Pi.sub_apply] at h3
  rw [h3, h4, h5] at h2
  simp only [inner_sub_left] at h1 ⊢
  rw [integral_sub i3 i6] at h1
  rw [integral_sub i3 i5]
  linarith

end FurtherProofs.InstantonKnot.QuaternionBundle
