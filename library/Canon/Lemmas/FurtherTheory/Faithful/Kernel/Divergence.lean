/-
The divergence of a vector field on a closed Riemannian manifold.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Kernel.FieldDerivative
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointExists
import Canon.Lemmas.Manifold.DifferentialOperator.Algebra
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Canon.Lemmas.Manifold.DifferentialOperator.Trivial
import Canon.Lemmas.Manifold.LeviCivitaSmooth

/-!
# The divergence of a vector field

The derivative along a smooth vector field is a differential operator of order one, so it has a
formal adjoint on a closed Riemannian manifold.  The value of the adjoint at the constant function
one is minus the divergence.

## Main result

* `FurtherTheory.Faithful.exists_divergence`: integration by parts along a smooth field.
-/

open Bundle MeasureTheory Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The derivative along a smooth vector field, as an operator on the smooth functions. -/
def fieldOperator {W : Π x : M, TangentSpace (𝓡 n) x}
    (hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) :
    contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) →ₗ[𝕜]
      contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜) where
  toFun s := ⟨fun x => (mfderiv (𝓡 n) 𝓘(ℝ, 𝕜) (s.1 : M → 𝕜) x (W x) : 𝕜),
    mem_contMDiffSections_trivial_iff.2
      (contMDiff_mfderiv_apply (mem_contMDiffSections_trivial_iff.1 s.2) hW)⟩
  map_add' s t := Subtype.ext <| funext fun x => by
    have hs := (mem_contMDiffSections_trivial_iff.1 s.2).mdifferentiableAt (by simp) (x := x)
    have ht := (mem_contMDiffSections_trivial_iff.1 t.2).mdifferentiableAt (by simp) (x := x)
    have h := (hs.hasMFDerivAt.add ht.hasMFDerivAt).mfderiv
    exact congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] 𝕜 => L (W x)) h
  map_smul' c s := Subtype.ext <| funext fun x => by
    have hs := (mem_contMDiffSections_trivial_iff.1 s.2).mdifferentiableAt (by simp) (x := x)
    have h := ((ContinuousLinearMap.mul ℝ 𝕜 c).hasMFDerivAt.comp x hs.hasMFDerivAt).mfderiv
    exact congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] 𝕜 => L (W x)) h

variable {𝕜} in
/-- The derivative of a product along a smooth vector field. -/
theorem fieldOperator_smulFun {W : Π x : M, TangentSpace (𝓡 n) x}
    (hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M))
    (f : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℝ), ℝ⟯) (s : contMDiffSections (𝓡 n) 𝕜 𝕜 (Bundle.Trivial M 𝕜)) (x : M) :
    (fieldOperator 𝕜 hW (contMDiffSections.smulFun f s)).1 x =
      (f x : 𝕜) • (fieldOperator 𝕜 hW s).1 x + (mvfderiv (𝓡 n) f x (W x) : 𝕜) • s.1 x := by
  have hf := f.contMDiff.mdifferentiableAt (by simp) (x := x)
  have hs := (mem_contMDiffSections_trivial_iff.1 s.2).mdifferentiableAt (by simp) (x := x)
  have h := (((RCLike.ofRealCLM (K := 𝕜)).hasMFDerivAt.comp x hf.hasMFDerivAt).mul
    hs.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] 𝕜 => L (W x)) h).trans ?_
  show (f x : 𝕜) * _ + s.1 x * _ = (f x : 𝕜) * _ + _ * s.1 x
  rw [mul_comm (s.1 x)]
  rfl

/-- The derivative along a smooth vector field has order one. -/
theorem isDifferentialOperator_fieldOperator {W : Π x : M, TangentSpace (𝓡 n) x}
    (hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) :
    IsDifferentialOperator 1 (fieldOperator 𝕜 hW) :=
  isDifferentialOperator_one_of_leibniz (fun f x => mvfderiv (𝓡 n) f x (W x))
    (fieldOperator_smulFun hW)

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- **Integration by parts along a vector field** on a closed Riemannian manifold: the integral of
the derivative of a function is that of its product with a smooth function that depends on the
field alone. -/
theorem exists_divergence {W : Π x : M, TangentSpace (𝓡 n) x}
    (hW : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 n) M)) :
    ∃ δ : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ δ ∧ ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      ∫ x, (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (W x) : ℝ) ∂Riemannian.volumeMeasure g =
        ∫ x, δ x * f x ∂Riemannian.volumeMeasure g := by
  obtain ⟨D', -, hD⟩ := (isDifferentialOperator_fieldOperator ℝ hW).exists_isFormalAdjoint (g := g)
  let one : contMDiffSections (𝓡 n) ℝ ℝ (Bundle.Trivial M ℝ) :=
    ⟨fun _ => (1 : ℝ), mem_contMDiffSections_trivial_iff.2 contMDiff_const⟩
  refine ⟨(D' one).1, mem_contMDiffSections_trivial_iff.1 (D' one).2, fun f hf => ?_⟩
  have h := hD ⟨f, mem_contMDiffSections_trivial_iff.2 hf⟩ one
  refine Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (h.trans (integral_congr_ae
    (.of_forall fun x => ?_)))
  · show _ = (1 : ℝ) * _
    rw [one_mul]
    rfl
  · rfl

end FurtherTheory.Faithful

end
