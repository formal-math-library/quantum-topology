/-
Parametrisations of an almost complex manifold by holomorphic coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.ChartChange
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Kahler
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Parametrisations by holomorphic coordinates

Two parametrisations of a manifold by complex coordinates that are holomorphic for the same almost
complex structure differ by a holomorphic map, and the matrix of the metric of an invariant two-form
changes by its Jacobian matrix.

## Main definitions and results

* `FurtherTheory.Faithful.IsHolomorphicParam`
* `FurtherTheory.Faithful.IsHolomorphicParam.exists_transition`
* `FurtherTheory.Faithful.kahlerMatrix_comp`
-/

open Filter
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- A real differentiable map whose derivative commutes with `√-1` is complex differentiable. -/
theorem differentiableAt_of_fderiv_smul_I {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : F → G} {z : F} (hf : DifferentiableAt ℝ f z)
    (h : ∀ v, fderiv ℝ f z (Complex.I • v) = Complex.I • fderiv ℝ f z v) :
    DifferentiableAt ℂ f z := by
  refine (differentiableAt_iff_restrictScalars ℝ hf).2
    ⟨⟨⟨⟨fderiv ℝ f z, map_add _⟩, fun a v => ?_⟩, (fderiv ℝ f z).cont⟩, rfl⟩
  change fderiv ℝ f z (a • v) = a • fderiv ℝ f z v
  rw [fderiv_complex_smul, h, smul_smul, ← add_smul, Complex.re_add_im]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m : ℕ}

/-- Near `z` the map `τ` is a parametrisation of the manifold by coordinates that are holomorphic
for the almost complex structure `J`. -/
structure IsHolomorphicParam (J : M → E → E) (τ : (Fin m → ℂ) → M) (z : Fin m → ℂ) : Prop where
  contMDiffAt : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, Fin m → ℂ) I ∞ τ w
  bijective : Function.Bijective (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z)
  map_smul_I : ∀ᶠ w in 𝓝 z, ∀ v : Fin m → ℂ, mfderiv 𝓘(ℝ, Fin m → ℂ) I τ w (Complex.I • v) =
    J (τ w) (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ w v)

variable {I} {J : M → E → E} {τ τ' : (Fin m → ℂ) → M} {z z' : Fin m → ℂ}

/-- **Changes of holomorphic parametrisations are holomorphic.** -/
theorem IsHolomorphicParam.exists_transition [CompleteSpace E] [IsManifold I ∞ M]
    (h : IsHolomorphicParam I J τ z) (h' : IsHolomorphicParam I J τ' z') (hz : τ z = τ' z') :
    ∃ (φ : (Fin m → ℂ) → Fin m → ℂ), φ z = z' ∧ ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ φ w ∧
      τ w = τ' (φ w) := by
  have hd := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint h'.contMDiffAt h'.bijective
  set ψ := hd.localInverse
  have hφz : ψ (τ z) = z' := by
    rw [hz]
    exact hd.localInverse_left_inv hd.localInverse_mem_target
  have hc : ContinuousAt τ z := h.contMDiffAt.self_of_nhds.continuousAt
  have hs : ∀ᶠ w in 𝓝 z, τ w ∈ ψ.source :=
    hc.eventually (ψ.open_source.mem_nhds (hz ▸ hd.localInverse_mem_source))
  have hψ : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (ψ ∘ τ) w := by
    filter_upwards [hs, h.contMDiffAt] with w hw hτ
    exact (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hw)).comp w hτ
  have hφ : Tendsto (ψ ∘ τ) (𝓝 z) (𝓝 z') := hφz ▸ hψ.self_of_nhds.continuousAt
  refine ⟨ψ ∘ τ, hφz, ?_⟩
  have h1 : ContMDiffAt 𝓘(ℝ, Fin m → ℂ) I 1 τ' z' := h'.contMDiffAt.self_of_nhds.of_le (by simp)
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h2 := Manifold.eventually_bijective_mfderiv h1 h'.bijective
  filter_upwards [hs.eventually_nhds, hψ, h.map_smul_I, hφ.eventually h'.contMDiffAt,
    hφ.eventually h'.map_smul_I, hφ.eventually h2] with w hw hψw hJ hτ' hJ' hb
  have hev : τ =ᶠ[𝓝 w] τ' ∘ (ψ ∘ τ) := hw.mono fun u hu => (hd.localInverse_right_inv hu).symm
  have hdφ : DifferentiableAt ℝ (ψ ∘ τ) w := hψw.contDiffAt.differentiableAt (by simp)
  refine ⟨differentiableAt_of_fderiv_smul_I hdφ fun v => hb.1 ?_, hev.self_of_nhds⟩
  have hder : ∀ v, mfderiv 𝓘(ℝ, Fin m → ℂ) I τ w v =
      mfderiv 𝓘(ℝ, Fin m → ℂ) I τ' ((ψ ∘ τ) w) (fderiv ℝ (ψ ∘ τ) w v) := fun v => by
    rw [hev.mfderiv_eq, mfderiv_comp w (hτ'.mdifferentiableAt (by simp))
      hdφ.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl
  exact (hder _).symm.trans ((hJ v).trans ((congrArg₂ J hev.self_of_nhds (hder v)).trans
    (hJ' (fderiv ℝ (ψ ∘ τ) w v)).symm))

/-- A real bilinear form that is invariant under multiplication by `√-1` is the imaginary part of a
sesquilinear form. -/
theorem bilin_smul_I_sub_eq_sum {B : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ}
    (hB : ∀ u v, B (Complex.I • u) (Complex.I • v) = B u v) (u v : Fin m → ℂ) :
    (B u (Complex.I • v) - Complex.I * B u v : ℂ) = ∑ d, (∑ b, u b *
      (B (Pi.single b 1) (Complex.I • Pi.single d 1) -
        Complex.I * B (Pi.single b 1) (Pi.single d 1))) * conj (v d) := by
  have h1 (u v : Fin m → ℂ) : (B u (Complex.I • v) - Complex.I * B u v : ℂ) =
      -2 * Complex.I * dBar v (fun y => (B u y : ℂ)) 0 := by
    have h : fderiv ℝ (fun y => (B u y : ℂ)) 0 = Complex.ofRealCLM ∘L B u :=
      (Complex.ofRealCLM ∘L B u).fderiv
    rw [dBar, wirtinger, h]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    linear_combination (B u (Complex.I • v) : ℂ) * Complex.I_mul_I
  have h2 (u v : Fin m → ℂ) : (B u (Complex.I • v) - Complex.I * B u v : ℂ) =
      -2 * Complex.I * dHol u (fun y => (B y v : ℂ)) 0 := by
    have h : fderiv ℝ (fun y => (B y v : ℂ)) 0 = Complex.ofRealCLM ∘L B.flip v :=
      (Complex.ofRealCLM ∘L B.flip v).fderiv
    have h3 : B u (Complex.I • v) = -B (Complex.I • u) v := by
      rw [← hB u, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
    rw [dHol, wirtinger, h, h3]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      ContinuousLinearMap.flip_apply]
    push_cast
    linear_combination (-(B (Complex.I • u) v) : ℂ) * Complex.I_mul_I
  rw [h1, dBar_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [smul_eq_mul, mul_left_comm, ← h1, h2, dHol_eq_sum, Finset.mul_sum, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h2, smul_eq_mul]
  ring

/-- **The matrix of the metric in other holomorphic coordinates.** -/
theorem kahlerMatrix_comp {σ : M → E → E → ℝ} {B : E →L[ℝ] E →L[ℝ] ℝ}
    {φ : (Fin m → ℂ) → Fin m → ℂ} (hσ : ∀ u v, σ (τ' (φ z)) u v = B u v)
    (hJ : ∀ u v, B (J (τ' (φ z)) u) (J (τ' (φ z)) v) = B u v)
    (hτ' : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) I τ' (φ z))
    (hτJ : ∀ v : Fin m → ℂ, mfderiv 𝓘(ℝ, Fin m → ℂ) I τ' (φ z) (Complex.I • v) =
      J (τ' (φ z)) (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ' (φ z) v))
    (hφ : DifferentiableAt ℂ φ z) (h : τ =ᶠ[𝓝 z] τ' ∘ φ) :
    kahlerMatrix I σ τ z = (jacobian φ z).transpose * kahlerMatrix I σ τ' (φ z) *
      (jacobian φ z).map conj := by
  let D : (Fin m → ℂ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin m → ℂ) I τ' (φ z)
  have hD (v : Fin m → ℂ) : mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z v = D (fderiv ℂ φ z v) := by
    rw [h.mfderiv_eq, mfderiv_comp z hτ' (hφ.restrictScalars ℝ).mdifferentiableAt,
      mfderiv_eq_fderiv, hφ.fderiv_restrictScalars ℝ]
    rfl
  let B' : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ) →L[ℝ] ℝ := B.bilinearComp D D
  have hB (u v : Fin m → ℂ) : B' (Complex.I • u) (Complex.I • v) = B' u v :=
    (congrArg₂ (fun a b => B a b) (hτJ u) (hτJ v)).trans (hJ _ _)
  ext a c
  have key := bilin_smul_I_sub_eq_sum hB (fderiv ℂ φ z (Pi.single a 1))
    (fderiv ℂ φ z (Pi.single c 1))
  rw [← map_smul] at key
  have e1 (u v : Fin m → ℂ) : σ (τ z) (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z u)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ z v) = B' (fderiv ℂ φ z u) (fderiv ℂ φ z v) :=
    (congrArg₂ (σ (τ z)) (hD u) (hD v)).trans ((congrArg (fun x => σ x _ _) h.self_of_nhds).trans
      (hσ _ _))
  have e2 (u v : Fin m → ℂ) : σ (τ' (φ z)) (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ' (φ z) u)
      (mfderiv 𝓘(ℝ, Fin m → ℂ) I τ' (φ z) v) = B' u v := hσ _ _
  simp only [kahlerMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.map_apply, e1, e2]
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [jacobian, Matrix.of_apply]
  ring

end FurtherTheory.Faithful
