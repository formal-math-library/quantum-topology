/-
Zero sets of complex functions with regular zeros are oriented on chains.
-/
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Regular levels are oriented

Let `G : E → ℂ` be smooth with regular zeros, `E` of dimension `n + 2`.  Two vectors `ξ₀`, `ξ₁`
depending continuously on the point, whose images under `dG` are independent, make the zero set
oriented by the form `v ↦ det (ξ₀, ξ₁, v)`.

## Main results

* `Manifold.IsSubmersiveLevelSet.exists_isOrientation`: the zero set is oriented on chains.
-/

open Module AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a continuous family of surjections to the plane, the vectors `∑ Re T(eᵢ) eᵢ` and
`∑ Im T(eᵢ) eᵢ` have independent images. -/
theorem eq_zero_of_apply_sum_re_add_sum_im {ι : Type*} [Fintype ι] (e : Basis ι ℝ E)
    {T : E →L[ℝ] ℂ} (hT : Function.Surjective T) {a b : ℝ}
    (h : T (a • ∑ i, (T (e i)).re • e i + b • ∑ i, (T (e i)).im • e i) = 0) :
    a = 0 ∧ b = 0 := by
  set f : ι → ℝ := fun i => a * (T (e i)).re + b * (T (e i)).im
  have hsum : T (a • ∑ i, (T (e i)).re • e i + b • ∑ i, (T (e i)).im • e i) =
      ∑ i, f i • T (e i) := by
    simp only [map_add, map_smul, map_sum, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib,
      f, add_smul]
  rw [hsum] at h
  have hr : ∑ i, f i * (T (e i)).re = 0 := by simpa using congrArg Complex.re h
  have hi : ∑ i, f i * (T (e i)).im = 0 := by simpa using congrArg Complex.im h
  have hsq : ∑ i, f i ^ 2 = 0 := by
    have : ∀ i, f i ^ 2 = a * (f i * (T (e i)).re) + b * (f i * (T (e i)).im) := fun i => by
      simp only [f]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hr, hi, mul_zero, add_zero]
  have hf : ∀ i, f i = 0 := fun i => pow_eq_zero_iff (n := 2) (by norm_num) |>.1 <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hsq i (Finset.mem_univ i)
  obtain ⟨φ, hφ⟩ : ∃ φ : E →ₗ[ℝ] ℝ,
      φ = a • (Complex.reLm ∘ₗ T.toLinearMap) + b • (Complex.imLm ∘ₗ T.toLinearMap) := ⟨_, rfl⟩
  have hφ0 : φ = 0 := e.ext fun i => by simpa [hφ, f] using hf i
  obtain ⟨u, hu⟩ := hT 1
  obtain ⟨v, hv⟩ := hT Complex.I
  exact ⟨by simpa [hφ, hu] using LinearMap.congr_fun hφ0 u,
    by simpa [hφ, hv] using LinearMap.congr_fun hφ0 v⟩

variable [FiniteDimensional ℝ E] {S : Set E} {G : E → ℂ} {n : ℕ}

/-- **The zero set of a complex function with regular zeros is oriented on chains.** -/
theorem IsSubmersiveLevelSet.exists_isOrientation (h : IsSubmersiveLevelSet S G)
    (hE : finrank ℝ E = n + 2) (hn : n ≠ 0) :
    ∃ O : singularChain S n → S → Prop, IsOrientation O := by
  classical
  have hE' : finrank ℝ E = n + finrank ℝ ℂ := by rw [Complex.finrank_real_complex, hE]
  let _ := h.chartedSpace hE'
  have hM : IsManifold (𝓡 n) ∞ S := h.isManifold hE'
  have hM1 : IsManifold (𝓡 n) 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ (Subtype.val : S → E) := h.contMDiff_val hE'
  let L : ∀ x : S, EuclideanSpace ℝ (Fin n) →L[ℝ] E := fun x =>
    mvfderiv (𝓡 n) (Subtype.val : S → E) x
  have hinj : ∀ x, Function.Injective (L x) := h.injective_mfderiv_val hE'
  have hker : ∀ (x : S) v, fderiv ℝ G x (L x v) = 0 := fun x v => by
    have hconst : (G ∘ (Subtype.val : S → E)) = fun _ => (0 : ℂ) :=
      funext fun y => (h.mem_iff _).1 y.2
    have h1 := mfderiv_comp x ((h.contDiff.differentiable (by simp) _).mdifferentiableAt)
      ((hsm x).mdifferentiableAt (by simp))
    rw [hconst, mfderiv_const, mfderiv_eq_fderiv] at h1
    exact (congrArg (fun T : TangentSpace (𝓡 n) x →L[ℝ] ℂ => T v) h1).symm
  let e : Basis (Fin (n + 2)) ℝ E := finBasisOfFinrankEq ℝ E hE
  let ξ₀ : E → E := fun p => ∑ i, (fderiv ℝ G p (e i)).re • e i
  let ξ₁ : E → E := fun p => ∑ i, (fderiv ℝ G p (e i)).im • e i
  have hdG : Continuous (fderiv ℝ G) := h.contDiff.continuous_fderiv (by simp)
  have hξ₀ : Continuous ξ₀ := continuous_finsetSum _ fun i _ =>
    (Complex.continuous_re.comp (hdG.clm_apply continuous_const)).smul continuous_const
  have hξ₁ : Continuous ξ₁ := continuous_finsetSum _ fun i _ =>
    (Complex.continuous_im.comp (hdG.clm_apply continuous_const)).smul continuous_const
  let σ : Fin n ≃ Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    finCongr finrank_euclideanSpace_fin.symm
  let Ω : ∀ x : S, TangentSpace (𝓡 n) x
      [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))]→ₗ[ℝ] ℝ := fun x =>
    (((e.det.curryLeft (ξ₀ x)).curryLeft (ξ₁ x)).compLinearMap (L x).toLinearMap).domDomCongr σ
  have hΩ : ∀ x, Ω x ≠ 0 := by
    intro x h0
    let b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := (EuclideanSpace.basisFun _ ℝ).toBasis
    let w : Fin (n + 2) → E := Fin.cons (ξ₀ x) (Fin.cons (ξ₁ x) fun j => L x (b j))
    have hw : LinearIndependent ℝ w := Fintype.linearIndependent_iff.2 fun c hc => by
      simp only [Fin.sum_univ_succ, w, Fin.cons_zero, Fin.cons_succ] at hc
      have hd := congrArg (fderiv ℝ G x) hc
      simp only [map_add, map_sum, map_smul, hker, smul_zero, Finset.sum_const_zero, add_zero,
        map_zero] at hd
      rw [← map_smul, ← map_smul, ← map_add] at hd
      obtain ⟨ha, hb⟩ := eq_zero_of_apply_sum_re_add_sum_im e (h.surjective_fderiv x x.2) hd
      simp only [ha, hb, zero_smul, zero_add, ← map_smul, ← map_sum] at hc
      have hz := Fintype.linearIndependent_iff.1 b.linearIndependent _
        (hinj x (hc.trans (map_zero _).symm))
      exact fun i => Fin.cases ha (Fin.cases hb hz) i
    let bw := basisOfLinearIndependentOfCardEqFinrank hw (by simp [hE])
    have hne : e.det w ≠ 0 := by
      have := AlternatingMap.apply_basis_ne_zero bw e.det e.det_ne_zero
      rwa [coe_basisOfLinearIndependentOfCardEqFinrank] at this
    have h1 : Ω x (fun i => b (σ.symm i)) = 0 := by rw [h0]; rfl
    have h2 : e.det (Fin.cons (ξ₀ x) (Fin.cons (ξ₁ x) fun j => L x (b (σ.symm (σ j))))) = 0 := h1
    simp only [Equiv.symm_apply_apply] at h2
    exact hne h2
  have hcont : ∀ (x₀ : S)
      (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)),
      ContinuousAt (fun x => Ω x fun i => tangentCoordChange (𝓡 n) x₀ x x (v i)) x₀ := by
    intro x₀ v
    have hL := continuousAt_mvfderiv_comp_tangentCoordChange ((hsm x₀).of_le (m := 1) (by simp))
    have hfam : ContinuousAt (fun x : S =>
        (Fin.cons (ξ₀ x) (Fin.cons (ξ₁ x)
          fun j => L x (tangentCoordChange (𝓡 n) x₀ x x (v (σ j)))) :
          Fin (n + 2) → E)) x₀ := by
      rw [continuousAt_pi]
      intro i
      refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_) i
      · exact (hξ₀.comp continuous_subtype_val).continuousAt
      · exact (hξ₁.comp continuous_subtype_val).continuousAt
      · simp only [Fin.cons_succ]
        exact hL.clm_apply continuousAt_const
    exact e.continuous_det.continuousAt.comp hfam
  let o : Manifold.Orientation (𝓡 n) S :=
    { toFun := fun x => rayOfNeZero ℝ (Ω x) (hΩ x)
      locally_const := eventually_map_tangentCoordChange_rayOfNeZero Ω hΩ hcont }
  exact ⟨_, isOrientation_isLocalCycleAt o finrank_euclideanSpace_fin hn fun x =>
    BoundarylessManifold.isInteriorPoint⟩

end Manifold

end
