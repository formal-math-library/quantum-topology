/-
The area of a curve beyond a slice, by Stokes' theorem.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionWedge
import Canon.Lemmas.Manifold.Integral.TangentialStokes
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.LocallyConstant
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Confinement.SurfaceForms
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The area of a curve beyond a slice

On a surface let a two-form `α` bound the energy of a map `f` to a normed space, and let it have a
primitive `κ · df`, where `κ` is a Lipschitz function of `f`.  Then the area beyond a slice of a
function `ρ` is at most the area near this slice, times the diameter of the components of the slice:
by Stokes' theorem, since `κ` can be centred at a point of the component.

## Main definition

* `FurtherProofs.OoguriVafa.HasPrimitiveBeyond`: the conditions for monotonicity.

## Main results

* `FurtherProofs.OoguriVafa.integral_smul_le`: the weighted area of a map.
* `FurtherProofs.OoguriVafa.HasPrimitiveBeyond.exists_forall_integral_le`: the bound for the area
  beyond a slice.
-/

open Filter Manifold Module Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A bilinear form as a one-form on a normed space, and its exterior derivative. -/
theorem exists_linearForm {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : W →L[ℝ] W →L[ℝ] ℝ) :
    ∃ θ : (x : W) → TangentSpace 𝓘(ℝ, W) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm 𝓘(ℝ, W) θ ∧
      (∀ x v : W, θ x ![v] = B x v) ∧
      ∀ x v w : W, Manifold.extDeriv 𝓘(ℝ, W) θ x ![v, w] = B v w - B w v := by
  let T : W →L[ℝ] W [⋀^Fin 1]→L[ℝ] ℝ :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)) :
      (W →L[ℝ] ℝ) →L[ℝ] _).comp B
  refine ⟨T, (isSmoothForm_self_iff T).2 T.contDiff, fun x v => rfl, fun x v w => ?_⟩
  have h : _root_.extDeriv T x ![v, w] = B v w - B w v := by
    rw [_root_.extDeriv, T.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    rw [← sub_eq_add_neg]
    rfl
  rw [extDeriv_self]
  exact h

/-- The one-form `κ · df` and its exterior derivative. -/
theorem exists_oneForm {f : S → V} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f) {κ : S → V →L[ℝ] ℝ}
    (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ) :
    ∃ a : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡∂ 2) a ∧
      (∀ p j, a p ![EuclideanSpace.single j (1 : ℝ)] = κ p (partialDeriv f j p)) ∧
      ∀ p, density (Manifold.extDeriv (𝓡∂ 2) a) p =
        partialDeriv κ 1 p (partialDeriv f 0 p) - partialDeriv κ 0 p (partialDeriv f 1 p) := by
  obtain ⟨θ, hθ, hθv, hdθ⟩ := exists_linearForm
    (((ContinuousLinearMap.compL ℝ (V × (V →L[ℝ] ℝ)) V ℝ).flip
      (ContinuousLinearMap.fst ℝ V (V →L[ℝ] ℝ))).comp (ContinuousLinearMap.snd ℝ V (V →L[ℝ] ℝ)))
  have hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V × (V →L[ℝ] ℝ)) ∞ fun p => (f p, κ p) := hf.prodMk_space hκ
  have hFd : ∀ p j, partialDeriv (fun p => (f p, κ p)) j p =
      (partialDeriv f j p, partialDeriv κ j p) := fun p j => by
    have h1 := (hf p).mdifferentiableAt (by simp)
    have h2 := (hκ p).mdifferentiableAt (by simp)
    have h0 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, V × (V →L[ℝ] ℝ)) (fun p => (f p, κ p)) p
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f p).prod (mfderiv (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) κ p)) :=
      ⟨h1.continuousAt.prodMk h2.continuousAt, h1.hasMFDerivAt.2.prodMk h2.hasMFDerivAt.2⟩
    exact DFunLike.congr_fun h0.mfderiv _
  refine ⟨pullback (𝓡∂ 2) 𝓘(ℝ, V × (V →L[ℝ] ℝ)) (fun p => (f p, κ p)) θ, hθ.pullback hF,
    fun p j => ?_, fun p => ?_⟩
  · refine Eq.trans (congrArg (θ (f p, κ p)) (funext fun i => ?_))
      ((hθv (f p, κ p) (partialDeriv (fun p => (f p, κ p)) j p)).trans ?_)
    · fin_cases i
      rfl
    · rw [hFd]
      rfl
  · rw [extDeriv_pullback hθ hF]
    refine Eq.trans (congrArg (Manifold.extDeriv _ θ (f p, κ p)) (funext fun i => ?_))
      ((hdθ (f p, κ p) (partialDeriv (fun p => (f p, κ p)) 1 p)
        (partialDeriv (fun p => (f p, κ p)) 0 p)).trans ?_)
    · fin_cases i <;> rfl
    · rw [hFd, hFd]
      rfl

/-- The exterior derivative of the product of a function and a one-form. -/
theorem density_extDeriv_smul {g : S → ℝ} (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g)
    {a : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 1]→L[ℝ] ℝ} (ha : IsSmoothForm (𝓡∂ 2) a) (p : S) :
    density (Manifold.extDeriv (𝓡∂ 2) fun p => g p • a p) p =
      partialDeriv g 1 p * a p ![EuclideanSpace.single 0 (1 : ℝ)] -
        partialDeriv g 0 p * a p ![EuclideanSpace.single 1 (1 : ℝ)] +
          g p * density (Manifold.extDeriv (𝓡∂ 2) a) p := by
  have h1 : ∀ j, differential (𝓡∂ 2) g p ![EuclideanSpace.single j (1 : ℝ)] =
      partialDeriv g j p := fun j => differential_apply (hg.mdifferentiableAt (by simp)) _
  have h2 : density (wedgeOne (𝓡∂ 2) (ContinuousLinearMap.mul ℝ ℝ) (differential (𝓡∂ 2) g) a) p =
      partialDeriv g 1 p * a p ![EuclideanSpace.single 0 (1 : ℝ)] -
        partialDeriv g 0 p * a p ![EuclideanSpace.single 1 (1 : ℝ)] := by
    rw [← h1, ← h1]
    exact wedgeOne_apply_one _ _ _ p _ _
  rw [extDeriv_fun_smul hg ha, ← h2]
  rfl

variable [CompactSpace S]

/-- **The weighted area of a map.**  Where the weight `g` does not vanish, the form `α` has the
primitive `κ · df`.  Where `g` varies, `α` bounds the energy of `f`, and `κ` is close to a locally
constant function.  Then the area weighted with `g` is at most the area where `g` varies, times the
distance. -/
theorem integral_smul_le {α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ}
    (hα : ContinuousInCharts (𝓡∂ 2) α) {f : S → V} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f)
    {κ : S → V →L[ℝ] ℝ} (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ) {c : S → V × (V →L[ℝ] ℝ)}
    (hc : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V × (V →L[ℝ] ℝ)) ∞ c) {g ψ : S → ℝ}
    (hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g) (hψ : Continuous ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hgψ : ∀ p j, |partialDeriv g j p| ≤ ψ p * ‖partialDeriv f j p‖)
    (hgα : ∀ p, g p ≠ 0 → density α p =
      partialDeriv κ 1 p (partialDeriv f 0 p) - partialDeriv κ 0 p (partialDeriv f 1 p))
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, g p * κ p (partialDeriv f 1 p) = 0 ∧
      ψ p * (c p).2 (f p - (c p).1) = 0) {C d : ℝ}
    (h : ∀ p, ψ p ≠ 0 →
      ‖partialDeriv f 0 p‖ ^ 2 + ‖partialDeriv f 1 p‖ ^ 2 ≤ C * density α p ∧
        mfderiv (𝓡∂ 2) 𝓘(ℝ, V × (V →L[ℝ] ℝ)) c p = 0 ∧ ‖κ p - (c p).2‖ ≤ d) :
    integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) (fun p => g p • α p) ≤
      C * d * integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) (fun p => ψ p • α p) := by
  obtain ⟨a, ha, hav, hda⟩ := exists_oneForm hf hκ
  let G : S → ℝ := fun p => (c p).2 (f p - (c p).1)
  have hc1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ fun p => (c p).1 := contDiff_fst.contMDiff.comp hc
  have hc2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ fun p => (c p).2 := contDiff_snd.contMDiff.comp hc
  have hG : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ G := hc2.clm_apply (hf.sub hc1)
  have hdg := isSmoothForm_differential hg
  have hgj : ∀ p j, differential (𝓡∂ 2) g p ![EuclideanSpace.single j (1 : ℝ)] =
      partialDeriv g j p := fun p j => differential_apply (hg.mdifferentiableAt (by simp)) _
  have hgp : ∀ p, ψ p = 0 → ∀ j, partialDeriv g j p = 0 := fun p hp j => by
    have h1 := hgψ p j
    rw [hp, zero_mul] at h1
    exact abs_nonpos_iff.1 h1
  -- a one-form that vanishes on the boundary
  let ζ : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 1]→L[ℝ] ℝ :=
    (fun p => g p • a p) + fun p => G p • differential (𝓡∂ 2) g p
  have hζ : IsSmoothForm (𝓡∂ 2) ζ := (ha.fun_smul hg).add (hdg.fun_smul hG)
  have : IsManifold (𝓡∂ 2) ∞ S := inferInstance
  have hζ0 : integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
      (Manifold.extDeriv (𝓡∂ 2) ζ) = 0 :=
    integral_extDeriv_eq_zero_of_tangential (k := 1) _ hζ fun p hp v hv => by
      have h1 : v = ![v 0 1 • EuclideanSpace.single 1 (1 : ℝ)] := funext fun i => by
        obtain rfl := Subsingleton.elim i 0
        ext j
        fin_cases j
        exacts [by simp [hv 0], by simp]
      have h2 : ζ p v = v 0 1 * ζ p ![EuclideanSpace.single 1 (1 : ℝ)] :=
        (congrArg (ζ p) h1).trans ((ζ p).vecCons_smul ![] (v 0 1) (EuclideanSpace.single 1 (1 : ℝ)))
      have h3 : ζ p ![EuclideanSpace.single 1 (1 : ℝ)] =
          g p * κ p (partialDeriv f 1 p) + G p * partialDeriv g 1 p := by
        rw [← hav, ← hgj]
        rfl
      have h4 : G p * partialDeriv g 1 p = 0 := by
        rcases eq_or_ne (ψ p) 0 with h0 | h0
        · rw [hgp p h0, mul_zero]
        · exact mul_eq_zero_of_left ((mul_eq_zero.1 (hb p hp).2).resolve_left h0) _
      rw [h2, h3, h4, (hb p hp).1, add_zero, mul_zero]
  have hζp : ∀ p, density (Manifold.extDeriv (𝓡∂ 2) ζ) p =
      partialDeriv g 1 p * (κ p (partialDeriv f 0 p) - partialDeriv G 0 p) -
        partialDeriv g 0 p * (κ p (partialDeriv f 1 p) - partialDeriv G 1 p) +
          g p * (partialDeriv κ 1 p (partialDeriv f 0 p) -
            partialDeriv κ 0 p (partialDeriv f 1 p)) := fun p => by
    have h1 : density (Manifold.extDeriv (𝓡∂ 2) ζ) p =
        density (Manifold.extDeriv (𝓡∂ 2) fun p => g p • a p) p +
          density (Manifold.extDeriv (𝓡∂ 2) fun p => G p • differential (𝓡∂ 2) g p) p := by
      rw [extDeriv_add (ha.fun_smul hg) (hdg.fun_smul hG)]
      rfl
    have h2 : density (Manifold.extDeriv (𝓡∂ 2) (differential (𝓡∂ 2) g)) p = 0 := by
      rw [differential, extDeriv_extDeriv (isSmoothForm_functionForm hg)]
      rfl
    rw [h1, density_extDeriv_smul hg ha, density_extDeriv_smul hG hdg, h2, hda, hav, hav, hgj, hgj]
    ring
  have hαψ : ContinuousInCharts (𝓡∂ 2) fun p => (C * d) • (ψ p • α p) := fun c v =>
    (hψ.continuousOn.smul (hα c v)).const_smul (C * d)
  have h1 := integral_add_of_continuousInCharts (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
    hζ.extDeriv.continuousInCharts hαψ finrank_euclideanSpace_fin.symm
  rw [hζ0, zero_add, integral_const_smul] at h1
  refine (integral_le_integral (fun c v => hg.continuous.continuousOn.smul (hα c v))
    (fun c v => (hζ.extDeriv.continuousInCharts _ c v).add (hαψ c v)) fun p => ?_).trans_eq h1
  change g p * density α p ≤ density (Manifold.extDeriv (𝓡∂ 2) ζ) p +
    C * d * (ψ p * density α p)
  have h2 : g p * density α p = g p * (partialDeriv κ 1 p (partialDeriv f 0 p) -
      partialDeriv κ 0 p (partialDeriv f 1 p)) := by
    rcases eq_or_ne (g p) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · rw [hgα p h0]
  rw [h2, hζp]
  rcases eq_or_ne (ψ p) 0 with h0 | h0
  · rw [hgp p h0, hgp p h0, h0]
    simp
  obtain ⟨he, hc0, hκc⟩ := h p h0
  have hGj : ∀ j, partialDeriv G j p = (c p).2 (partialDeriv f j p) := fun j => by
    have h1 := (hc.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
    have h2 := (hf.mdifferentiableAt (by simp) (x := p)).hasMFDerivAt
    have h3 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, (V × (V →L[ℝ] ℝ)) × V) (fun p => (c p, f p)) p
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, V × (V →L[ℝ] ℝ)) c p).prod (mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f p)) :=
      ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
    have h4 : HasFDerivAt (fun x : (V × (V →L[ℝ] ℝ)) × V => x.1.2 (x.2 - x.1.1)) _ (c p, f p) :=
      (hasFDerivAt_fst.snd).clm_apply (hasFDerivAt_snd.sub hasFDerivAt_fst.fst)
    have h5 : partialDeriv G j p = _ := DFunLike.congr_fun (h4.hasMFDerivAt.comp p h3).mfderiv _
    rw [h5, hc0]
    change (c p).2 (partialDeriv f j p - 0) + (0 : V →L[ℝ] ℝ) (f p - (c p).1) = _
    rw [sub_zero, zero_apply, add_zero]
  rw [hGj, hGj]
  have h3 : ∀ i j,
      |partialDeriv g i p * (κ p (partialDeriv f j p) - (c p).2 (partialDeriv f j p))| ≤
        ψ p * d * (‖partialDeriv f i p‖ * ‖partialDeriv f j p‖) := fun i j => by
    rw [abs_mul]
    calc _ ≤ ψ p * ‖partialDeriv f i p‖ * (d * ‖partialDeriv f j p‖) :=
          mul_le_mul (hgψ p i) (((κ p - (c p).2).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hκc (norm_nonneg _))) (abs_nonneg _)
            (mul_nonneg (hψ0 p) (norm_nonneg _))
      _ = _ := by ring
  have h4 := (abs_le.1 (h3 1 0)).1
  have h5 := (abs_le.1 (h3 0 1)).2
  have h6 : 0 ≤ ψ p * d := mul_nonneg (hψ0 p) ((norm_nonneg _).trans hκc)
  have h7 := mul_le_mul_of_nonneg_left he h6
  nlinarith [mul_nonneg h6 (sq_nonneg (‖partialDeriv f 0 p‖ - ‖partialDeriv f 1 p‖))]

omit [BorderedRiemannSurface S] [CompactSpace S] in
/-- The derivatives of a function of a function. -/
theorem partialDeriv_comp {χ : ℝ → ℝ} {ρ : S → ℝ} {p : S} (hχ : DifferentiableAt ℝ χ (ρ p))
    (hρ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ρ p) (j : Fin 2) :
    partialDeriv (fun p => χ (ρ p)) j p = deriv χ (ρ p) * partialDeriv ρ j p := by
  have h1 : partialDeriv (fun p => χ (ρ p)) j p = fderiv ℝ χ (ρ p) (partialDeriv ρ j p) :=
    DFunLike.congr_fun (hχ.hasFDerivAt.hasMFDerivAt.comp p hρ.hasMFDerivAt).mfderiv _
  rw [h1, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- **The conditions for monotonicity.**  Where `r₀ < ρ`, the two-form `α` of a surface bounds the
energy of the map `f`.  Between `r₀` and `r₁` the function `ρ` varies at most as `f` does, and `κ`
is a Lipschitz function of `f` that vanishes on the boundary.  Where `r₀ < ρ`, the form `α` has the
primitive `κ · df`, and `κ` vanishes on the boundary; or `α` has this primitive everywhere, the
boundary is farther away, where `r₁ ≤ ρ`, and the integral of `α` is zero. -/
structure HasPrimitiveBeyond (α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ) (f : S → V)
    (κ : S → V →L[ℝ] ℝ) (ρ : S → ℝ) (C r₀ r₁ : ℝ) : Prop where
  sq_norm_le : ∀ p, r₀ < ρ p →
    ‖partialDeriv f 0 p‖ ^ 2 + ‖partialDeriv f 1 p‖ ^ 2 ≤ C * density α p
  abs_le : ∀ p, ρ p ∈ Ioo r₀ r₁ → ∀ j, |partialDeriv ρ j p| ≤ ‖partialDeriv f j p‖
  norm_sub_le : ∀ p q, ρ p ∈ Ioo r₀ r₁ → ρ q ∈ Ioo r₀ r₁ → ‖κ p - κ q‖ ≤ C * ‖f p - f q‖
  eq_zero : ∀ p ∈ (𝓡∂ 2).boundary S, ρ p ∈ Ioo r₀ r₁ → κ p = 0
  density_eq : (∀ p, r₀ < ρ p → density α p = partialDeriv κ 1 p (partialDeriv f 0 p) -
      partialDeriv κ 0 p (partialDeriv f 1 p) ∧ (p ∈ (𝓡∂ 2).boundary S → κ p = 0)) ∨
    (∀ p, density α p = partialDeriv κ 1 p (partialDeriv f 0 p) -
      partialDeriv κ 0 p (partialDeriv f 1 p)) ∧ (∀ p ∈ (𝓡∂ 2).boundary S, r₁ ≤ ρ p) ∧
      integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) α = 0

variable {α : (p : S) → TangentSpace (𝓡∂ 2) p [⋀^Fin 2]→L[ℝ] ℝ} {f : S → V} {κ : S → V →L[ℝ] ℝ}
  {ρ : S → ℝ} {r₀ r₁ C : ℝ}

/-- **The area beyond a slice** is at most the area near this slice times the diameter of the
components of the slice, divided by the width. -/
theorem HasPrimitiveBeyond.exists_forall_integral_le (h : HasPrimitiveBeyond α f κ ρ C r₀ r₁)
    (hα : ContinuousInCharts (𝓡∂ 2) α) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f)
    (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V →L[ℝ] ℝ) ∞ κ) (hρ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ρ) (hC : 1 ≤ C)
    {r d d' : ℝ} (hr : r ∈ Ioo r₀ r₁) (hd : ∀ p, ρ p = r →
      ∀ q ∈ connectedComponentIn {q | ρ q = r} p, ‖f q - f p‖ ≤ d) (hd' : d < d') :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ χ ψ : ℝ → ℝ, ContDiff ℝ ∞ χ → Continuous ψ →
      (∀ t ≤ r - δ, χ t = 0) → (∀ t ≥ r + δ, χ t = 1) → (∀ t, |deriv χ t| ≤ 1 / δ * ψ t) →
      (∀ t ∉ Ioo (r - δ) (r + δ), ψ t = 0) →
      integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) (fun p => χ (ρ p) • α p) ≤
        C ^ 2 * d' / δ *
          integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) (fun p => ψ (ρ p) • α p) := by
  have hC0 : 0 < C := one_pos.trans_le hC
  obtain ⟨c, hc, U, hU, hΓU, hcU⟩ := exists_isLocallyConstant_near (I := 𝓡∂ 2)
    (f := fun p => (f p, κ p)) (hf.continuous.prodMk hκ.continuous)
    (isClosed_eq hρ.continuous continuous_const) (d := C * d) (δ := C * (d' - d))
    (mul_pos hC0 (sub_pos.2 hd')) (fun p hp q hq => by
      have h1 : ρ q = r := connectedComponentIn_subset {q | ρ q = r} p hq
      have h2 := hd p hp q hq
      refine (max_le ?_ (h.norm_sub_le q p (h1 ▸ hr) ((show ρ p = r from hp) ▸ hr))).trans
        (mul_le_mul_of_nonneg_left h2 hC0.le)
      exact le_mul_of_one_le_left (norm_nonneg (f q - f p)) hC)
    ((𝓡∂ 2).isClosed_boundary (M := S) (n := ∞) (by simp))
    (F := {v | v.2 = 0}) fun p hp => h.eq_zero p hp.1 ((show ρ p = r from hp.2) ▸ hr)
  obtain ⟨δ₁, hδ₁, hδU⟩ : ∃ δ₁ > 0, ∀ p ∈ Uᶜ, δ₁ ≤ |ρ p - r| :=
    hU.isClosed_compl.isCompact.exists_forall_le'
      (hρ.continuous.sub continuous_const).abs.continuousOn
      fun p hp => abs_pos.2 (sub_ne_zero.2 fun h => hp (hΓU h))
  refine ⟨min δ₁ (min (r - r₀) (r₁ - r)), lt_min hδ₁ (lt_min (sub_pos.2 hr.1) (sub_pos.2 hr.2)),
    fun δ hδ χ ψ hχ hψ hχ0 hχ1 hχψ hψ0 => ?_⟩
  obtain ⟨hδ1, hδ2, hδ3⟩ : δ < δ₁ ∧ δ < r - r₀ ∧ δ < r₁ - r := by simpa using hδ.2
  have hψ₀ : ∀ t, 0 ≤ 1 / δ * ψ t := fun t => (abs_nonneg _).trans (hχψ t)
  have hψρ : ∀ p, 1 / δ * ψ (ρ p) ≠ 0 → ρ p ∈ Ioo r₀ r₁ ∧ p ∈ U := fun p hp => by
    have h1 : ρ p ∈ Ioo (r - δ) (r + δ) := by
      by_contra h
      exact hp (by rw [hψ0 _ h, mul_zero])
    refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ?_⟩
    by_contra h
    exact (hδU p h).not_gt ((abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩).trans hδ1)
  -- the weight, up to a constant which does not change the area
  obtain ⟨k, hk, hkb, hkα⟩ : ∃ k : ℝ, (∀ p, χ (ρ p) - k ≠ 0 → density α p =
        partialDeriv κ 1 p (partialDeriv f 0 p) - partialDeriv κ 0 p (partialDeriv f 1 p)) ∧
      (∀ p ∈ (𝓡∂ 2).boundary S, (χ (ρ p) - k) * κ p (partialDeriv f 1 p) = 0) ∧
      k * integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) α = 0 := by
    rcases h.density_eq with hb | ⟨hα', hb, h0⟩
    · have h1 : ∀ p, χ (ρ p) - 0 ≠ 0 → r₀ < ρ p := fun p hp => by
        by_contra h
        exact hp (by rw [hχ0 _ (by linarith [not_lt.1 h]), sub_zero])
      refine ⟨0, fun p hp => (hb p (h1 p hp)).1, fun p hp => ?_, zero_mul _⟩
      rcases eq_or_ne (χ (ρ p) - 0) 0 with h2 | h2
      · rw [h2, zero_mul]
      · rw [(hb p (h1 p h2)).2 hp, zero_apply, mul_zero]
    · exact ⟨1, fun p _ => hα' p, fun p hp => by
        rw [hχ1 _ (by linarith [hb p hp]), sub_self, zero_mul], (one_mul _).trans h0⟩
  have hg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun p => χ (ρ p) - k :=
    (hχ.sub contDiff_const).contMDiff.comp hρ
  have h1 := integral_smul_le hα hf hκ hc hg (ψ := fun p => 1 / δ * ψ (ρ p))
    (continuous_const.mul (hψ.comp hρ.continuous)) (fun p => hψ₀ _) (fun p j => ?_) hk
    (fun p hp => ⟨hkb p hp, ?_⟩) (C := C) (d := C * d') fun p hp => ?_
  · have h2 := integral_add_of_continuousInCharts (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
      (α := fun p => (χ (ρ p) - k) • α p) (β := fun p => k • α p)
      (fun c v => hg.continuous.continuousOn.smul (hα c v)) (fun c v => (hα c v).const_smul k)
      finrank_euclideanSpace_fin.symm
    have h3 : (fun p => (χ (ρ p) - k) • α p + k • α p) = fun p => χ (ρ p) • α p :=
      funext fun p => by rw [← add_smul, sub_add_cancel]
    have h5 : integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S)
        (fun p => (1 / δ * ψ (ρ p)) • α p) = 1 / δ *
          integral (𝓡∂ 2) (BorderedRiemannSurface.orientation S) fun p => ψ (ρ p) • α p := by
      rw [← integral_const_smul]
      exact congrArg _ (funext fun p => mul_smul _ _ _)
    rw [h3, integral_const_smul, hkα, add_zero] at h2
    rw [h2]
    refine h1.trans_eq ?_
    rw [h5]
    ring
  · have h2 : partialDeriv (fun p => χ (ρ p) - k) j p = deriv χ (ρ p) * partialDeriv ρ j p := by
      rw [← deriv_sub_const (x := ρ p) k]
      exact partialDeriv_comp (χ := fun t => χ t - k)
        ((hχ.sub contDiff_const).differentiable (by simp) _) (hρ.mdifferentiableAt (by simp)) j
    rw [h2, abs_mul]
    rcases eq_or_ne (1 / δ * ψ (ρ p)) 0 with h3 | h3
    · have h4 := hχψ (ρ p)
      rw [h3] at h4 ⊢
      rw [abs_nonpos_iff.1 h4, abs_zero, zero_mul, zero_mul]
    · exact mul_le_mul (hχψ _) (h.abs_le p (hψρ p h3).1 j) (abs_nonneg _) (hψ₀ _)
  · rcases eq_or_ne (1 / δ * ψ (ρ p)) 0 with h3 | h3
    · rw [h3, zero_mul]
    · rw [show (c p).2 = 0 from (hcU p (hψρ p h3).2).2.2 hp, zero_apply, mul_zero]
  · obtain ⟨h2, h3⟩ := hψρ p hp
    obtain ⟨h4, h5, -⟩ := hcU p h3
    exact ⟨h.sq_norm_le p h2.1, h4, ((le_max_right _ _).trans h5).trans_eq (by ring)⟩

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
