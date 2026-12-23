/-
Parametrisations of a surface along a circle.
-/
import Canon.Lemmas.Manifold.ChartTranslation
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalWinding
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceChart

/-!
# Parametrisations of a surface along a circle

Near a point of a circle on the surface `h = 0` the surface is parametrised by the complex numbers
so that the real numbers parametrise the circle.

## Main results

* `FurtherProofs.KuperbergFramed.exists_surfaceParam`: the parametrisation, in a chart.
* `FurtherProofs.KuperbergFramed.exists_surfaceInverse`: its inverse.
-/

open Set Filter Function Kuperberg Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}

/-- **A parametrisation of the surface along a circle**, in a chart. -/
theorem exists_surfaceParam (o : Manifold.Orientation (𝓡 3) M) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    {c : Circle → M} (hc : IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ c) (hc0 : ∀ z, h (c z) = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (c 1) ≠ 0) :
    ∃ (X : EuclideanSpace ℝ (Fin 3) → M) (Ψ : ℂ → ℂ) (w : ℂ), IsSurfaceChart o h X ∧ X 0 = c 1 ∧
      w ≠ 0 ∧ ContDiffAt ℝ ∞ Ψ 0 ∧ Ψ 0 = 0 ∧ HasFDerivAt Ψ (w • (1 : ℂ →L[ℝ] ℂ)) 0 ∧
      ∀ᶠ x : ℝ in 𝓝 0, X (planePoint (Ψ x)) = c (Circle.exp x) := by
  obtain ⟨X, hX, hX0⟩ := exists_isSurfaceChart o hh (hc0 1) hreg
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ X := hX.2.2.1.isLocalDiffeomorph hX.1
  let f : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => invFun X (c (Circle.exp s))
  have hc1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ => c (Circle.exp s) :=
    hc.contMDiff.comp contMDiff_circleExp
  have he : c (Circle.exp 0) = X 0 := by rw [Circle.exp_zero, hX0]
  have hf : ContDiffAt ℝ ∞ f 0 := ContMDiffAt.contDiffAt ((contMDiffAt_invFun_of_isLocalDiffeomorph
    hloc hX.2.1 (he ▸ mem_range_self 0)).comp 0 hc1.contMDiffAt)
  have hfX : ∀ᶠ s in 𝓝 0, X (f s) = c (Circle.exp s) :=
    (hc1.continuous.continuousAt.eventually_mem
      (hloc.isOpen_range.mem_nhds (he ▸ mem_range_self 0))).mono fun s hs => invFun_eq hs
  have hf0 : f 0 = 0 := (congrArg (invFun X) he).trans (leftInverse_invFun hX.2.1 0)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3)))
  let ψ : ℝ → ℂ := fun s => L (f s)
  have hψ : ContDiffAt ℝ ∞ ψ 0 := L.contDiff.contDiffAt.comp 0 hf
  have hψX : ∀ᶠ s in 𝓝 0, X (planePoint (ψ s)) = c (Circle.exp s) := hfX.mono fun s hs => by
    have h2 : f s 2 = 0 := by rw [← sign_eq_zero_iff, ← hX.2.2.2, hs, hc0, sign_zero]
    rw [← hs]
    congr 1
    ext i
    fin_cases i <;> simp [planePoint_apply, ψ, L, h2]
  have hd : HasDerivAt ψ (deriv ψ 0) 0 := (hψ.differentiableAt (by simp)).hasDerivAt
  have hw : deriv ψ 0 ≠ 0 := fun h0 => by
    refine mfderiv_comp_circleExp_ne_zero (t := 0) (hc.contMDiff.mdifferentiableAt (by simp))
      (hc.isImmersion.injective_mfderiv (by simp) _) ?_
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => planePoint (ψ s)) 0
        (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      refine hasMFDerivAt_iff_hasFDerivAt.2
        ((planePoint.hasFDerivAt.comp_hasDerivAt 0 hd).hasFDerivAt.congr_fderiv ?_)
      ext
      simp [h0]
    have h2 := HasMFDerivAt.comp 0 (hX.1.mdifferentiableAt (by simp)).hasMFDerivAt h1
    exact (h2.congr_of_eventuallyEq (hψX.mono fun _ => Eq.symm)).mfderiv.trans
      (ContinuousLinearMap.comp_zero _)
  refine ⟨X, fun z => ψ z.re + z.im * (Complex.I * deriv ψ 0), deriv ψ 0, hX, hX0, hw, ?_, ?_, ?_,
    by simpa using hψX⟩
  · exact (ContDiffAt.comp (0 : ℂ) (g := ψ) hψ Complex.reCLM.contDiff.contDiffAt).add
      ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).mul contDiff_const).contDiffAt
  · simp [ψ, hf0]
  · have h1 : HasFDerivAt (fun z : ℂ => ψ z.re) _ 0 :=
      HasFDerivAt.comp (0 : ℂ) (g := ψ) hd.hasFDerivAt Complex.reCLM.hasFDerivAt
    have h2 := ((Complex.ofRealCLM.comp Complex.imCLM).hasFDerivAt (x := 0)).mul_const
      (Complex.I * deriv ψ 0)
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun z => ?_)
    simp
    linear_combination deriv ψ 0 * Complex.re_add_im z

/-- **The inverse of a parametrisation of the surface** near its centre. -/
theorem exists_surfaceInverse {X : EuclideanSpace ℝ (Fin 3) → M} {Ψ : ℂ → ℂ} {w : ℂ}
    (hX : IsSurfaceChart o h X) (hw : w ≠ 0) (hΨ : ContDiffAt ℝ ∞ Ψ 0) (hΨ0 : Ψ 0 = 0)
    (hΨ' : HasFDerivAt Ψ (w • (1 : ℂ →L[ℝ] ℂ)) 0) :
    ∃ ι : M → ℂ, (∀ᶠ p in 𝓝 (X 0), ContinuousAt ι p ∧ (h p = 0 → X (planePoint (Ψ (ι p))) = p)) ∧
      ∀ᶠ z in 𝓝 0, ι (X (planePoint (Ψ z))) = z := by
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ X := hX.2.2.1.isLocalDiffeomorph hX.1
  have hXi {p : M} (hp : p ∈ range X) : ContinuousAt (invFun X) p :=
    (contMDiffAt_invFun_of_isLocalDiffeomorph hloc hX.2.1 hp).continuousAt
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse (w • (1 : ℂ →L[ℝ] ℂ))
    (w⁻¹ • (1 : ℂ →L[ℝ] ℂ)) (fun z => by simp [hw]) (fun z => by simp [hw])
  let E := hΨ.toOpenPartialHomeomorph Ψ (f' := e) hΨ' (by simp)
  have hE0 : (0 : ℂ) ∈ E.source := hΨ.mem_toOpenPartialHomeomorph_source (f' := e) hΨ' (by simp)
  have hE0' : (0 : ℂ) ∈ E.target := hΨ0 ▸ E.map_source hE0
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap ∘L
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3)))
  have hL (v : EuclideanSpace ℝ (Fin 3)) (hv : v 2 = 0) : planePoint (L v) = v := by
    ext i
    fin_cases i <;> simp [planePoint_apply, L, hv]
  have hL' (z : ℂ) : L (planePoint z) = z := by
    apply Complex.ext <;> simp [planePoint_apply, L]
  have hi (v : EuclideanSpace ℝ (Fin 3)) : invFun X (X v) = v := leftInverse_invFun hX.2.1 v
  refine ⟨fun p => E.symm (L (invFun X p)), ?_, ?_⟩
  · have h1 : ∀ᶠ p in 𝓝 (X 0), p ∈ range X := hloc.isOpen_range.mem_nhds (mem_range_self 0)
    have h2 : ∀ᶠ p in 𝓝 (X 0), L (invFun X p) ∈ E.target :=
      (L.continuous.continuousAt.comp (hXi (mem_range_self 0))).eventually_mem
        (E.open_target.mem_nhds (by simpa [hi] using hE0'))
    filter_upwards [h1, h2] with p h1 h2
    refine ⟨ContinuousAt.comp (f := fun p => L (invFun X p)) (E.continuousAt_symm h2)
      (L.continuous.continuousAt.comp (hXi h1)), fun h3 => ?_⟩
    have h4 : invFun X p 2 = 0 := by
      rw [← sign_eq_zero_iff, ← hX.2.2.2, invFun_eq h1, h3, sign_zero]
    have h5 : Ψ (E.symm (L (invFun X p))) = L (invFun X p) := E.right_inv h2
    rw [h5, hL _ h4, invFun_eq h1]
  · filter_upwards [E.open_source.mem_nhds hE0] with z hz
    rw [hi, hL']
    exact E.left_inv hz

end FurtherProofs.KuperbergFramed
