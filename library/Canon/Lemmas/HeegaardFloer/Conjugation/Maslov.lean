/-
The Maslov index of a conjugate Whitney disk.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Curves
import Canon.Lemmas.HeegaardFloer.Conjugation.Disk
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Maslov index under conjugation

Let `h` exchange two families of curves antiholomorphically.  A Whitney disk `u` and the disk
`z ↦ Sym h (u (-z̄))` have the same Maslov index: a trivialisation along the first gives one
along the second by conjugation, the two boundary arcs change places and direction, and the
angle along each changes sign, while the corner angles stay.

## Main results

* `HeegaardFloer.Conjugation.hasMaslovIndex_conjDisk`: the index of the conjugate disk.
-/

open Set Topology SymmetricProductSpace Metric
open scoped Manifold ContDiff ComplexConjugate

namespace HeegaardFloer
namespace Conjugation

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'}

/-- The differentials of the map of symmetric products are conjugate linear. -/
theorem symDeriv_smul (hh : IsAntiBiholomorphic h) (s : SymmetricProductSpace S d) (c : ℂ)
    (v : Fin d → ℂ) : symDeriv h s (c • v) = conj c • symDeriv h s v := by
  have hv : c • v = c.re • v + c.im • (Complex.I • v) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  rw [hv, map_add, map_smul, map_smul, symDeriv_smul_I hh]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Complex.real_smul]
  rw [show (conj c : ℂ) = (c.re : ℂ) - c.im * Complex.I from
    Complex.ext (by simp) (by simp)]
  ring

/-- The complex linear map `v ↦ conj (A (symDeriv h.symm x v))`. -/
noncomputable def conjTriv (hh : IsAntiBiholomorphic h) (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (x : SymmetricProductSpace S' d) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) where
  toFun v := conjPi d (A (symDeriv h.symm x v))
  map_add' v w := by simp only [map_add]
  map_smul' c v := by
    rw [symDeriv_smul hh.symm, map_smul]
    funext i
    simp
  cont := by fun_prop

/-- The values of the conjugate of a map of a trivialisation. -/
theorem conjTriv_apply (hh : IsAntiBiholomorphic h) (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    (x : SymmetricProductSpace S' d) (v : Fin d → ℂ) :
    conjTriv hh A x v = conjPi d (A (symDeriv h.symm x v)) := rfl

/-- In charts the conjugate of a map of a trivialisation is the map composed with the
derivative of the inverse of the map of symmetric products, and conjugated. -/
theorem conjTriv_comp_chart (hh : IsAntiBiholomorphic h) (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))
    {c : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)}
    {c' : OpenPartialHomeomorph (SymmetricProductSpace S' d) (Fin d → ℂ)}
    (hc : c ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S d))
    (hc' : c' ∈ atlas (Fin d → ℂ) (SymmetricProductSpace S' d)) {p : SymmetricProductSpace S d}
    (hp : p ∈ c.source) (hp' : symHomeomorph h d p ∈ c'.source) :
    ((conjTriv hh A (symHomeomorph h d p)).comp
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c'.symm (c' (symHomeomorph h d p)) :
        (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))).restrictScalars ℝ =
      (conjPi d : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
        (((A.comp (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c.symm (c p) :
            (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))).restrictScalars ℝ).comp
          (fderiv ℝ (fun e => c (symHomeomorph h.symm d (c'.symm e)))
            (c' (symHomeomorph h d p)))) := by
  set e := c' (symHomeomorph h d p) with he
  set T : (Fin d → ℂ) → Fin d → ℂ := fun e => c (symHomeomorph h.symm d (c'.symm e))
  have hl : c'.symm e = symHomeomorph h d p := c'.left_inv hp'
  have hback : symHomeomorph h.symm d (c'.symm e) = p := by
    rw [hl]
    exact (symHomeomorph h d).symm_apply_apply p
  have hd1 := hasMFDerivAt_real (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, Fin d → ℂ)) hc'
    (c'.map_source hp'))
  have hd3 := ((contMDiff_symHomeomorph hh.symm (d := d) (c'.symm e)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hTd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) T e := by
    refine MDifferentiableAt.comp e (g := c) (f := symHomeomorph h.symm d ∘ c'.symm) ?_
      (hd3.mdifferentiableAt.comp _ hd1.mdifferentiableAt)
    rw [Function.comp_apply, hback]
    exact (hasMFDerivAt_real (mdifferentiableAt_atlas (I := 𝓘(ℂ, Fin d → ℂ)) hc
      hp)).mdifferentiableAt
  have hd2' : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c.symm (T e)
      ((mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c.symm (c p) :
        (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).restrictScalars ℝ) := by
    rw [show T e = c p from congrArg c hback]
    exact hasMFDerivAt_real (mdifferentiableAt_atlas_symm (I := 𝓘(ℂ, Fin d → ℂ)) hc
      (c.map_source hp))
  have hL := hd3.comp e hd1
  have hR := hd2'.comp e
    (mdifferentiableAt_iff_differentiableAt.1 hTd).hasFDerivAt.hasMFDerivAt
  have hEq : symHomeomorph h.symm d ∘ c'.symm =ᶠ[𝓝 e] c.symm ∘ T := by
    have hcc : ContinuousAt (fun y => symHomeomorph h.symm d (c'.symm y)) e :=
      (symHomeomorph h.symm d).continuous.continuousAt.comp
        (c'.continuousAt_symm (c'.map_source hp'))
    have hmem : (fun y => symHomeomorph h.symm d (c'.symm y)) ⁻¹' c.source ∈ 𝓝 e :=
      hcc.preimage_mem_nhds (c.open_source.mem_nhds (by rw [hback]; exact hp))
    filter_upwards [hmem] with y hy
    exact (c.left_inv hy).symm
  have hchain := hasMFDerivAt_unique (hL.congr_of_eventuallyEq hEq.symm) hR
  ext1 v
  have h5 := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v) hchain
  have key : ∀ (y : SymmetricProductSpace S' d) (_ : y = c'.symm e) (w : Fin d → ℂ),
      symDeriv h.symm y w = symDeriv h.symm (c'.symm e) w := by
    rintro y rfl w
    rfl
  refine congrArg (fun w => conjPi d (A w)) ?_
  refine (key _ hl.symm _).trans ?_
  exact h5

/-- A trivialisation along a disk gives one along the conjugate disk. -/
theorem isTrivialization_conjDisk (hh : IsAntiBiholomorphic h)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hΨ : IsTrivialization u Ψ) :
    IsTrivialization (conjDisk (symMap h d) u) fun z =>
      conjTriv hh (Ψ (-conj z)) (symHomeomorph h d (diskExtension u (-conj z))) := by
  intro z₀ hz₀
  have hz₀' : -conj z₀ ∈ closedBall (0 : ℂ) 1 := by simpa using hz₀
  obtain ⟨⟨A₀, hA₀⟩, hcont⟩ := hΨ _ hz₀'
  set x₀ := diskExtension u (-conj z₀) with hx₀
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective
        (conjTriv hh (Ψ (-conj z₀)) (symHomeomorph h d x₀) : (Fin d → ℂ) → Fin d → ℂ) := by
      intro v w hvw
      have h1 := congrArg A₀ ((conjPi d).injective hvw)
      have h2 : ∀ y, A₀ (Ψ (-conj z₀) y) = y := fun y =>
        congrArg (fun L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) => L y) hA₀
      rw [h2, h2] at h1
      have h3 := congrArg (symDeriv h (symHomeomorph h.symm d (symHomeomorph h d x₀))) h1
      have h4 : ∀ y, symDeriv h (symHomeomorph h.symm d (symHomeomorph h d x₀))
          (symDeriv h.symm (symHomeomorph h d x₀) y) = y :=
        symDeriv_symm_symDeriv hh.symm (symHomeomorph h d x₀)
      rwa [h4, h4] at h3
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
      (conjTriv hh (Ψ (-conj z₀)) (symHomeomorph h d x₀) :
        (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
    exact ⟨LinearMap.toContinuousLinearMap g,
      ContinuousLinearMap.ext fun v => congrArg (fun L => L v) hg⟩
  · have hext : diskExtension (conjDisk (symMap h d) u) =
        fun z => symHomeomorph h d (diskExtension u (-conj z)) :=
      funext fun z => diskExtension_conjDisk _ u z
    rw [hext]
    set c := chartAt (Fin d → ℂ) x₀
    set c' := chartAt (Fin d → ℂ) (symHomeomorph h d x₀)
    have hp₀ := mem_chart_source (Fin d → ℂ) x₀
    have hp₀' := mem_chart_source (Fin d → ℂ) (symHomeomorph h d x₀)
    have hρ : ContinuousWithinAt (fun z : ℂ => -conj z) (closedBall 0 1) z₀ := by fun_prop
    have hρmaps : MapsTo (fun z : ℂ => -conj z) (closedBall 0 1) (closedBall 0 1) :=
      fun z hz => by simpa using hz
    have hu : ContinuousWithinAt (fun z => diskExtension u (-conj z)) (closedBall 0 1) z₀ :=
      (MaslovTransport.continuousOn_diskExtension u _ hz₀').comp (f := fun z : ℂ => -conj z) hρ
        hρmaps
    have hu' : ContinuousWithinAt (fun z => symHomeomorph h d (diskExtension u (-conj z)))
        (closedBall 0 1) z₀ :=
      (symHomeomorph h d).continuous.continuousAt.comp_continuousWithinAt hu
    set T : (Fin d → ℂ) → Fin d → ℂ := fun e => c (symHomeomorph h.symm d (c'.symm e))
    have hT : ContDiffAt ℝ 1 T (c' (symHomeomorph h d x₀)) := by
      have hpt : symHomeomorph h.symm d (c'.symm (c' (symHomeomorph h d x₀))) = x₀ := by
        rw [c'.left_inv hp₀']
        exact (symHomeomorph h d).symm_apply_apply x₀
      have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c'.symm
          (c' (symHomeomorph h d x₀)) :=
        contMDiffOn_chart_symm.contMDiffAt (c'.open_target.mem_nhds (c'.map_source hp₀'))
      have h2 := ((contMDiff_symHomeomorph hh.symm (d := d)) _).comp _ h1
      have h3 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ c
          ((symHomeomorph h.symm d ∘ c'.symm) (c' (symHomeomorph h d x₀))) := by
        rw [Function.comp_apply, hpt]
        exact contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hp₀)
      exact (contMDiffAt_iff_contDiffAt.1 (h3.comp _ h2)).of_le
        (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
    set e : ℂ → Fin d → ℂ := fun z => c' (symHomeomorph h d (diskExtension u (-conj z)))
    have he : ContinuousWithinAt e (closedBall 0 1) z₀ :=
      (c'.continuousAt hp₀').comp_continuousWithinAt
        (f := fun z => symHomeomorph h d (diskExtension u (-conj z))) hu'
    set K : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := fun z => (Ψ (-conj z)).comp
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c.symm (c (diskExtension u (-conj z))))
    have hK : ContinuousWithinAt K (closedBall 0 1) z₀ :=
      hcont.comp (f := fun z : ℂ => -conj z) hρ hρmaps
    have hB : ContinuousWithinAt (fun z => (conjPi d : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
        (((K z).restrictScalars ℝ).comp (fderiv ℝ T (e z)))) (closedBall 0 1) z₀ := by
      have h1 : ContinuousWithinAt (fun z => (K z).restrictScalars ℝ) (closedBall 0 1) z₀ :=
        (ContinuousLinearMap.restrictScalarsIsometry ℂ (Fin d → ℂ) (Fin d → ℂ) ℝ
          ℝ).continuous.continuousAt.comp_continuousWithinAt hK
      have h2 : ContinuousWithinAt (fun z => fderiv ℝ T (e z)) (closedBall 0 1) z₀ :=
        (hT.continuousAt_fderiv one_ne_zero).comp_continuousWithinAt (f := e) he
      exact continuousWithinAt_const.clm_comp (h1.clm_comp h2)
    rw [ContinuousWithinAt, (ContinuousLinearMap.restrictScalarsIsometry ℂ (Fin d → ℂ)
      (Fin d → ℂ) ℝ ℝ).isometry.isEmbedding.isInducing.tendsto_nhds_iff]
    have hA : ∀ z, diskExtension u (-conj z) ∈ c.source →
        symHomeomorph h d (diskExtension u (-conj z)) ∈ c'.source →
        ((conjTriv hh (Ψ (-conj z)) (symHomeomorph h d (diskExtension u (-conj z)))).comp
          (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c'.symm (e z) :
            (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))).restrictScalars ℝ =
          (conjPi d : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp
            (((K z).restrictScalars ℝ).comp (fderiv ℝ T (e z))) := fun z hz1 hz2 =>
      conjTriv_comp_chart hh (Ψ (-conj z)) (chart_mem_atlas (Fin d → ℂ) x₀)
        (chart_mem_atlas (Fin d → ℂ) (symHomeomorph h d x₀)) hz1 hz2
    have hev : ∀ᶠ z in 𝓝[closedBall 0 1] z₀,
        diskExtension u (-conj z) ∈ c.source ∧
          symHomeomorph h d (diskExtension u (-conj z)) ∈ c'.source :=
      Filter.Eventually.and (hu.preimage_mem_nhdsWithin (c.open_source.mem_nhds hp₀))
        (hu'.preimage_mem_nhdsWithin (c'.open_source.mem_nhds hp₀'))
    refine Filter.Tendsto.congr' (hev.mono fun z hz => (hA z hz.1 hz.2).symm) ?_
    show Filter.Tendsto _ _ (𝓝 (((conjTriv hh (Ψ (-conj z₀)) (symHomeomorph h d x₀)).comp
      (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c'.symm (c' (symHomeomorph h d x₀)) :
        (Fin d → ℂ) →L[ℂ] (Fin d → ℂ))).restrictScalars ℝ))
    rw [hA z₀ hp₀ hp₀']
    exact hB

/-- The point of the boundary opposite to `exp (i t)` under the reflection. -/
theorem neg_conj_exp (t : ℝ) :
    -conj (Complex.exp (t * Complex.I)) = Complex.exp ((Real.pi - t : ℝ) * Complex.I) := by
  rw [← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I,
    map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.exp_neg]
  ring

/-- The function measuring the rotation along an arc gives, negated and read backwards, that
along the reflected arc of the conjugate disk. -/
theorem isBoundaryAngle_conjDisk (hh : IsAntiBiholomorphic h) {b : Fin d → Set S}
    {a' : Fin d → Set S'} {σ : Equiv.Perm (Fin d)} (hσ : ∀ k, a' k = h '' b (σ k))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} {t₀ t₁ : ℝ} {ϑ : ℝ → ℝ}
    (hϑ : IsBoundaryAngle SymmetricProductSpace.mk b u Ψ t₀ t₁ ϑ) :
    IsBoundaryAngle SymmetricProductSpace.mk a' (conjDisk (symMap h d) u)
      (fun z => conjTriv hh (Ψ (-conj z)) (symHomeomorph h d (diskExtension u (-conj z))))
      (Real.pi - t₁) (Real.pi - t₀) fun t => -ϑ (Real.pi - t) := by
  obtain ⟨hcont, P, τ, D, hD⟩ := hϑ
  have hmaps : MapsTo (fun t : ℝ => Real.pi - t) (Icc (Real.pi - t₁) (Real.pi - t₀))
      (Icc t₀ t₁) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨(hcont.comp (continuousOn_const.sub continuousOn_id) hmaps).neg,
    fun t => h ∘ P (Real.pi - t) ∘ σ,
    fun t k => surfaceDeriv h (P (Real.pi - t) (σ k)) (τ (Real.pi - t) (σ k)),
    fun t => ((Equiv.Perm.sign σ : ℤ) : ℂ) * conj (D (Real.pi - t)), fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD _ (hmaps ht)
  set p := P (Real.pi - t) with hp
  have hz : -conj (Complex.exp (t * Complex.I)) =
      Complex.exp ((Real.pi - t : ℝ) * Complex.I) := neg_conj_exp t
  have hsq : (((Equiv.Perm.sign σ : ℤ) : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  have hne : (((Equiv.Perm.sign σ : ℤ) : ℂ)) ≠ 0 := fun h0 => by simp [h0] at hsq
  refine ⟨?_, fun k => ⟨?_, ?_⟩, ?_, mul_ne_zero hne (by simpa using h4), ?_⟩
  · rw [diskExtension_conjDisk, hz, ← h1]
    exact (mk_comp_perm (h ∘ p) σ).trans (symHomeomorph_mk h p).symm
  · rw [hσ]
    exact ⟨_, (h2 (σ k)).1, rfl⟩
  · rw [hσ]
    exact isTangentVector_image hh.apply (h2 (σ k)).2
  · have hcol : ∀ k, conjTriv hh (Ψ (-conj (Complex.exp (t * Complex.I))))
        (symHomeomorph h d (diskExtension u (-conj (Complex.exp (t * Complex.I)))))
        (mkDeriv (h ∘ p ∘ σ) (Pi.single k (surfaceDeriv h (p (σ k)) (τ (Real.pi - t) (σ k))))) =
        conjPi d (Ψ (Complex.exp ((Real.pi - t : ℝ) * Complex.I))
          (mkDeriv p (Pi.single (σ k) (τ (Real.pi - t) (σ k))))) := fun k => by
      have e1 : Pi.single k (surfaceDeriv h (p (σ k)) (τ (Real.pi - t) (σ k))) =
          fun j => surfaceDeriv h (p (σ j))
            ((Pi.single (σ k) (τ (Real.pi - t) (σ k)) : Fin d → ℂ) (σ j)) := by
        funext j
        by_cases hj : j = k
        · subst hj
          simp
        · simp [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (σ.injective.ne hj)]
      rw [hz, conjTriv_apply, e1, mfderiv_mk_comp hh, ← h1]
      exact congrArg (fun w => conjPi d (Ψ _ w)) (symDeriv_symm_symDeriv hh (mk p) _)
    show ((Equiv.Perm.sign σ : ℤ) : ℂ) * conj (D (Real.pi - t)) =
      (Matrix.of fun i k : Fin d => conjTriv hh (Ψ (-conj (Complex.exp (t * Complex.I))))
        (symHomeomorph h d (diskExtension u (-conj (Complex.exp (t * Complex.I)))))
        (mkDeriv (h ∘ p ∘ σ)
          (Pi.single k (surfaceDeriv h (p (σ k)) (τ (Real.pi - t) (σ k))))) i).det
    simp only [hcol]
    rw [h3, RingHom.map_det, ← Matrix.det_permute']
    rfl
  · rw [mul_pow, hsq, one_mul, ← map_pow, h5, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_ofReal, Complex.conj_I, norm_mul, Complex.norm_intCast]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

/-- **A disk and its conjugate have the same Maslov index.** -/
theorem hasMaslovIndex_conjDisk {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
    (H : IsConjugateCurves h a b a' b') {x y : SymmetricProductSpace S d} (hx : x ∈ torus b)
    (hy : y ∈ torus b) {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {μ : ℤ}
    (hμ : HasMaslovIndex SymmetricProductSpace.mk a b x y u μ) :
    HasMaslovIndex SymmetricProductSpace.mk a' b' (symHomeomorph h d x) (symHomeomorph h d y)
      (conjDisk (symMap h d) u) μ := by
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, hα, hβ, hΘx, hΘy, heq⟩ := hμ
  obtain ⟨σ, hσ⟩ := H.lower
  obtain ⟨τ, hτ⟩ := H.upper
  have hα' := isBoundaryAngle_conjDisk H.anti hσ hβ
  have hβ' := isBoundaryAngle_conjDisk H.anti hτ hα
  rw [show Real.pi - 3 * Real.pi / 2 = -(Real.pi / 2) by ring,
    show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hα'
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
    show Real.pi - -(Real.pi / 2) = 3 * Real.pi / 2 by ring] at hβ'
  refine ⟨_, _, _, Θx, Θy, isTrivialization_conjDisk H.anti hΨ, hα', hβ',
    isCornerAngle_symHomeomorph H hx hΘx, isCornerAngle_symHomeomorph H hy hΘy, ?_⟩
  rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
    show Real.pi - -(Real.pi / 2) = 3 * Real.pi / 2 by ring,
    show Real.pi - 3 * Real.pi / 2 = -(Real.pi / 2) by ring]
  linarith

end Conjugation
end HeegaardFloer
