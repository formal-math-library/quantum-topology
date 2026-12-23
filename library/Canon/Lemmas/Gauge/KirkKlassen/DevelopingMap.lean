/-
Local developing maps of flat connections.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.Transport
import Canon.Lemmas.Gauge.KirkKlassen.DevelopedVolume

/-!
# Local developing maps of flat connections

* `Gauge.exists_isUnitPrimitiveOn_toGL`: a flat `SL(n, ℂ)` connection has near every point a
  primitive with values in `SL(n, ℂ)`.
* `Gauge.Connection.IsFlat.exists_volumeForm_eq_pullback`: near every point the volume form of a
  flat `SL(2, ℂ)` connection is the pull-back of that of hyperbolic space by a developing map.
-/

open Set Hyperbolic
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A flat `SL(n, ℂ)` connection has near every point a primitive with values in `SL(n, ℂ)`. -/
theorem exists_isUnitPrimitiveOn_toGL {n : ℕ} (A : Connection (𝓡∂ 3) M (specialLinearMker n))
    (hA : A.IsFlat) (x : M) :
    ∃ (U : Set M) (h : M → Matrix.SpecialLinearGroup (Fin n) ℂ), IsOpen U ∧ x ∈ U ∧
      IsUnitPrimitiveOn A U fun y => Matrix.SpecialLinearGroup.toGL (h y) := by
  classical
  obtain ⟨U, k, hU, hxU, hk⟩ := exists_isUnitPrimitiveOn A hA x
  obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.1
    (Filter.inter_mem (hU.mem_nhds hxU) (hk.eventually_det_eq hU hxU))
  have hdet : ∀ y ∈ V,
      (((k x)⁻¹ * k y : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    intro y hy
    rw [Units.val_mul, Matrix.det_mul, (hV hy).2, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  let h : M → Matrix.SpecialLinearGroup (Fin n) ℂ := fun y =>
    if hy : (((k x)⁻¹ * k y : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ).det = 1
      then ⟨_, hy⟩ else 1
  have hh : ∀ y ∈ V, (Matrix.SpecialLinearGroup.toGL (h y) : Matrix (Fin n) (Fin n) ℂ) =
      ((k x)⁻¹ * k y : (Matrix (Fin n) (Fin n) ℂ)ˣ) := fun y hy =>
    congrArg Subtype.val (dif_pos (hdet y hy) : h y = ⟨_, hdet y hy⟩)
  have hp := (hk.mono fun y (hy : y ∈ V) => (hV hy).1).const_mul (k x)⁻¹
  have he : ∀ y ∈ V, (fun z => (Matrix.SpecialLinearGroup.toGL (h z) : Matrix (Fin n) (Fin n) ℂ))
      =ᶠ[𝓝 y] fun z => (((k x)⁻¹ * k z : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) :=
    fun y hy => Filter.eventually_of_mem (hVo.mem_nhds hy) hh
  refine ⟨V, h, hVo, hxV, fun y hy => (hp.contMDiffAt y hy).congr_of_eventuallyEq (he y hy),
    fun y hy v => ?_⟩
  rw [(he y hy).mfderiv_eq, hh y hy]
  exact hp.deriv_eq y hy v

/-- Near every point the volume form of a flat `SL(2, ℂ)` connection `A` is the pull-back of the
volume form `dx dy dt / t³` of hyperbolic space by a developing map `y ↦ h(y) · (0, 1)`, where
`dh = h A`. -/
theorem Connection.IsFlat.exists_volumeForm_eq_pullback
    {A : Connection (𝓡∂ 3) M (specialLinearMker 2)} (hA : A.IsFlat) (x : M) :
    ∃ (U : Set M) (h : M → Matrix.SpecialLinearGroup (Fin 2) ℂ), IsOpen U ∧ x ∈ U ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ∞ (fun y => (h y).1) U ∧
      let p : M → ℂ × ℝ := fun y => (poincareExtension (h y) ⟨(0, 1), one_pos⟩).1
      ∀ y ∈ U, (∀ w, mfderiv (𝓡∂ 3) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun y => (h y).1) y w =
          (h y).1 * A y ![w]) ∧
        ∀ v, A.volumeForm y v = (Matrix.of fun i => mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ)
          (fun y => ![(p y).1.re, (p y).1.im, (p y).2]) y (v i)).det / (p y).2 ^ 3 := by
  obtain ⟨U, h, hU, hxU, hh⟩ := exists_isUnitPrimitiveOn_toGL A hA x
  refine ⟨U, h, hU, hxU, fun y hy => (hh.contMDiffAt y hy).contMDiffWithinAt, fun y hy =>
    ⟨fun w => hh.deriv_eq y hy w, fun v => ?_⟩⟩
  set p : M → ℂ × ℝ := fun y => (poincareExtension (h y) ⟨(0, 1), one_pos⟩).1
  have hN : Complex.normSq ((h y).1 1 1) + Complex.normSq ((h y).1 1 0) ≠ 0 := fun h0 => by
    have h1 : 0 < (halfSpacePoint (h y)).2 := by
      rw [halfSpacePoint_eq]
      exact UpperHalfSpace.t_pos _
    simp [halfSpacePoint, h0] at h1
  obtain ⟨F', hF, -⟩ := exists_hasFDerivAt_halfSpacePoint _ hN
  have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) p y := by
    have h1 := (HasMFDerivAt.comp (I' := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)) (I'' := 𝓘(ℝ, ℂ × ℝ))
      (g := halfSpacePoint) (f := fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) y hF.hasMFDerivAt
      (hh.hasMFDerivAt hy)).mdifferentiableAt
    rwa [show halfSpacePoint ∘ (fun y => (h y : Matrix (Fin 2) (Fin 2) ℂ)) = p from
      funext fun y => halfSpacePoint_eq (h y)] at h1
  let L : ℂ × ℝ →L[ℝ] Fin 3 → ℝ := ContinuousLinearMap.pi
    ![Complex.reCLM ∘L .fst ℝ ℂ ℝ, Complex.imCLM ∘L .fst ℝ ℂ ℝ, .snd ℝ ℂ ℝ]
  have hL : ∀ q : ℂ × ℝ, L q = ![q.1.re, q.1.im, q.2] := fun q => by
    funext i
    fin_cases i <;> rfl
  have hLp : ∀ w, mfderiv (𝓡∂ 3) 𝓘(ℝ, Fin 3 → ℝ) (fun y => ![(p y).1.re, (p y).1.im, (p y).2]) y w =
      L (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) p y w) := by
    intro w
    rw [show (fun y => ![(p y).1.re, (p y).1.im, (p y).2]) = L ∘ p from
      funext fun y => (hL (p y)).symm, (L.hasMFDerivAt.comp y hd.hasMFDerivAt).mfderiv]
    rfl
  refine (A.volumeForm_eq_pullback hh hy v).trans ?_
  simp only [hLp]
  rfl

end Gauge
