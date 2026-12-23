/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Symplectic.QuotientSection
import Canon.Lemmas.Lie.RepresentationDifferential
import Canon.Lemmas.Manifold.SubmersionChart
import Canon.Lemmas.FurtherProofs.ThetaMetric.Basic
import Canon.Lemmas.StatementNotions.ChernForm.ComplexStructure
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The curvature of a length on a manifold of classes

A function on representations that is the square of a length on all smooth families gives a function
on the manifold of classes, and its curvature there is the pairing form.

## Main results

* `ThetaMetric.eq_extDeriv_of_isLengthAt`: the form on the manifold of classes from those on
  families.
-/

noncomputable section

open Filter FlatConnection Goldman LaszloRoute QuantumRep.SUn StatementNotions
open scoped Manifold ContDiff MatrixGroups Topology

namespace ThetaMetric

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {π : Type} [Group π] {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type} [TopologicalSpace G] [ChartedSpace E G]
  [Group G] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- The lines in a smooth family of representations are smooth curves. -/
theorem isSmoothCurve_line {s : T → π →* G} {z : T}
    (hs : ∀ᶠ y in 𝓝 z, ∀ γ, ContMDiffAt 𝓘(ℝ, T) 𝓘(ℝ, E) ∞ (fun y => s y γ) y) (u : T) :
    IsSmoothCurve 𝓘(ℝ, E) fun t : ℝ => s (z + t • u) := by
  have hc : Continuous fun t : ℝ => z + t • u := by fun_prop
  refine ⟨_, hc.continuousAt.preimage_mem_nhds (t := {y | ∀ γ, ContMDiffAt 𝓘(ℝ, T) 𝓘(ℝ, E) ∞
    (fun y => s y γ) y}) (by rwa [zero_smul, add_zero]), fun γ t ht => ?_⟩
  exact ((ht γ).comp t (f := fun t : ℝ => z + t • u)
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt.contMDiffAt).contMDiffWithinAt

/-- The velocity along a line. -/
theorem velocity_line (ρ : T → Rep g N) (z u : T) :
    velocity (fun t : ℝ => ρ (z + t • u)) 0 1 = velocity ρ z u := by
  funext w
  simp [velocity, lineDeriv]

variable [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G]
  {V : G →* Matrix.specialUnitaryGroup (Fin N) ℂ}

open scoped Matrix.Norms.L2Operator in
/-- The values of a unitary representation along a smooth map are smooth. -/
theorem contDiffAt_rep_apply (hV : Continuous V) {x : T → G} {t : T}
    (hx : ContMDiffAt 𝓘(ℝ, T) 𝓘(ℝ, E) ∞ x t) (i j : Fin N) :
    ContDiffAt ℝ ∞ (fun s => (V (x s)).1 i j) t := by
  have h1 := LieGroup.contMDiff_rep (E := E)
    (φ := (Matrix.specialUnitaryGroup (Fin N) ℂ).subtype.comp V) (continuous_subtype_val.comp hV)
  let A : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun B => B i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact A.toContinuousLinearMap.contDiff.contDiffAt.comp t ((h1 (x t)).comp t hx).contDiffAt

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M] {U : Set (π →* G)} {p : U → M}
  {J : ∀ y : M, TangentSpace (𝓡 d) y →L[ℝ] TangentSpace (𝓡 d) y} {e : π ≃* SurfaceGroup g}

omit [FiniteDimensional ℝ E] [CompactSpace G] [T2Space G] in
/-- A section of the classes over the chart at a class, through a given representation. -/
theorem exists_section_inChart (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) (φ : U) :
    ∃ s : EuclideanSpace ℝ (Fin d) → U, s (extChartAt (𝓡 d) (p φ) (p φ)) = φ ∧
      ∀ᶠ z in 𝓝 (extChartAt (𝓡 d) (p φ) (p φ)),
        z ∈ (extChartAt (𝓡 d) (p φ)).target ∧ p (s z) = (extChartAt (𝓡 d) (p φ)).symm z ∧
          ∀ γ, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (fun z => (s z).1 γ) z := by
  obtain ⟨n, O, ψ, x, hψ, rfl⟩ := hp.exists_parametrization_through φ
  obtain ⟨hP, hPs⟩ := hp.submersion n O ψ hψ
  obtain ⟨σ, hσx, hσ, hPσ⟩ :=
    Manifold.exists_contMDiffAt_section_of_surjective_mfderiv hP (hPs x)
  refine ⟨fun z => ψ (σ ((extChartAt (𝓡 d) (p (ψ x))).symm z)), ?_, ?_⟩
  · exact (congrArg (fun y => ψ (σ y)) (extChartAt_to_inv (p (ψ x)))).trans (congrArg ψ hσx)
  · have hc := continuousAt_extChartAt_symm (I := 𝓡 d) (p (ψ x))
    rw [ContinuousAt, extChartAt_to_inv] at hc
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓡 d) (p (ψ x)), hc.eventually hσ,
      hc.eventually hPσ] with z hz h1 h2
    exact ⟨hz, h2, fun γ => (hψ.contMDiff γ _).comp z (h1.comp z
      ((contMDiffOn_extChartAt_symm (p (ψ x))).contMDiffAt
        ((isOpen_extChartAt_target _).mem_nhds hz)))⟩

omit [T2Space M] in
/-- The derivative of a line in the chart at `m`. -/
theorem mfderiv_line_extChartAt_symm {m : M} {z u : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ (extChartAt (𝓡 d) m).target) {a : ℝ → M}
    (ha : a =ᶠ[𝓝 0] fun t => (extChartAt (𝓡 d) m).symm (z + t • u)) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) a 0 (1 : ℝ) : EuclideanSpace ℝ (Fin d)) =
      tangentCoordChange (𝓡 d) m ((extChartAt (𝓡 d) m).symm z) ((extChartAt (𝓡 d) m).symm z) u := by
  have h1 : HasMFDerivAt (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) m).symm (z + (0 : ℝ) • u)
      (tangentCoordChange (𝓡 d) m ((extChartAt (𝓡 d) m).symm z)
        ((extChartAt (𝓡 d) m).symm z)) := by
    have h2 := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 d) (x₀ := m)
      (x := (extChartAt (𝓡 d) m).symm z)
      (by rw [← extChartAt_source (𝓡 d)]; exact (extChartAt (𝓡 d) m).map_target hz)
    rw [(extChartAt (𝓡 d) m).right_inv hz, modelWithCornersSelf_coe, Set.range_id,
      mfderivWithin_univ] at h2
    rw [zero_smul, add_zero, ← h2]
    exact (((contMDiffOn_extChartAt_symm (n := ∞) m).contMDiffAt
      ((isOpen_extChartAt_target m).mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasFDerivAt (fun t : ℝ => z + t • u) (ContinuousLinearMap.toSpanSingleton ℝ u) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ u).hasFDerivAt.const_add z
  rw [ha.mfderiv_eq]
  refine (congrArg (fun A => A (1 : ℝ)) (h1.comp (0 : ℝ) h3.hasMFDerivAt).mfderiv).trans ?_
  exact congrArg _ (one_smul ℝ u)

/-- **The form on the manifold of classes** from those on families. -/
theorem eq_extDeriv_of_isLengthAt (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 d) U p) (hV : Continuous V)
    (hJ : IsPeriodRotation E h (fun φ : U => rep V e φ.1) p J) {k : ℕ} {L : Rep g N → ℝ}
    {f : M → ℝ} (hf : ∀ φ : U, f (p φ) = L (rep V e φ.1)) {φ : U}
    (hL : ∀ {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
      {ρ : T → Rep g N} {t : T}, IsSmoothFamilyAt ρ t → ρ t = rep V e φ.1 →
        ∃ β, IsLengthAt h k L ρ t β)
    {w : TangentSpace (𝓡 d) (p φ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hw : ∀ a b : ℝ → U, a 0 = φ → b 0 = φ → IsSmoothCurve 𝓘(ℝ, E) (fun t => (a t).1) →
      IsSmoothCurve 𝓘(ℝ, E) (fun t => (b t).1) →
        w ![mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ a) 0 (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ b) 0 (1 : ℝ)] =
          2 * k * relatorPairing (velocity (fun t => rep V e (a t).1) 0 1)
            (velocity (fun t => rep V e (b t).1) 0 1)) :
    0 < f (p φ) ∧ ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞ f (p φ) ∧
      w = (4 * Real.pi)⁻¹ • Manifold.extDeriv (𝓡 d)
        (twistedDifferential J fun y => Real.log (f y)) (p φ) := by
  obtain ⟨s, hs₀, hs⟩ := exists_section_inChart hp φ
  set z₀ := extChartAt (𝓡 d) (p φ) (p φ) with hz₀
  set c := (extChartAt (𝓡 d) (p φ)).symm with hc
  let ρ : EuclideanSpace ℝ (Fin d) → Rep g N := fun z => rep V e (s z).1
  have hρ : IsSmoothFamilyAt ρ z₀ := hs.mono fun z hz x i j =>
    contDiffAt_rep_apply hV (hz.2.2 (e.symm (pairGenerator g x))) i j
  obtain ⟨β, hβ⟩ := hL hρ (congrArg (fun φ : U => rep V e φ.1) hs₀)
  -- the function in the chart
  have hfρ : ∀ᶠ z in 𝓝 z₀, f (c z) = L (ρ z) := hs.mono fun z hz => by
    rw [← hz.2.1, hf]
  have hlog : ∀ᶠ z in 𝓝 z₀, HasFDerivAt (fun z => Real.log (f (c z)))
      (-2 • Complex.reCLM ∘L β z) z := by
    filter_upwards [hβ.hasFDerivAt, hfρ.eventually_nhds] with z hz h1
    exact hz.congr_of_eventuallyEq (h1.mono fun y hy => congrArg Real.log hy)
  have hsm : ContDiffAt ℝ ∞ (fun z => Real.log (f (c z))) z₀ := by
    refine contDiffAt_infty.2 fun n => ContDiffAt.of_le (n := n + 1) ?_ le_self_add
    exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨_, ⟨_, hlog, fun z hz => hz⟩,
      ((contDiffAt_const.clm_comp hβ.contDiffAt).const_smul (-2 : ℤ)).of_le
        (by exact_mod_cast le_top)⟩
  have hcz : c z₀ = p φ := extChartAt_to_inv (p φ)
  have hpos : ∀ᶠ z in 𝓝 z₀, 0 < f (c z) := by
    filter_upwards [hfρ, hβ.pos] with z h1 h2
    rwa [h1]
  have hfs : ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞ f (p φ) := by
    refine ((Real.contDiff_exp.contDiffAt.comp z₀ hsm).contMDiffAt.comp (p φ)
      (contMDiffAt_extChartAt (n := ∞))).congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 d) (p φ),
      (continuousAt_extChartAt (I := 𝓡 d) (p φ)).eventually hpos] with y h1 h2
    have h3 : c (extChartAt (𝓡 d) (p φ) y) = y := (extChartAt (𝓡 d) (p φ)).left_inv h1
    rw [h3] at h2
    show f y = Real.exp (Real.log (f (c (extChartAt (𝓡 d) (p φ) y))))
    rw [h3, Real.exp_log h2]
  refine ⟨hcz ▸ hpos.self_of_nhds, hfs, ?_⟩
  -- the curvature in the chart
  have hline : ∀ {z}, (∀ᶠ y in 𝓝 z, y ∈ (extChartAt (𝓡 d) (p φ)).target ∧ p (s y) = c y ∧
      ∀ γ, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (fun z => (s z).1 γ) y) → ∀ u,
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (p ∘ fun t : ℝ => s (z + t • u)) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin d)) = tangentCoordChange (𝓡 d) (p φ) (c z) (c z) u :=
    fun {z} hz u => mfderiv_line_extChartAt_symm hz.self_of_nhds.1 (by
      have h : Tendsto (fun t : ℝ => z + t • u) (𝓝 0) (𝓝 z) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      exact (h.eventually hz).mono fun t ht => ht.2.1)
  let Λ (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (2 : ℝ) • Complex.imCLM ∘L β z
  have hev : Manifold.formInChartB (𝓡 d) (p φ) (twistedDifferential J fun y => Real.log (f y))
      =ᶠ[𝓝 z₀] fun z => ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (Λ z) := by
    have h0 : ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) 2 (fun y => Real.log (f y)) (p φ) :=
      (((Real.contDiffAt_log (n := ∞)).2 (hcz ▸ hpos.self_of_nhds).ne').contMDiffAt.comp _
        hfs).of_le ENat.LEInfty.out
    refine (formInChart_twistedDifferential_eventuallyEq h0).trans ?_
    filter_upwards [hs.eventually_nhds, hlog, hβ.apply_rotation] with z h1 h2 h3
    refine congrArg _ (ContinuousLinearMap.ext fun u => ?_)
    set v := endomorphismInChart J (p φ) z u with hv
    have h4 : IsRotation h (ρ z) (velocity ρ z u) (velocity ρ z v) := by
      have h5 := hJ (fun t => s (z + t • u)) (fun t => s (z + t • v)) (by simp)
        (isSmoothCurve_line (h1.mono fun y hy => hy.2.2) u)
        (isSmoothCurve_line (h1.mono fun y hy => hy.2.2) v) ?_
      · have h6 : z + (0 : ℝ) • u = z := by simp
        have h7 := (velocity_line ρ z u).symm
        have h8 := (velocity_line ρ z v).symm
        rw [h7, h8]
        rwa [h6] at h5
      · have h6 : p (s (z + (0 : ℝ) • u)) = c z := by simpa using h1.self_of_nhds.2.1
        have h7 : c z ∈ (extChartAt (𝓡 d) (p φ)).source :=
          (extChartAt (𝓡 d) (p φ)).map_target h1.self_of_nhds.1
        let J' : M → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := J
        have h8 : J' (c z) (tangentCoordChange (𝓡 d) (p φ) (c z) (c z) u) =
            tangentCoordChange (𝓡 d) (p φ) (c z) (c z) v :=
          (tangentCoordChange_tangentCoordChange h7 _).symm
        exact (congrArg₂ (fun y x => J' y x) h6 (hline h1 u)).trans (h8.trans (hline h1 v).symm)
    have h9 : fderiv ℝ ((fun y => Real.log (f y)) ∘ c) z v = -2 * (β z v).re := by
      rw [show (fun y => Real.log (f y)) ∘ c = fun z => Real.log (f (c z)) from rfl, h2.fderiv]
      simp
    refine h9.trans ?_
    rw [h3 u v h4]
    simp [Λ]
  refine ContinuousAlternatingMap.ext_fin_two fun (u v : EuclideanSpace ℝ (Fin d)) => ?_
  have hΛ := (((2 : ℝ) • ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) ℂ ℝ
    Complex.imCLM).hasFDerivAt (x := β z₀)).comp z₀
      (hβ.contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hΛ' : ∀ u v, fderiv ℝ Λ z₀ u v = 2 * (fderiv ℝ β z₀ u v).im := fun u v =>
    congrArg (fun A => A u v) hΛ.fderiv
  have h1 : Manifold.extDeriv (𝓡 d) (twistedDifferential J fun y => Real.log (f y)) (p φ) ![u, v] =
      fderiv ℝ Λ z₀ u v - fderiv ℝ Λ z₀ v u :=
    extDeriv_apply_of_eventuallyEq hΛ.differentiableAt hev u v
  have h2 : ∀ u : EuclideanSpace ℝ (Fin d), (mfderiv 𝓘(ℝ, ℝ) (𝓡 d)
      (p ∘ fun t : ℝ => s (z₀ + t • u)) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin d)) = u := fun u => by
    have h : tangentCoordChange (𝓡 d) (p φ) (c z₀) (c z₀) u = u := by
      rw [hcz]
      exact tangentCoordChange_self (mem_extChartAt_source _)
    exact (hline hs u).trans h
  have h3 := hw (fun t => s (z₀ + t • u)) (fun t => s (z₀ + t • v)) (by simpa using hs₀)
    (by simpa using hs₀) (isSmoothCurve_line (hs.mono fun y hy => hy.2.2) u)
    (isSmoothCurve_line (hs.mono fun y hy => hy.2.2) v)
  have h4 : (fderiv ℝ β z₀ u v).im - (fderiv ℝ β z₀ v u).im =
      4 * Real.pi * k * relatorPairing (velocity ρ z₀ u) (velocity ρ z₀ v) := by
    rw [← Complex.sub_im, hβ.fderiv_sub u v]
    simp
  refine (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin d) => w ![x, y]) (h2 u) (h2 v)).symm.trans
    (h3.trans (Eq.trans (congrArg ((2 * k : ℝ) * ·) (congrArg₂ relatorPairing (velocity_line ρ z₀ u)
      (velocity_line ρ z₀ v))) (Eq.trans ?_ (congrArg ((4 * Real.pi)⁻¹ * ·) h1).symm)))
  rw [hΛ', hΛ', ← mul_sub, h4]
  field_simp

end ThetaMetric
