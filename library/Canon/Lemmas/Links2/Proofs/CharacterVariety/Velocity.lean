import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Canon.Lemmas.SU2Rep.SU2
import Canon.Lemmas.WittenVolume.LieDictionary
import Canon.Other.Proofs.CharacterVariety.LiouvilleMeasure

/-!
# The velocity of a family of representations in `SU(2)`

`Canon.CharacterVariety.velocityCocycle` is the velocity of a family of representations in `SU(2)`
with parameters in `ℝⁿ`, written with the partial derivatives of the matrix entries.  The official
velocity of a curve of representations in a Lie group is `Goldman.velocity`, an element of the Lie
algebra.  The two agree on every family with differentiable entries.

## Main results

* `Published2.Links.CharacterVariety.mfderiv_velocity_eq_velocityCocycle`: in every Lie group
  isomorphic to `SU(2)`.
* `Published2.Links.CharacterVariety.velocity_eq_velocityCocycle`: in the group of invertible
  matrices.
-/

open Canon.CharacterVariety Filter Function LieGroup LieGroup.ChartCalculus Matrix
open scoped ContDiff Manifold Matrix.Norms.L2Operator Topology

noncomputable section

namespace Published2.Links.CharacterVariety

section Curve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {φ : G →* A}

/-- A curve through the identity of a compact Lie group is differentiable there as soon as it is
differentiable in a faithful representation. -/
theorem mdifferentiableAt_of_repComp (hφ : Continuous φ) (hinj : Injective φ) {y : ℝ → G}
    (h0 : y 0 = 1) (hy : DifferentiableAt ℝ (fun s => φ (y s)) 0) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) y 0 := by
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨L, hL⟩ := (repDeriv (E := E) φ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
  let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap L
  let F : E → E := fun a => Lc (φ (param 𝓘(ℝ, E) G a))
  have hF : ContDiffAt ℝ ∞ F (origin 𝓘(ℝ, E) G) :=
    Lc.contDiff.contDiffAt.comp _ ((contDiffOn_rep_param (E := E) hφ).contDiffAt
      ((isOpen_extChartAt_target 1).mem_nhds (mem_extChartAt_target 1)))
  have hFd : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      (origin 𝓘(ℝ, E) G) := by
    refine (Lc.hasFDerivAt.comp _ (hasFDerivAt_rep_param hφ)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    exact LinearMap.congr_fun hL v
  have hyc : ContinuousAt y 0 :=
    (hφ.isClosedEmbedding hinj).isEmbedding.isInducing.continuousAt_iff.2 hy.continuousAt
  have hz : DifferentiableAt ℝ (fun s => Lc (φ (y s))) 0 := Lc.differentiableAt.comp 0 hy
  have hz0 : Lc (φ (y 0)) = F (origin 𝓘(ℝ, E) G) := by simp [F, h0]
  let hloc := hF.hasStrictFDerivAt' hFd (by simp)
  have hev : (fun s => chart 𝓘(ℝ, E) G (y s)) =ᶠ[𝓝 0] fun s =>
      hF.localInverse hFd (by simp) (Lc (φ (y s))) := by
    have hyt : Tendsto y (𝓝 0) (𝓝 1) := h0 ▸ hyc
    filter_upwards [hyt.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G)),
      ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) (1 : G)).tendsto.comp hyt).eventually
        hloc.eventually_left_inverse] with s hs hs'
    refine hs'.symm.trans ?_
    simp only [F, Function.comp_apply]
    rw [show param 𝓘(ℝ, E) G (extChartAt 𝓘(ℝ, E) (1 : G) (y s)) = y s from
      (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hs]
    rfl
  have hc : DifferentiableAt ℝ (fun s => chart 𝓘(ℝ, E) G (y s)) 0 := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
    refine DifferentiableAt.comp (g := hF.localInverse hFd (by simp)) 0 ?_ hz
    rw [hz0]
    exact (hF.to_localInverse hFd (by simp)).differentiableAt (by simp)
  refine (mdifferentiableAt_iff _ _).2 ⟨hyc, ?_⟩
  simp only [writtenInExtChartAt, h0]
  exact hc.differentiableWithinAt

/-- The velocity of a curve of representations in a compact Lie group, read in a faithful
representation of the group. -/
theorem mfderiv_velocity {π : Type*} [Group π] (hφ : Continuous φ) (hinj : Injective φ)
    {c : ℝ → (π →* G)} {γ : π} {w : A} (hc : HasDerivAt (fun s => φ (c s γ)) w 0) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) φ 1 (Goldman.velocity 𝓘(ℝ, E) c γ) = w * φ (c 0 γ)⁻¹ := by
  let y : ℝ → G := fun s => c s γ * (c 0 γ)⁻¹
  have h0 : y 0 = 1 := mul_inv_cancel _
  have hy : HasDerivAt (fun s => φ (y s)) (w * φ (c 0 γ)⁻¹) 0 := by
    simpa [y] using hc.mul_const (φ (c 0 γ)⁻¹)
  have hm := mdifferentiableAt_of_repComp (E := E) hφ hinj h0 hy.differentiableAt
  have h := mfderiv_comp_apply (0 : ℝ) (((contMDiff_rep hφ) (y 0)).mdifferentiableAt (by simp)) hm
    (1 : ℝ)
  rw [mfderiv_eq_fderiv, h0] at h
  exact h.symm.trans hy.deriv

end Curve

section Family

variable {π : Type*} [Group π] {n : ℕ} {φ : (Fin n → ℝ) → IrreducibleSUTwoRep π}
  {t : Fin n → ℝ} {x : π}

/-- The derivative of the matrices of a family along a coordinate line, by the partial derivatives
of the entries. -/
theorem hasDerivAt_line
    (h : ∀ i j, DifferentiableAt ℝ (fun s => ((φ s).1 x : Matrix (Fin 2) (Fin 2) ℂ) i j) t)
    (k : Fin n) :
    HasDerivAt (fun s : ℝ => ((φ (t + s • Pi.single k 1)).1 x : Matrix (Fin 2) (Fin 2) ℂ))
      (Matrix.of fun i j =>
        fderiv ℝ (fun s => ((φ s).1 x : Matrix (Fin 2) (Fin 2) ℂ) i j) t (Pi.single k 1)) 0 := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  exact ((h i j).hasFDerivAt.hasLineDerivAt (Pi.single k 1))

/-- **The two velocities agree in `SU(2)`.**  Let `G` be a Lie group isomorphic to `SU(2)`, and let
`φ` be a family of representations whose matrix at `x` has entries that are differentiable at the
parameter `t`.  Then `Canon.CharacterVariety.velocityCocycle φ t k x` is the matrix of the velocity
at `x`, in the sense of `Goldman.velocity`, of the curve of representations in `G` which runs
through `φ t` in the `k`th direction. -/
theorem mfderiv_velocity_eq_velocityCocycle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (ψ : G ≃ₜ* specialUnitaryGroup (Fin 2) ℂ)
    (h : ∀ i j, DifferentiableAt ℝ (fun s => ((φ s).1 x : Matrix (Fin 2) (Fin 2) ℂ) i j) t)
    (k : Fin n) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ)
        (fun p : G => (ψ p : Matrix (Fin 2) (Fin 2) ℂ)) 1
        (Goldman.velocity 𝓘(ℝ, E) (fun s : ℝ =>
          (ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp (φ (t + s • Pi.single k 1)).1) x) =
      velocityCocycle φ t k x := by
  have := SU2Rep.compactSpace_su2
  have : CompactSpace G := ψ.toHomeomorph.symm.compactSpace
  have : T2Space G := ψ.toHomeomorph.symm.t2Space
  let ι : G →* Matrix (Fin 2) (Fin 2) ℂ := (Submonoid.subtype (specialUnitaryGroup (Fin 2) ℂ)).comp
    (ψ : G →* specialUnitaryGroup (Fin 2) ℂ)
  have h1 := mfderiv_velocity (E := E) (φ := ι) (continuous_subtype_val.comp ψ.continuous)
    (Subtype.val_injective.comp ψ.injective) (γ := x)
    (c := fun s : ℝ =>
      (ψ.symm : specialUnitaryGroup (Fin 2) ℂ →* G).comp (φ (t + s • Pi.single k 1)).1)
    ((hasDerivAt_line h k).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [ι]))
  refine h1.trans (congrArg _ ?_)
  simp only [zero_smul, add_zero]
  show (ψ (ψ.symm ((φ t).1 x))⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) = _
  rw [map_inv, ψ.apply_symm_apply]
  rfl

/-- **The two velocities agree in the invertible matrices.**  For a family of representations in
`SU(2)` whose matrix at `x` has entries that are differentiable at the parameter `t`,
`Canon.CharacterVariety.velocityCocycle φ t k x` is the velocity at `x`, in the sense of
`Goldman.velocity`, of the curve which runs through `φ t` in the `k`th direction, seen as a curve
of representations in the Lie group of invertible matrices. -/
theorem velocity_eq_velocityCocycle
    (h : ∀ i j, DifferentiableAt ℝ (fun s => ((φ s).1 x : Matrix (Fin 2) (Fin 2) ℂ) i j) t)
    (k : Fin n) :
    Goldman.velocity 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) (fun s : ℝ =>
      ((Submonoid.subtype _).comp (φ (t + s • Pi.single k 1)).1).toHomUnits) x =
      velocityCocycle φ t k x := by
  refine Units.mfderiv_curve_apply_one ?_
  have h1 := (hasDerivAt_line h k).mul_const (star ((φ t).1 x : Matrix (Fin 2) (Fin 2) ℂ))
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [zero_smul, add_zero, ← map_inv, Units.val_mul, MonoidHom.coe_toHomUnits]
  exact congrArg _ (congrArg Subtype.val (map_inv (φ t).1 x))

end Family

end Published2.Links.CharacterVariety
