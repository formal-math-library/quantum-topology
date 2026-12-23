/-
The density of the Goldman pairing under a change of parameter and a variable conjugation.
-/
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Goldman.Symplectic.CupSum
import Canon.Lemmas.Goldman.Symplectic.Slice
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The density of the pairing in two parametrisations

If two smooth families of representations are related by a change of parameter and a smoothly
varying conjugation, their velocities differ by the derivative of the change of parameter and by
coboundaries, so the densities of the pairing differ by the absolute value of the Jacobian.

## Main results

* `Goldman.pairingDensity_eq_sqrt_cupSum`: the density in terms of the cup sum.
* `Goldman.pairingDensity_eq_mul_of_conjugate`: the change of parameter.
-/

open Set Filter Function LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  (Bc : E →L[ℝ] E →L[ℝ] ℝ) (hBc : ∀ X Y, Bc X Y = B X Y) (c : π × π →₀ ℤ) {n : ℕ}

include hBc in
/-- The density is the square root of the determinant of the cup sums of the partial
derivatives. -/
theorem pairingDensity_eq_sqrt_cupSum {ρ : EuclideanSpace ℝ (Fin n) → (π →* G)}
    {y : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y) :
    pairingDensity 𝓘(ℝ, E) B c ρ y = Real.sqrt |(Matrix.of fun i j : Fin n => cupSum Bc (ρ y) c
      (fun γ => rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y (EuclideanSpace.single i 1))
      (fun γ => rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y (EuclideanSpace.single j 1))).det| := by
  have hvel : ∀ (i : Fin n) γ, @id E (velocity 𝓘(ℝ, E)
      (fun t : ℝ => ρ (y + t • EuclideanSpace.single i 1)) γ) =
      rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y (EuclideanSpace.single i 1) := fun i γ => by
    set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have hl : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hy : y + (0 : ℝ) • v = y := by simp
    have hl' : ContDiff ℝ ∞ fun t : ℝ => y + t • v :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hρ' : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ)
        (y + (0 : ℝ) • v) := hy.symm ▸ hρ γ
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => ρ (y + t • v) γ) 0 :=
      hρ'.comp (0 : ℝ) (f := fun t : ℝ => y + t • v) hl'.contDiffAt.contMDiffAt
    refine (velocity_eq_rightLogDeriv γ hc).trans ?_
    rw [rightLogDeriv_comp 𝓘(ℝ, E) (y := fun w => ρ w γ) (f := fun t : ℝ => y + t • v)
      hρ' hl.differentiableAt, ContinuousLinearMap.comp_apply, hy,
      fderiv_apply_one_eq_deriv, hl.deriv]
  refine congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => Real.sqrt |M.det|) ?_
  ext i j
  refine Finset.sum_congr rfl fun ab _ => ?_
  dsimp only
  rw [zsmul_eq_mul, ← hvel i, ← hvel j, hBc]
  simp only [id]
  exact congrArg (fun z : E => (c ab : ℝ) * B _ z) (adRepresentation_apply (ρ y ab.1) _)

variable (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a)
  (hcyc : ∀ h : π → ℝ, ∑ ab ∈ c.support, (c ab : ℝ) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)

include hBc hB hsym hcyc in
/-- **Change of parameter.** If `σ ∘ s` is a smooth conjugate of `ρ` near `y`, the density of `ρ`
at `y` is the absolute Jacobian of `s` times the density of `σ` at `s y`. -/
theorem pairingDensity_eq_mul_of_conjugate {ρ σ : EuclideanSpace ℝ (Fin n) → (π →* G)}
    {s : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {κ : EuclideanSpace ℝ (Fin n) → G} {y : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => ρ w γ) y)
    (hσ : ∀ γ, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (fun w => σ w γ) (s y))
    (hs : DifferentiableAt ℝ s y)
    (hκ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ κ y)
    (h : ∀ᶠ w in 𝓝 y, conjHom (κ w) (ρ w) = σ (s w)) :
    pairingDensity 𝓘(ℝ, E) B c ρ y =
      |(fderiv ℝ s y).det| * pairingDensity 𝓘(ℝ, E) B c σ (s y) := by
  let u : EuclideanSpace ℝ (Fin n) → π → E := fun v γ =>
    rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y v
  let U : EuclideanSpace ℝ (Fin n) → π → E := fun v γ =>
    rightLogDeriv 𝓘(ℝ, E) (fun w => σ w γ) (s y) v
  have hU : ∀ v a b, U v (a * b) = U v a + chartAd 𝓘(ℝ, E) (σ (s y) a) (U v b) := fun v a b =>
    (DFunLike.congr_fun (rightLogDeriv_map_mul 𝓘(ℝ, E) hσ a b) v).trans rfl
  have hUadd : ∀ v w, U (v + w) = U v + U w := fun v w => funext fun γ => map_add _ v w
  have hUsmul : ∀ (t : ℝ) v, U (t • v) = t • U v := fun t v => funext fun γ => map_smul _ t v
  let b : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun v w => cupSum Bc (σ (s y)) c (U v) (U w))
      (fun v v' w => by rw [hUadd, cupSum_add_left])
      (fun t v w => by rw [hUsmul, cupSum_smul_left, smul_eq_mul])
      (fun v w w' => by rw [hUadd, cupSum_add_right])
      (fun t v w => by rw [hUsmul, cupSum_smul_right, smul_eq_mul])
  have key : ∀ v w, cupSum Bc (ρ y) c (u v) (u w) = b (fderiv ℝ s y v) (fderiv ℝ s y w) := by
    intro v w
    have hrel : ∀ v γ, chartAd 𝓘(ℝ, E) (κ y) (u v γ) = U (fderiv ℝ s y v) γ +
        (chartAd 𝓘(ℝ, E) (σ (s y) γ) (rightLogDeriv 𝓘(ℝ, E) κ y v) -
          rightLogDeriv 𝓘(ℝ, E) κ y v) := fun v γ => by
      have h1 := rightLogDeriv_conjHom hκ hρ γ v
      rw [rightLogDeriv_congr 𝓘(ℝ, E) (y := fun w => σ (s w) γ)
          (h.mono fun w hw => DFunLike.congr_fun hw γ),
        rightLogDeriv_comp 𝓘(ℝ, E) (y := fun w => σ w γ) (hσ γ) hs, h.self_of_nhds,
        ContinuousLinearMap.comp_apply] at h1
      show _ = rightLogDeriv 𝓘(ℝ, E) (fun w => σ w γ) (s y) (fderiv ℝ s y v) + _
      rw [h1]
      abel
    rw [← cupSum_conj hB (κ y) c (u v) (u w)]
    show cupSum Bc (conjHom (κ y) (ρ y)) c _ _ = _
    rw [h.self_of_nhds]
    exact cupSum_congr_coboundary hB hsym hcyc (hU _) (hU _) (hrel v) (hrel w)
  let bs := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : (Matrix.of fun i j : Fin n => cupSum Bc (ρ y) c (u (EuclideanSpace.single i 1))
      (u (EuclideanSpace.single j 1))) = (LinearMap.toMatrix bs bs (fderiv ℝ s y).toLinearMap)ᵀ *
        LinearMap.toMatrix₂ bs bs b * LinearMap.toMatrix bs bs (fderiv ℝ s y).toLinearMap := by
    rw [← LinearMap.toMatrix₂_compl₁₂ bs bs]
    ext i j
    simp [bs, key, LinearMap.toMatrix₂_apply]
  have hM : LinearMap.toMatrix₂ bs bs b = Matrix.of fun i j : Fin n => cupSum Bc (σ (s y)) c
      (U (EuclideanSpace.single i 1)) (U (EuclideanSpace.single j 1)) := by
    ext i j
    simp [bs, b, LinearMap.toMatrix₂_apply]
  rw [pairingDensity_eq_sqrt_cupSum B Bc hBc c hρ, pairingDensity_eq_sqrt_cupSum B Bc hBc c hσ,
    show Real.sqrt |(Matrix.of fun i j : Fin n => cupSum Bc (ρ y) c
      (fun γ => rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y (EuclideanSpace.single i 1))
      (fun γ => rightLogDeriv 𝓘(ℝ, E) (fun w => ρ w γ) y (EuclideanSpace.single j 1))).det| =
      Real.sqrt |((LinearMap.toMatrix bs bs (fderiv ℝ s y).toLinearMap)ᵀ *
        LinearMap.toMatrix₂ bs bs b * LinearMap.toMatrix bs bs (fderiv ℝ s y).toLinearMap).det| from
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => Real.sqrt |M.det|) hmat, hM]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix,
    show ∀ a m : ℝ, a * m * a = a * a * m from fun a m => by ring, abs_mul, abs_mul_self,
    Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]

end Goldman
