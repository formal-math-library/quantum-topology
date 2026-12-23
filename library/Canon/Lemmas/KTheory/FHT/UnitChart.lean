/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ProductIsotopy
import Canon.Lemmas.Lie.MatrixGroup.ExpChart

/-!
# The multiplication in exponential coordinates at the unit

Let `W` be the Lie algebra of a closed group in a Banach algebra `𝔸` and `pr` a projection on it.
In exponential coordinates the map `(a, b, A) ↦ (exp a exp b, exp a (1 + A - pr A), pr A)`, through
which the multiplication is factored, is strictly differentiable at the origin; its derivative is
the triple map of the matrix that takes `(a, b, c)` to `(a + b, c, a)`.

## Main results

* `KTheory.UnitChart.exists_chart`: the coordinates and the derivative.
-/

open Filter Topology NormedSpace

noncomputable section

namespace KTheory.UnitChart

variable {𝔸 D : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The domain of the coordinates at the unit. -/
abbrev Source (W : Submodule ℝ 𝔸) (D : Type*) : Type _ :=
  ((W × D) × (W × D)) × 𝔸

/-- The range of the coordinates at the unit. -/
abbrev Target (W : Submodule ℝ 𝔸) (D : Type*) : Type _ :=
  ((W × D) × 𝔸) × (W × D)

/-- **The multiplication in exponential coordinates at the unit**: near the origin a map `ℓ` gives
`exp (ℓ a b) = exp a exp b`, and the embedding through which the multiplication is factored has
the derivative of the triple map. -/
theorem exists_chart {G : Submonoid 𝔸} (hcl : IsClosed (G : Set 𝔸))
    (hinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1) (W : Submodule ℝ 𝔸)
    (hW : ∀ X, X ∈ W ↔ X ∈ Gauge.lieAlgebra G) (pr : 𝔸 →ₗ[ℝ] W)
    (hpr : ∀ a : W, pr (a : 𝔸) = a) :
    ∃ (ℓ : W → W → W) (L : Source W D ≃L[ℝ] Target W D),
      (∀ᶠ q : W × W in 𝓝 0, exp (ℓ q.1 q.2 : 𝔸) = exp (q.1 : 𝔸) * exp (q.2 : 𝔸)) ∧
      ℓ 0 0 = 0 ∧
      (∀ x, L x = ProductIsotopy.tripleMap W.subtype pr !![1, 1, 0; 0, 0, 1; 1, 0, 0] x) ∧
      HasStrictFDerivAt (fun x : Source W D =>
        ((((ℓ x.1.1.1 x.1.2.1, x.1.1.2),
            exp (x.1.1.1 : 𝔸) * (1 + (x.2 - (pr x.2 : 𝔸)))),
          (pr x.2, x.1.2.2)) : Target W D)) (L : Source W D →L[ℝ] Target W D) 0 := by
  have : CompleteSpace 𝔸 := FiniteDimensional.complete ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨log, hmem, hlog1, -, hexp, hdiff⟩ := Gauge.exists_log hcl hinv W hW
  have he : HasStrictFDerivAt (exp : 𝔸 → 𝔸)
      ((ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 ≃L[ℝ] 𝔸) : 𝔸 →L[ℝ] 𝔸) 0 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  let inv : 𝔸 → 𝔸 := he.localInverse exp _ 0
  have hinv' : HasStrictFDerivAt inv (1 : 𝔸 →L[ℝ] 𝔸) 1 := by
    have h := he.to_localInverse
    rw [exp_zero] at h
    exact h.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  have hinv1 : inv 1 = 0 := by
    simpa [inv] using he.eventually_left_inverse.self_of_nhds
  let P : 𝔸 →L[ℝ] W := LinearMap.toContinuousLinearMap pr
  have hexpW : ∀ a : W, exp (a : 𝔸) ∈ G := fun a => by
    simpa using (hW a).1 a.2 1
  let m : W × W → 𝔸 := fun q => exp (q.1 : 𝔸) * exp (q.2 : 𝔸)
  have hm1 : m 0 = 1 := by simp [m]
  let ℓ : W → W → W := fun a b => P (inv (m (a, b)))
  have hmc : Tendsto m (𝓝 0) (𝓝 1) :=
    ((exp_continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
      (exp_continuous.comp (continuous_subtype_val.comp continuous_snd))).tendsto' _ _ hm1
  have hlogc : Tendsto log (𝓝 1) (𝓝 0) := hlog1 ▸ hdiff.self_of_nhds.continuousAt
  have hℓ : ∀ᶠ q : W × W in 𝓝 0, exp (ℓ q.1 q.2 : 𝔸) = exp (q.1 : 𝔸) * exp (q.2 : 𝔸) := by
    filter_upwards [hmc.eventually hexp,
      (hlogc.comp hmc).eventually he.eventually_left_inverse] with q hq hq'
    have hG : m q ∈ G := mul_mem (hexpW _) (hexpW _)
    have hL : inv (m q) = log (m q) := by
      rw [show inv (m q) = inv (exp (log (m q))) by rw [hq hG]]
      exact hq'
    change exp ((P (inv (m q)) : W) : 𝔸) = m q
    rw [hL, show (P (log (m q)) : W) = ⟨log (m q), hmem _⟩ from hpr ⟨_, hmem _⟩]
    exact hq hG
  obtain ⟨p, -, hdet, -, hp1⟩ := ProductIsotopy.exists_continuous_path
  have hM : (!![1, 1, 0; 0, 0, 1; 1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := hp1 ▸ hdet 1
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 0, 1; 1, 0, 0]
  have hMdet : IsUnit M.det := by
    rw [show M.det = 1 from hM]
    exact isUnit_one
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ hMdet
  have hMinv' : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ hMdet
  -- The coordinates of the source.
  let ca : Source W D →L[ℝ] W :=
    (ContinuousLinearMap.fst ℝ W D).comp ((ContinuousLinearMap.fst ℝ (W × D) (W × D)).comp
      (ContinuousLinearMap.fst ℝ ((W × D) × (W × D)) 𝔸))
  let cb : Source W D →L[ℝ] W :=
    (ContinuousLinearMap.fst ℝ W D).comp ((ContinuousLinearMap.snd ℝ (W × D) (W × D)).comp
      (ContinuousLinearMap.fst ℝ ((W × D) × (W × D)) 𝔸))
  let cs : Source W D →L[ℝ] D :=
    (ContinuousLinearMap.snd ℝ W D).comp ((ContinuousLinearMap.fst ℝ (W × D) (W × D)).comp
      (ContinuousLinearMap.fst ℝ ((W × D) × (W × D)) 𝔸))
  let ct : Source W D →L[ℝ] D :=
    (ContinuousLinearMap.snd ℝ W D).comp ((ContinuousLinearMap.snd ℝ (W × D) (W × D)).comp
      (ContinuousLinearMap.fst ℝ ((W × D) × (W × D)) 𝔸))
  let cA : Source W D →L[ℝ] 𝔸 := ContinuousLinearMap.snd ℝ ((W × D) × (W × D)) 𝔸
  let L₀ : Source W D →L[ℝ] Target W D :=
    (((ca + cb).prod cs).prod (W.subtypeL.comp ca + (cA - W.subtypeL.comp (P.comp cA)))).prod
      ((P.comp cA).prod ct)
  have hL₀ : ∀ x, L₀ x = ProductIsotopy.tripleMap W.subtype pr M x := fun x => by
    rw [ProductIsotopy.tripleMap_derivative]
    rfl
  let back : Target W D → Source W D := fun y =>
    ProductIsotopy.regroup (ProductIsotopy.tripleMap W.subtype pr M⁻¹ (ProductIsotopy.regroup y))
  have hback : Continuous back := by
    have hr : Continuous (ProductIsotopy.regroup : Target W D → Source W D) :=
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst)
    exact hr.comp (((ProductIsotopy.continuous_tripleMap (T := Unit) (p := fun _ => M⁻¹)
      continuous_subtype_val P.continuous continuous_const).comp
        (continuous_id.prodMk (continuous_const (y := ())))).comp hr)
  let L : Source W D ≃L[ℝ] Target W D :=
    { L₀.toLinearMap with
      invFun := back
      left_inv := fun x => by
        change back (L₀ x) = x
        simp only [back, hL₀]
        rw [ProductIsotopy.tripleMap_mul hpr, hMinv, ProductIsotopy.tripleMap_one]
        rfl
      right_inv := fun y => by
        change L₀ (back y) = y
        simp only [back, hL₀]
        rw [ProductIsotopy.tripleMap_mul hpr, hMinv', ProductIsotopy.tripleMap_one]
        rfl
      continuous_toFun := L₀.continuous
      continuous_invFun := hback }
  refine ⟨ℓ, L, hℓ, ?_, hL₀, ?_⟩
  · change P (inv (m (0, 0))) = 0
    rw [show ((0, 0) : W × W) = 0 from rfl, hm1, hinv1, map_zero]
  have hexp0 : ∀ c : Source W D →L[ℝ] W,
      HasStrictFDerivAt (fun x => exp (c x : 𝔸)) (W.subtypeL.comp c) 0 := fun c => by
    have h1 : HasStrictFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) (W.subtypeL.comp c 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
    exact (HasStrictFDerivAt.comp (0 : Source W D) h1
      (W.subtypeL.comp c).hasStrictFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
  have hℓd : HasStrictFDerivAt (fun x : Source W D => ℓ (ca x) (cb x)) (ca + cb) 0 := by
    have hm : HasStrictFDerivAt (fun x : Source W D => exp (ca x : 𝔸) * exp (cb x : 𝔸))
        (W.subtypeL.comp ca + W.subtypeL.comp cb) 0 := by
      refine ((hexp0 ca).mul' (hexp0 cb)).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
      simp [add_comm]
    have hi : HasStrictFDerivAt inv (1 : 𝔸 →L[ℝ] 𝔸)
        (exp (ca 0 : 𝔸) * exp (cb 0 : 𝔸)) := by simpa using hinv'
    refine (P.hasStrictFDerivAt.comp (0 : Source W D)
      (HasStrictFDerivAt.comp (0 : Source W D) hi hm)).congr_fderiv
      (ContinuousLinearMap.ext fun x => ?_)
    change P ((ca x : 𝔸) + (cb x : 𝔸)) = ca x + cb x
    rw [map_add]
    exact congrArg₂ _ (hpr _) (hpr _)
  have hN : HasStrictFDerivAt
      (fun x : Source W D => exp (ca x : 𝔸) * (1 + (cA x - (P (cA x) : 𝔸))))
      (W.subtypeL.comp ca + (cA - W.subtypeL.comp (P.comp cA))) 0 := by
    refine ((hexp0 ca).mul' (((cA - W.subtypeL.comp (P.comp cA)).hasStrictFDerivAt).const_add
      (1 : 𝔸))).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    simp [add_comm]
  exact (((hℓd.prodMk cs.hasStrictFDerivAt).prodMk hN).prodMk
    ((P.comp cA).hasStrictFDerivAt.prodMk ct.hasStrictFDerivAt))

end KTheory.UnitChart
