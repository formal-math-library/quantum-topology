/-
A lower bound for the self-dual part of a field of endomorphisms.
-/
import Canon.Lemmas.InstantonFloer.SelfDualSmooth

/-!
# A lower bound for the self-dual part

An endomorphism that turns the vectors of two orthogonal planes to the same side has a self-dual
part.  The same holds near a point for a field of endomorphisms that mixes the two planes only
little.

## Main results

* `exists_le_mul_selfDualEnd`
-/

open Matrix Filter Asymptotics Topology

namespace SingularInstanton

/-- An endomorphism of a plane that turns all vectors to the same side does so for each metric. -/
theorem mul_rotation_nonneg {g₀ g₁ g₂ a b c d σ : ℝ} (h2 : 0 < g₂) (hg : 0 < g₀ * g₂ - g₁ * g₁)
    (h : ∀ x y, 0 ≤ σ * (x * (c * x + d * y) - y * (a * x + b * y))) :
    σ * (g₂ * (c * g₂ - d * g₁) + g₁ * (a * g₂ - b * g₁)) / g₂ ≤
      σ * (g₁ * a + g₂ * c - (g₀ * b + g₁ * d)) := by
  rw [div_le_iff₀ h2]
  nlinarith [mul_nonneg hg.le (h 0 1)]

variable {X : Type*} {l : Filter X} {G A A' : X → Matrix (Fin 4) (Fin 4) ℝ}
  {G₀ B : Matrix (Fin 4) (Fin 4) ℝ}

/-- The 2-form of the self-dual part on the first of two orthogonal planes. -/
theorem mul_selfDualEnd_eq (hG : G₀.PosDef) (h : ∀ i j : Fin 4, i.val / 2 ≠ j.val / 2 → G₀ i j = 0)
    (A : Matrix (Fin 4) (Fin 4) ℝ) : (G₀ * selfDualEnd G₀ A) 1 0 =
      G₀ 0 1 * A 0 0 + G₀ 1 1 * A 1 0 - (G₀ 0 0 * A 0 1 + G₀ 0 1 * A 1 1) +
        (Real.sqrt G₀.det)⁻¹ * (G₀ 0 0 * G₀ 1 1 - G₀ 0 1 * G₀ 0 1) *
          (G₀ 2 3 * A 2 2 + G₀ 3 3 * A 3 2 - (G₀ 2 2 * A 2 3 + G₀ 2 3 * A 3 3)) := by
  have hs (i j) : G₀ i j = G₀ j i := (congrFun (congrFun (isHermitian_iff_isSymm.1 hG.1) j) i)
  have h02 := h 0 2 (by decide)
  have h03 := h 0 3 (by decide)
  have h12 := h 1 2 (by decide)
  have h13 := h 1 3 (by decide)
  rw [mul_selfDualEnd hG]
  simp [Matrix.mul_apply, Fin.sum_univ_four, dualMatrix, h02, h03, h12, h13, hs 1 0, hs 2 0, hs 3 0,
    hs 2 1, hs 3 1, hs 3 2]
  ring

/-- The 2-form of the self-dual part along a filter. -/
theorem tendsto_mul_selfDualEnd_sub (hGt : ∀ i j, Tendsto (fun x => G x i j) l (𝓝 (G₀ i j)))
    (hG : G₀.PosDef) (hA : ∀ i j, (fun x => A x i j) =O[l] fun _ => (1 : ℝ))
    (hA' : ∀ i j, Tendsto (fun x => A x i j - A' x i j) l (𝓝 0)) (i j : Fin 4) :
    Tendsto (fun x => (G x * selfDualEnd (G x) (A x)) i j - (G₀ * selfDualEnd G₀ (A' x)) i j) l
      (𝓝 0) := by
  let φ (M : Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
    (Matrix.of M * selfDualEnd (Matrix.of M) (Matrix.single μ ν 1)) i j
  have hφ (M A : Matrix (Fin 4) (Fin 4) ℝ) :
      (M * selfDualEnd M A) i j = ∑ μ, ∑ ν, φ M μ ν * A μ ν := by
    let L : Matrix (Fin 4) (Fin 4) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => (M * selfDualEnd M A) i j
        map_add' := fun A B => by
          have := selfDualEnd_add M 1 1 A B
          simp only [one_smul] at this
          rw [this, Matrix.mul_add, Matrix.add_apply]
        map_smul' := fun r A => by
          have := selfDualEnd_add M r 0 A 0
          simp only [zero_smul, add_zero] at this
          rw [this, Matrix.mul_smul, Matrix.smul_apply, RingHom.id_apply] }
    have h1 : L A = _ := congrArg L (matrix_eq_sum_single A)
    refine h1.trans ?_
    simp only [map_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [show Matrix.single μ ν (A μ ν) = A μ ν • Matrix.single μ ν (1 : ℝ) by simp, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have hc (μ ν : Fin 4) : Tendsto (fun x => φ (G x) μ ν) l (𝓝 (φ G₀ μ ν)) := by
    have h1 (i j : Fin 4) : ContDiffAt ℝ 0 (fun M : Fin 4 → Fin 4 → ℝ => Matrix.of M i j) G₀ :=
      (contDiff_apply_apply ℝ ℝ i j).contDiffAt
    have h2 := contDiffAt_mul_apply h1 (contDiffAt_selfDualEnd h1
      (A := fun _ => Matrix.single μ ν 1) (fun _ _ => contDiffAt_const) hG) i j
    exact h2.continuousAt.tendsto.comp
      (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hGt i j)
  simp only [hφ, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin 4)))]
  refine tendsto_finsetSum _ fun μ _ => ?_
  rw [← Finset.sum_const_zero (s := (Finset.univ : Finset (Fin 4)))]
  refine tendsto_finsetSum _ fun ν _ => ?_
  have h1 : Tendsto (fun x => (φ (G x) μ ν - φ G₀ μ ν) * A x μ ν) l (𝓝 0) := by
    have h2 : (fun x => φ (G x) μ ν - φ G₀ μ ν) =o[l] fun _ => (1 : ℝ) :=
      (isLittleO_one_iff ℝ).2 (by simpa using (hc μ ν).sub_const (φ G₀ μ ν))
    simpa using (isLittleO_one_iff ℝ).1 (by simpa using h2.mul_isBigO (hA μ ν))
  have h2 := h1.add ((hA' μ ν).const_mul (φ G₀ μ ν))
  simp only [mul_zero, add_zero] at h2
  exact h2.congr fun x => by ring

/-- **The self-dual part has a lower bound** along a filter if the endomorphisms turn the vectors of
the two planes to the same side. -/
theorem exists_le_mul_selfDualEnd (hGt : ∀ i j, Tendsto (fun x => G x i j) l (𝓝 (G₀ i j)))
    (hG : G₀.PosDef) (hG' : ∀ i j : Fin 4, i.val / 2 ≠ j.val / 2 → G₀ i j = 0)
    (hA : ∀ i j, (fun x => A x i j) =O[l] fun _ => (1 : ℝ))
    (hA' : ∀ i j, Tendsto (fun x => A x i j - A' x i j) l (𝓝 0)) {σ : ℝ}
    (h₁ : ∀ᶠ x in l, ∀ i j : Fin 4, i.val / 2 = 0 → j.val / 2 = 0 → A' x i j = B i j)
    (h₂ : ∀ y z, 0 ≤ σ * (y * (B 1 0 * y + B 1 1 * z) - z * (B 0 0 * y + B 0 1 * z)))
    (h₃ : ∀ y z, y ≠ 0 → 0 < σ * (y * (B 1 0 * y + B 1 1 * z) - z * (B 0 0 * y + B 0 1 * z)))
    (h₄ : ∀ᶠ x in l, ∀ y z, 0 ≤ σ * (y * (A' x 3 2 * y + A' x 3 3 * z) -
      z * (A' x 2 2 * y + A' x 2 3 * z))) :
    ∃ c > 0, ∀ᶠ x in l, c ≤ σ * (G x * selfDualEnd (G x) (A x)) 1 0 := by
  have hd (i : Fin 4) : 0 < G₀ i i := hG.diag_pos
  have hpos (i j : Fin 4) (h : i ≠ j) : 0 < G₀ i i * G₀ j j - G₀ i j * G₀ i j := by
    have hs : G₀ j i = G₀ i j := congrFun (congrFun (isHermitian_iff_isSymm.1 hG.1) i) j
    have h5 := hG.dotProduct_mulVec_pos (x := G₀ j j • Pi.single i 1 - G₀ i j • Pi.single j 1)
      fun h0 => (hd j).ne' (by simpa [h.symm, Pi.single_apply, h] using congrFun h0 i)
    simp [mulVec_sub, mulVec_smul, hs] at h5
    exact pos_of_mul_pos_left (a := G₀ i i * G₀ j j - G₀ i j * G₀ i j) (by linarith) (hd j).le
  set s := σ * (G₀ 1 1 * (B 1 0 * G₀ 1 1 - B 1 1 * G₀ 0 1) +
    G₀ 0 1 * (B 0 0 * G₀ 1 1 - B 0 1 * G₀ 0 1)) / G₀ 1 1 with hs
  have hs0 : 0 < s := div_pos (by linarith [h₃ (G₀ 1 1) (-G₀ 0 1) (hd 1).ne']) (hd 1)
  refine ⟨s / 2, half_pos hs0, ?_⟩
  have h5 := (tendsto_mul_selfDualEnd_sub hGt hG hA hA' 1 0).const_mul σ
  rw [mul_zero] at h5
  filter_upwards [h5.eventually_const_lt (neg_neg_of_pos (half_pos hs0)), h₁, h₄] with x h5 h6 h7
  rw [mul_selfDualEnd_eq hG hG', h6 0 0 rfl rfl, h6 0 1 rfl rfl, h6 1 0 rfl rfl,
    h6 1 1 rfl rfl] at h5
  have h8 := mul_rotation_nonneg (hd 1) (hpos 0 1 (by decide)) h₂
  have h9 := mul_rotation_nonneg (hd 3) (hpos 2 3 (by decide)) h7
  have h10 : 0 ≤ σ * (G₀ 3 3 * (A' x 3 2 * G₀ 3 3 - A' x 3 3 * G₀ 2 3) +
      G₀ 2 3 * (A' x 2 2 * G₀ 3 3 - A' x 2 3 * G₀ 2 3)) / G₀ 3 3 :=
    div_nonneg (by linarith [h7 (G₀ 3 3) (-G₀ 2 3)]) (hd 3).le
  have h11 : 0 < (Real.sqrt G₀.det)⁻¹ * (G₀ 0 0 * G₀ 1 1 - G₀ 0 1 * G₀ 0 1) :=
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 hG.det_pos)) (hpos 0 1 (by decide))
  linarith [mul_nonneg h11.le (h10.trans h9)]

end SingularInstanton
