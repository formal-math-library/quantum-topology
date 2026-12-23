/-
Moving a link with an unknotted great-circle component into position for a twist in a cylinder.
-/
import Canon.Lemmas.Analysis.SphereGeneralPosition
import Canon.Lemmas.Kirby.TwistLinking
import Canon.Lemmas.Knot.SphereRotation
import Canon.Lemmas.Knot.StereographicEquivalence

/-!
# Position of a link with respect to the great circle

A complex linear map `(z, w) ↦ (l (z - c w), d w)` of `ℂ²`, with `l > 0` and `d ≠ 0`, followed by
normalisation, keeps the complement of the great circle `w = 0` of the 3-sphere. A path of such
maps moves a link, whose component `k` is this circle, off the pole and close to the axis circle
`z = 0`.

## Main definitions and results

* `Kirby.shearPush`: the normalised complex linear map.
* `Kirby.exists_shearPush_path`: a path of maps that moves a link into position.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Real Manifold3.UnknotSurgery Knot.SphereTube

namespace Kirby

/-- The complex linear map `(z, w) ↦ (l (z - c w), d w)`. -/
def shearMap (l : ℝ) (c d : ℂ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ofCoords (l * (zCoord y - c * wCoord y)) (d * wCoord y)

/-- The complex linear map followed by normalisation to the unit sphere. -/
def shearPush (l : ℝ) (c d : ℂ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  ‖shearMap l c d y‖⁻¹ • shearMap l c d y

/-- The map commutes with multiplication by real scalars. -/
theorem shearMap_smul (l : ℝ) (c d : ℂ) (a : ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    shearMap l c d (a • y) = a • shearMap l c d y := by
  have h1 : zCoord (a • y) = a * zCoord y := by
    apply Complex.ext <;> simp [zCoord]
  have h2 : wCoord (a • y) = a * wCoord y := by
    apply Complex.ext <;> simp [wCoord]
  rw [shearMap, shearMap, h1, h2, Knot.euclidean_four_ext_iff]
  simp [ofCoords]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The inverse of the complex linear map. -/
theorem shearMap_shearMap {l : ℝ} (hl : l ≠ 0) (c : ℂ) {d : ℂ} (hd : d ≠ 0)
    (y : EuclideanSpace ℝ (Fin 4)) :
    shearMap l⁻¹ (-((l : ℂ) * c) / d) d⁻¹ (shearMap l c d y) = y := by
  conv_rhs => rw [← ofCoords_zCoord_wCoord y]
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
  rw [shearMap, shearMap, zCoord_ofCoords, wCoord_ofCoords, Complex.ofReal_inv]
  congr 1 <;> field_simp
  ring

/-- The complex linear map is injective. -/
theorem shearMap_ne_zero {l : ℝ} (hl : l ≠ 0) (c : ℂ) {d : ℂ} (hd : d ≠ 0)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) : shearMap l c d y ≠ 0 := fun h => hy <| by
  have h0 := shearMap_smul l⁻¹ (-((l : ℂ) * c) / d) d⁻¹ 0 0
  rw [zero_smul, zero_smul] at h0
  rw [← shearMap_shearMap hl c hd y, h, h0]

/-- The normalised maps take values in the unit sphere. -/
theorem norm_shearPush {l : ℝ} (hl : l ≠ 0) (c : ℂ) {d : ℂ} (hd : d ≠ 0)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) : ‖shearPush l c d y‖ = 1 := by
  rw [shearPush, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (shearMap_ne_zero hl c hd hy))]

/-- The normalised maps are undone by the normalised inverse maps on the unit sphere. -/
theorem shearPush_shearPush {l : ℝ} (hl : l ≠ 0) (c : ℂ) {d : ℂ} (hd : d ≠ 0)
    {y : EuclideanSpace ℝ (Fin 4)}
    (hy : ‖y‖ = 1) : shearPush l⁻¹ (-((l : ℂ) * c) / d) d⁻¹ (shearPush l c d y) = y := by
  have hpos : 0 < ‖shearMap l c d y‖ := norm_pos_iff.2
    (shearMap_ne_zero hl c hd (norm_ne_zero_iff.1 (hy ▸ one_ne_zero)))
  rw [shearPush, shearPush, shearMap_smul, shearMap_shearMap hl c hd, norm_smul, hy,
    mul_one, smul_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  rw [inv_inv, mul_inv_cancel₀ hpos.ne', one_smul]

/-- The second coordinate of the image under a normalised map. -/
theorem wCoord_shearPush (l : ℝ) (c d : ℂ) (y : EuclideanSpace ℝ (Fin 4)) :
    wCoord (shearPush l c d y) = (‖shearMap l c d y‖⁻¹ : ℝ) * (d * wCoord y) := by
  apply Complex.ext <;> simp [shearPush, wCoord, shearMap, ofCoords]

/-- The normalised maps depend smoothly on the parameters and the point. -/
theorem contDiffAt_shearPush {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : F → ℝ}
    {c d : F → ℂ} {y : F → EuclideanSpace ℝ (Fin 4)} {x : F} (hl : ContDiffAt ℝ ∞ l x)
    (hc : ContDiffAt ℝ ∞ c x)
    (hd : ContDiffAt ℝ ∞ d x) (hy : ContDiffAt ℝ ∞ y x) (hl0 : l x ≠ 0) (hd0 : d x ≠ 0)
    (hy0 : y x ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => shearPush (l q) (c q) (d q) (y q)) x := by
  have hcoord : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun q => y q i) x := fun i =>
    contDiffAt_euclidean.1 hy i
  have hz : ContDiffAt ℝ ∞ (fun q => zCoord (y q)) x :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x ((hcoord 0).prodMk (hcoord 1))
  have hw' : ContDiffAt ℝ ∞ (fun q => wCoord (y q)) x :=
    Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x ((hcoord 2).prodMk (hcoord 3))
  have h1 : ContDiffAt ℝ ∞ (fun q => (l q : ℂ) * (zCoord (y q) - c q * wCoord (y q))) x :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x hl).mul (hz.sub (hc.mul hw'))
  have h2 : ContDiffAt ℝ ∞ (fun q => d q * wCoord (y q)) x := hd.mul hw'
  have hm : ContDiffAt ℝ ∞ (fun q => shearMap (l q) (c q) (d q) (y q)) x := by
    rw [contDiffAt_euclidean]
    intro j
    fin_cases j
    · exact Complex.reCLM.contDiff.contDiffAt.comp x h1
    · exact Complex.imCLM.contDiff.contDiffAt.comp x h1
    · exact Complex.reCLM.contDiff.contDiffAt.comp x h2
    · exact Complex.imCLM.contDiff.contDiffAt.comp x h2
  have hne := shearMap_ne_zero hl0 (c x) hd0 hy0
  exact ((hm.norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).smul hm

variable {m n : ℕ} {M : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {k : Fin m}

/-- A component other than the great circle stays off it. -/
theorem wCoord_component_ne_zero
    (hk : ∀ t, (M k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0]) {j : Fin m}
    (hj : j ≠ k) (t : ℝ) :
    wCoord (M j t) ≠ 0 := fun h => by
  obtain ⟨s, hs⟩ := exists_eq_cos_sin_of_norm_eq_one (mem_sphere_zero_iff_norm.1 (M j t).2)
    (congrArg Complex.re h) (congrArg Complex.im h)
  exact hj (M.injective (Subtype.ext (hs.trans (hk s).symm))).1

/-- A component other than the great circle keeps a positive distance from it. -/
theorem exists_pos_le_normSq_wCoord
    (hk : ∀ t, (M k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0]) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j ≠ k, ∀ t, δ ≤ ‖wCoord (M j t)‖ ^ 2 := by
  classical
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  have hone : ∀ j, ∃ δ : ℝ, 0 < δ ∧ (j ≠ k → ∀ t, δ ≤ ‖wCoord (M j t)‖ ^ 2) := fun j => by
    by_cases hj : j = k
    · exact ⟨1, one_pos, fun h => absurd hj h⟩
    · have hc : Continuous fun t => ‖wCoord (M j t)‖ ^ 2 := by
        have h := (M.contDiff_coe_sphere j).continuous
        have h' : Continuous fun t => wCoord (M j t) :=
          Complex.equivRealProdCLM.symm.continuous.comp
            ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp h)).prodMk
              ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp h))
        exact h'.norm.pow 2
      have hper : Function.Periodic (fun t => ‖wCoord (M j t)‖ ^ 2) (2 * π) := fun t =>
        congrArg (fun x : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => ‖wCoord x‖ ^ 2)
            (M.periodic j t)
      obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.2 (by positivity : (0 : ℝ) ≤ 2 * π)) hc.continuousOn
      refine ⟨_, sq_pos_of_pos (norm_pos_iff.2 (wCoord_component_ne_zero hk hj s)),
        fun _ t => ?_⟩
      obtain ⟨t', ht', he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos t
      exact le_of_le_of_eq (hs (Set.Ico_subset_Icc_self ht')) he.symm
  choose δ hδ hle using hone
  refine ⟨Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ δ, (Finset.lt_inf'_iff _).2 fun j _ => hδ j,
    fun j hj t => le_trans (Finset.inf'_le _ (Finset.mem_univ j)) (hle j hj t)⟩

/-- **The path of maps.** Let the component `k` of a link of the 3-sphere be the great circle
`t ↦ (cos t, sin t, 0, 0)`. A path of normalised complex linear maps from the identity moves the
other components off the pole and to points whose second coordinate has a squared modulus above
`5 / 9`. -/
theorem exists_shearPush_path
    (hk : ∀ t, (M k t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0]) :
    ∃ (l : ℝ → ℝ) (c d : ℝ → ℂ), ContDiff ℝ ∞ l ∧ ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ d ∧
      (∀ u, l u ≠ 0) ∧ (∀ u, d u ≠ 0) ∧
      (∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ = 1 → shearPush (l 0) (c 0) (d 0) y = y) ∧
      ∀ j ≠ k, ∀ t, shearPush (l 1) (c 1) (d 1) (M j t) ≠ Knot.spherePole ∧
        5 / 9 < ‖wCoord (shearPush (l 1) (c 1) (d 1) (M j t))‖ ^ 2 := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_normSq_wCoord hk
  obtain ⟨q, hq1, hq2, hq⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := fun j t => (M j t : EuclideanSpace ℝ (Fin 4)))
    (fun j => (M.contDiff_coe_sphere j).of_le (by simp))
    (by simp) (x := EuclideanSpace.single 2 1) (by simp) (by norm_num : (0 : ℝ) < 1 / 2)
  have hqw : wCoord q ≠ 0 := fun h => by
    have h1 : |q 2 - 1| ≤ dist q (EuclideanSpace.single 2 1) := by
      rw [dist_eq_norm]
      have h2 := PiLp.norm_apply_le (q - EuclideanSpace.single 2 1) 2
      rwa [Real.norm_eq_abs, PiLp.sub_apply,
        show (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 4)) 2 = 1 by simp] at h2
    rw [show q 2 = 0 from congrArg Complex.re h] at h1
    norm_num at h1
    linarith
  set c₀ : ℂ := zCoord q / wCoord q
  set b : ℝ := π / 2 - Complex.arg (wCoord q)
  set lam : ℝ := √(δ / 2) / (1 + ‖c₀‖) with hlam
  have hlam0 : 0 < lam := div_pos (sqrt_pos.2 (half_pos hδ)) (by positivity)
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  let l : ℝ → ℝ := fun u => 1 + σ u * (lam - 1)
  let c : ℝ → ℂ := fun u => (σ u : ℂ) * c₀
  let d : ℝ → ℂ := fun u => Complex.exp ((σ u * b : ℝ) * Complex.I)
  have hl : ∀ u, l u ≠ 0 := fun u => ne_of_gt <| by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    simp only [l, σ]
    rcases le_total 1 lam with h | h <;> nlinarith
  have hd : ∀ u, d u ≠ 0 := fun u => Complex.exp_ne_zero _
  have h1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  refine ⟨l, c, d, contDiff_const.add (hσ.mul contDiff_const),
    (Complex.ofRealCLM.contDiff.comp hσ).mul contDiff_const, Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (hσ.mul contDiff_const)).mul contDiff_const), hl, hd,
    fun y hy => ?_, fun j hj t => ⟨fun h => ?_, ?_⟩⟩
  · have hm : shearMap (l 0) (c 0) (d 0) y = y := by
      simp [shearMap, l, c, d, σ, Real.smoothTransition.zero_of_nonpos, ofCoords_zCoord_wCoord]
    rw [shearPush, hm, hy, inv_one, one_smul]
  · -- only `q` goes to the pole
    have hpole : shearPush (l 1) (c 1) (d 1) q = Knot.spherePole := by
      have hm : shearMap (l 1) (c 1) (d 1) q = ofCoords 0 (‖wCoord q‖ * Complex.I) := by
        have e1 : zCoord q - c 1 * wCoord q = 0 := by
          simp only [c, c₀, h1, Complex.ofReal_one, one_mul, div_mul_cancel₀ _ hqw, sub_self]
        have e2 : d 1 * wCoord q = ‖wCoord q‖ * Complex.I := by
          conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (wCoord q)]
          rw [mul_left_comm]
          congr 1
          rw [← Complex.exp_add, h1, one_mul, ← add_mul, ← Complex.ofReal_add,
            show b + Complex.arg (wCoord q) = π / 2 by simp [b]]
          simp [Complex.exp_mul_I]
        rw [shearMap, e1, e2, mul_zero]
      have hn : ‖shearMap (l 1) (c 1) (d 1) q‖ = ‖wCoord q‖ := by
        rw [hm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq,
          zCoord_ofCoords, wCoord_ofCoords]
        simp
      rw [shearPush, hn, hm, Knot.euclidean_four_ext_iff]
      simp [ofCoords, Knot.spherePole, inv_mul_cancel₀ (norm_ne_zero_iff.2 hqw)]
    refine hq j ⟨t, ?_⟩
    show (M j t : EuclideanSpace ℝ (Fin 4)) = q
    rw [← shearPush_shearPush (hl 1) (c 1) (hd 1) (mem_sphere_zero_iff_norm.1 (M j t).2), h,
      ← hpole]
    exact shearPush_shearPush (hl 1) _ (hd 1) hq1
  · -- the other components are near the axis circle
    set y : EuclideanSpace ℝ (Fin 4) :=
        ((M j t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) with hy
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 (M j t).2
    have hne := norm_ne_zero_iff.2 (shearMap_ne_zero (hl 1) (c 1) (hd 1)
      (norm_ne_zero_iff.1 (hy1 ▸ one_ne_zero)))
    have hdn : ‖d 1‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hA : ‖shearMap (l 1) (c 1) (d 1) y‖ ^ 2 =
        lam ^ 2 * ‖zCoord y - c₀ * wCoord y‖ ^ 2 + ‖wCoord y‖ ^ 2 := by
      rw [shearMap, norm_sq_eq, zCoord_ofCoords, wCoord_ofCoords, norm_mul, norm_mul, hdn,
        Complex.norm_real, mul_pow]
      simp [l, c, h1, sq_abs]
    have hone : ‖zCoord y‖ ^ 2 + ‖wCoord y‖ ^ 2 = 1 := by
      rw [← norm_sq_eq, hy1, one_pow]
    have hz : ‖zCoord y‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith)
    have hwy : ‖wCoord y‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (by nlinarith)
    have hdiff : lam * ‖zCoord y - c₀ * wCoord y‖ ≤ √(δ / 2) := by
      have hb : ‖zCoord y - c₀ * wCoord y‖ ≤ 1 + ‖c₀‖ := by
        refine (norm_sub_le _ _).trans (add_le_add hz ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hwy
      calc lam * ‖zCoord y - c₀ * wCoord y‖ ≤ lam * (1 + ‖c₀‖) :=
            mul_le_mul_of_nonneg_left hb hlam0.le
        _ = √(δ / 2) := div_mul_cancel₀ _ (by positivity)
    have hsq : lam ^ 2 * ‖zCoord y - c₀ * wCoord y‖ ^ 2 ≤ δ / 2 := by
      rw [← mul_pow, ← Real.sq_sqrt (half_pos hδ).le]
      exact pow_le_pow_left₀ (mul_nonneg hlam0.le (norm_nonneg _)) hdiff 2
    have hwδ := hδle j hj t
    rw [← hy] at hwδ
    rw [wCoord_shearPush, norm_mul, norm_mul, hdn, one_mul, Complex.norm_real,
      norm_inv, norm_norm, mul_pow, inv_pow, inv_mul_eq_div,
      lt_div_iff₀ (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hne).symm), hA]
    nlinarith

end Kirby
