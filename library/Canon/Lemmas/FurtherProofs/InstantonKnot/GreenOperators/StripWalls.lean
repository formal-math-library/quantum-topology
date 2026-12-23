/-
Operators on a strip with walls in thin layers.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.ChangeInterval
import Canon.Lemmas.FloerAnalysis.SquareStrip.ThinWalls
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowClocks

/-!
# Walls of a strip

The operator `d/dt - i d/ds` on a strip around `[0, 1] × ℝ` may have walls in the thin layers off
`[0, 1] × ℝ`, which move slowly. It is invertible, and its inverse is near the one on `[0, 1] × ℝ`.

## Main definitions

* `FurtherProofs.InstantonKnot.IsSlowWall`: coefficients of a wall which moves slowly.
* `FurtherProofs.InstantonKnot.wallField m c`: the term with these coefficients.

## Main results

* `FurtherProofs.InstantonKnot.exists_isSlowTerm`: walls are slow terms.
* `FurtherProofs.InstantonKnot.exists_norm_timeDeriv_le`: bounds of solutions.
* `FurtherProofs.InstantonKnot.exists_isInvertible_clockOperator`: walls and clocks.
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace ComplexConjugate
open Set Filter MeasureTheory Complex
open FloerAnalysis

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- The coefficients `m` and `c` of a wall off `[0, 1] × ℝ`, with the derivatives `m'` and `c'` in
the time, which are small compared to them. -/
structure IsSlowWall (K κ r α β : ℝ) (B : Set ℝ) (m m' c c' : ℝ × ℝ →ᵇ ℝ) : Prop where
  isThinWall (t : ℝ) : IsThinWall K r α β B (timeSlice m t) (timeSlice c t)
  hasDerivAt_mass {s : ℝ} (hs : s ∈ Icc α β) (t : ℝ) :
    HasDerivAt (fun t => m (s, t)) (m' (s, t)) t
  hasDerivAt_shear {s : ℝ} (hs : s ∈ Icc α β) (t : ℝ) :
    HasDerivAt (fun t => c (s, t)) (c' (s, t)) t
  rate {s : ℝ} (hs : s ∈ Icc α β) (t : ℝ) :
    |m' (s, t)| + 2 * |c' (s, t)| ≤ κ * (|m (s, t)| + B.indicator (fun _ => K / r) s)

variable {d : ℕ} {K κ r α β : ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ} {B : Fin d → Set ℝ}

/-- The linear map of a wall as a linear function of the coefficients. -/
private def wallLinear (d : ℕ) : (Fin d → ℝ) × (Fin d → ℝ) →L[ℝ]
    EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun p := wallMap p.1 p.2
      map_add' p q := by
        ext a j
        simp only [wallMap_apply, add_apply, PiLp.add_apply, Prod.fst_add,
          Prod.snd_add, Pi.add_apply]
        push_cast
        ring
      map_smul' x p := by
        ext a j
        simp only [wallMap_apply, smul_apply, PiLp.smul_apply, Prod.smul_fst,
          Prod.smul_snd, Pi.smul_apply, real_smul, smul_eq_mul, RingHom.id_apply]
        push_cast
        ring }

private theorem continuous_wallMap (m c : Fin d → ℝ × ℝ →ᵇ ℝ) :
    Continuous fun p => wallMap (fun j => m j p) fun j => c j p := by
  have h1 : Continuous fun p => ((fun j => m j p, fun j => c j p) : (Fin d → ℝ) × (Fin d → ℝ)) := by
    fun_prop
  exact (wallLinear d).continuous.comp h1

private theorem norm_wallMap_le (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (p : ℝ × ℝ) :
    ‖wallMap (fun j => m j p) fun j => c j p‖ ≤ ‖wallLinear d‖ * (‖m‖ + ‖c‖) := by
  refine ((wallLinear d).le_opNorm (fun j => m j p, fun j => c j p)).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (Prod.norm_mk _ _).trans_le (max_le ?_ ?_)
  · exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      ((m j).norm_coe_le_norm p).trans (norm_le_pi_norm m j)).trans
        (le_add_of_nonneg_right (norm_nonneg _))
  · exact ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      ((c j).norm_coe_le_norm p).trans (norm_le_pi_norm c j)).trans
        (le_add_of_nonneg_left (norm_nonneg _))

/-- **The term of a wall** on the strip. -/
def wallField (m c : Fin d → ℝ × ℝ →ᵇ ℝ) :
    ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  .ofNormedAddCommGroup _ (continuous_wallMap m c) _ (norm_wallMap_le m c)

theorem wallField_apply (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (p : ℝ × ℝ) :
    wallField m c p = wallMap (fun j => m j p) fun j => c j p := rfl

/-- The terms of walls are symmetric. -/
theorem inner_wallMap (m c : Fin d → ℝ) (a b : EuclideanSpace ℂ (Fin d)) :
    ⟪wallMap m c a, b⟫ = ⟪a, wallMap m c b⟫ := by
  simp only [PiLp.inner_apply, wallMap_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.inner]
  simp
  ring

/-- The terms of walls are bounded by their coefficients. -/
theorem abs_inner_wallMap_le (m c : Fin d → ℝ) (a : EuclideanSpace ℂ (Fin d)) :
    |⟪a, wallMap m c a⟫| ≤ ∑ j, (|m j| + 2 * |c j|) * ‖a j‖ ^ 2 := by
  simp only [PiLp.inner_apply, wallMap_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 : ⟪a j, I * (m j * conj (a j) - 2 * c j * (a j).im)⟫ =
      m j * (2 * (a j).re * (a j).im) - 2 * c j * (a j).im ^ 2 := by
    simp only [Complex.inner]
    simp
    ring
  rw [h1, ← normSq_eq_norm_sq, normSq_apply, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
    · nlinarith [sq_nonneg ((a j).re + (a j).im)]
    · nlinarith [sq_nonneg ((a j).re - (a j).im)]
  · rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (sq_nonneg (a j).im)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a j).re]) (by positivity)

/-- Terms of walls have derivatives in the time. -/
private theorem IsSlowWall.hasDerivAt
    (h : ∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) {s : ℝ} (hs : s ∈ Icc α β)
    (t : ℝ) :
    HasDerivAt (fun t => wallField m c (s, t)) (wallField m' c' (s, t)) t := by
  have h1 : HasDerivAt (fun t => ((fun j => m j (s, t), fun j => c j (s, t)) :
      (Fin d → ℝ) × (Fin d → ℝ))) (fun j => m' j (s, t), fun j => c' j (s, t)) t :=
    (hasDerivAt_pi.2 fun j => (h j).hasDerivAt_mass hs t).prodMk
      (hasDerivAt_pi.2 fun j => (h j).hasDerivAt_shear hs t)
  exact (wallLinear d).hasFDerivAt.comp_hasDerivAt t h1

/-- Multiplication by symmetric maps is symmetric. -/
private theorem isSymmetric_sliceTerm (m c : Fin d → ℝ × ℝ →ᵇ ℝ) (t : ℝ) :
    (sliceTerm α β (wallField m c) t).toLinearMap.IsSymmetric := by
  intro f g
  change ⟪fibreMul (volume.restrict (Icc α β)) 2 (timeSlice (wallField m c) t) f, g⟫ =
    ⟪f, fibreMul (volume.restrict (Icc α β)) 2 (timeSlice (wallField m c) t) g⟫
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fibreMul (timeSlice (wallField m c) t) f,
    coeFn_fibreMul (timeSlice (wallField m c) t) g] with s h1 h2
  rw [h1, h2]
  exact inner_wallMap _ _ _ _

private theorem exists_isSlowTerm_one (d : ℕ) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    ∃ C > 0, ∀ ε > 0, ∃ L₀ > 0, ∀ {r L α β : ℝ} {B : Fin d → Set ℝ}
      {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}, 0 < r → L ≤ L₀ →
      α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) →
        IsSlowTerm (intervalInverse α β) (intervalInverse 0 1) C ε
          (sliceTerm α β (wallField m c)) (sliceTerm α β (wallField m' c')) := by
  obtain ⟨C, hC, h⟩ := exists_wall_le d hK
  let δ : ℝ := min 1 (1 / (4 * κ * C))
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : 4 * κ * C * δ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right 1 (1 / (4 * κ * C)))
      (show 0 ≤ 4 * κ * C by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h1
  refine ⟨√(2 * κ * C * δ⁻¹), by positivity, fun ε hε => ?_⟩
  refine ⟨min δ (min (1 / (4 * C)) (ε ^ 2 / (18 * C))), by positivity,
    fun {r L α β B m m' c c'} hr hL hα hβ hw => ?_⟩
  have hL0 : 0 ≤ L := by linarith [hα.1, hα.2]
  have hI : Icc 0 1 ⊆ Icc α β := Icc_subset_Icc hα.2 hβ.1
  have hL1 : L ≤ δ := hL.trans (min_le_left _ _)
  have hL2 : 4 * C * L ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left (hL.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (show 0 ≤ 4 * C by positivity)
    rwa [mul_one_div_cancel (by positivity)] at h1
  have hL3 : 18 * C * L ≤ ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hL.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (show 0 ≤ 18 * C by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h1
  have h1 (t : ℝ) := h (W := timeSlice (wallField m c) t) hr (hL1.trans hδ1) hα hβ
    (fun j => (hw j).isThinWall t) fun s _ => rfl
  refine ⟨hasDerivAt_sliceTerm fun s hs t => IsSlowWall.hasDerivAt hw hs t,
    isSymmetric_sliceTerm m c, fun t y => ?_, fun t y => ?_⟩
  · have h2 := (h1 t y).2 δ ⟨hδ, hδ1⟩ (κ⁻¹ • timeSlice (wallField m' c') t) (fun s hs => ?_)
      fun s hs a => ?_
    · rw [map_smul, smul_apply, inner_smul_right, abs_mul,
        abs_of_pos (inv_pos.2 hκ), inv_mul_le_iff₀ hκ] at h2
      refine (mul_le_mul_of_nonneg_left h2 zero_le_two).trans ?_
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h3 : 2 * κ * C * (L + δ) ≤ 1 := by
        refine le_trans ?_ hδ2
        have h4 : 0 ≤ κ * C := by positivity
        nlinarith
      have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖y + fibreMul (volume.restrict (Icc α β))
        2 (timeSlice (wallField m c) t) (intervalInverse α β y)‖)
      rw [one_mul] at h4
      refine le_trans (le_of_eq ?_) (add_le_add_left h4 _)
      ring
    · have h3 (j : Fin d) : m' j (s, t) = 0 ∧ c' j (s, t) = 0 := by
        have h4 := hasDerivAt_const t (0 : ℝ)
        exact ⟨((hw j).hasDerivAt_mass (hI hs) t).unique (h4.congr_of_eventuallyEq
          (.of_forall fun t => (((hw j).isThinWall t).page hs).1)),
          ((hw j).hasDerivAt_shear (hI hs) t).unique (h4.congr_of_eventuallyEq
            (.of_forall fun t => (((hw j).isThinWall t).page hs).2))⟩
      change κ⁻¹ • wallMap (fun j => m' j (s, t)) (fun j => c' j (s, t)) = 0
      ext a j
      simp [wallMap_apply, h3]
    · change |⟪a, κ⁻¹ • wallMap (fun j => m' j (s, t)) (fun j => c' j (s, t)) a⟫| ≤ _
      rw [inner_smul_right, abs_mul, abs_of_pos (inv_pos.2 hκ), inv_mul_le_iff₀ hκ, Finset.mul_sum]
      refine (abs_inner_wallMap_le _ _ a).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hw j).rate hs t) (sq_nonneg _)
  · have h2 := (h1 t y).1
    have h3 := norm_le_norm_add_norm_sub' (intervalInverse α β y) (intervalInverse 0 1
      (y + sliceTerm α β (wallField m c) t (intervalInverse α β y)))
    have h4 := norm_intervalInverse_le zero_le_one
      (y + sliceTerm α β (wallField m c) t (intervalInverse α β y))
    change ‖intervalInverse α β y - intervalInverse 0 1
      (y + sliceTerm α β (wallField m c) t (intervalInverse α β y))‖ ^ 2 ≤ C * (L *
        (‖y + sliceTerm α β (wallField m c) t (intervalInverse α β y)‖ ^ 2 +
          ‖intervalInverse α β y‖ ^ 2)) at h2
    set u := intervalInverse α β y
    set f := y + sliceTerm α β (wallField m c) t u
    set x := ‖u - intervalInverse 0 1 f‖
    have h5 : ‖u‖ ^ 2 ≤ 2 * x ^ 2 + 8 * ‖f‖ ^ 2 := by
      have h6 := pow_le_pow_left₀ (norm_nonneg u) (h3.trans (add_le_add_left h4 _)) 2
      nlinarith [sq_nonneg (2 * ‖f‖ - x)]
    refine le_of_sq_le_sq ?_ (by positivity)
    have h6 : 0 ≤ C * L := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    have h8 := mul_le_mul_of_nonneg_right hL2 (sq_nonneg x)
    have h9 := mul_le_mul_of_nonneg_right hL3 (sq_nonneg ‖f‖)
    nlinarith

/-- Parts of walls are walls. -/
private theorem IsSlowWall.smul {B : Set ℝ} {m m' c c' : ℝ × ℝ →ᵇ ℝ}
    (h : IsSlowWall K κ r α β B m m' c c') (hK : 0 ≤ K / r) (hκ : 0 ≤ κ) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : IsSlowWall K κ r α β B (τ • m) (τ • m') (τ • c) (τ • c') := by
  have hB (s : ℝ) : 0 ≤ B.indicator (fun _ => K / r) s := indicator_nonneg (fun _ _ => hK) s
  refine ⟨fun t => ⟨(h.isThinWall t).measurableSet, (h.isThinWall t).volume_le, fun hs => ?_,
    fun {s} hs => ?_, fun {s} hs => ?_, fun {s} hs => ?_⟩,
    fun hs t => (h.hasDerivAt_mass hs t).const_mul τ,
    fun hs t => (h.hasDerivAt_shear hs t).const_mul τ, fun {s} hs t => ?_⟩
  · have h1 := (h.isThinWall t).page hs
    simp only [timeSlice_apply] at h1
    simp [h1]
  · have h1 := (h.isThinWall t).left hs
    simp only [timeSlice_apply, BoundedContinuousFunction.coe_smul, smul_eq_mul] at h1 ⊢
    nlinarith [hB s, hτ.1, hτ.2]
  · have h1 := (h.isThinWall t).right hs
    simp only [timeSlice_apply, BoundedContinuousFunction.coe_smul, smul_eq_mul] at h1 ⊢
    nlinarith [hB s, hτ.1, hτ.2]
  · have h1 := (h.isThinWall t).shear hs
    simp only [timeSlice_apply, BoundedContinuousFunction.coe_smul, smul_eq_mul, abs_mul,
      abs_of_nonneg hτ.1] at h1 ⊢
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans h1
  · have h1 := h.rate hs t
    simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, abs_mul, abs_of_nonneg hτ.1]
    have h2 : τ * (κ * B.indicator (fun _ => K / r) s) ≤ κ * B.indicator (fun _ => K / r) s :=
      mul_le_of_le_one_left (mul_nonneg hκ (hB s)) hτ.2
    have h3 := mul_le_mul_of_nonneg_left h1 hτ.1
    linarith

private theorem smul_sliceTerm (τ : ℝ) (m c : Fin d → ℝ × ℝ →ᵇ ℝ) :
    τ • sliceTerm α β (wallField m c) = sliceTerm α β (wallField (τ • m) (τ • c)) := by
  have h1 : wallField (τ • m) (τ • c) = τ • wallField m c := by
    ext1 p
    exact (wallLinear d).map_smul τ (fun j => m j p, fun j => c j p)
  ext1 t
  rw [h1]
  exact (map_smul (fibreMul (volume.restrict (Icc α β)) 2) τ (timeSlice (wallField m c) t)).symm

/-- **Thin walls which move slowly** are slow terms, together with their parts. -/
theorem exists_isSlowTerm (d : ℕ) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) :
    ∃ C > 0, ∀ ε > 0, ∃ L₀ > 0, ∀ {r L α β : ℝ} {B : Fin d → Set ℝ}
      {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}, 0 < r → L ≤ L₀ →
      α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ∀ τ ∈ Icc (0 : ℝ) 1,
        IsSlowTerm (intervalInverse α β) (intervalInverse 0 1) C ε
          (τ • sliceTerm α β (wallField m c)) (τ • sliceTerm α β (wallField m' c')) := by
  obtain ⟨C, hC, h⟩ := exists_isSlowTerm_one d hK hκ
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨L₀, hL₀, h⟩ := h ε hε
  refine ⟨L₀, hL₀, fun {r L α β B m m' c c'} hr hL hα hβ hw τ hτ => ?_⟩
  rw [smul_sliceTerm, smul_sliceTerm]
  exact h hr hL hα hβ fun j => (hw j).smul (by positivity) hκ.le hτ

/-- **Solutions on a strip with thin walls**, in both directions of the time: their derivatives in
the time are bounded, and they are small off `[0, 1] × ℝ`. -/
theorem exists_norm_timeDeriv_le (d : ℕ) {K κ A : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ C, ∀ ε > 0, ∃ L₀ > 0, ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
      {u u' y : SquarePaths (IntervalFunctions d α β)} {σ : ℝ}, 0 < r → L ≤ L₀ →
      α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → (∀ t, ‖b t‖ ≤ A) →
      IsTimeDeriv u u' → (intervalInverse α β).compLpL 2 volume y = u → σ * σ = 1 →
        let f := σ • u' + (y + fibreMul volume 2 (sliceTerm α β (wallField m c) + b) u)
        ‖u'‖ ≤ ‖f‖ + C * ‖u‖ ∧ ‖u - (changeInterval 0 1 α β).compLpL 2 volume
          ((changeInterval α β 0 1).compLpL 2 volume u)‖ ≤ ε * (‖f‖ + ‖u‖) := by
  obtain ⟨C, hC, h⟩ := exists_isSlowTerm d hK hκ
  refine ⟨A + C, fun ε hε => ?_⟩
  obtain ⟨L₀, hL₀, h⟩ := h (ε / (2 * (2 + 2 * A + C))) (by positivity)
  refine ⟨L₀, hL₀, fun {r L α β B m m' c c' b u u' y σ} hr hL hα hβ hw hb hu hy hσ => ?_⟩
  have hI : Icc 0 1 ⊆ Icc α β := Icc_subset_Icc hα.2 hβ.1
  have hG := isSymmetric_intervalInverse (d := d) (show α < β by linarith [hα.2, hβ.1]) subset_rfl
  have h1 := h hr hL hα hβ hw 1 (by simp)
  have h2 : (changeInterval 0 1 α β : IntervalFunctions d 0 1 →L[ℝ] _) ∘L intervalInverse 0 1 ∘L
      changeInterval α β 0 1 = intervalInverse 0 1 :=
    ContinuousLinearMap.ext (changeInterval_intervalInverse hI)
  rw [one_smul, one_smul] at h1
  rw [← h2] at h1
  obtain ⟨h3, h4⟩ := h1.norm_timeDeriv_le hG hC.le (by positivity) hA
    (changeInterval_changeInterval hI) norm_changeInterval_le norm_changeInterval_le hb hu hy hσ
  refine ⟨h3, h4.trans_eq ?_⟩
  field_simp

/-- **Operators on a strip with clocks** stay invertible if walls are added in thin layers off the
strip `[0, 1] × ℝ`. The bounds of the solutions do not depend on the walls. -/
theorem exists_isInvertible_clockOperator (d : ℕ) {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ) (A : ℝ)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : ∃ C, ∃ L₀ > 0,
    ∀ {r L α β : ℝ} {B : Fin d → Set ℝ} {m m' c c' : Fin d → ℝ × ℝ →ᵇ ℝ}
      {b : ℝ →ᵇ IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β}
      {b' : ℝ →ᵇ IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
      {θ : SquarePaths (IntervalFunctions d 0 1) →L[ℝ] F}, 0 < r → L ≤ L₀ →
      α ∈ Icc (-L) 0 → β ∈ Icc 1 (1 + L) →
      (∀ j, IsSlowWall K κ r α β (B j) (m j) (m' j) (c j) (c' j)) → ‖θ‖ ≤ A → (∀ t, ‖b t‖ ≤ A) →
      (∀ t x, ‖changeInterval α β 0 1 (b t (changeInterval 0 1 α β x)) - b' t x‖ ≤ A * L * ‖x‖) →
      (clockOperator (timeGreen (intervalInverse 0 1)) b' θ).IsInvertible →
      (∀ x, ‖x‖ ≤ A * ‖clockOperator (timeGreen (intervalInverse 0 1)) b' θ x‖) →
        let T := clockOperator (timeGreen (intervalInverse α β)) (sliceTerm α β (wallField m c) + b)
          (θ ∘L (changeInterval α β 0 1).compLpL 2 volume)
        T.IsInvertible ∧ ∀ x, ‖timeGreen (intervalInverse α β) x‖ ≤ C * ‖T x‖ := by
  obtain ⟨C, hC, h⟩ := exists_isSlowTerm d hK hκ
  let A' : ℝ := max (max A C) 2
  have hA' : 2 ≤ A' := le_max_right _ _
  have hAA' : A ≤ A' := (le_max_left _ _).trans (le_max_left _ _)
  have hCA' : C ≤ A' := (le_max_right _ _).trans (le_max_left _ _)
  have hA0 : 0 < A' := by linarith
  obtain ⟨L₀, hL₀, h⟩ := h (1 / (60 * A' ^ 6)) (by positivity)
  refine ⟨20 * A' ^ 4, min L₀ (1 / (60 * A' ^ 7)), by positivity,
    fun {r L α β B m m' c c' b b' θ} hr hL hα hβ hw hθ hb hb' hT hTA => ?_⟩
  have hI : Icc 0 1 ⊆ Icc α β := Icc_subset_Icc hα.2 hβ.1
  have hαβ : α < β := by linarith [hα.2, hβ.1]
  have h1 : (changeInterval 0 1 α β : IntervalFunctions d 0 1 →L[ℝ] _) ∘L intervalInverse 0 1 ∘L
      changeInterval α β 0 1 = intervalInverse 0 1 :=
    ContinuousLinearMap.ext (changeInterval_intervalInverse hI)
  have h2 := h hr (hL.trans (min_le_left _ _)) hα hβ hw
  rw [← h1] at h2
  have h3 := IsSlowTerm.isInvertible_coprod (A := A') (N := (0 : (Fin 0 → ℝ) →L[ℝ] _)) h2
    (isSymmetric_intervalInverse hαβ subset_rfl) (isSymmetric_intervalInverse one_pos subset_rfl)
    (h1 ▸ isSymmetric_intervalInverse one_pos hI) (by linarith) (by positivity) ?_ hC.le hCA' ?_
    (changeInterval_changeInterval hI) norm_changeInterval_le norm_changeInterval_le
    (hθ.trans hAA') (fun t => (hb t).trans hAA') (fun t x => (hb' t x).trans ?_)
    (by rw [norm_zero]; exact hA0.le) (isInvertible_coprod_iff.2 hT) fun x => ?_
  · exact ⟨isInvertible_coprod_iff.1 h3.1, fun x => by simpa using h3.2 (x, 0)⟩
  · rw [mul_one_div_cancel (by positivity)]
  · refine ContinuousLinearMap.opNorm_le_bound _ hA0.le fun f => ?_
    refine (norm_intervalInverse_le zero_le_one f).trans ?_
    rw [sub_zero, mul_one]
    exact mul_le_mul_of_nonneg_right hA' (norm_nonneg _)
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hL0 : 0 ≤ L := by linarith [hα.1, hα.2]
    refine (mul_le_mul hAA' (hL.trans (min_le_right _ _)) hL0 hA0.le).trans_eq ?_
    field_simp
  · obtain ⟨x, y⟩ := x
    rw [Subsingleton.elim y 0, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    refine ((hTA x).trans (mul_le_mul_of_nonneg_right hAA' (norm_nonneg _))).trans_eq ?_
    simp

end FurtherProofs.InstantonKnot
