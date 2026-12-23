/-
The limit points of a real group whose cusped compact cover fills the half-plane.
-/
import Canon.Lemmas.Kleinian.GeometricallyFinite.BoundedParabolic
import Canon.Lemmas.Kleinian.FiniteArea.Escape
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere
import Canon.Lemmas.Kleinian.Uniformisation.Unique.Marking

/-!
# Radial points of a real group with a cusped compact cover

Let a group of real matrices have a compact set and finitely many horodiscs at parabolic points
whose translates cover the upper half-plane.  A ray to a point of the line which is no translate
of a cusp meets, arbitrarily far down, translates of the compact set enlarged by a segment of
each horocycle: when a horodisc contains a point of the ray, the ray leaves it below.  So such a
point is radial, and the others are bounded parabolic.

## Main results

* `Kleinian.Jordan.isRadialPoint_of_tendsto_axis`: points of a ray in translates of a compact set.
* `Kleinian.Jordan.exists_cusp_or_isRadialPoint_of_cover`: translates of cusps or radial points.
* `Kleinian.Jordan.isRadialPoint_or_isBoundedParabolicPoint_of_cover`: the points of the line.
-/

open Filter Topology Set Complex Hyperbolic
open UpperHalfPlane hiding I
open Kleinian.Uniformisation
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Jordan

/-- The diagonal matrix of `SL(2, ℝ)` that multiplies the half-plane by `s ^ 2`. -/
def dilation (s : ℝ) (hs : s ≠ 0) : SL(2, ℝ) :=
  ⟨!![s, 0; 0, s⁻¹], by simp [Matrix.det_fin_two, hs]⟩

/-- The entries of the complex matrix of a real one. -/
theorem complexMatrix_apply (A : SL(2, ℝ)) (i j : Fin 2) :
    complexMatrix A i j = (A i j : ℂ) :=
  rfl

/-- Complex matrices of products. -/
theorem complexMatrix_mul (A B : SL(2, ℝ)) :
    complexMatrix (A * B) = complexMatrix A * complexMatrix B :=
  map_mul (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ)) A B

/-- Complex matrices of inverses. -/
theorem complexMatrix_inv (A : SL(2, ℝ)) : complexMatrix A⁻¹ = (complexMatrix A)⁻¹ :=
  map_inv (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ)) A

/-- The entries of a dilation and of its inverse as complex matrices. -/
theorem dilation_apply (s : ℝ) (hs : s ≠ 0) :
    (complexMatrix (dilation s hs) 0 0 = s ∧ complexMatrix (dilation s hs) 0 1 = 0 ∧
      complexMatrix (dilation s hs) 1 0 = 0 ∧ complexMatrix (dilation s hs) 1 1 = (s : ℂ)⁻¹) ∧
    (complexMatrix (dilation s hs))⁻¹ 0 0 = (s : ℂ)⁻¹ ∧
      (complexMatrix (dilation s hs))⁻¹ 0 1 = 0 ∧
      (complexMatrix (dilation s hs))⁻¹ 1 0 = 0 ∧ (complexMatrix (dilation s hs))⁻¹ 1 1 = s := by
  have e : ((complexMatrix (dilation s hs)) : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(s : ℂ), 0; 0, (s : ℂ)⁻¹] := by
    ext i j
    fin_cases i <;> fin_cases j
    exacts [rfl, ofReal_zero, ofReal_zero, ofReal_inv s]
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, e]
  simp

/-- A real point of the sphere is carried by a real matrix to a real point. -/
theorem mapsTo_complexMatrix_realCircle (A : SL(2, ℝ)) :
    MapsTo (moebiusAtInfinity (complexMatrix A)) realCircle realCircle := by
  intro x hx
  rcases hx with rfl | ⟨z, hz, rfl⟩
  · rw [moebiusAtInfinity_infty_eq, spherePoint]
    split_ifs
    · exact infty_mem_realCircle
    · simp [complexMatrix_apply, div_im]
  · rw [moebiusAtInfinity_coe, spherePoint]
    split_ifs
    · exact infty_mem_realCircle
    · have hz' : z.im = 0 := hz
      simp [complexMatrix_apply, div_im, hz']

/-- Every point of the completed line is the image of `0` under a real matrix. -/
theorem exists_complexMatrix_zero_eq {ξ : OnePoint ℂ} (hξ : ξ ∈ realCircle) :
    ∃ g : SL(2, ℝ), moebiusAtInfinity (complexMatrix g) ((0 : ℂ) : OnePoint ℂ) = ξ := by
  rcases hξ with rfl | ⟨z, hz, rfl⟩
  · refine ⟨⟨!![0, -1; 1, 0], by simp⟩, (moebiusAtInfinity_zero_eq _).trans ?_⟩
    show spherePoint ((-1 : ℝ) : ℂ) ((0 : ℝ) : ℂ) = ∞
    simp [spherePoint]
  · refine ⟨⟨!![1, z.re; 0, 1], by simp⟩, (moebiusAtInfinity_zero_eq _).trans ?_⟩
    show spherePoint (z.re : ℂ) ((1 : ℝ) : ℂ) = _
    have e : (z.re : ℂ) = z := Complex.ext rfl (by simpa using (show z.im = 0 from hz).symm)
    simp [spherePoint, e]

/-- The point on the geodesic above `0` in coordinates `g`. -/
def rayPoint (g : SL(2, ℝ)) (t : ℝ) (ht : 0 < t) : ℍ :=
  g • UpperHalfPlane.mk (t * I) (by simpa using ht)

/-- The height of a point of a ray in coordinates. -/
theorem im_rayPoint (B : SL(2, ℝ)) {t : ℝ} (ht : 0 < t) :
    (rayPoint B t ht).im = t / ((B 1 0 * t) ^ 2 + B 1 1 ^ 2) := by
  rw [rayPoint, UpperHalfPlane.im, UpperHalfPlane.coe_specialLinearGroup_apply, div_im]
  have hdet := B.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp [normSq_apply]
  rw [← sq, ← sq, ← sub_div]
  congr 1
  · linear_combination t * hdet
  · ring

/-- The entries of a real matrix carrying `i` into a compact set of the half-plane are bounded. -/
theorem exists_sq_entries_le {L : Set ℍ} (hL : IsCompact L) :
    ∃ C, ∀ A : SL(2, ℝ), A • UpperHalfPlane.I ∈ L → ∀ i j, A i j ^ 2 ≤ C := by
  obtain ⟨C, hC⟩ := (hL.image (Real.continuous_cosh.comp
    ((continuous_const (y := UpperHalfPlane.I)).dist continuous_id))).bddAbove
  refine ⟨2 * C, fun A hA i j => ?_⟩
  have h : Real.cosh (dist UpperHalfPlane.I (A • UpperHalfPlane.I)) ≤ C :=
    hC ⟨_, hA, rfl⟩
  rw [FiniteArea.cosh_dist_smul_I] at h
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    linarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1), sq_nonneg (A 1 0), sq_nonneg (A 1 1)]

/-- **Radial points.** If translates of a compact set of the half-plane meet the ray to a point of
the line arbitrarily far down, the point is radial. -/
theorem isRadialPoint_of_tendsto_axis {Γ : Subgroup SL(2, ℂ)} {L : Set ℍ} (hL : IsCompact L)
    {g : SL(2, ℝ)} {γ : ℕ → SL(2, ℝ)} {t : ℕ → ℝ} (ht : ∀ n, 0 < t n)
    (htn : Tendsto t atTop (𝓝 0)) (hγ : ∀ n, complexMatrix (γ n) ∈ Γ)
    (hmem : ∀ n, γ n • rayPoint g (t n) (ht n) ∈ L) :
    IsRadialPoint Γ (moebiusAtInfinity (complexMatrix g) ((0 : ℂ) : OnePoint ℂ)) := by
  set s : ℕ → ℝ := fun n => Real.sqrt (t n)
  have hs : ∀ n, s n ≠ 0 := fun n => (Real.sqrt_pos.2 (ht n)).ne'
  set h : ℕ → SL(2, ℝ) := fun n => γ n * g * dilation (s n) (hs n) with hh
  have hI : ∀ n, h n • UpperHalfPlane.I ∈ L := fun n => by
    have e : dilation (s n) (hs n) • UpperHalfPlane.I =
        UpperHalfPlane.mk (t n * I) (by simpa using ht n) := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp [dilation]
      rw [mul_right_comm, ← ofReal_mul, Real.mul_self_sqrt (ht n).le]
    simpa [hh, mul_smul, rayPoint, e] using hmem n
  obtain ⟨C, hC⟩ := exists_sq_entries_le hL
  set v : ℕ → Fin 2 → Fin 2 → ℝ := fun n i j => h n i j
  have hbdd : ∀ n, v n ∈ Metric.closedBall (0 : Fin 2 → Fin 2 → ℝ) (Real.sqrt C) := fun n => by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact fun i => (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
      Real.abs_le_sqrt (hC _ (hI n) i j)
  obtain ⟨N, -, φ, hφ, hlim⟩ := (isCompact_closedBall _ _).tendsto_subseq hbdd
  have hN : ∀ i j, Tendsto (fun n => (h (φ n) i j : ℂ)) atTop (𝓝 (N i j : ℂ)) := fun i j =>
    (continuous_ofReal.tendsto _).comp ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i)) j)
  have hdet : (N 0 0 : ℂ) * N 1 1 - N 0 1 * N 1 0 = 1 := by
    refine tendsto_nhds_unique (((hN 0 0).mul (hN 1 1)).sub ((hN 0 1).mul (hN 1 0)))
      (tendsto_const_nhds.congr fun n => ?_)
    have := (h (φ n)).det_coe
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this.symm
  have hent : ∀ n i j, complexMatrix (h n) i j = (h n i j : ℂ) := fun n i j => rfl
  have hcol : ∀ y n, moebiusAtInfinity (complexMatrix (γ n)) (moebiusAtInfinity (complexMatrix g) y)
      = moebiusAtInfinity (complexMatrix (h n))
        (moebiusAtInfinity (complexMatrix (dilation (s n) (hs n)))⁻¹ y) := fun y n => by
    simp only [hh]
    rw [complexMatrix_mul, complexMatrix_mul, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
      moebiusAtInfinity_apply_inv]
  have hdil : ∀ n (w : ℂ),
      moebiusAtInfinity (complexMatrix (dilation (s n) (hs n))) ((0 : ℂ) : OnePoint ℂ) =
        ((0 : ℂ) : OnePoint ℂ) ∧
      moebiusAtInfinity (complexMatrix (dilation (s n) (hs n)))⁻¹ (w : OnePoint ℂ) =
        ((w / t n : ℂ) : OnePoint ℂ) ∧
      moebiusAtInfinity (complexMatrix (dilation (s n) (hs n)))⁻¹ ∞ = ∞ := fun n w => by
    have hsn : (s n : ℂ) ≠ 0 := ofReal_ne_zero.2 (hs n)
    have hst : (s n : ℂ) * s n = t n := by exact_mod_cast Real.mul_self_sqrt (ht n).le
    obtain ⟨⟨-, d01, -, d11⟩, i00, i01, i10, i11⟩ := dilation_apply (s n) (hs n)
    refine ⟨?_, ?_, ?_⟩
    · simp [moebiusAtInfinity_coe, spherePoint, d01, d11, hsn]
    · simp [moebiusAtInfinity_coe, spherePoint, i00, i01, i10, i11, hsn, ← hst]
      field_simp
    · simp [moebiusAtInfinity_infty_eq, spherePoint, i10]
  refine ⟨fun n => complexMatrix (γ (φ n)), spherePoint (N 0 1) (N 1 1),
    spherePoint (N 0 0) (N 1 0), fun e => ?_, fun n => hγ _, ?_, fun y hy => ?_⟩
  · have h11 : (N 1 1 : ℂ) = 0 → (N 0 1 : ℂ) ≠ 0 := fun a b => by simp [a, b] at hdet
    unfold spherePoint at e
    split_ifs at e with a b b
    · simp [a, b] at hdet
    · exact OnePoint.infty_ne_coe _ e
    · exact OnePoint.coe_ne_infty _ e
    · rw [OnePoint.coe_eq_coe, div_eq_div_iff a b] at e
      exact one_ne_zero (hdet ▸ by linear_combination -e : (1 : ℂ) = 0)
  · refine (tendsto_spherePoint (hN 0 1) (hN 1 1) fun a b => by simp [a, b] at hdet).congr
      fun n => ?_
    rw [hcol]
    have e := moebiusAtInfinity_inv_apply (complexMatrix (dilation (s (φ n)) (hs _)))
      ((0 : ℂ) : OnePoint ℂ)
    rw [(hdil (φ n) 0).1] at e
    rw [e, moebiusAtInfinity_zero_eq, hent, hent]
  · obtain ⟨w, rfl⟩ : ∃ w, moebiusAtInfinity (complexMatrix g) w = y :=
      ⟨_, moebiusAtInfinity_apply_inv _ y⟩
    simp only [hcol]
    induction w using OnePoint.rec with
    | infty =>
      simp only [(hdil _ 0).2.2, moebiusAtInfinity_infty_eq, hent]
      exact tendsto_spherePoint (hN 0 0) (hN 1 0) fun a b => by simp [a, b] at hdet
    | coe w =>
      have hw : w ≠ 0 := fun e => hy (by rw [e])
      simp only [(hdil _ w).2.1, moebiusAtInfinity_coe, hent]
      have ht0 : Tendsto (fun n => (t (φ n) : ℂ) / w) atTop (𝓝 0) := by
        have := ((continuous_ofReal.tendsto _).comp (htn.comp hφ.tendsto_atTop)).div_const w
        simpa using this
      refine ((tendsto_spherePoint (u := fun n => (h (φ n) 0 0 : ℂ) + h (φ n) 0 1 * (t (φ n) / w))
        (v := fun n => (h (φ n) 1 0 : ℂ) + h (φ n) 1 1 * (t (φ n) / w))
        (by simpa using (hN 0 0).add ((hN 0 1).mul ht0))
        (by simpa using (hN 1 0).add ((hN 1 1).mul ht0)) fun a b => by
          simp [a, b] at hdet).congr fun n => ?_)
      have htn' : (t (φ n) : ℂ) ≠ 0 := ofReal_ne_zero.2 (ht _).ne'
      conv_lhs => rw [← spherePoint_mul (div_ne_zero hw htn')]
      congr 1 <;> field_simp

/-- A translation in coordinates is iterated by integers. -/
theorem zpow_apply_of_translation {M τ : SL(2, ℂ)}
    (hτ : ∀ z : ℂ, moebiusAtInfinity τ (moebiusAtInfinity M z) =
      moebiusAtInfinity M ((z + 1 : ℂ) : OnePoint ℂ)) (k : ℤ) (z : ℂ) :
    moebiusAtInfinity (τ ^ k) (moebiusAtInfinity M z) =
      moebiusAtInfinity M ((z + k : ℂ) : OnePoint ℂ) := by
  induction k generalizing z with
  | zero => simp [moebiusAtInfinity]
  | succ i ih =>
    rw [zpow_add_one, moebiusAtInfinity_mul, hτ, ih]
    push_cast
    ring_nf
  | pred i ih =>
    rw [zpow_sub_one, moebiusAtInfinity_mul,
      show z = (z - 1) + 1 by ring, ← hτ, moebiusAtInfinity_inv_apply, ih]
    push_cast
    ring_nf

/-- **Cusps or radial points**: a point of the line which is no translate of a cusp is radial. -/
theorem exists_cusp_or_isRadialPoint_of_cover {Γ : Subgroup SL(2, ℂ)}
    (hreal : ∀ γ ∈ Γ, ∃ a : SL(2, ℝ), complexMatrix a = γ) {K : Set ℍ} (hK : IsCompact K)
    {κ : Type*} [Finite κ] (M : κ → SL(2, ℝ)) (τ : κ → SL(2, ℂ)) {Y : ℝ} (hY : 0 < Y)
    (hτ : ∀ j, τ j ∈ Γ ∧ (τ j : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (τ j) (moebiusAtInfinity (complexMatrix (M j)) ∞) =
        moebiusAtInfinity (complexMatrix (M j)) ∞ ∧
      ∀ z : ℂ, moebiusAtInfinity (τ j) (moebiusAtInfinity (complexMatrix (M j)) z) =
        moebiusAtInfinity (complexMatrix (M j)) ((z + 1 : ℂ) : OnePoint ℂ))
    (hcov : ∀ w : ℍ, ∃ a : SL(2, ℝ), complexMatrix a ∈ Γ ∧
      (a • w ∈ K ∨ ∃ j, Y ≤ ((M j)⁻¹ • a • w).im))
    {ξ : OnePoint ℂ} (hξ : ξ ∈ realCircle) :
    (∃ j, ∃ γ ∈ Γ, moebiusAtInfinity γ (moebiusAtInfinity (complexMatrix (M j)) ∞) = ξ) ∨
      IsRadialPoint Γ ξ := by
  refine or_iff_not_imp_left.2 fun hcusp => ?_
  push Not at hcusp
  obtain ⟨g, rfl⟩ := exists_complexMatrix_zero_eq hξ
  set seg : κ → Set ℍ := fun j => (fun r : Icc (0 : ℝ) 1 =>
    M j • UpperHalfPlane.mk (r + Y * I) (by simpa using hY)) '' univ
  set L := K ∪ ⋃ j, seg j
  have hL : IsCompact L := hK.union (isCompact_iUnion fun j => isCompact_univ.image
    ((continuous_const_smul (M j)).comp
      (UpperHalfPlane.isEmbedding_coe.continuous_iff.2 (by fun_prop))))
  have key : ∀ t : ℝ, ∀ ht : 0 < t, ∃ s, ∃ hs : 0 < s, s ≤ t ∧ ∃ a : SL(2, ℝ),
      complexMatrix a ∈ Γ ∧ a • rayPoint g s hs ∈ L := by
    intro t ht
    obtain ⟨a, ha, hw | ⟨j, hj⟩⟩ := hcov (rayPoint g t ht)
    · exact ⟨t, ht, le_rfl, a, ha, Or.inl hw⟩
    set B := (M j)⁻¹ * a * g with hB
    have hray : ∀ s, ∀ hs : 0 < s, (M j)⁻¹ • a • rayPoint g s hs = rayPoint B s hs := fun s hs => by
      simp [rayPoint, hB, mul_smul]
    have hd : B 1 1 ≠ 0 := fun e => by
      refine hcusp j (complexMatrix a)⁻¹ (inv_mem ha) ?_
      have h0 : moebiusAtInfinity (complexMatrix B) ((0 : ℂ) : OnePoint ℂ) = ∞ := by
        simp [moebiusAtInfinity_zero_eq, spherePoint, complexMatrix_apply, e]
      rw [← h0, hB, complexMatrix_mul, complexMatrix_mul, moebiusAtInfinity_mul,
        moebiusAtInfinity_mul, complexMatrix_inv,
        moebiusAtInfinity_apply_inv, moebiusAtInfinity_inv_apply]
    rw [hray, im_rayPoint] at hj
    set F : ℝ → ℝ := fun s => s / ((B 1 0 * s) ^ 2 + B 1 1 ^ 2)
    have hden : ∀ s : ℝ, (B 1 0 * s) ^ 2 + B 1 1 ^ 2 ≠ 0 := fun s => by positivity
    obtain ⟨s, hs, hsY⟩ := intermediate_value_Icc ht.le (f := F)
      (continuousOn_id.div (by fun_prop) fun s _ => hden s)
      ⟨show F 0 ≤ Y by simpa [F] using hY.le, hj⟩
    have hs0 : 0 < s := hs.1.lt_of_ne fun e => by
      subst e; simp [F] at hsY; linarith
    have him : (rayPoint B s hs0).im = Y := (im_rayPoint B hs0).trans hsY
    set z := rayPoint B s hs0
    obtain ⟨b, hb⟩ := hreal (τ j ^ (-⌊z.re⌋)) (zpow_mem (hτ j).1 _)
    refine ⟨s, hs0, hs.2, b * a,
      by rw [complexMatrix_mul, hb]; exact mul_mem (zpow_mem (hτ j).1 _) ha,
      Or.inr (mem_iUnion.2 ⟨j, ⟨⟨z.re - ⌊z.re⌋, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
        trivial, ?_⟩⟩)⟩
    have e1 : a • rayPoint g s hs0 = M j • z := by
      rw [show z = (M j)⁻¹ • a • rayPoint g s hs0 from (hray s hs0).symm, smul_inv_smul]
    rw [mul_smul, e1]
    apply UpperHalfPlane.ext
    refine OnePoint.coe_injective ?_
    rw [← moebiusAtInfinity_complexMatrix, ← moebiusAtInfinity_complexMatrix, hb,
      ← moebiusAtInfinity_complexMatrix, zpow_apply_of_translation (hτ j).2.2.2]
    congr 2
    apply Complex.ext <;> simp [← him, sub_eq_add_neg]
  choose s hs hle a ha hmem using fun n : ℕ => key (1 / (n + 1)) (by positivity)
  exact (isRadialPoint_of_tendsto_axis hL hs (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hs n).le) hle) ha hmem)

/-- **Radial or bounded parabolic**: a real group whose translates of a compact set and of
finitely many horodiscs at parabolic points cover the half-plane has only such points on the
completed line. -/
theorem isRadialPoint_or_isBoundedParabolicPoint_of_cover {Γ : Subgroup SL(2, ℂ)}
    (hreal : ∀ γ ∈ Γ, ∃ a : SL(2, ℝ), complexMatrix a = γ) {K : Set ℍ} (hK : IsCompact K)
    {κ : Type*} [Finite κ] (M : κ → SL(2, ℝ)) (τ : κ → SL(2, ℂ)) {Y : ℝ} (hY : 0 < Y)
    (hτ : ∀ j, τ j ∈ Γ ∧ (τ j : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (τ j) (moebiusAtInfinity (complexMatrix (M j)) ∞) =
        moebiusAtInfinity (complexMatrix (M j)) ∞ ∧
      ∀ z : ℂ, moebiusAtInfinity (τ j) (moebiusAtInfinity (complexMatrix (M j)) z) =
        moebiusAtInfinity (complexMatrix (M j)) ((z + 1 : ℂ) : OnePoint ℂ))
    (hcov : ∀ w : ℍ, ∃ a : SL(2, ℝ), complexMatrix a ∈ Γ ∧
      (a • w ∈ K ∨ ∃ j, Y ≤ ((M j)⁻¹ • a • w).im))
    {ξ : OnePoint ℂ} (hξ : ξ ∈ realCircle) :
    IsRadialPoint Γ ξ ∨ IsBoundedParabolicPoint Γ realCircle ξ := by
  have hinv : ∀ γ ∈ Γ, moebiusAtInfinity γ '' realCircle = realCircle := by
    have h : ∀ γ ∈ Γ, MapsTo (moebiusAtInfinity γ) realCircle realCircle := fun γ hγ => by
      obtain ⟨a, rfl⟩ := hreal γ hγ
      exact mapsTo_complexMatrix_realCircle a
    exact fun γ hγ => (h γ hγ).image_subset.antisymm fun x hx =>
      ⟨_, h γ⁻¹ (inv_mem hγ) hx, moebiusAtInfinity_apply_inv γ x⟩
  rcases exists_cusp_or_isRadialPoint_of_cover hreal hK M τ hY hτ hcov hξ with
    ⟨j, γ, hγ, rfl⟩ | hrad
  · obtain ⟨hτΓ, hpar, hfix, htr⟩ := hτ j
    set C := complexMatrix (M j)
    have hbp : IsBoundedParabolicPoint Γ realCircle (moebiusAtInfinity C ∞) := by
      refine ⟨⟨τ j, hτΓ, hpar, hfix⟩,
        (fun r : ℝ => moebiusAtInfinity C (r : ℂ)) '' Icc 0 1,
        isCompact_Icc.image ((continuous_moebiusAtInfinity C).comp
          (OnePoint.continuous_coe.comp continuous_ofReal)),
        fun ⟨r, _, e⟩ => OnePoint.coe_ne_infty _ ((moebiusHomeomorph C).injective e),
        fun y hy hne => ?_⟩
      obtain ⟨r, rfl⟩ : ∃ r : ℝ, moebiusAtInfinity C ((r : ℂ) : OnePoint ℂ) = y := by
        have hy' : moebiusAtInfinity C⁻¹ y ∈ realCircle := by
          rw [← complexMatrix_inv]; exact mapsTo_complexMatrix_realCircle _ hy
        rcases hy' with e | ⟨z, hz, e⟩
        · exact absurd (by rw [← e, moebiusAtInfinity_apply_inv]) hne
        · refine ⟨z.re, ?_⟩
          rw [show ((z.re : ℝ) : ℂ) = z from Complex.ext rfl
            (by simpa using (show z.im = 0 from hz).symm), e, moebiusAtInfinity_apply_inv]
      refine ⟨τ j ^ (-⌊r⌋), zpow_mem hτΓ _, ?_, r - ⌊r⌋,
        ⟨Int.fract_nonneg r, (Int.fract_lt_one r).le⟩, ?_⟩
      · exact (Subgroup.zpow_mem
          { carrier := {k | moebiusAtInfinity k (moebiusAtInfinity C ∞) = moebiusAtInfinity C ∞}
            one_mem' := by simp [moebiusAtInfinity]
            mul_mem' := fun {a b} ha hb => by
              show moebiusAtInfinity (a * b) _ = _
              rw [moebiusAtInfinity_mul, hb, ha]
            inv_mem' := fun {a} ha => by
              show moebiusAtInfinity a⁻¹ _ = _
              conv_lhs => rw [← ha, moebiusAtInfinity_inv_apply] } hfix _ :)
      · rw [zpow_apply_of_translation htr]
        push_cast
        ring_nf
    have := hbp.map (Γ' := Γ) (moebiusHomeomorph γ) fun δ hδ =>
      ⟨γ * δ * γ⁻¹, mul_mem (mul_mem hγ hδ) (inv_mem hγ), fun y => by
        show moebiusAtInfinity (γ * δ * γ⁻¹) (moebiusAtInfinity γ y) =
          moebiusAtInfinity γ (moebiusAtInfinity δ y)
        rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]⟩
    rw [show ⇑(moebiusHomeomorph γ) = moebiusAtInfinity γ from rfl, hinv γ hγ] at this
    exact Or.inr this
  exact Or.inl hrad

end Kleinian.Jordan
