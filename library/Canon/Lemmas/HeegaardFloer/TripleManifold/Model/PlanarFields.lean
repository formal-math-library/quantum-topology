/-
Fields of the large triangle that turn around its corners.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Corner
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Fields of the large triangle

The large triangle without its corners has two independent fields, the first of which turns around
each of the corners and the second of which points to the corner or away from it.  Further there is
a map to the half strip with the coordinates `ρ` and `m`, where `ρ` is `0` or `1` for `m` positive,
that is given by the polar coordinates near the corners.

## Main definitions

* `FloerAnalysis.TripleManifold.turningField`, `FloerAnalysis.TripleManifold.leavingField`: the two
  fields.
* `FloerAnalysis.TripleManifold.planarRay`, `FloerAnalysis.TripleManifold.planarHeight`: the
  coordinates `ρ` and `m` of the map.

## Main results

* `FloerAnalysis.TripleManifold.exists_planarFields`: the fields and the map.
-/

open Set Complex
open scoped ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- The large triangle without its corners. -/
def offCorners : Set ℂ := {t | t ∈ largeTriangle ∧ ∀ i, -1 < coord i t}

/-- The directions in which the fields run at the three corners. -/
def cornerSign : Fin 3 → ℝ := ![1, -1, -1]

/-- The number in the unit interval that is nearest to `x`. -/
def clamp (x : ℝ) : ℝ := projIcc (0 : ℝ) 1 zero_le_one x

/-- The direction of the first field at a corner. -/
def turning : Fin 3 → ℂ := ![⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, 1⟩]

/-- The direction of the second field at a corner, on the ray with the parameter `r`. -/
def leaving (i : Fin 3) (r : ℝ) : ℂ := ![⟨-r, r - 1⟩, ⟨1 - r, -1⟩, ⟨-1, r⟩] i

/-- The field that turns around the corners. -/
def turningField (t : ℂ) : ℂ :=
  ∑ i, (clamp (1 / 2 - coord i t) * (1 + coord i t)) • turning i

/-- The field that points to the corners or away from them. -/
def leavingField (t : ℂ) : ℂ :=
  ∑ i, (clamp (-4 * coord i t - 2) * (1 - coord i t ^ 2)) • leaving i (ray i t) -
    (1 - ∑ i, clamp (-4 * coord i t - 2)) • (⟨1, 1⟩ : ℂ)

/-- The parameter of the rays, extended to the large triangle. -/
def planarRay (t : ℂ) : ℝ :=
  clamp (1 / 2 + (coord 1 t - coord 2 t) / (2 * (1 + min (coord 0 t) 0)))

/-- The height of the half strip for the coordinates `l` and `l'`, off the other corner. -/
def stripHeight (l l' : ℝ) : ℝ :=
  (1 - clamp (-4 * l - 2) - clamp (-4 * l' - 2)) * max 0 (|l - l'| - 1) -
    clamp (-4 * l - 2) * l - clamp (-4 * l' - 2) * l'

/-- The height of the half strip over a point of the large triangle. -/
def planarHeight (t : ℂ) : ℝ := min (coord 0 t) 0 + stripHeight (coord 1 t) (coord 2 t)

/-! ### Numbers in the unit interval -/

theorem clamp_mem_Icc (x : ℝ) : clamp x ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one x).2

theorem clamp_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp x = 0 :=
  congrArg Subtype.val (projIcc_of_le_left zero_le_one h)

theorem clamp_of_one_le {x : ℝ} (h : 1 ≤ x) : clamp x = 1 :=
  congrArg Subtype.val (projIcc_of_right_le zero_le_one h)

theorem clamp_of_mem {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) : clamp x = x :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one h)

theorem clamp_pos {x : ℝ} (h : 0 < x) : 0 < clamp x := by
  rcases le_total 1 x with h1 | h1
  · simp [clamp_of_one_le h1]
  · rwa [clamp_of_mem ⟨h.le, h1⟩]

theorem continuous_clamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc

/-! ### The fields near the corners -/

/-- A point near one corner is far from the others. -/
theorem half_le_coord {t : ℂ} (ht : t ∈ largeTriangle) {i j : Fin 3} (hij : j ≠ i)
    (hi : coord i t ≤ -1 / 2) : 1 / 2 ≤ coord j t := by
  have h := coord_add_coord_add_coord i t
  rcases eq_or_eq_add j i with rfl | rfl | rfl
  · exact absurd rfl hij
  · linarith [ht (i + 2)]
  · linarith [ht (i + 1)]

/-- The derivative of a curve in the plane. -/
theorem hasDerivAt_mk {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) : HasDerivAt (fun x => (⟨f x, g x⟩ : ℂ)) ⟨f', g'⟩ x :=
  equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt x (hf.prodMk hg)

/-- The derivative along the parameter of the rays. -/
theorem deriv_polar_ray (i : Fin 3) (r l : ℝ) :
    deriv (fun r => polar i r l) r = (cornerSign i * (1 + l)) • turning i := by
  have h1 : HasDerivAt (fun r => 1 - (1 + l) * r) (-(1 + l)) r := by
    simpa using ((hasDerivAt_id r).const_mul (1 + l)).const_sub 1
  have h2 : HasDerivAt (fun r => 1 - (1 + l) * (1 - r)) (1 + l) r := by
    simpa using (((hasDerivAt_id r).const_sub 1).const_mul (1 + l)).const_sub 1
  fin_cases i
  · refine (hasDerivAt_mk h1 h2).deriv.trans (Complex.ext ?_ ?_) <;> simp [cornerSign, turning]
  · refine (hasDerivAt_mk h2 (hasDerivAt_const r l)).deriv.trans (Complex.ext ?_ ?_) <;>
      simp [cornerSign, turning]
  · refine (hasDerivAt_mk (hasDerivAt_const r l) h1).deriv.trans (Complex.ext ?_ ?_) <;>
      simp [cornerSign, turning]

/-- The derivative along the rays. -/
theorem deriv_polar_tanh (i : Fin 3) (r s : ℝ) : deriv (fun s => polar i r (Real.tanh s)) s =
    (cornerSign i * (1 - Real.tanh s ^ 2)) • leaving i r := by
  have h (c : ℝ) : HasDerivAt (fun s => 1 - (1 + Real.tanh s) * c)
      (-((1 - Real.tanh s ^ 2) * c)) s :=
    (((hasDerivAt_tanh s).const_add 1).mul_const c).const_sub 1
  have h' := hasDerivAt_tanh s
  generalize 1 - Real.tanh s ^ 2 = d at h h' ⊢
  fin_cases i
  · refine (hasDerivAt_mk (h r) (h (1 - r))).deriv.trans (Complex.ext ?_ ?_)
    · simp [cornerSign, leaving]
    · simp [cornerSign, leaving]
      ring
  · refine (hasDerivAt_mk (h (1 - r)) h').deriv.trans (Complex.ext ?_ ?_) <;>
      simp [cornerSign, leaving]
  · refine (hasDerivAt_mk h' (h r)).deriv.trans (Complex.ext ?_ ?_) <;>
      simp [cornerSign, leaving]

/-- The first field near a corner. -/
theorem turningField_eq {t : ℂ} (ht : t ∈ largeTriangle) {i : Fin 3} (hi : coord i t ≤ -1 / 2) :
    turningField t = (1 + coord i t) • turning i := by
  rw [turningField, Finset.sum_eq_single i]
  · rw [clamp_of_one_le (by linarith), one_mul]
  · intro j _ hj
    rw [clamp_of_nonpos (by linarith [half_le_coord ht hj hi]), zero_mul, zero_smul]
  · simp

/-- The second field near a corner. -/
theorem leavingField_eq {t : ℂ} (ht : t ∈ largeTriangle) {i : Fin 3} (hi : coord i t ≤ -1 / 2) :
    leavingField t = (clamp (-4 * coord i t - 2) * (1 - coord i t ^ 2)) • leaving i (ray i t) -
      (1 - clamp (-4 * coord i t - 2)) • (⟨1, 1⟩ : ℂ) := by
  have h (j) (hj : j ≠ i) : clamp (-4 * coord j t - 2) = 0 :=
    clamp_of_nonpos (by linarith [half_le_coord ht hj hi])
  rw [leavingField, Finset.sum_eq_single i, Finset.sum_eq_single i]
  · exact fun j _ hj => h j hj
  · simp
  · intro j _ hj
    rw [h j hj, zero_mul, zero_smul]
  · simp

/-- The fields are independent. -/
theorem im_conj_mul_pos {t : ℂ} (ht : t ∈ offCorners) :
    0 < ((starRingEnd ℂ) (turningField t) * leavingField t).im := by
  by_cases h : ∃ i, coord i t ≤ -1 / 2
  · obtain ⟨i, hi⟩ := h
    rw [turningField_eq ht.1 hi, leavingField_eq ht.1 hi]
    have hl := ht.2 i
    have hc := clamp_mem_Icc (-4 * coord i t - 2)
    generalize clamp (-4 * coord i t - 2) = c at hc ⊢
    generalize ray i t = r
    have h1 : 0 < 1 - coord i t ^ 2 := by nlinarith
    generalize 1 - coord i t ^ 2 = d at h1 ⊢
    have key (k : ℝ) (hk : 1 ≤ k) : 0 < (1 + coord i t) * (c * d + (1 - c) * k) := by
      refine mul_pos (by linarith) ?_
      obtain rfl | h := hc.2.eq_or_lt
      · linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.1 h1.le) (mul_pos (sub_pos.2 h) (by linarith))
    generalize coord i t = l at key ⊢
    fin_cases i
    · convert key 2 one_le_two using 1
      simp [turning, leaving]
      ring
    · convert key 1 le_rfl using 1
      simp [turning, leaving]
      ring
    · convert key 1 le_rfl using 1
      simp [turning, leaving]
      ring
  · push Not at h
    have h0 (i) : clamp (-4 * coord i t - 2) = 0 := clamp_of_nonpos (by linarith [h i])
    have h1 (i) : 0 ≤ clamp (1 / 2 - coord i t) * (1 + coord i t) :=
      mul_nonneg (clamp_mem_Icc _).1 (by linarith [ht.2 i])
    have h2 : 0 < ∑ i, clamp (1 / 2 - coord i t) * (1 + coord i t) := by
      have h2 : coord 0 t + coord 1 t + coord 2 t = 1 := coord_add_coord_add_coord 0 t
      obtain ⟨i, hi⟩ : ∃ i, coord i t < 1 / 2 := by
        by_contra! h3
        linarith [h3 0, h3 1, h3 2]
      exact Finset.sum_pos' (fun i _ => h1 i)
        ⟨i, Finset.mem_univ i, mul_pos (clamp_pos (by linarith)) (by linarith [ht.2 i])⟩
    rw [Fin.sum_univ_three] at h2
    simp only [turningField, leavingField, h0, Fin.sum_univ_three]
    have h3 := h1 0
    generalize clamp (1 / 2 - coord 0 t) * (1 + coord 0 t) = a at h2 h3 ⊢
    generalize clamp (1 / 2 - coord 1 t) * (1 + coord 1 t) = b at h2 ⊢
    generalize clamp (1 / 2 - coord 2 t) * (1 + coord 2 t) = c at h2 ⊢
    simp [turning]
    linarith

/-! ### Continuity -/

theorem continuous_turningField : Continuous turningField :=
  continuous_finsetSum _ fun i _ => by
    have h := (contDiff_coord i).continuous
    exact ((continuous_clamp.comp (by fun_prop)).mul (by fun_prop)).smul continuous_const

theorem continuousOn_ray (i : Fin 3) : ContinuousOn (ray i) offCorners := fun _ ht =>
  (contDiffAt_ray (ht.2 i)).continuousAt.continuousWithinAt

theorem continuous_leaving (i : Fin 3) : Continuous (leaving i) := by
  have h (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      Continuous fun r => (⟨f r, g r⟩ : ℂ) := equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  fin_cases i <;> exact h _ _ (by fun_prop) (by fun_prop)

theorem continuousOn_leavingField : ContinuousOn leavingField offCorners := by
  have h (i) : Continuous fun t => clamp (-4 * coord i t - 2) :=
    continuous_clamp.comp (by have h := (contDiff_coord i).continuous; fun_prop)
  have h' (i) := (contDiff_coord i).continuous
  refine (continuousOn_finsetSum _ fun i _ => ?_).sub ((continuous_const.sub
    (continuous_finsetSum _ fun i _ => h i)).smul continuous_const).continuousOn
  exact ((h i).mul (continuous_const.sub ((h' i).pow 2))).continuousOn.smul
    ((continuous_leaving i).comp_continuousOn (continuousOn_ray i))

theorem continuousOn_planarRay : ContinuousOn planarRay offCorners := by
  have h (i) := (contDiff_coord i).continuous
  refine continuous_clamp.comp_continuousOn (continuousOn_const.add
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_))
  have : -1 < min (coord 0 t) 0 := lt_min (ht.2 0) (by norm_num)
  linarith

theorem continuous_planarHeight : Continuous planarHeight := by
  have h (i) := (contDiff_coord i).continuous
  have h' := continuous_clamp
  unfold planarHeight stripHeight
  fun_prop

/-! ### The map to the half strip -/

/-- The map to the half strip near the corner with the number `0`. -/
theorem planarRay_eq_and_planarHeight_eq {t : ℂ} (ht : t ∈ offCorners) (h : coord 0 t ≤ 0) :
    planarRay t = ray 0 t ∧ planarHeight t = coord 0 t := by
  have h0 := ht.2 0
  have h1 := ht.1 1
  have h2 := ht.1 2
  have hs : coord 0 t + coord 1 t + coord 2 t = 1 := coord_add_coord_add_coord 0 t
  constructor
  · have hr := clamp_of_mem (ray_mem_Icc ht.1 0)
    rw [← hr, planarRay, min_eq_left h]
    congr 1
    change _ = (1 - coord 2 t) / (1 + coord 0 t)
    have : 1 + coord 0 t ≠ 0 := by linarith
    field_simp
    linarith
  · rw [planarHeight, stripHeight, min_eq_left h,
      clamp_of_nonpos (by linarith : -4 * coord 1 t - 2 ≤ 0),
      clamp_of_nonpos (by linarith : -4 * coord 2 t - 2 ≤ 0),
      max_eq_left (sub_nonpos.2 (abs_le.2 ⟨by linarith, by linarith⟩))]
    ring

section Strip

variable {l l' : ℝ}

theorem stripHeight_comm (l l' : ℝ) : stripHeight l l' = stripHeight l' l := by
  rw [stripHeight, stripHeight, abs_sub_comm]
  ring

theorem stripHeight_eq_of_le (h : 0 ≤ l + l') (hl : l ≤ -1 / 2) : stripHeight l l' =
    (1 - clamp (-4 * l - 2)) * (l' - l - 1) + clamp (-4 * l - 2) * -l := by
  rw [stripHeight, clamp_of_nonpos (by linarith : -4 * l' - 2 ≤ 0), abs_of_nonpos (by linarith),
    max_eq_right (by linarith)]
  ring

theorem stripHeight_eq_of_lt (hl : -1 / 2 < l) (hl' : -1 / 2 < l') :
    stripHeight l l' = max 0 (|l - l'| - 1) := by
  rw [stripHeight, clamp_of_nonpos (by linarith : -4 * l - 2 ≤ 0),
    clamp_of_nonpos (by linarith : -4 * l' - 2 ≤ 0)]
  ring

/-- The height near the corner and on the side. -/
theorem stripHeight_eq_neg (h : 0 ≤ l + l') (hl : l ≤ -3 / 4 ∨ l' = 1 ∧ l ≤ 0) :
    stripHeight l l' = -l ∧ 1 ≤ l' - l := by
  obtain hl | ⟨rfl, hl⟩ := hl
  · rw [stripHeight_eq_of_le h (by linarith), clamp_of_one_le (by linarith)]
    exact ⟨by ring, by linarith⟩
  · refine ⟨?_, by linarith⟩
    obtain hl' | hl' := le_or_gt l (-1 / 2)
    · rw [stripHeight_eq_of_le h hl']
      ring
    · rw [stripHeight_eq_of_lt hl' (by norm_num), abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]
      ring

theorem stripHeight_bounds_of_le (h : 0 ≤ l + l') (hl : l ≤ -1 / 2) (h1 : -1 < l) (h2 : l' ≤ 1) :
    0 ≤ stripHeight l l' ∧ stripHeight l l' < 1 := by
  rw [stripHeight_eq_of_le h hl]
  have hc := clamp_mem_Icc (-4 * l - 2)
  generalize clamp (-4 * l - 2) = c at hc ⊢
  constructor
  · exact add_nonneg (mul_nonneg (by linarith [hc.2]) (by linarith))
      (mul_nonneg hc.1 (by linarith))
  · nlinarith [mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 h2)]

/-- The height is in the unit interval, and it is `0` if the two coordinates are near. -/
theorem stripHeight_bounds (h : 0 ≤ l + l') (hl : -1 < l) (hl' : -1 < l') (h1 : l ≤ 1)
    (h2 : l' ≤ 1) :
    0 ≤ stripHeight l l' ∧ stripHeight l l' < 1 ∧ (0 < stripHeight l l' → 1 ≤ |l - l'|) := by
  obtain h3 | h3 := le_or_gt l (-1 / 2)
  · obtain ⟨h4, h5⟩ := stripHeight_bounds_of_le h h3 hl h2
    exact ⟨h4, h5, fun _ => by rw [abs_of_nonpos (by linarith)]; linarith⟩
  obtain h4 | h4 := le_or_gt l' (-1 / 2)
  · obtain ⟨h5, h6⟩ := stripHeight_bounds_of_le (add_comm l l' ▸ h) h4 hl' h1
    rw [stripHeight_comm]
    exact ⟨h5, h6, fun _ => by rw [abs_of_nonneg (by linarith)]; linarith⟩
  rw [stripHeight_eq_of_lt h3 h4]
  refine ⟨le_max_left _ _, max_lt one_pos ?_, fun h => ?_⟩
  · rw [sub_lt_iff_lt_add, abs_lt]
    constructor <;> linarith
  · obtain h | h := lt_max_iff.1 h
    · exact absurd h (lt_irrefl 0)
    · linarith

end Strip

/-- The parameter of the rays, where `coord 0` is not negative. -/
theorem planarRay_eq_of_nonneg {t : ℂ} (h : 0 ≤ coord 0 t) :
    planarRay t = clamp (1 / 2 + (coord 1 t - coord 2 t) / 2) := by
  rw [planarRay, min_eq_right h]
  norm_num

/-- **Fields that turn around the corners.** -/
theorem exists_planarFields : ∃ (T η : ℂ → ℂ) (ρ m : ℂ → ℝ),
    ContinuousOn T offCorners ∧ ContinuousOn η offCorners ∧
    ContinuousOn ρ offCorners ∧ ContinuousOn m offCorners ∧
    (∀ t ∈ offCorners, 0 < ((starRingEnd ℂ) (T t) * η t).im) ∧
    (∀ i, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s, Real.tanh s ≤ -3 / 4 →
      T (polar i r (Real.tanh s)) = cornerSign i • deriv (fun r => polar i r (Real.tanh s)) r ∧
      η (polar i r (Real.tanh s)) = cornerSign i • deriv (fun s => polar i r (Real.tanh s)) s) ∧
    (∀ t ∈ offCorners, ρ t ∈ Icc (0 : ℝ) 1 ∧ m t ∈ Ioo (-1 : ℝ) 1 ∧
      (0 < m t → ρ t = 0 ∨ ρ t = 1)) ∧
    (∀ t ∈ offCorners, coord 0 t ≤ 0 → ρ t = ray 0 t ∧ m t = coord 0 t) ∧
    (∀ t ∈ offCorners, coord 1 t ≤ -3 / 4 ∨ coord 2 t = 1 ∧ coord 1 t ≤ 0 →
      ρ t = 0 ∧ m t = -coord 1 t) ∧
    ∀ t ∈ offCorners, coord 2 t ≤ -3 / 4 ∨ coord 1 t = 1 ∧ coord 2 t ≤ 0 →
      ρ t = 1 ∧ m t = -coord 2 t := by
  have hs (t) : coord 0 t + coord 1 t + coord 2 t = 1 := coord_add_coord_add_coord 0 t
  have hsign (i) : cornerSign i * cornerSign i = 1 := by fin_cases i <;> simp [cornerSign]
  refine ⟨turningField, leavingField, planarRay, planarHeight,
    continuous_turningField.continuousOn, continuousOn_leavingField, continuousOn_planarRay,
    continuous_planarHeight.continuousOn, fun t ht => im_conj_mul_pos ht, fun i r hr s hl => ?_,
    fun t ht => ⟨clamp_mem_Icc _, ?_⟩, fun t ht h => planarRay_eq_and_planarHeight_eq ht h,
    fun t ht h => ?_, fun t ht h => ?_⟩
  · have h1 := Real.neg_one_lt_tanh s
    have ht := polar_mem_largeTriangle i hr h1.le (Real.tanh_lt_one s).le
    have hi : coord i (polar i r (Real.tanh s)) ≤ -1 / 2 := by
      rw [coord_polar]
      linarith
    rw [turningField_eq ht hi, leavingField_eq ht hi, coord_polar, ray_polar i r h1,
      clamp_of_one_le (by linarith), deriv_polar_ray, deriv_polar_tanh, smul_smul, smul_smul,
      ← mul_assoc, ← mul_assoc, hsign]
    simp
  · obtain h | h := le_or_gt (coord 0 t) 0
    · rw [(planarRay_eq_and_planarHeight_eq ht h).2]
      exact ⟨⟨ht.2 0, by linarith⟩, fun h' => absurd h' h.not_gt⟩
    · have h0 : 0 ≤ coord 1 t + coord 2 t := by linarith [hs t, ht.1 0]
      obtain ⟨h1, h2, h3⟩ := stripHeight_bounds h0 (ht.2 1) (ht.2 2) (ht.1 1) (ht.1 2)
      rw [planarRay_eq_of_nonneg h.le, planarHeight, min_eq_right h.le, zero_add]
      refine ⟨⟨by linarith, h2⟩, fun h' => ?_⟩
      obtain h4 | h4 := le_abs.1 (h3 h')
      · exact .inr (clamp_of_one_le (by linarith))
      · exact .inl (clamp_of_nonpos (by linarith))
  · have h0 : 0 ≤ coord 1 t + coord 2 t := by linarith [hs t, ht.1 0]
    obtain ⟨h1, h2⟩ := stripHeight_eq_neg h0 h
    have h3 : 0 ≤ coord 0 t := by
      obtain h | ⟨h, h'⟩ := h <;> linarith [hs t, ht.1 2]
    rw [planarRay_eq_of_nonneg h3, planarHeight, min_eq_right h3, zero_add]
    exact ⟨clamp_of_nonpos (by linarith), h1⟩
  · have h0 : 0 ≤ coord 2 t + coord 1 t := by linarith [hs t, ht.1 0]
    obtain ⟨h1, h2⟩ := stripHeight_eq_neg h0 h
    have h3 : 0 ≤ coord 0 t := by
      obtain h | ⟨h, h'⟩ := h <;> linarith [hs t, ht.1 1]
    rw [planarRay_eq_of_nonneg h3, planarHeight, min_eq_right h3, zero_add, stripHeight_comm]
    exact ⟨clamp_of_one_le (by linarith), h1⟩

end FloerAnalysis.TripleManifold
