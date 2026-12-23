/-
The unit disc with a slit, between a half line of the real axis and the unit circle.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.BigonModuli
import Canon.Lemmas.HeegaardFloer.DiskWinding

/-!
# Discs with a slit

In the complex plane, seen as its own first symmetric product, the half line `]-1, ∞[` of the real
axis and the unit circle cross in the point `1` only.

* There is one generator (`HeegaardFloer.SlitDisk.halfLineTorus_inter_circleTorus`), and the classes
  of disks from it to itself have even Maslov index
  (`HeegaardFloer.SlitDisk.even_of_hasClassMaslovIndex`).
* The unit disc slit along the interval `[s, 1]` is the image of a holomorphic Whitney disk
  `HeegaardFloer.SlitDisk.slitDisk s`, for `-1 < s < 1`.  These disks lie in one class, of Maslov
  index two (`HeegaardFloer.SlitDisk.hasClassMaslovIndex_slitClass`), and no two of them are
  translates of each other, so there are infinitely many unparametrised holomorphic disks in it
  (`HeegaardFloer.SlitDisk.infinite_unparametrizedModuli`).
-/

noncomputable section

namespace HeegaardFloer.SlitDisk

open Complex Metric ModelDisk PlaneModel
open scoped Manifold ContDiff Real

/-- The torus of the half line `]-1, ∞[` of the real axis in the model. -/
abbrev halfLineTorus : Set (Fin 1 → ℂ) :=
  torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {v : ℂ | v.im = 0 ∧ -1 < v.re})

/-- The torus of the unit circle in the model. -/
abbrev circleTorus : Set (Fin 1 → ℂ) :=
  torus.model (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)

/-- The half line and the unit circle meet in the point `1` only. -/
theorem halfLineTorus_inter_circleTorus : halfLineTorus ∩ circleTorus = {fun _ => 1} := by
  rw [halfLineTorus, circleTorus, torus_eq, torus_eq]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_sphere_iff_norm, sub_zero,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : ((p 0).re + 1) * ((p 0).re - 1) = 0 := by
      have := Complex.sq_norm (p 0)
      rw [h3, Complex.normSq_apply, h1] at this
      nlinarith
    have h5 : (p 0).re = 1 := by
      rcases mul_eq_zero.1 h4 with h | h <;> linarith
    funext k
    rw [Subsingleton.elim k 0]
    exact Complex.ext (by simp [h5]) (by simp [h1])
  · rintro rfl
    simp

/-! ### The Maslov index is even -/

/-- A Maslov index for a smaller curve of the first family is one for a larger curve. -/
theorem hasMaslovIndex_mono {A A' B : Set ℂ} (h : A ⊆ A') {x y : Fin 1 → ℂ}
    {u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)} {μ : ℤ}
    (hμ : HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) x y u μ) :
    HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => A') (fun _ => B) x y u μ := by
  have ht : ∀ {p τ : ℂ}, IsTangentVector A p τ → IsTangentVector A' p τ :=
    fun ⟨γ, h0, hγ, hc, hd⟩ => ⟨γ, h0, fun t => h (hγ t), hc, hd⟩
  have hc : ∀ {z : Fin 1 → ℂ} {Θ : ℝ},
      IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => A) (fun _ => B) z Θ →
        IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => A') (fun _ => B) z Θ :=
    fun ⟨p, ta, tb, hp, hk, hΘ⟩ => ⟨p, ta, tb, hp,
      fun k => ⟨h (hk k).1, ht (hk k).2.1, (hk k).2.2⟩, hΘ⟩
  obtain ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, ⟨hα, P, τ, D, hD⟩, hβ, hx, hy, e⟩ := hμ
  exact ⟨Ψ, ϑα, ϑβ, Θx, Θy, hΨ, ⟨hα, P, τ, D, fun t h' => ⟨(hD t h').1,
    fun k => ⟨h ((hD t h').2.1 k).1, ht ((hD t h').2.1 k).2⟩, (hD t h').2.2⟩⟩, hβ, hc hx, hc hy, e⟩

/-- Between the half line and the circle every class of disks from the generator to itself has an
even Maslov index: the second boundary arc runs around the circle a whole number of times, and its
tangent line makes two half turns each time. -/
theorem even_of_hasClassMaslovIndex
    {φ : WhitneyClass halfLineTorus circleTorus (fun _ => 1) (fun _ => 1)} {μ : ℤ}
    (h : HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {v : ℂ | v.im = 0 ∧ -1 < v.re})
      (fun _ => sphere (0 : ℂ) 1) φ μ) : Even μ := by
  obtain ⟨U, hU, -, hμ⟩ := h
  rw [← planeDisk_eval U] at hU hμ
  set u : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => U z 0, by fun_prop⟩
  have hu := isWhitneyDisk_planeDisk_iff.1 hU
  have hn : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), ‖u (circlePt t)‖ = 1 := fun t ht =>
    mem_sphere_zero_iff_norm.1 (hu.2.2.2 (circlePt t) (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonpos_of_mem ht))
  obtain ⟨θ, hθ, he⟩ := exists_continuousOn_exp_eq
    (u.continuous.comp continuous_circlePt).continuousOn hn
  have h1 := (hasMaslovIndex_real_circle_iff (Or.inl rfl) (Or.inl rfl) hθ
    (fun t ht => (hu.2.2.1 (circlePt t) (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)).1) he).1
    (hasMaslovIndex_mono (fun _ hv => hv.1) hμ)
  have hπ := Real.pi_pos
  have e1 : Complex.exp (θ (3 * π / 2) * I) = 1 := by
    rw [← he _ ⟨by linarith, le_rfl⟩]
    exact hu.1 _ coe_circlePt_three_pi_div_two
  have e2 : Complex.exp (θ (π / 2) * I) = 1 := by
    rw [← he _ ⟨le_rfl, by linarith⟩]
    exact hu.2.1 _ coe_circlePt_pi_div_two
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 e1
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e2
  have e3 : θ (3 * π / 2) = m * (2 * π) := by
    have := congrArg Complex.im hm
    simpa using this
  have e4 : θ (π / 2) = n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  rw [e3, e4] at h1
  have e5 : π * ((μ : ℝ) - 2 * (m - n)) = 0 := by linarith
  have e6 := (mul_eq_zero.1 e5).resolve_left hπ.ne'
  exact ⟨m - n, by exact_mod_cast (by push_cast; linarith : (μ : ℝ) = ((m - n + (m - n) : ℤ) : ℝ))⟩

/-! ### The disks -/

/-- The map `bigonMap` sends the closed unit disk into itself. -/
theorem norm_bigonMap_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖bigonMap z‖ ≤ 1 := by
  have him := abs_le.1 ((abs_im_le_norm z).trans hz)
  set p := (z + I) ^ (2⁻¹ : ℂ) with hp
  set r := (1 + I * z) ^ (2⁻¹ : ℂ) with hr
  have hp2 : p ^ 2 = z + I := cpow_ofNat_inv_pow _ 2
  have hr2 : r ^ 2 = 1 + I * z := cpow_ofNat_inv_pow _ 2
  have hp_re : 0 ≤ p.re := by
    rw [hp, cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hp_im : 0 ≤ p.im := by
    rw [hp, cpow_inv_two_im_eq_sqrt (by simp; linarith)]
    exact Real.sqrt_nonneg _
  have hr_re : 0 ≤ r.re := by
    rw [hr, cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have e1 : p.re ^ 2 - p.im ^ 2 = z.re := by
    have := congrArg Complex.re hp2
    simp [sq] at this
    linarith
  have e2 : 2 * (p.re * p.im) = z.im + 1 := by
    have := congrArg Complex.im hp2
    simp [sq] at this
    linarith
  have e3 : r.re ^ 2 - r.im ^ 2 = 1 - z.im := by
    have := congrArg Complex.re hr2
    simp [sq] at this
    linarith
  have e4 : 2 * (r.re * r.im) = z.re := by
    have := congrArg Complex.im hr2
    simp [sq] at this
    linarith
  have hz2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have key : 0 ≤ p.re * r.re + p.im * r.im := by
    by_contra! h
    have h1 : p.im * r.im < 0 := by nlinarith [mul_nonneg hp_re hr_re]
    have h2 : r.im < 0 := by
      by_contra! h3
      exact absurd h1 (not_lt.2 (mul_nonneg hp_im h3))
    have h3 : 0 < p.im := hp_im.lt_of_ne fun h3 => by simp [← h3] at h1
    have h4 : 0 < r.re := hr_re.lt_of_ne fun h4 => by
      rw [← h4] at e3
      nlinarith
    have h5 : 0 < p.im * r.re - p.re * r.im := by nlinarith [mul_pos h3 h4]
    have h6 : 2 * ((p.re * r.re + p.im * r.im) * (p.im * r.re - p.re * r.im)) =
        1 - (z.re ^ 2 + z.im ^ 2) := by
      linear_combination (r.re ^ 2 - r.im ^ 2) * e2 + (z.im + 1) * e3 -
        2 * (r.re * r.im) * e1 - z.re * e4
    nlinarith [mul_neg_of_neg_of_pos h h5]
  have hne : p + r ≠ 0 := bigonMap_denom_ne_zero z
  change ‖(p - r) / (p + r)‖ ≤ 1
  rw [norm_div, div_le_one (norm_pos_iff.2 hne)]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [add_re, add_im, sub_re, sub_im]
  nlinarith

/-- The denominator of an automorphism of the unit disk does not vanish in the disk. -/
theorem one_add_mul_ne_zero {s : ℝ} (hs : s ∈ Set.Ioo (-1) 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 + (s : ℂ) * w ≠ 0 := by
  intro h
  have h1 : ‖(s : ℂ) * w‖ = 1 := by
    rw [← norm_neg, ← eq_neg_of_add_eq_zero_left h, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : |s| < 1 := abs_lt.2 hs
  nlinarith [norm_nonneg w, abs_nonneg s]

/-- The square of the bigon map on the closed unit disk. -/
theorem norm_bigonDisk_sq_le_one (z : closedBall (0 : ℂ) 1) : ‖bigonDisk z ^ 2‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (norm_bigonMap_le_one (mem_closedBall_zero_iff.1 z.2))

/-- The map `z ↦ (β² + s) / (1 + s β²)` of the closed unit disk into the plane, with `β` the map
`bigonMap`, for `-1 < s < 1`.  It opens the disk slit along `[s, 1]`. -/
def slitDisk (s : Set.Ioo (-1 : ℝ) 1) : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => (bigonDisk z ^ 2 + (s : ℝ)) / (1 + (s : ℝ) * bigonDisk z ^ 2),
    Continuous.div₀ (by fun_prop) (by fun_prop)
      fun z => one_add_mul_ne_zero s.2 (norm_bigonDisk_sq_le_one z)⟩

/-- The formula for the map. -/
theorem slitDisk_apply (s : Set.Ioo (-1 : ℝ) 1) (z : closedBall (0 : ℂ) 1) :
    slitDisk s z = (bigonDisk z ^ 2 + (s : ℝ)) / (1 + (s : ℝ) * bigonDisk z ^ 2) := rfl

/-- On the first boundary arc the values of the map are real, and at least `s`. -/
theorem exists_slitDisk_eq_ofReal (s : Set.Ioo (-1 : ℝ) 1) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) (hr : 0 ≤ (z : ℂ).re) : ∃ x : ℝ, (s : ℝ) ≤ x ∧ slitDisk s z = x := by
  obtain ⟨s, hs⟩ := s
  have him : (bigonDisk z).im = 0 := im_bigonMap_of_re_nonneg hz hr
  obtain ⟨y, hy⟩ : ∃ y : ℝ, bigonDisk z = y := ⟨_, Complex.ext (ofReal_re _).symm him⟩
  have hy1 := norm_bigonDisk_sq_le_one z
  rw [hy, ← ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg y)] at hy1
  have hd : 0 < 1 + s * y ^ 2 := by nlinarith [hs.1, hs.2, sq_nonneg y]
  refine ⟨(y ^ 2 + s) / (1 + s * y ^ 2), ?_, ?_⟩
  · rw [le_div_iff₀ hd]
    have : 0 ≤ y ^ 2 * (1 - s ^ 2) :=
      mul_nonneg (sq_nonneg y) (by nlinarith [hs.1, hs.2])
    nlinarith
  · rw [slitDisk_apply, hy]
    push_cast
    rfl

/-- The map is a Whitney disk from `1` to `1` between the half line and the circle. -/
theorem isWhitneyDisk_slitDisk (s : Set.Ioo (-1 : ℝ) 1) :
    IsWhitneyDisk {v : ℂ | v.im = 0 ∧ -1 < v.re} (sphere (0 : ℂ) 1) 1 1 (slitDisk s) := by
  have hne : (1 : ℂ) + (s : ℝ) ≠ 0 := by
    simpa using one_add_mul_ne_zero s.2 (w := 1) (by simp)
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
  · rw [slitDisk_apply, bigonDisk_apply, hz, bigonMap_neg_I]
    simp [hne]
  · rw [slitDisk_apply, bigonDisk_apply, hz, bigonMap_I]
    simp [hne]
  · obtain ⟨x, hx, h⟩ := exists_slitDisk_eq_ofReal s hz hr
    rw [h]
    exact ⟨ofReal_im x, s.2.1.trans_le (hx.trans_eq (ofReal_re x).symm)⟩
  · have hw : ‖bigonDisk z ^ 2‖ = 1 := by
      rw [norm_pow, bigonDisk_apply, norm_bigonMap_of_re_nonpos hz hr, one_pow]
    rw [mem_sphere_zero_iff_norm, slitDisk_apply, norm_div, div_eq_one_iff_eq
      (norm_ne_zero_iff.2 (one_add_mul_ne_zero s.2 hw.le))]
    set w := bigonDisk z ^ 2
    have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h := Complex.sq_norm w
      rw [hw, Complex.normSq_apply] at h
      linarith
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, add_im, ofReal_re, ofReal_im, one_re, one_im, mul_re, mul_im]
    linear_combination (1 - (s : ℝ) ^ 2) * hw2

/-- In the model, the map is a Whitney disk. -/
theorem isWhitneyDisk_planeDisk_slitDisk (s : Set.Ioo (-1 : ℝ) 1) :
    IsWhitneyDisk halfLineTorus circleTorus (fun _ => 1) (fun _ => 1) (planeDisk (slitDisk s)) :=
  isWhitneyDisk_planeDisk_iff.2 (isWhitneyDisk_slitDisk s)

/-- The class of the disc with a slit among the disks from the generator to itself. -/
def slitClass (s : Set.Ioo (-1 : ℝ) 1) :
    WhitneyClass halfLineTorus circleTorus (fun _ => 1) (fun _ => 1) :=
  Quot.mk _ ⟨planeDisk (slitDisk s), isWhitneyDisk_planeDisk_slitDisk s⟩

/-- The class does not depend on the length of the slit. -/
theorem slitClass_eq (s s' : Set.Ioo (-1 : ℝ) 1) : slitClass s = slitClass s' := by
  have hσ : ∀ t : unitInterval, (1 - (t : ℝ)) * s + t * s' ∈ Set.Ioo (-1 : ℝ) 1 := fun t =>
    convex_Ioo (-1 : ℝ) 1 s.2 s'.2 (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  refine Quot.sound ⟨⟨⟨⟨fun p => fun _ => slitDisk ⟨_, hσ p.1⟩ p.2, ?_⟩, fun z => ?_, fun z => ?_⟩,
    fun t => isWhitneyDisk_planeDisk_slitDisk ⟨_, hσ t⟩⟩⟩
  · refine continuous_pi fun _ => ?_
    simp only [slitDisk_apply]
    exact Continuous.div₀ (by fun_prop) (by fun_prop)
      fun p => one_add_mul_ne_zero (hσ p.1) (norm_bigonDisk_sq_le_one p.2)
  · funext _
    change slitDisk ⟨_, hσ 0⟩ z = slitDisk s z
    congr 2
    exact Subtype.ext (by simp)
  · funext _
    change slitDisk ⟨_, hσ 1⟩ z = slitDisk s' z
    congr 2
    exact Subtype.ext (by simp)

/-- A translate of the disc with a slit has a slit at least as long: at the middle of the first
boundary arc the disc slit along `[s', 1]` has the value `s'`. -/
theorem le_of_isTranslate {s s' : Set.Ioo (-1 : ℝ) 1} (h : IsTranslate (slitDisk s) (slitDisk s')) :
    (s : ℝ) ≤ s' := by
  obtain ⟨c, hc, h⟩ := h
  have hc2 : c ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one c).2 hc
  have hd : (1 : ℂ) + I * c ≠ 0 := fun h0 => by simpa using congrArg Complex.re h0
  have hconj : (1 : ℂ) - I * c = (starRingEnd ℂ) (1 + I * c) := by simp [Complex.ext_iff]
  have hnorm : ‖((1 : ℂ) - I * c) / (1 + I * c)‖ = 1 := by
    rw [norm_div, hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.2 hd)]
  have hre : 0 ≤ (((1 : ℂ) - I * c) / (1 + I * c)).re := by
    rw [Complex.div_re]
    simp only [sub_re, one_re, mul_re, I_re, ofReal_re, I_im, ofReal_im, add_re, sub_im, one_im,
      mul_im, add_im]
    rw [← add_div]
    exact div_nonneg (by nlinarith) (Complex.normSq_nonneg _)
  have h1 := h ⟨1, by simp⟩ ⟨_, mem_closedBall_zero_iff.2 hnorm.le⟩ (by
    simp only [mul_one]
    exact div_mul_cancel₀ _ hd)
  obtain ⟨x, hx, hx'⟩ := exists_slitDisk_eq_ofReal s (z := ⟨_, mem_closedBall_zero_iff.2 hnorm.le⟩)
    hnorm hre
  have h2 : slitDisk s' ⟨1, by simp⟩ = (s' : ℝ) := by
    rw [slitDisk_apply, show bigonDisk ⟨1, by simp⟩ = 0 by
      rw [bigonDisk_apply, bigonMap, mul_one, add_comm (1 : ℂ) I, sub_self, zero_div]]
    simp
  rw [h2, hx'] at h1
  exact hx.trans_eq (ofReal_injective h1).symm

/-- The disks of the class of the disc with a slit that are holomorphic for multiplication by `i`
are infinitely many, also up to translation. -/
theorem infinite_unparametrizedModuli (s : Set.Ioo (-1 : ℝ) 1) :
    (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) standardStructure halfLineTorus circleTorus
      (fun _ => 1) (fun _ => 1) (slitClass s)).Infinite := by
  have : Infinite (Set.Ioo (-1 : ℝ) 1) := (Set.Ioo_infinite (by norm_num)).to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun s' => {V | IsTranslate (planeDisk (slitDisk s')) V}) (fun m n hmn => ?_) fun s' => ?_
  · have h1 : IsTranslate (planeDisk (slitDisk n)) (planeDisk (slitDisk m)) :=
      (Set.ext_iff.1 hmn _).1 (IsTranslate.refl _)
    have h2 : IsTranslate (planeDisk (slitDisk m)) (planeDisk (slitDisk n)) :=
      (Set.ext_iff.1 hmn _).2 (IsTranslate.refl _)
    exact Subtype.ext (le_antisymm (le_of_isTranslate (isTranslate_planeDisk_iff.1 h2))
      (le_of_isTranslate (isTranslate_planeDisk_iff.1 h1)))
  · refine ⟨planeDisk (slitDisk s'), ⟨isAlmostComplexPath_standardStructure,
      isWhitneyDisk_planeDisk_slitDisk s', slitClass_eq s' s,
      (isHolomorphicDisk_planeDisk_iff _).2 ?_⟩, rfl⟩
    have hdiff : DifferentiableOn ℂ
        (fun z => (bigonMap z ^ 2 + (s' : ℝ)) / (1 + (s' : ℝ) * bigonMap z ^ 2)) (ball 0 1) :=
      ((differentiableOn_bigonMap.pow 2).add_const _).div
        (((differentiableOn_bigonMap.pow 2).const_mul _).const_add _) fun z hz =>
          one_add_mul_ne_zero s'.2 (norm_bigonDisk_sq_le_one ⟨z, ball_subset_closedBall hz⟩)
    exact hdiff.congr fun z hz => diskExtension_of_mem _ (ball_subset_closedBall hz)

/-! ### Their Maslov index -/

/-- The half line has the tangent vector `1` at each of its points. -/
theorem isTangentVector_halfLine {p : ℂ} (hp : p.im = 0 ∧ -1 < p.re) :
    IsTangentVector {v : ℂ | v.im = 0 ∧ -1 < v.re} p 1 := by
  have h0 : 0 < p.re + 1 := by linarith [hp.2]
  have hd : HasDerivAt (fun t : ℝ => (p.re + 1) * Real.exp (t / (p.re + 1)) - 1) 1 0 := by
    have h :=
      (((hasDerivAt_id (0 : ℝ)).div_const (p.re + 1)).exp.const_mul (p.re + 1)).sub_const 1
    simpa [h0.ne'] using h
  refine isTangentVector_plane_iff.2
    ⟨fun t => (((p.re + 1) * Real.exp (t / (p.re + 1)) - 1 : ℝ) : ℂ),
    Complex.ext (by simp) (by simp [hp.1]), fun t => ⟨ofReal_im _, ?_⟩,
    hd.ofReal_comp.continuousAt, by simpa using hd.ofReal_comp⟩
  rw [ofReal_re]
  have := mul_pos h0 (Real.exp_pos (t / (p.re + 1)))
  linarith

/-- The class of the disc with a slit has Maslov index two. -/
theorem hasClassMaslovIndex_slitClass (s : Set.Ioo (-1 : ℝ) 1) :
    HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => {v : ℂ | v.im = 0 ∧ -1 < v.re})
      (fun _ => sphere (0 : ℂ) 1) (slitClass s) 2 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by simp
  have hu (z : closedBall (0 : ℂ) 1) : slitDisk ⟨0, h0⟩ z = bigonDisk z ^ 2 := by
    simp [slitDisk_apply]
  have hβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2),
      ‖bigonDisk (circlePt t)‖ = 1 ∧ 0 ≤ (bigonDisk (circlePt t)).im := fun t ht =>
    have hr : (circlePt t : ℂ).re ≤ 0 := by rw [re_circlePt]; exact cos_nonpos_of_mem ht
    ⟨norm_bigonMap_of_re_nonpos (norm_circlePt t) hr,
      im_bigonMap_nonneg_of_re_nonpos (norm_circlePt t) hr⟩
  have hθ : ContinuousOn (fun t => arg (bigonDisk (circlePt t))) (Set.Icc (π / 2) (3 * π / 2)) :=
    continuousOn_arg_of_im_nonneg.comp (bigonDisk.continuous.comp continuous_circlePt).continuousOn
      fun t ht => ⟨(hβ t ht).2, norm_ne_zero_iff.1 ((hβ t ht).1.symm ▸ one_ne_zero)⟩
  have he : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), slitDisk ⟨0, h0⟩ (circlePt t) =
      Complex.exp ((2 * arg (bigonDisk (circlePt t)) : ℝ) * I) := fun t ht => by
    have h := Complex.norm_mul_exp_arg_mul_I (bigonDisk (circlePt t))
    rw [(hβ t ht).1, ofReal_one, one_mul] at h
    rw [hu, ← h, ← Complex.exp_nat_mul, h]
    push_cast
    ring_nf
  have hc : IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => {v : ℂ | v.im = 0 ∧ -1 < v.re})
      (fun _ => sphere (0 : ℂ) 1) (fun _ => 1) (π / 2) :=
    ⟨fun _ => 1, fun _ => 1, fun _ => I, rfl, fun _ => ⟨by simp, isTangentVector_halfLine (by simp),
      one_ne_zero, by
        rw [Set.iUnion_const]
        exact (isTangentVector_sphere_iff norm_one).2 ⟨1, by simp⟩, I_ne_zero⟩,
      by simp [lineAngle]⟩
  refine ⟨planeDisk (slitDisk ⟨0, h0⟩), isWhitneyDisk_planeDisk_slitDisk _, slitClass_eq _ s,
    hasMaslovIndex_of (vα := fun _ => 1) (gα := fun _ => 0)
      (vβ := fun t => I * Complex.exp ((2 * arg (bigonDisk (circlePt t)) : ℝ) * I))
      (gβ := fun t => 2 * (2 * arg (bigonDisk (circlePt t))) + π) continuousOn_const
      ((continuousOn_const.mul (continuousOn_const.mul hθ)).add continuousOn_const)
      (fun t ht => ?_) (fun t ht => ?_) hc hc ?_⟩
  · have h := (isWhitneyDisk_slitDisk ⟨0, h0⟩).2.2.1 (circlePt t) (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
    exact ⟨h, isTangentVector_halfLine h, by simp⟩
  · have h := (isWhitneyDisk_slitDisk ⟨0, h0⟩).2.2.2 (circlePt t) (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
    exact ⟨h, (isTangentVector_sphere_iff (mem_sphere_zero_iff_norm.1 h)).2
      ⟨1, by rw [he t ht, ofReal_one, one_mul]⟩, I_mul_exp_sq _⟩
  · simp only [bigonDisk_apply, coe_circlePt_three_pi_div_two, coe_circlePt_pi_div_two,
      bigonMap_neg_I, bigonMap_I, arg_neg_one, arg_one]
    push_cast
    ring

end HeegaardFloer.SlitDisk
