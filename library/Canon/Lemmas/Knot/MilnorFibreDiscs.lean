/-
The closed Milnor fibre of `Z₁ ^ p - Z₂ ^ q` as `p + q` discs glued along `p q` arcs.
-/
import Canon.Lemmas.Knot.MilnorFibration
import Canon.Lemmas.Knot.WeightedRay
import Canon.Lemmas.Surface.MarkedDisc
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The closed Milnor fibre as a union of discs

In the scaled coordinates `Z₁ = √2 z₁`, `Z₂ = √2 z₂` of the three-sphere (`|Z₁|² + |Z₂|² = 2`)
the closed Milnor fibre over `1` of `Z₁ ^ p - Z₂ ^ q` is the set where `Z₁ ^ p - Z₂ ^ q` is real
and non-negative.  Where `|Z₂| ≤ 1` it is the union of `p` graphs over the closed unit disc of
`Z₂`: for `w` in the disc and `i < p`,

  `Z₂ = w`,  `Z₁ = √(2 - |w|²) · exp (i (arcsin (Im (w ^ q) / (2 - |w|²) ^ (p / 2)) + 2π i) / p)`,

and where `|Z₁| ≤ 1` it is the union of `q` graphs over the closed unit disc of `Z₁`: for `u` in
the disc and `j < q`,

  `Z₁ = u`,
  `Z₂ = √(2 - |u|²) · exp (i (π - arcsin (Im (u ^ p) / (2 - |u|²) ^ (q / 2)) + 2π j) / q)`.

These are `p + q` closed discs.  Two of the same kind are disjoint; the `i`-th of the first kind
and the `j`-th of the second kind meet in one arc of the Clifford torus, on which
`Z₁ ^ p = e^{iα}`, `Z₂ ^ q = e^{i(π - α)}` with `cos α ≥ 0`; it is a side of both boundary
circles, cut into `2 q` and `2 p` equal sides, traversed in opposite directions.  The other
sides are arcs of the torus knot.

* `Knot.Milnor.root`, `Knot.Milnor.exists_root`: the `n`-th roots of a complex number given by
  its modulus and an angle;
* `Knot.Milnor.depCoord`, `Knot.Milnor.depCoord_pow`, `Knot.Milnor.exists_depCoord`: the
  coordinate that depends on the other one on a sheet of the fibre;
* `Knot.Milnor.discP`, `Knot.Milnor.discQ`: the discs of the two families, and
  `Knot.Milnor.mem_range_discP_or_discQ`: they cover the fibre;
* `Knot.Milnor.discArc_discQ_eq_reverseArc`: the common sides;
* `Knot.Milnor.exists_discs_closedFibre`: the closed fibre as a system of discs.
-/

open Set Function Metric

noncomputable section

namespace Knot.Milnor

open Surface Knot.OpenBook Complex

/-- The `k`-th of the `n`-th roots of the complex number with modulus `r ^ n` and angle `β`. -/
def root (n : ℕ) (r β : ℝ) (k : ℕ) : ℂ :=
  (r : ℂ) * exp (((β + 2 * Real.pi * k) / n : ℝ) * I)

/-- The roots are the first one turned by the powers of a primitive root of unity. -/
theorem root_eq (n : ℕ) (r β : ℝ) (k : ℕ) :
    root n r β k = (r : ℂ) * exp (((β / n : ℝ) : ℂ) * I) * exp (2 * Real.pi * I / n) ^ k := by
  rw [← exp_nat_mul, mul_assoc (r : ℂ), ← exp_add, root]
  congr 2
  push_cast
  ring

/-- The `n`-th power of a root. -/
theorem root_pow {n : ℕ} (hn : n ≠ 0) (r β : ℝ) (k : ℕ) :
    root n r β k ^ n = (r : ℂ) ^ n * exp (β * I) := by
  rw [root, mul_pow, ← exp_nat_mul]
  congr 1
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h : (n : ℂ) * (((β + 2 * Real.pi * k) / n : ℝ) * I) = β * I + k * (2 * Real.pi * I) := by
    push_cast
    field_simp
  rw [h, exp_add, exp_nat_mul, exp_two_pi_mul_I, one_pow, mul_one]

/-- The modulus of a root. -/
theorem norm_root (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (β : ℝ) (k : ℕ) : ‖root n r β k‖ = r := by
  rw [root, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr]

/-- Different roots are different. -/
theorem root_injective {n : ℕ} {r : ℝ} (hr : r ≠ 0) (β : ℝ) {k k' : ℕ} (hk : k < n)
    (hk' : k' < n) (h : root n r β k = root n r β k') : k = k' := by
  have hn : n ≠ 0 := by omega
  rw [root_eq, root_eq] at h
  have h0 : (r : ℂ) * exp (((β / n : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hr) (exp_ne_zero _)
  exact (isPrimitiveRoot_exp n hn).pow_inj hk hk' (mul_left_cancel₀ h0 h)

/-- Every `n`-th root of the complex number with modulus `r ^ n` and angle `β` is one of the
roots. -/
theorem exists_root {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : r ≠ 0) (β : ℝ) {Z : ℂ}
    (hZ : Z ^ n = (r : ℂ) ^ n * exp (β * I)) : ∃ k < n, Z = root n r β k := by
  have h0 : (r : ℂ) * exp (((β / n : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.2 hr) (exp_ne_zero _)
  have h1 : (Z / ((r : ℂ) * exp (((β / n : ℝ) : ℂ) * I))) ^ n = 1 := by
    rw [div_pow, hZ, mul_pow, ← exp_nat_mul]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have h : (n : ℂ) * (((β / n : ℝ) : ℂ) * I) = β * I := by
      push_cast
      field_simp
    rw [h]
    exact div_self (mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.2 hr)) (exp_ne_zero _))
  have : NeZero n := ⟨hn⟩
  obtain ⟨k, hk, hk'⟩ := (isPrimitiveRoot_exp n hn).eq_pow_of_pow_eq_one h1
  refine ⟨k, hk, ?_⟩
  rw [root_eq, hk', mul_div_cancel₀ _ h0]


/-- The angle with sine `t` whose cosine has the sign of `ε`: it is `arcsin t` for `ε = 1` and
`π - arcsin t` for `ε = -1`. -/
def branchAngle (ε t : ℝ) : ℝ := (1 - ε) * (Real.pi / 2) + ε * Real.arcsin t

/-- The point of the unit circle at the angle `branchAngle ε t`. -/
theorem exp_branchAngle {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {t : ℝ} (ht : |t| ≤ 1) :
    exp (branchAngle ε t * I) = ((ε * √(1 - t ^ 2) : ℝ) : ℂ) + t * I := by
  have ht' := abs_le.1 ht
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re]
    rcases hε with rfl | rfl
    · simp [branchAngle, Real.cos_arcsin]
    · have h : branchAngle (-1) t = Real.pi - Real.arcsin t := by
        rw [branchAngle]
        ring
      simp [h, Real.cos_pi_sub, Real.cos_arcsin]
  · rw [exp_ofReal_mul_I_im]
    rcases hε with rfl | rfl
    · simp [branchAngle, Real.sin_arcsin ht'.1 ht'.2]
    · have h : branchAngle (-1) t = Real.pi - Real.arcsin t := by
        rw [branchAngle]
        ring
      simp [h, Real.sin_pi_sub, Real.sin_arcsin ht'.1 ht'.2]

/-- The coordinate that depends on the other one on a sheet of the closed Milnor fibre: for the
free coordinate `v` of modulus at most one it is the `k`-th of the `n`-th roots of the complex
number of modulus `(2 - |v|²) ^ (n / 2)` with the imaginary part of `v ^ m` whose real part has
the sign of `ε`. -/
def depCoord (n m : ℕ) (ε : ℝ) (k : ℕ) (v : ℂ) : ℂ :=
  root n (√(2 - ‖v‖ ^ 2)) (branchAngle ε ((v ^ m).im / √(2 - ‖v‖ ^ 2) ^ n)) k

/-- The radius of the dependent coordinate is at least one. -/
theorem one_le_sqrt_two_sub {v : ℂ} (hv : ‖v‖ ≤ 1) : 1 ≤ √(2 - ‖v‖ ^ 2) := by
  rw [Real.le_sqrt' zero_lt_one]
  nlinarith [norm_nonneg v]

/-- The modulus of the dependent coordinate. -/
theorem norm_depCoord (n m : ℕ) (ε : ℝ) (k : ℕ) (v : ℂ) :
    ‖depCoord n m ε k v‖ = √(2 - ‖v‖ ^ 2) :=
  norm_root n (Real.sqrt_nonneg _) _ k

/-- The point with the two coordinates lies on the sphere of radius `√2`. -/
theorem norm_depCoord_sq_add (n m : ℕ) (ε : ℝ) (k : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    ‖depCoord n m ε k v‖ ^ 2 + ‖v‖ ^ 2 = 2 := by
  rw [norm_depCoord, Real.sq_sqrt (by nlinarith [norm_nonneg v])]
  ring

/-- The real part of `v ^ m` is bounded by the square root that appears in the power of the
dependent coordinate. -/
theorem abs_re_pow_le (n m : ℕ) {v : ℂ} (hv : ‖v‖ ≤ 1) :
    |(v ^ m).re| ≤ √((2 - ‖v‖ ^ 2) ^ n - (v ^ m).im ^ 2) := by
  apply Real.abs_le_sqrt
  have h1 : (v ^ m).re ^ 2 + (v ^ m).im ^ 2 = ‖v ^ m‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have h2 : ‖v ^ m‖ ^ 2 ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg v) hv)
  have h3 : (1 : ℝ) ≤ (2 - ‖v‖ ^ 2) ^ n := one_le_pow₀ (by nlinarith [norm_nonneg v])
  linarith

/-- The `n`-th power of the dependent coordinate: its imaginary part is that of `v ^ m`, and its
real part has the sign of `ε`. -/
theorem depCoord_pow {n : ℕ} (hn : n ≠ 0) (m : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : ℕ) {v : ℂ}
    (hv : ‖v‖ ≤ 1) :
    depCoord n m ε k v ^ n =
      ((ε * √((2 - ‖v‖ ^ 2) ^ n - (v ^ m).im ^ 2) : ℝ) : ℂ) + ((v ^ m).im : ℂ) * I := by
  have hr := one_le_sqrt_two_sub hv
  have hR : (1 : ℝ) ≤ √(2 - ‖v‖ ^ 2) ^ n := one_le_pow₀ hr
  have hR0 : (0 : ℝ) < √(2 - ‖v‖ ^ 2) ^ n := by linarith
  have hR2 : (√(2 - ‖v‖ ^ 2) ^ n) ^ 2 = (2 - ‖v‖ ^ 2) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by nlinarith [norm_nonneg v])]
  have him : |(v ^ m).im| ≤ 1 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg v) hv
  have ht : |(v ^ m).im / √(2 - ‖v‖ ^ 2) ^ n| ≤ 1 := by
    rw [abs_div, abs_of_pos hR0, div_le_one hR0]
    linarith
  have h1 : √(2 - ‖v‖ ^ 2) ^ n * √(1 - ((v ^ m).im / √(2 - ‖v‖ ^ 2) ^ n) ^ 2) =
      √((2 - ‖v‖ ^ 2) ^ n - (v ^ m).im ^ 2) := by
    have h2 : √(2 - ‖v‖ ^ 2) ^ n = √((√(2 - ‖v‖ ^ 2) ^ n) ^ 2) := (Real.sqrt_sq hR0.le).symm
    rw [h2, ← Real.sqrt_mul (sq_nonneg _), ← h2]
    congr 1
    rw [← hR2]
    field_simp
  rw [depCoord, root_pow hn, exp_branchAngle hε ht]
  apply Complex.ext
  · simp only [← ofReal_pow, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, mul_zero,
      zero_mul, sub_zero, add_zero, mul_one]
    rw [← h1]
    ring
  · simp only [← ofReal_pow, mul_im, ofReal_re, ofReal_im, add_im, I_re, I_im, mul_zero,
      zero_mul, add_zero, mul_one, zero_add]
    field_simp


/-- Every complex number of the right modulus whose `n`-th power has the imaginary part of
`v ^ m` and a real part of the sign of `ε` is a value of the dependent coordinate. -/
theorem exists_depCoord {n : ℕ} (hn : n ≠ 0) (m : ℕ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {v : ℂ}
    (hv : ‖v‖ ≤ 1) {Z : ℂ} (hZ : ‖Z‖ ^ 2 + ‖v‖ ^ 2 = 2) (him : (Z ^ n).im = (v ^ m).im)
    (hre : 0 ≤ ε * (Z ^ n).re) : ∃ k < n, Z = depCoord n m ε k v := by
  have hr := one_le_sqrt_two_sub hv
  have h1 : Z ^ n = depCoord n m ε 0 v ^ n := by
    rw [depCoord_pow hn m hε 0 hv]
    have h2 : (Z ^ n).re ^ 2 + (Z ^ n).im ^ 2 = (2 - ‖v‖ ^ 2) ^ n := by
      have h3 : (Z ^ n).re ^ 2 + (Z ^ n).im ^ 2 = ‖Z ^ n‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [h3, norm_pow, ← pow_mul, mul_comm, pow_mul]
      congr 1
      linarith
    apply Complex.ext
    · simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
        add_zero]
      rw [← him, ← h2, add_sub_cancel_right, Real.sqrt_sq_eq_abs]
      rcases hε with rfl | rfl
      · rw [one_mul] at hre ⊢
        exact (abs_of_nonneg hre).symm
      · rw [abs_of_nonpos (by linarith)]
        ring
    · simp [him]
  rw [depCoord, root_pow hn] at h1
  exact exists_root hn (by linarith) _ h1

/-- The dependent coordinate is a continuous function of the free coordinate on the closed unit
disc. -/
theorem continuous_depCoord (n m : ℕ) (ε : ℝ) (k : ℕ) :
    Continuous fun w : closedBall (0 : ℂ) 1 => depCoord n m ε k (w : ℂ) := by
  have h1 : Continuous fun w : closedBall (0 : ℂ) 1 => √(2 - ‖(w : ℂ)‖ ^ 2) := by fun_prop
  have h2 : Continuous fun w : closedBall (0 : ℂ) 1 =>
      ((w : ℂ) ^ m).im / √(2 - ‖(w : ℂ)‖ ^ 2) ^ n :=
    (Complex.continuous_im.comp (by fun_prop)).div (h1.pow n) fun w =>
      pow_ne_zero _ (by
        have := one_le_sqrt_two_sub (mem_closedBall_zero_iff.1 w.2)
        linarith)
  have h3 := Real.continuous_arcsin.comp h2
  unfold depCoord root branchAngle
  fun_prop

/-- The dependent coordinate over a point of the unit circle. -/
theorem depCoord_exp (n m : ℕ) (ε : ℝ) (k : ℕ) (θ : ℝ) :
    depCoord n m ε k (exp (θ * I)) =
      exp (((branchAngle ε (Real.sin (m * θ)) + 2 * Real.pi * k) / n : ℝ) * I) := by
  have h1 : ‖exp (θ * I)‖ = 1 := norm_exp_ofReal_mul_I θ
  have h2 : (exp (θ * I) ^ m).im = Real.sin (m * θ) := by
    rw [← exp_nat_mul, ← mul_assoc, ← ofReal_natCast, ← ofReal_mul, exp_ofReal_mul_I_im]
  rw [depCoord, h1, h2]
  norm_num [root]

/-- The point of `ℝ⁴ = ℂ²` with the scaled complex coordinates `Z₁ = √2 z₁` and
`Z₂ = √2 z₂`. -/
def scaledPt (Z₁ Z₂ : ℂ) : EuclideanSpace ℝ (Fin 4) := pt (Z₁ / (√2 : ℝ)) (Z₂ / (√2 : ℝ))

/-- The first scaled coordinate of the point with given scaled coordinates. -/
@[simp] theorem sqrt_two_mul_z₁_scaledPt (Z₁ Z₂ : ℂ) :
    ((√2 : ℝ) : ℂ) * z₁ (scaledPt Z₁ Z₂) = Z₁ := by
  rw [scaledPt, z₁_pt, mul_div_cancel₀ _ sqrt_two_ne_zero]

/-- The second scaled coordinate of the point with given scaled coordinates. -/
@[simp] theorem sqrt_two_mul_z₂_scaledPt (Z₁ Z₂ : ℂ) :
    ((√2 : ℝ) : ℂ) * z₂ (scaledPt Z₁ Z₂) = Z₂ := by
  rw [scaledPt, z₂_pt, mul_div_cancel₀ _ sqrt_two_ne_zero]

/-- A point is the point with its scaled coordinates. -/
theorem scaledPt_z (x : EuclideanSpace ℝ (Fin 4)) :
    scaledPt (((√2 : ℝ) : ℂ) * z₁ x) (((√2 : ℝ) : ℂ) * z₂ x) = x := by
  rw [scaledPt, mul_div_cancel_left₀ _ sqrt_two_ne_zero, mul_div_cancel_left₀ _ sqrt_two_ne_zero,
    pt_z₁_z₂]

/-- The point with scaled coordinates on the sphere of radius `√2` lies on the unit sphere. -/
theorem scaledPt_mem_sphere {Z₁ Z₂ : ℂ} (h : ‖Z₁‖ ^ 2 + ‖Z₂‖ ^ 2 = 2) :
    scaledPt Z₁ Z₂ ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  apply pt_mem_sphere
  rw [norm_div, norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), div_pow, div_pow,
    Real.sq_sqrt zero_le_two, ← add_div, h]
  norm_num

/-- The scaled coordinates of a point of the unit sphere lie on the sphere of radius `√2`. -/
theorem norm_sq_scaled (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖((√2 : ℝ) : ℂ) * z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 +
      ‖((√2 : ℝ) : ℂ) * z₂ (x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 2 := by
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, mul_pow,
    Real.sq_sqrt zero_le_two, ← mul_add, sq_add_sq_of_mem_sphere, mul_one]

/-- The polynomial `Z₁ ^ a - Z₂ ^ b` at the point with given scaled coordinates. -/
theorem poly_scaledPt (a b : ℕ) (Z₁ Z₂ : ℂ) : poly a b (scaledPt Z₁ Z₂) = Z₁ ^ a - Z₂ ^ b := by
  rw [poly, sqrt_two_mul_z₁_scaledPt, sqrt_two_mul_z₂_scaledPt]

/-- The point with given scaled coordinates depends continuously on them. -/
theorem continuous_scaledPt : Continuous fun p : ℂ × ℂ => scaledPt p.1 p.2 := by
  unfold scaledPt
  exact continuous_pt.comp ((continuous_fst.div_const _).prodMk (continuous_snd.div_const _))


/-- The `i`-th disc of the first family: the graph of the first coordinate over the closed unit
disc of the second coordinate `Z₂ = w`, with
`Z₁ = √(2 - |w|²) · exp (i (arcsin (Im (w ^ q) / (2 - |w|²) ^ (p / 2)) + 2π i) / p)`. -/
def discP (p q i : ℕ) : C(closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun w := ⟨scaledPt (depCoord p q 1 i w) w,
    scaledPt_mem_sphere (norm_depCoord_sq_add p q 1 i (mem_closedBall_zero_iff.1 w.2))⟩
  continuous_toFun := (continuous_scaledPt.comp
    ((continuous_depCoord p q 1 i).prodMk continuous_subtype_val)).subtype_mk _

/-- The `j`-th disc of the second family: the graph of the second coordinate over the closed
unit disc of the first coordinate `Z₁ = u`, with
`Z₂ = √(2 - |u|²) · exp (i (π - arcsin (Im (u ^ p) / (2 - |u|²) ^ (q / 2)) + 2π j) / q)`. -/
def discQ (p q j : ℕ) : C(closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun u := ⟨scaledPt u (depCoord q p (-1) j u), scaledPt_mem_sphere (by
    rw [add_comm]
    exact norm_depCoord_sq_add q p (-1) j (mem_closedBall_zero_iff.1 u.2))⟩
  continuous_toFun := (continuous_scaledPt.comp
    (continuous_subtype_val.prodMk (continuous_depCoord q p (-1) j))).subtype_mk _

/-- The point of a disc of the first family over `w`. -/
theorem coe_discP (p q i : ℕ) (w : closedBall (0 : ℂ) 1) :
    (discP p q i w : EuclideanSpace ℝ (Fin 4)) = scaledPt (depCoord p q 1 i w) w := rfl

/-- The point of a disc of the second family over `u`. -/
theorem coe_discQ (p q j : ℕ) (u : closedBall (0 : ℂ) 1) :
    (discQ p q j u : EuclideanSpace ℝ (Fin 4)) = scaledPt u (depCoord q p (-1) j u) := rfl

/-- The discs of the first family are embedded. -/
theorem discP_injective (p q i : ℕ) : Injective (discP p q i) := fun w w' h => by
  have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    ((√2 : ℝ) : ℂ) * z₂ (x : EuclideanSpace ℝ (Fin 4))) h
  simp only [coe_discP, sqrt_two_mul_z₂_scaledPt] at h1
  exact Subtype.ext h1

/-- The discs of the second family are embedded. -/
theorem discQ_injective (p q j : ℕ) : Injective (discQ p q j) := fun u u' h => by
  have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    ((√2 : ℝ) : ℂ) * z₁ (x : EuclideanSpace ℝ (Fin 4))) h
  simp only [coe_discQ, sqrt_two_mul_z₁_scaledPt] at h1
  exact Subtype.ext h1

/-- The discs of the first family lie in the closed Milnor fibre over `1`. -/
theorem discP_mem_closedFibre {p : ℕ} (hp : p ≠ 0) (q i : ℕ) (w : closedBall (0 : ℂ) 1) :
    discP p q i w ∈ closedFibre p q 1 := by
  have hw : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  refine ⟨√((2 - ‖(w : ℂ)‖ ^ 2) ^ p - ((w : ℂ) ^ q).im ^ 2) - ((w : ℂ) ^ q).re, ?_, ?_⟩
  · linarith [abs_re_pow_le p q hw, le_abs_self ((w : ℂ) ^ q).re]
  · rw [coe_discP, poly_scaledPt, depCoord_pow hp q (Or.inl rfl) i hw]
    apply Complex.ext <;> simp

/-- The discs of the second family lie in the closed Milnor fibre over `1`. -/
theorem discQ_mem_closedFibre (p : ℕ) {q : ℕ} (hq : q ≠ 0) (j : ℕ) (u : closedBall (0 : ℂ) 1) :
    discQ p q j u ∈ closedFibre p q 1 := by
  have hu : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
  refine ⟨((u : ℂ) ^ p).re + √((2 - ‖(u : ℂ)‖ ^ 2) ^ q - ((u : ℂ) ^ p).im ^ 2), ?_, ?_⟩
  · linarith [abs_re_pow_le q p hu, neg_abs_le ((u : ℂ) ^ p).re]
  · rw [coe_discQ, poly_scaledPt, depCoord_pow hq p (Or.inr rfl) j hu]
    apply Complex.ext <;> simp

/-- Every point of the closed Milnor fibre over `1` lies in a disc of one of the two
families. -/
theorem mem_range_discP_or_discQ {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ closedFibre p q 1) :
    (∃ i < p, x ∈ range (discP p q i)) ∨ ∃ j < q, x ∈ range (discQ p q j) := by
  obtain ⟨c, hc, hpoly⟩ := hx
  have hZ := norm_sq_scaled x
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁, Z₁ = ((√2 : ℝ) : ℂ) * z₁ (x : EuclideanSpace ℝ (Fin 4)) := ⟨_, rfl⟩
  obtain ⟨Z₂, hZ₂⟩ : ∃ Z₂, Z₂ = ((√2 : ℝ) : ℂ) * z₂ (x : EuclideanSpace ℝ (Fin 4)) := ⟨_, rfl⟩
  have hxZ : (x : EuclideanSpace ℝ (Fin 4)) = scaledPt Z₁ Z₂ := by rw [hZ₁, hZ₂, scaledPt_z]
  rw [poly, ← hZ₁, ← hZ₂] at hpoly
  rw [← hZ₁, ← hZ₂] at hZ
  have him : (Z₁ ^ p).im = (Z₂ ^ q).im := by
    have h := congrArg Complex.im hpoly
    simp only [sub_im, mul_im, ofReal_re, ofReal_im, Circle.coe_one, one_im, one_re, mul_zero,
      zero_mul, add_zero] at h
    linarith
  have hre : (Z₂ ^ q).re ≤ (Z₁ ^ p).re := by
    have h := congrArg Complex.re hpoly
    simp only [sub_re, Circle.coe_one, mul_one, ofReal_re] at h
    linarith
  have hA : (Z₁ ^ p).re ^ 2 + (Z₁ ^ p).im ^ 2 = (‖Z₁‖ ^ p) ^ 2 := by
    rw [← norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hB : (Z₂ ^ q).re ^ 2 + (Z₂ ^ q).im ^ 2 = (‖Z₂‖ ^ q) ^ 2 := by
    rw [← norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have ha0 := norm_nonneg Z₁
  have hb0 := norm_nonneg Z₂
  have hap : 0 ≤ ‖Z₁‖ ^ p := pow_nonneg ha0 p
  have hbq : 0 ≤ ‖Z₂‖ ^ q := pow_nonneg hb0 q
  have key : (0 ≤ (Z₁ ^ p).re ∧ ‖Z₂‖ ≤ 1) ∨ ((Z₂ ^ q).re ≤ 0 ∧ ‖Z₁‖ ≤ 1) := by
    by_cases hb : ‖Z₂‖ ≤ 1
    · by_cases hA0 : 0 ≤ (Z₁ ^ p).re
      · exact Or.inl ⟨hA0, hb⟩
      · refine Or.inr ⟨by linarith, ?_⟩
        have h5 : (Z₁ ^ p).re ^ 2 ≤ (Z₂ ^ q).re ^ 2 := by nlinarith
        have h1 : ‖Z₁‖ ^ p ≤ ‖Z₂‖ ^ q := by
          rw [← sq_le_sq₀ hap hbq, ← hA, ← hB, him]
          linarith
        have h2 : ‖Z₂‖ ^ q ≤ 1 := pow_le_one₀ hb0 hb
        have h3 : 1 ≤ ‖Z₁‖ := by nlinarith
        have h4 : ‖Z₁‖ ≤ ‖Z₁‖ ^ p := le_self_pow₀ h3 hp
        linarith
    · have hb' : 1 < ‖Z₂‖ := lt_of_not_ge hb
      have ha : ‖Z₁‖ < 1 := by nlinarith
      by_cases hB0 : (Z₂ ^ q).re ≤ 0
      · exact Or.inr ⟨hB0, ha.le⟩
      · exfalso
        have h5 : (Z₂ ^ q).re ^ 2 ≤ (Z₁ ^ p).re ^ 2 := by nlinarith
        have h1 : ‖Z₂‖ ^ q ≤ ‖Z₁‖ ^ p := by
          rw [← sq_le_sq₀ hbq hap, ← hA, ← hB, him]
          linarith
        have h2 : ‖Z₁‖ ^ p ≤ ‖Z₁‖ := pow_le_of_le_one ha0 ha.le hp
        have h3 : ‖Z₂‖ ≤ ‖Z₂‖ ^ q := le_self_pow₀ hb'.le hq
        linarith
  rcases key with ⟨h0, hb⟩ | ⟨h0, ha⟩
  · obtain ⟨i, hi, hi'⟩ := exists_depCoord hp q (Or.inl rfl) hb hZ him (by linarith)
    refine Or.inl ⟨i, hi, ⟨Z₂, mem_closedBall_zero_iff.2 hb⟩, Subtype.ext ?_⟩
    rw [coe_discP, hxZ, ← hi']
  · obtain ⟨j, hj, hj'⟩ := exists_depCoord hq p (Or.inr rfl) ha (by linarith) him.symm
      (by linarith)
    refine Or.inr ⟨j, hj, ⟨Z₁, mem_closedBall_zero_iff.2 ha⟩, Subtype.ext ?_⟩
    rw [coe_discQ, hxZ, ← hj']


/-- The angle at which the `a`-th side of a circle cut into `2 n` equal sides begins, the first
side beginning at the angle `- π / (2 n)`. -/
def cutAngle (n a : ℕ) : ℝ := (2 * a - 1) * Real.pi / (2 * n)

/-- The cutting angles increase. -/
theorem cutAngle_lt {n : ℕ} (hn : n ≠ 0) (a : ℕ) : cutAngle n a < cutAngle n (a + 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  rw [cutAngle, cutAngle, div_lt_div_iff_of_pos_right (by positivity)]
  push_cast
  nlinarith [Real.pi_pos]

/-- The last cutting angle is the first one after a full turn. -/
theorem cutAngle_two_mul {n : ℕ} (hn : n ≠ 0) :
    cutAngle n (2 * n) = cutAngle n 0 + 2 * Real.pi := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [cutAngle, cutAngle]
  push_cast
  field_simp
  ring

/-- The sides of the `i`-th disc of the first family: its boundary circle cut into `2 q` equal
sides. -/
def sidesP (p q i : ℕ) : List C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  List.ofFn fun a : Fin (2 * q) => discArc (discP p q i) (cutAngle q a) (cutAngle q (a + 1))

/-- The sides of the `j`-th disc of the second family: its boundary circle cut into `2 p` equal
sides. -/
def sidesQ (p q j : ℕ) : List C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  List.ofFn fun a : Fin (2 * p) => discArc (discQ p q j) (cutAngle p a) (cutAngle p (a + 1))

/-- The discs of the first family are marked discs. -/
theorem isMarked_discP (p : ℕ) {q : ℕ} (hq : q ≠ 0) (i : ℕ) :
    IsMarked (range (discP p q i)) (sidesP p q i) 0 0 :=
  isMarked_range_closedBall (discP p q i) (discP_injective p q i) (by omega) (cutAngle q)
    (fun a _ => cutAngle_lt hq a) (cutAngle_two_mul hq)

/-- The discs of the second family are marked discs. -/
theorem isMarked_discQ {p : ℕ} (hp : p ≠ 0) (q j : ℕ) :
    IsMarked (range (discQ p q j)) (sidesQ p q j) 0 0 :=
  isMarked_range_closedBall (discQ p q j) (discQ_injective p q j) (by omega) (cutAngle p)
    (fun a _ => cutAngle_lt hp a) (cutAngle_two_mul hp)

/-- A point of an arc of the boundary circle of an embedded disc is the image of a point of the
unit circle. -/
theorem discArc_eq {X : Type*} [TopologicalSpace X] (e : C(closedBall (0 : ℂ) 1, X))
    (θ₀ θ₁ : ℝ) (s : unitInterval) :
    ∃ w : closedBall (0 : ℂ) 1,
      (w : ℂ) = exp ((((1 - (s : ℝ)) * θ₀ + s * θ₁ : ℝ) : ℂ) * I) ∧ discArc e θ₀ θ₁ s = e w :=
  ⟨_, Circle.coe_exp _, rfl⟩

/-- The arcs of the boundary circle of an embedded disc lie in the disc. -/
theorem range_discArc_subset {X : Type*} [TopologicalSpace X] (e : C(closedBall (0 : ℂ) 1, X))
    (θ₀ θ₁ : ℝ) : range (discArc e θ₀ θ₁) ⊆ range e := by
  rintro _ ⟨s, rfl⟩
  exact ⟨_, rfl⟩

/-- A disc of the first family over a point of the unit circle at which the sine of `q` times
the angle is the sine of `y`, with `y` between `- π / 2` and `π / 2`. -/
theorem coe_discP_of_sin (p q i : ℕ) {w : closedBall (0 : ℂ) 1} {θ y : ℝ}
    (hw : (w : ℂ) = exp (θ * I)) (hy : y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hsin : Real.sin (q * θ) = Real.sin y) :
    (discP p q i w : EuclideanSpace ℝ (Fin 4)) =
      scaledPt (exp (((y + 2 * Real.pi * i) / p : ℝ) * I)) (exp (θ * I)) := by
  rw [coe_discP, hw, depCoord_exp, hsin, branchAngle, Real.arcsin_sin hy.1 hy.2]
  norm_num

/-- A disc of the second family over a point of the unit circle at which the sine of `p` times
the angle is the sine of `y`, with `y` between `- π / 2` and `π / 2`. -/
theorem coe_discQ_of_sin (p q j : ℕ) {u : closedBall (0 : ℂ) 1} {θ y : ℝ}
    (hu : (u : ℂ) = exp (θ * I)) (hy : y ∈ Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hsin : Real.sin (p * θ) = Real.sin y) :
    (discQ p q j u : EuclideanSpace ℝ (Fin 4)) =
      scaledPt (exp (θ * I)) (exp (((Real.pi - y + 2 * Real.pi * j) / q : ℝ) * I)) := by
  rw [coe_discQ, hu, depCoord_exp, hsin, branchAngle, Real.arcsin_sin hy.1 hy.2]
  congr 4
  ring


/-- **The common sides.**  The side `2 i` of the `j`-th disc of the second family is the side
`2 j + 1` of the `i`-th disc of the first family traversed backwards: on it
`Z₁ = exp (i (- π / 2 + π s + 2π i) / p)` and `Z₂ = exp (i (3π / 2 - π s + 2π j) / q)`. -/
theorem discArc_discQ_eq_reverseArc {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (i j : ℕ) :
    discArc (discQ p q j) (cutAngle p (2 * i)) (cutAngle p (2 * i + 1)) =
      reverseArc (discArc (discP p q i) (cutAngle q (2 * j + 1)) (cutAngle q (2 * j + 1 + 1))) := by
  ext s : 1
  rw [reverseArc_apply]
  obtain ⟨u, hu, hQ⟩ := discArc_eq (discQ p q j) (cutAngle p (2 * i)) (cutAngle p (2 * i + 1)) s
  obtain ⟨w, hw, hP⟩ := discArc_eq (discP p q i) (cutAngle q (2 * j + 1))
    (cutAngle q (2 * j + 1 + 1)) (unitInterval.symm s)
  rw [hQ, hP]
  apply Subtype.ext
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hy : -(Real.pi / 2) + Real.pi * s ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [s.2.1, Real.pi_pos], by nlinarith [s.2.2, Real.pi_pos]⟩
  have h1 : (1 - (s : ℝ)) * cutAngle p (2 * i) + s * cutAngle p (2 * i + 1) =
      (-(Real.pi / 2) + Real.pi * s + 2 * Real.pi * i) / p := by
    rw [cutAngle, cutAngle]
    push_cast
    field_simp
    ring
  have h2 : (1 - ((unitInterval.symm s : unitInterval) : ℝ)) * cutAngle q (2 * j + 1) +
      (unitInterval.symm s : unitInterval) * cutAngle q (2 * j + 1 + 1) =
      (Real.pi - (-(Real.pi / 2) + Real.pi * s) + 2 * Real.pi * j) / q := by
    rw [cutAngle, cutAngle, unitInterval.coe_symm_eq]
    push_cast
    field_simp
    ring
  have h3 : Real.sin (p * ((1 - (s : ℝ)) * cutAngle p (2 * i) + s * cutAngle p (2 * i + 1))) =
      Real.sin (-(Real.pi / 2) + Real.pi * s) := by
    rw [h1, mul_div_cancel₀ _ hp', mul_comm (2 * Real.pi), Real.sin_add_nat_mul_two_pi]
  have h4 : Real.sin (q * ((1 - ((unitInterval.symm s : unitInterval) : ℝ)) *
      cutAngle q (2 * j + 1) + (unitInterval.symm s : unitInterval) *
      cutAngle q (2 * j + 1 + 1))) = Real.sin (-(Real.pi / 2) + Real.pi * s) := by
    rw [h2, mul_div_cancel₀ _ hq', mul_comm (2 * Real.pi), Real.sin_add_nat_mul_two_pi,
      Real.sin_pi_sub]
  rw [coe_discQ_of_sin p q j hu hy h3, coe_discP_of_sin p q i hw hy h4, h1, h2]

/-- The `p`-th power of the first coordinate at the middle of the `a`-th side of a disc of the
second family. -/
theorem z₁_pow_discArc_discQ {p : ℕ} (hp : p ≠ 0) (q j a : ℕ) :
    (((√2 : ℝ) : ℂ) * z₁ (discArc (discQ p q j) (cutAngle p a) (cutAngle p (a + 1))
      ⟨1 / 2, by norm_num, by norm_num⟩ : EuclideanSpace ℝ (Fin 4))) ^ p = (-1) ^ a := by
  obtain ⟨u, hu, h⟩ := discArc_eq (discQ p q j) (cutAngle p a) (cutAngle p (a + 1))
    ⟨1 / 2, by norm_num, by norm_num⟩
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have h1 : (p : ℂ) * ((((1 - (1 / 2 : ℝ)) * cutAngle p a + (1 / 2 : ℝ) * cutAngle p (a + 1) : ℝ) :
      ℂ) * I) = a * (Real.pi * I) := by
    rw [cutAngle, cutAngle]
    push_cast
    field_simp
    ring
  rw [h, coe_discQ, sqrt_two_mul_z₁_scaledPt, hu, ← exp_nat_mul, h1, exp_nat_mul, exp_pi_mul_I]

/-- On the discs of the first family the `p`-th power of the first coordinate has non-negative
real part. -/
theorem re_z₁_pow_discP_nonneg {p : ℕ} (hp : p ≠ 0) (q i : ℕ) (w : closedBall (0 : ℂ) 1) :
    0 ≤ ((((√2 : ℝ) : ℂ) * z₁ (discP p q i w : EuclideanSpace ℝ (Fin 4))) ^ p).re := by
  rw [coe_discP, sqrt_two_mul_z₁_scaledPt,
    depCoord_pow hp q (Or.inl rfl) i (mem_closedBall_zero_iff.1 w.2)]
  simp [Real.sqrt_nonneg]

/-- A side of a disc of the second family which lies in a disc of the first family has even
index: the middle of a side of odd index is a point of the knot at which `Z₁ ^ p = -1`. -/
theorem even_of_range_discArc_subset {p : ℕ} (hp : p ≠ 0) (q i j a : ℕ)
    (h : range (discArc (discQ p q j) (cutAngle p a) (cutAngle p (a + 1))) ⊆
      range (discP p q i)) : a % 2 = 0 := by
  obtain ⟨w, hw⟩ := h (mem_range_self ⟨1 / 2, by norm_num, by norm_num⟩)
  have h1 := re_z₁_pow_discP_nonneg hp q i w
  rw [hw, z₁_pow_discArc_discQ hp] at h1
  by_contra hodd
  have h2 : (-1 : ℂ) ^ a = -1 := Odd.neg_one_pow (Nat.odd_iff.2 (by omega))
  rw [h2] at h1
  norm_num at h1

/-- The number of sides of a disc of the second family. -/
theorem length_sidesQ (p q j : ℕ) : (sidesQ p q j).length = 2 * p := List.length_ofFn

/-- The `a`-th side of a disc of the second family. -/
theorem getElem_sidesQ (p q j a : ℕ) (ha : a < (sidesQ p q j).length) :
    (sidesQ p q j)[a] = discArc (discQ p q j) (cutAngle p a) (cutAngle p (a + 1)) := by
  simp [sidesQ]

/-- The sides of even index of a disc of the second family are its common sides with the discs
of the first family. -/
theorem discArc_discQ_mem {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) {i j : ℕ} (hi : i < p)
    (hj : j < q) :
    discArc (discQ p q j) (cutAngle p (2 * i)) (cutAngle p (2 * i + 1)) ∈ sidesQ p q j ∧
      reverseArc (discArc (discQ p q j) (cutAngle p (2 * i)) (cutAngle p (2 * i + 1))) ∈
        sidesP p q i := by
  constructor
  · exact List.mem_ofFn.2 ⟨⟨2 * i, by omega⟩, by push_cast; rfl⟩
  · rw [discArc_discQ_eq_reverseArc hp hq, reverseArc_reverseArc]
    exact List.mem_ofFn.2 ⟨⟨2 * j + 1, by omega⟩, by push_cast; rfl⟩

/-- A disc of the first family and a disc of the second family meet only in their common
side. -/
theorem inter_subset_range_discArc {p : ℕ} (hp : p ≠ 0) (q i j : ℕ) :
    range (discP p q i) ∩ range (discQ p q j) ⊆
      range (discArc (discQ p q j) (cutAngle p (2 * i)) (cutAngle p (2 * i + 1))) := by
  rintro x ⟨⟨w, hw⟩, u, hu⟩
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  have hu1 : ‖(u : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
  have hw1 : ‖(w : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 w.2
  have h1 : depCoord p q 1 i w = u := by
    have h := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ((√2 : ℝ) : ℂ) * z₁ (x : EuclideanSpace ℝ (Fin 4))) (hw.trans hu.symm)
    simpa only [coe_discP, coe_discQ, sqrt_two_mul_z₁_scaledPt] using h
  have h2 : ‖(u : ℂ)‖ = √(2 - ‖(w : ℂ)‖ ^ 2) := by rw [← h1, norm_depCoord]
  have h3 := one_le_sqrt_two_sub hw1
  have h4 : √(2 - ‖(w : ℂ)‖ ^ 2) = 1 := le_antisymm (h2 ▸ hu1) h3
  have hw' : ‖(w : ℂ)‖ = 1 := by
    have h5 := Real.sq_sqrt (show 0 ≤ 2 - ‖(w : ℂ)‖ ^ 2 by nlinarith [norm_nonneg (w : ℂ)])
    rw [h4] at h5
    nlinarith [norm_nonneg (w : ℂ)]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 hw'
  have hy1 := Real.neg_pi_div_two_le_arcsin (Real.sin (q * θ))
  have hy2 := Real.arcsin_le_pi_div_two (Real.sin (q * θ))
  have hu2 : (u : ℂ) =
      exp (((Real.arcsin (Real.sin (q * θ)) + 2 * Real.pi * i) / p : ℝ) * I) := by
    rw [← h1, ← hθ, depCoord_exp, branchAngle]
    norm_num
  have hs : (Real.arcsin (Real.sin (q * θ)) + Real.pi / 2) / Real.pi ∈ unitInterval :=
    ⟨div_nonneg (by linarith) Real.pi_pos.le, by
      rw [div_le_one Real.pi_pos]
      linarith⟩
  obtain ⟨u', hu', h⟩ := discArc_eq (discQ p q j) (cutAngle p (2 * i)) (cutAngle p (2 * i + 1))
    ⟨_, hs⟩
  refine ⟨⟨_, hs⟩, ?_⟩
  rw [h, ← hu]
  congr 1
  apply Subtype.ext
  rw [hu', hu2]
  congr 3
  rw [cutAngle, cutAngle]
  push_cast
  field_simp
  ring


/-- A disc of the first family and a disc of the second family have a common point. -/
theorem inter_discP_discQ_nonempty {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (i j : ℕ) :
    (range (discP p q i) ∩ range (discQ p q j)).Nonempty := by
  refine ⟨discArc (discQ p q j) (cutAngle p (2 * i)) (cutAngle p (2 * i + 1)) 0, ?_,
    range_discArc_subset _ _ _ (mem_range_self _)⟩
  rw [discArc_discQ_eq_reverseArc hp hq, reverseArc_apply]
  exact range_discArc_subset _ _ _ (mem_range_self _)

/-- **The closed Milnor fibre over `1` of `Z₁ ^ p - Z₂ ^ q` is a union of `p + q` discs glued
along `p q` arcs.**  There are marked discs `P i`, `i < p`, and `Q j`, `j < q`, in the
three-sphere whose union is the closed Milnor fibre; discs of the same family are disjoint; `P i`
and `Q j` meet exactly in the sides of `Q j` whose reverse is a side of `P i`; each `Q j` has
exactly `p` such sides, no two of them cyclically consecutive; and the fibre is connected. -/
theorem exists_discs_closedFibre {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ (P : Fin p → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (lP : Fin p → List C(unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (Q : Fin q → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (lQ : Fin q → List C(unitInterval, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      (∀ i, IsMarked (P i) (lP i) 0 0) ∧ (∀ j, IsMarked (Q j) (lQ j) 0 0) ∧
      (Pairwise fun i i' => Disjoint (P i) (P i')) ∧
      (Pairwise fun j j' => Disjoint (Q j) (Q j')) ∧
      (∀ i j, P i ∩ Q j = ⋃ c ∈ {c | c ∈ lQ j ∧ reverseArc c ∈ lP i}, range c) ∧
      (∀ (j : Fin q) (a : ℕ) (ha : a < (lQ j).length),
        ¬ ((∃ i, reverseArc ((lQ j)[a]) ∈ lP i) ∧
          ∃ i, reverseArc ((lQ j)[(a + 1) % (lQ j).length]'(Nat.mod_lt _ (by omega))) ∈ lP i)) ∧
      (∀ j, {c | c ∈ lQ j ∧ ∃ i, reverseArc c ∈ lP i}.ncard = p) ∧
      ((⋃ i, P i) ∪ ⋃ j, Q j) = closedFibre p q 1 ∧
      IsConnected (closedFibre p q 1) := by
  have hp0 : p ≠ 0 := hp.ne'
  have hq0 : q ≠ 0 := hq.ne'
  -- a side of `Q j` whose reverse is a side of `P i` lies in `P i`
  have hsub : ∀ (i : ℕ) (c : C(unitInterval, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      reverseArc c ∈ sidesP p q i → range c ⊆ range (discP p q i) := by
    intro i c hc
    obtain ⟨a, ha⟩ := List.mem_ofFn.1 hc
    rw [← range_reverseArc, ← ha]
    exact range_discArc_subset _ _ _
  -- such a side has even index
  have heven : ∀ (j : ℕ) (b : ℕ) (hb : b < (sidesQ p q j).length),
      (∃ i : Fin p, reverseArc ((sidesQ p q j)[b]) ∈ sidesP p q i) → b % 2 = 0 := by
    rintro j b hb ⟨i, hi⟩
    rw [getElem_sidesQ] at hi
    exact even_of_range_discArc_subset hp0 q i j b (hsub i _ hi)
  have hunion : ((⋃ i : Fin p, range (discP p q i)) ∪ ⋃ j : Fin q, range (discQ p q j)) =
      closedFibre p q 1 := by
    apply Subset.antisymm
    · rintro x (hx | hx)
      · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hx
        exact discP_mem_closedFibre hp0 q i w
      · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hx
        exact discQ_mem_closedFibre p hq0 j u
    · intro x hx
      rcases mem_range_discP_or_discQ hp0 hq0 hx with ⟨i, hi, h⟩ | ⟨j, hj, h⟩
      · exact Or.inl (mem_iUnion.2 ⟨⟨i, hi⟩, h⟩)
      · exact Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, h⟩)
  refine ⟨fun i => range (discP p q i), fun i => sidesP p q i, fun j => range (discQ p q j),
    fun j => sidesQ p q j, fun i => isMarked_discP p hq0 i, fun j => isMarked_discQ hp0 q j,
    ?_, ?_, ?_, ?_, ?_, hunion, ?_⟩
  · -- the discs of the first family are disjoint
    intro i i' hii'
    refine Set.disjoint_left.2 ?_
    rintro x ⟨w, hw⟩ ⟨w', hw'⟩
    have h := hw.trans hw'.symm
    have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ((√2 : ℝ) : ℂ) * z₂ (x : EuclideanSpace ℝ (Fin 4))) h
    have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ((√2 : ℝ) : ℂ) * z₁ (x : EuclideanSpace ℝ (Fin 4))) h
    simp only [coe_discP, sqrt_two_mul_z₂_scaledPt] at h2
    simp only [coe_discP, sqrt_two_mul_z₁_scaledPt, ← h2] at h1
    have hr := one_le_sqrt_two_sub (mem_closedBall_zero_iff.1 w.2)
    exact hii' (Fin.ext (root_injective (by linarith) _ i.2 i'.2 h1))
  · -- the discs of the second family are disjoint
    intro j j' hjj'
    refine Set.disjoint_left.2 ?_
    rintro x ⟨u, hu⟩ ⟨u', hu'⟩
    have h := hu.trans hu'.symm
    have h1 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ((√2 : ℝ) : ℂ) * z₁ (x : EuclideanSpace ℝ (Fin 4))) h
    have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      ((√2 : ℝ) : ℂ) * z₂ (x : EuclideanSpace ℝ (Fin 4))) h
    simp only [coe_discQ, sqrt_two_mul_z₁_scaledPt] at h1
    simp only [coe_discQ, sqrt_two_mul_z₂_scaledPt, ← h1] at h2
    have hr := one_le_sqrt_two_sub (mem_closedBall_zero_iff.1 u.2)
    exact hjj' (Fin.ext (root_injective (by linarith) _ j.2 j'.2 h2))
  · -- the intersections are the common sides
    intro i j
    apply Subset.antisymm
    · intro x hx
      have h := discArc_discQ_mem hp0 hq0 i.2 j.2
      exact mem_iUnion₂.2 ⟨_, h, inter_subset_range_discArc hp0 q i j hx⟩
    · intro x hx
      obtain ⟨c, ⟨hc, hc'⟩, hxc⟩ := mem_iUnion₂.1 hx
      obtain ⟨a, ha⟩ := List.mem_ofFn.1 hc
      refine ⟨hsub i c hc' hxc, ?_⟩
      rw [← ha] at hxc
      exact range_discArc_subset _ _ _ hxc
  · -- no two common sides are consecutive
    rintro j a ha ⟨h1, h2⟩
    have h3 := heven j a ha h1
    have h4 := heven j _ _ h2
    rw [length_sidesQ, Nat.mod_mod_of_dvd _ (Dvd.intro p rfl)] at h4
    omega
  · -- there are `p` common sides
    intro j
    have hset : {c | c ∈ sidesQ p q j ∧ ∃ i : Fin p, reverseArc c ∈ sidesP p q i} =
        (fun i : Fin p => discArc (discQ p q j) (cutAngle p (2 * i)) (cutAngle p (2 * i + 1))) ''
          univ := by
      ext c
      constructor
      · rintro ⟨hc, hc'⟩
        obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.1 hc
        have h1 := heven j b hb hc'
        rw [length_sidesQ] at hb
        refine ⟨⟨b / 2, by omega⟩, mem_univ _, ?_⟩
        rw [getElem_sidesQ]
        have h2 : 2 * (b / 2) = b := by omega
        simp only [h2]
      · rintro ⟨i, -, rfl⟩
        have h := discArc_discQ_mem hp0 hq0 i.2 j.2
        exact ⟨h.1, i, h.2⟩
    have hinj : Injective fun i : Fin p =>
        discArc (discQ p q j) (cutAngle p (2 * i)) (cutAngle p (2 * i + 1)) := by
      intro i i' h
      beta_reduce at h
      by_contra hne
      have hlen := length_sidesQ p q j
      have hi : 2 * (i : ℕ) < (sidesQ p q j).length := by omega
      have hi' : 2 * (i' : ℕ) < (sidesQ p q j).length := by omega
      have h1 := (isMarked_discQ hp0 q j).isClosedChain.separated (2 * i) (2 * i') hi hi'
        ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 2, by norm_num, by norm_num⟩
        (fun h => hne (Fin.ext (by omega)))
        (by rw [getElem_sidesQ, getElem_sidesQ, h])
      rcases h1 with ⟨-, h2, -⟩ | ⟨-, h2, -⟩
      · have := congrArg Subtype.val h2
        norm_num at this
      · have := congrArg Subtype.val h2
        norm_num at this
    rw [hset, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
  · -- the fibre is connected
    rw [← hunion]
    have hball : ConnectedSpace (closedBall (0 : ℂ) 1) :=
      Subtype.connectedSpace ((convex_closedBall (0 : ℂ) 1).isConnected
        ⟨0, mem_closedBall_self zero_le_one⟩)
    have hP : ∀ i, IsPreconnected (range (discP p q i)) := fun i =>
      (isConnected_range (discP p q i).continuous).isPreconnected
    have hQ : ∀ j, IsPreconnected (range (discQ p q j)) := fun j =>
      (isConnected_range (discQ p q j).continuous).isPreconnected
    have h1 : IsPreconnected (⋃ i : Fin p, (range (discP p q i) ∪ range (discQ p q 0))) := by
      refine isPreconnected_iUnion ⟨discQ p q 0 ⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩
        fun i => (hP i).union' (inter_discP_discQ_nonempty hp0 hq0 i 0) (hQ 0)
      exact mem_iInter.2 fun i => Or.inr (mem_range_self _)
    have h2 : IsPreconnected (⋃ j : Fin q, (range (discQ p q j) ∪
        ⋃ i : Fin p, (range (discP p q i) ∪ range (discQ p q 0)))) := by
      refine isPreconnected_iUnion ⟨discP p q 0 ⟨0, mem_closedBall_self zero_le_one⟩, ?_⟩
        fun j => (hQ j).union' ?_ h1
      · exact mem_iInter.2 fun j => Or.inr (mem_iUnion.2 ⟨⟨0, hp⟩, Or.inl (mem_range_self _)⟩)
      · obtain ⟨x, hx1, hx2⟩ := inter_discP_discQ_nonempty hp0 hq0 0 j
        exact ⟨x, hx2, mem_iUnion.2 ⟨⟨0, hp⟩, Or.inl hx1⟩⟩
    have h3 : ((⋃ i : Fin p, range (discP p q i)) ∪ ⋃ j : Fin q, range (discQ p q j)) =
        ⋃ j : Fin q, (range (discQ p q j) ∪
          ⋃ i : Fin p, (range (discP p q i) ∪ range (discQ p q 0))) := by
      apply Subset.antisymm
      · rintro x (hx | hx)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
          exact mem_iUnion.2 ⟨⟨0, hq⟩, Or.inr (mem_iUnion.2 ⟨i, Or.inl hi⟩)⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
          exact mem_iUnion.2 ⟨j, Or.inl hj⟩
      · intro x hx
        obtain ⟨j, hj | hj⟩ := mem_iUnion.1 hx
        · exact Or.inr (mem_iUnion.2 ⟨j, hj⟩)
        · obtain ⟨i, hi | hi⟩ := mem_iUnion.1 hj
          · exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
          · exact Or.inr (mem_iUnion.2 ⟨⟨0, hq⟩, hi⟩)
    rw [h3]
    exact ⟨⟨_, mem_iUnion.2 ⟨⟨0, hq⟩, Or.inl (mem_range_self
      (⟨0, mem_closedBall_self zero_le_one⟩ : closedBall (0 : ℂ) 1))⟩⟩, h2⟩

end Knot.Milnor
