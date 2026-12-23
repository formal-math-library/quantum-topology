/-
The classes of disks between two great circles of the sphere and the count of their holomorphic
disks.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.SphereBigons

/-!
# The classes and the disk counts of two great circles

For the real line with `∞` and the unit circle on the Riemann sphere a class of Whitney disks
has one Maslov index and at most one multiplicity at every point off the circles, the turns of
the four reference points.  These turns are not arbitrary: the two bigons from `-1` to `1`
together turn once more often than the two others along a disk from `-1` to `1`, and equally
often along a disk from a crossing to itself.  The classes of Maslov index one with holomorphic
disks are those of the four bigons, so a count of disks is a sum of two terms.

## Main results

* `HeegaardFloer.SphereMaslov.sub_eq_two_mul_turns`: the relation between the four turns.
* `HeegaardFloer.SphereMaslov.hasClassMaslovIndex_mk_iff`,
  `HeegaardFloer.SphereMaslov.eq_turns_of_hasClassMultiplicity`,
  `HeegaardFloer.SphereMaslov.hasClassMultiplicity_bigonClass_iff`: index and multiplicities.
* `HeegaardFloer.SphereMaslov.diskCount_self`, `HeegaardFloer.SphereMaslov.diskCount_eq_add`:
  the counts.
-/

open Set Metric Complex OnePoint
open Canon.Models.RiemannSphereOnePoint

open scoped Manifold ContDiff Real

noncomputable section

namespace HeegaardFloer

namespace ModelDisk

/-- A continuous function on the circle that avoids the non-positive reals on the arc of
non-negative real part and the non-negative reals on the other arc winds as often as the
principal arguments at `-i` and `i` say. -/
theorem hasWinding_of_slitPlane {g : ℂ → ℂ} (hc : ContinuousOn g (sphere 0 1))
    (hα : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → g z ∈ slitPlane)
    (hβ : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → -g z ∈ slitPlane) {n : ℤ}
    (hn : (arg (g I) - arg (-g I)) - (arg (g (-I)) - arg (-g (-I))) = 2 * π * n) :
    HasWinding g n := by
  have hgc : Continuous fun t : ℝ => g (Complex.exp (t * I)) :=
    hc.comp_continuous (by fun_prop) fun t => by simp [Complex.norm_exp_ofReal_mul_I]
  have hargc : ContinuousOn arg slitPlane := fun z hz =>
    (Complex.continuousAt_arg hz).continuousWithinAt
  have hαt : ∀ t ∈ Icc (-(π / 2)) (π / 2), g (Complex.exp (t * I)) ∈ slitPlane := fun t ht =>
    hα _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht)
  have hβt : ∀ t ∈ Icc (π / 2) (3 * π / 2), -g (Complex.exp (t * I)) ∈ slitPlane := fun t ht =>
    hβ _ (Complex.norm_exp_ofReal_mul_I t) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
  refine ⟨fun t => arg (g (Complex.exp (t * I))),
    fun t => arg (-g (Complex.exp (t * I))) + π, hargc.comp hgc.continuousOn hαt,
    (hargc.comp hgc.neg.continuousOn hβt).add continuousOn_const,
    fun t ht => exp_arg_mul_I (slitPlane_ne_zero (hαt t ht)), fun t ht => ?_, ?_⟩
  · push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      exp_arg_mul_I (slitPlane_ne_zero (hβt t ht)), norm_neg]
    ring
  · simp only [exp_pi_div_two_mul_I', exp_neg_pi_div_two_mul_I, exp_three_pi_div_two_mul_I]
    linarith

end ModelDisk

namespace SphereMaslov

open ModelDisk SphereLift

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  powerCharted power_isManifold power_isManifold_real

variable {x y : Fin 1 → OnePoint ℂ}

/-- The quotient of the functions of the two bigons from `-1` to `1` by those of the two bigons
from `1` to `-1`. -/
def crossRatio (v : ℂ × ℂ) : ℂ :=
  (pointValue (regionPoint 0) v * pointValue (regionPoint 3) v) /
    (pointValue (regionPoint 1) v * pointValue (regionPoint 2) v)

/-- The quotient in affine coordinates, off `∞`. -/
theorem crossRatio_eq {e : ℂ} {v : ℂ × ℂ} (h2 : v.2 ≠ 0) (h1 : v.1 = e * v.2) :
    crossRatio v = (e ^ 2 + 3 / 2 * I * e + 1) / (e ^ 2 - 3 / 2 * I * e + 1) := by
  have hn : pointValue (regionPoint 0) v * pointValue (regionPoint 3) v =
      v.2 ^ 2 * (e ^ 2 + 3 / 2 * I * e + 1) := by
    simp only [pointValue, regionPoint, h1, Matrix.cons_val_zero, Matrix.cons_val_three,
      Matrix.tail_cons, Matrix.head_cons]
    linear_combination (-v.2 ^ 2) * Complex.I_sq
  have hd : pointValue (regionPoint 1) v * pointValue (regionPoint 2) v =
      v.2 ^ 2 * (e ^ 2 - 3 / 2 * I * e + 1) := by
    simp only [pointValue, regionPoint, h1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination (-v.2 ^ 2) * Complex.I_sq
  rw [crossRatio, hn, hd, mul_div_mul_left _ _ (pow_ne_zero 2 h2)]

/-- Over the real circle the quotient avoids the non-positive reals. -/
theorem crossRatio_mem_slitPlane {v : ℂ × ℂ} (hv : v ≠ 0) (h : toSphere v ∈ realCircle 0) :
    crossRatio v ∈ slitPlane := by
  by_cases h2 : v.2 = 0
  · have h1 : v.1 ≠ 0 := fun h1 => hv (Prod.ext h1 h2)
    have : crossRatio v = 1 := by simp [crossRatio, pointValue, h2, h1]
    rw [this]
    exact one_mem_slitPlane
  rw [toSphere_of_snd_ne_zero h2, coe_mem_realCircle] at h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, v.1 / v.2 = r := ⟨(v.1 / v.2).re, Complex.ext rfl (by simp [h])⟩
  rw [crossRatio_eq h2 ((div_eq_iff h2).1 hr), Complex.mem_slitPlane_iff]
  set a : ℝ := r ^ 2 + 1 with ha
  set b : ℝ := 3 / 2 * r with hb
  have he : (((r : ℂ) ^ 2 + 3 / 2 * I * r + 1) / ((r : ℂ) ^ 2 - 3 / 2 * I * r + 1)) =
      (a + b * I) / (a - b * I) := by
    rw [ha, hb]
    push_cast
    ring_nf
  rw [he]
  have hpos : 0 < normSq ((a : ℂ) - b * I) := normSq_pos.2 fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    nlinarith
  by_cases hb0 : b = 0
  · left
    have ha0 : a ≠ 0 := by positivity
    simp [hb0, ha0]
  · right
    rw [Complex.div_im]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_re, add_im,
      mul_im, sub_im, mul_one, zero_add, add_zero, sub_zero, zero_sub]
    rw [← sub_div, ne_eq, div_eq_zero_iff, not_or]
    refine ⟨fun h0 => hb0 ?_, hpos.ne'⟩
    have : b * a = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (by nlinarith)

/-- Over the unit circle the quotient avoids the non-negative reals. -/
theorem neg_crossRatio_mem_slitPlane {v : ℂ × ℂ} (h : toSphere v ∈ unitCircle 0) :
    -crossRatio v ∈ slitPlane := by
  have h2 : v.2 ≠ 0 := fun h2 =>
    infty_notMem_unitCircle (k := 0) (toSphere_of_snd_eq_zero h2 ▸ h)
  rw [toSphere_of_snd_ne_zero h2, coe_mem_unitCircle] at h
  set e := v.1 / v.2 with he
  have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  have hee : e ^ 2 + 1 = e * (2 * e.re : ℝ) := by
    have h1 : e * (starRingEnd ℂ) e = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
      norm_num
    rw [← Complex.add_conj, mul_add, h1, sq]
  rw [crossRatio_eq h2 (div_eq_iff h2 |>.1 he.symm), Complex.mem_slitPlane_iff]
  rw [show e ^ 2 + 3 / 2 * I * e + 1 = e * (((2 * e.re : ℝ) : ℂ) + (3 / 2 : ℝ) * I) by
      push_cast at hee ⊢; linear_combination hee,
    show e ^ 2 - 3 / 2 * I * e + 1 = e * (((2 * e.re : ℝ) : ℂ) - (3 / 2 : ℝ) * I) by
      push_cast at hee ⊢; linear_combination hee,
    mul_div_mul_left _ _ he0]
  have hpos : 0 < normSq (((2 * e.re : ℝ) : ℂ) - (3 / 2 : ℝ) * I) := normSq_pos.2 fun h0 => by
    have := congrArg Complex.im h0
    simp at this
  by_cases hr : e.re = 0
  · left
    simp [hr]
  · right
    rw [Complex.neg_im, neg_ne_zero, Complex.div_im]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_re, add_im,
      mul_im, sub_im, mul_one, zero_add, add_zero, sub_zero, zero_sub]
    rw [← sub_div, ne_eq, div_eq_zero_iff, not_or]
    exact ⟨fun h0 => hr (by linarith), hpos.ne'⟩

/-- At the crossings the principal arguments of the quotient and of its negative differ by `π`,
with the sign of the crossing. -/
theorem arg_crossRatio_sub {v : ℂ × ℂ} {e : ℝ} (he : e = 1 ∨ e = -1) (hv : v ≠ 0)
    (h : toSphere v = ((e : ℂ) : OnePoint ℂ)) :
    arg (crossRatio v) - arg (-crossRatio v) = e * π := by
  have h2 : v.2 ≠ 0 := fun h2 =>
    OnePoint.infty_ne_coe _ ((toSphere_of_snd_eq_zero h2).symm.trans h)
  rw [crossRatio_eq h2 ((toSphere_eq_coe_iff hv).1 h)]
  rcases he with rfl | rfl
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos]
    · ring
    · norm_num [Complex.div_im, Complex.normSq, pow_two]
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg]
    · ring
    · norm_num [Complex.div_im, Complex.normSq, pow_two]

/-- **The relation between the turns.**  Along a Whitney disk from `a` to `b`, with `a`, `b` in
`{-1, 1}`, twice the difference of the turns of the two pairs of bigons is `b - a`. -/
theorem sub_eq_two_mul_turns {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hx : x = pt a) (hy : y = pt b)
    {n : Fin 4 → ℤ} (hn : ∀ i, Turns (regionPoint i) u (n i)) :
    b - a = 2 * ((n 0 + n 3 - n 1 - n 2 : ℤ) : ℝ) := by
  obtain ⟨L, hL⟩ := exists_isLift u
  have hnum := ((hn 0).hasWinding hL).mul ((hn 3).hasWinding hL)
  have hden := ((hn 1).hasWinding hL).mul ((hn 2).hasWinding hL)
  have hbd : ∀ z : ℂ, ‖z‖ = 1 → ∃ hz : z ∈ closedBall (0 : ℂ) 1,
      L z ≠ 0 ∧ toSphere (L z) = u ⟨z, hz⟩ 0 := fun z hz => by
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    exact ⟨hz', (hL.2 z hz').1, (hL.2 z hz').2.trans (by simp [diskExtension, hz'])⟩
  have hcont : ContinuousOn (fun z => crossRatio (L z)) (sphere 0 1) := by
    have hLc := hL.1.mono (sphere_subset_closedBall (x := (0 : ℂ)) (ε := 1))
    exact (((continuous_pointValue _).comp_continuousOn hLc).mul
      ((continuous_pointValue _).comp_continuousOn hLc)).div
      (((continuous_pointValue _).comp_continuousOn hLc).mul
        ((continuous_pointValue _).comp_continuousOn hLc))
      fun z hz => hden.ne_zero (mem_sphere_zero_iff_norm.1 hz)
  obtain ⟨m, hm⟩ := exists_hasWinding hcont fun z hz =>
    div_ne_zero (hnum.ne_zero hz) (hden.ne_zero hz)
  have hsum : m + (n 1 + n 2) = n 0 + n 3 :=
    ((hm.mul hden).congr fun z hz => by
      rw [crossRatio, div_mul_cancel₀ _ (hden.ne_zero hz)]).unique hnum
  have hdef : m = n 0 + n 3 - n 1 - n 2 := by omega
  have hend : ∀ (c : ℂ) (d : ℝ), ‖c‖ = 1 → (d = 1 ∨ d = -1) →
      (∀ hc : c ∈ closedBall (0 : ℂ) 1, u ⟨c, hc⟩ = pt d) →
      arg (crossRatio (L c)) - arg (-crossRatio (L c)) = d * π := fun c d hc hd hcd => by
    obtain ⟨hz, hv, hvu⟩ := hbd c hc
    exact arg_crossRatio_sub hd hv (hvu.trans (congrFun (hcd hz) 0))
  have hI := hend I b (by simp) hb fun hc => (hu.2.1 ⟨I, hc⟩ rfl).trans hy
  have hmI := hend (-I) a (by simp) ha fun hc => (hu.1 ⟨-I, hc⟩ rfl).trans hx
  obtain ⟨k, hk⟩ : ∃ k : ℤ, b - a = 2 * k := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    exacts [⟨0, by norm_num⟩, ⟨-1, by norm_num⟩, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩]
  have hw : HasWinding (fun z => crossRatio (L z)) k := by
    refine hasWinding_of_slitPlane hcont (fun z hz hre => ?_) (fun z hz hre => ?_) ?_
    · obtain ⟨hz', hv, hvu⟩ := hbd z hz
      exact crossRatio_mem_slitPlane hv
        (hvu ▸ FirstPower.mem_torus_model_iff.1 (hu.2.2.1 ⟨z, hz'⟩ hz hre))
    · obtain ⟨hz', -, hvu⟩ := hbd z hz
      exact neg_crossRatio_mem_slitPlane
        (hvu ▸ FirstPower.mem_torus_model_iff.1 (hu.2.2.2 ⟨z, hz'⟩ hz hre))
    · rw [hI, hmI, ← sub_mul, hk]
      ring
  rw [hk, ← hdef, hm.unique hw]

/-- The Maslov index of the class of a disk is the sum of its four turns, and there is no
other. -/
theorem hasClassMaslovIndex_mk_iff {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    {n : Fin 4 → ℤ} (hn : ∀ i, Turns (regionPoint i) u (n i)) (μ : ℤ) :
    HasClassMaslovIndex qS realCircle unitCircle
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle)
          x y) μ ↔ μ = ∑ i, n i := by
  refine ⟨fun ⟨v, hv, hcl, hμ⟩ => ?_, fun h => ⟨u, hu, rfl, (hasMaslovIndex_iff hu hn μ).2 h⟩⟩
  exact (hasMaslovIndex_iff hu hn μ).1 (hasMaslovIndex_of_class_eq hv hu hcl hμ)

/-- A multiplicity of a class at a point off the circles is the turn of the reference point of
the bigon of the point. -/
theorem eq_turns_of_hasClassMultiplicity {u : C(closedBall (0 : ℂ) 1, Fin 1 → OnePoint ℂ)}
    (hu : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y u)
    {p : ℂ} (hr : p.im ≠ 0) (hn : ‖p‖ ≠ 1) {j : Fin 4} (hj : SameRegion (regionPoint j) p)
    {k : ℤ} (hk : Turns (regionPoint j) u k) {m : ℤ}
    (h : HasClassMultiplicity qS realCircle unitCircle (p : OnePoint ℂ)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle)
        x y) m) : m = k := by
  obtain ⟨v, hv, hcl, hm⟩ := h
  exact ((turns_iff_of_class_eq hr hn hv hu hcl m).1 (turns_of_hasMultiplicity hm)).unique
    (turns_of_sameRegion (im_regionPoint_ne_zero j) (norm_regionPoint_ne_one j) hr hn hj hu hk)

/-- The class of the bigon `i`, between any points equal to its two corners. -/
def bigonClass (i : Fin 4)
    (h : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y (bigon i)) :
    WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle) x y :=
  Quot.mk _ ⟨bigon i, h⟩

/-- The class of a bigon has the one Maslov index one. -/
theorem hasClassMaslovIndex_bigonClass_iff {i : Fin 4}
    (h : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y (bigon i))
    (μ : ℤ) : HasClassMaslovIndex qS realCircle unitCircle (bigonClass i h) μ ↔ μ = 1 :=
  (hasClassMaslovIndex_mk_iff h (turns_bigon i) μ).trans (by simp)

/-- The class of a bigon has the one multiplicity one in its own region and zero in the
others. -/
theorem hasClassMultiplicity_bigonClass_iff {i j : Fin 4}
    (h : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y (bigon i))
    {p : ℂ} (hr : p.im ≠ 0) (hn : ‖p‖ ≠ 1) (hj : SameRegion (regionPoint j) p) (m : ℤ) :
    HasClassMultiplicity qS realCircle unitCircle (p : OnePoint ℂ) (bigonClass i h) m ↔
      m = if j = i then 1 else 0 := by
  refine ⟨fun hm => eq_turns_of_hasClassMultiplicity h hr hn hj (turns_bigon i j) hm, ?_⟩
  rintro rfl
  refine ⟨bigon i, h, rfl, ?_⟩
  by_cases hji : j = i
  · rw [if_pos hji]
    exact (hasMultiplicity_bigon i hr hn).1 (hji ▸ hj)
  · rw [if_neg hji]
    refine (hasMultiplicity_bigon i hr hn).2 fun hi => hji (sameRegion_regionPoint_iff.1 ?_)
    exact ⟨hj.1.trans hi.1.symm, hj.2.trans hi.2.symm⟩

/-- The bigon from `a` with the other end `b` has one of two numbers, fixed by `a`. -/
theorem eq_or_eq_of_pt_corner {i : Fin 4} (h : pt (corner i) = pt (-1)) : i = 0 ∨ i = 3 := by
  have h' : corner i = -1 := OnePoint.coe_eq_coe.1 (congrFun h 0)
  fin_cases i
  · exact Or.inl rfl
  · norm_num [corner] at h'
  · norm_num [corner] at h'
  · exact Or.inr rfl

/-- The bigon from `1` has one of two numbers. -/
theorem eq_or_eq_of_pt_corner_one {i : Fin 4} (h : pt (corner i) = pt 1) : i = 1 ∨ i = 2 := by
  have h' : corner i = 1 := OnePoint.coe_eq_coe.1 (congrFun h 0)
  fin_cases i
  · norm_num [corner] at h'
  · exact Or.inl rfl
  · exact Or.inr rfl
  · norm_num [corner] at h'

/-- A class with one holomorphic disk of Maslov index one at least is the class of a bigon. -/
theorem exists_eq_bigonClass
    {φ : WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle) x y}
    (hμ : HasClassMaslovIndex qS realCircle unitCircle φ 1)
    (hne : (unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) sphereJ (torus.model qS realCircle)
      (torus.model qS unitCircle) x y φ).ncard ≠ 0) :
    ∃ i h, x = pt (corner i) ∧ y = pt (-corner i) ∧ φ = bigonClass i h := by
  obtain ⟨v, hv, rfl, hvμ⟩ := hμ
  by_contra hcon
  refine hne ?_
  rw [unparametrizedModuli_eq_empty hv hvμ fun i hi heq => hcon ⟨i, hi, ?_, ?_, heq.symm⟩,
    Set.ncard_empty]
  · exact (hi.1 ⟨-I, by simp⟩ rfl).symm.trans ((isWhitneyDisk_bigon i).1 ⟨-I, by simp⟩ rfl)
  · exact (hi.2.1 ⟨I, by simp⟩ rfl).symm.trans ((isWhitneyDisk_bigon i).2.1 ⟨I, by simp⟩ rfl)

/-- No disk from a point to itself is counted. -/
theorem diskCount_self
    (P : WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle) x x → Prop) :
    diskCount qS realCircle unitCircle sphereJ x x P = 0 := by
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · by_contra hne
    obtain ⟨i, -, h1, h2, -⟩ := exists_eq_bigonClass h.1 fun h0 => hne (by rw [h0, Nat.cast_zero])
    have h3 : corner i = -corner i := OnePoint.coe_eq_coe.1 (congrFun (h1.symm.trans h2) 0)
    fin_cases i <;> norm_num [corner] at h3
  · rfl

open Classical in
/-- Between two crossings that are the two corners of the bigons `i` and `j` alone, a count is
the sum of the terms of these two classes. -/
theorem diskCount_eq_add {i j : Fin 4} (hij : i ≠ j)
    (hi : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y (bigon i))
    (hj : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y (bigon j))
    (honly : ∀ k, x = pt (corner k) → k = i ∨ k = j)
    (P : WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle) x y → Prop) :
    diskCount qS realCircle unitCircle sphereJ x y P =
      (if P (bigonClass i hi) then 1 else 0) + (if P (bigonClass j hj) then 1 else 0) := by
  have hne : bigonClass i hi ≠ bigonClass j hj := fun h => hij (eq_of_class_bigon_eq hi hj h)
  have hterm : ∀ k (hk : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle)
      x y (bigon k)),
      (if HasClassMaslovIndex qS realCircle unitCircle (bigonClass k hk) 1 ∧ P (bigonClass k hk)
        then ((unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) sphereJ (torus.model qS realCircle)
          (torus.model qS unitCircle) x y (bigonClass k hk)).ncard : ZMod 2) else 0) =
        if P (bigonClass k hk) then 1 else 0 := fun k hk => by
    rw [hasClassMaslovIndex_bigonClass_iff hk 1, bigonClass, unparametrizedModuli_bigon hk,
      Set.ncard_singleton, Nat.cast_one]
    simp
  unfold diskCount
  rw [finsum_eq_sum_of_support_subset _ (s := {bigonClass i hi, bigonClass j hj}),
    Finset.sum_pair hne, ← hterm i hi, ← hterm j hj]
  intro φ hφ
  rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hφ
  obtain ⟨⟨hμ, -⟩, hne0⟩ := hφ
  obtain ⟨k, hk, hxk, -, rfl⟩ :=
    exists_eq_bigonClass hμ fun h0 => hne0 (by rw [h0, Nat.cast_zero])
  rcases honly k hxk with rfl | rfl <;> simp

end SphereMaslov

end HeegaardFloer
