import Canon.Knot.PeripheralPair
import Canon.Lemmas.Knot.ChainLink
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChainMaps

/-!
# A tube of the chain of three circles

The chain is numbered here with its middle circle last.  Its tube is the product, in the
coordinates of the pair of pants times the circle, of small discs about the two missing points
and, about the middle circle, of a disc at infinity.  So every loop on the twists of this tube is,
in these coordinates, a pair of loops of constant speed.

## Main definitions and results

* `Knot.ChainLink.middleLast`, `Knot.ChainLink.middleLastTube`: the link and its tube.
* `Knot.ChainLink.preservesOrientation_middleLastTube`: it preserves orientation.
* `Knot.ChainLink.pantsHomeomorph`: the complement is the pair of pants times the circle.
* `Knot.ChainLink.pantsHomeomorph_symm_torusLoop`: the loops on the twisted tube.
-/

open scoped Manifold ContDiff
open Metric Function Knot.SphereTube Surface.PointPush
open Manifold3 (stdOrientationRealComplex)
open Manifold3.KeyChain (sphereCoord coSphereCoord coordFun squash squash_zero)

noncomputable section

namespace Knot.ChainLink

/-- The position in the chain of the `i`-th component, the middle circle coming last. -/
def position : Fin 3 ↪ Fin 3 :=
  ⟨![1, 2, 0], by decide⟩

/-- The chain of three circles with its middle circle last. -/
def middleLast : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  chainLink.sublink position

/-- The centre of the disc around the `i`-th circle. -/
def discCentre : Fin 3 → ℂ := ![0, 1, 0]

/-- The point of the plane with disc coordinate `w` around the `i`-th circle. -/
def discMap (i : Fin 3) (w : ℂ) : ℂ := discCentre i + squash (1 / 4) 1 w

/-- The coordinates of the sphere that carry the `i`-th tube. -/
def chart : Fin 3 → ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ![sphereCoord, sphereCoord, coSphereCoord]

/-- The tubes. -/
def middleLastTubeFun (i : Fin 3) (x : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  chart i (x.1, squash 4 1 (discMap i x.2))

/-- The disc maps stay within the disc of radius `1/4`. -/
theorem norm_squash_quarter_lt (w : ℂ) : ‖squash (1 / 4) 1 w‖ < 1 / 4 := by
  have h := Manifold3.KeyChain.norm_squash_sq_lt (k := 1 / 4) (m := 1) (by norm_num) one_pos w
  rw [one_mul] at h
  exact abs_lt_of_sq_lt_sq' h (by norm_num) |>.2

/-- Squashed points lie where the coordinates describe the sphere. -/
theorem norm_squash_four_lt (ζ : ℂ) : ‖squash 4 1 ζ‖ < 4 := by
  have h := Manifold3.KeyChain.norm_squash_sq_lt (k := 4) (m := 1) (by norm_num) one_pos ζ
  rw [one_mul] at h
  exact abs_lt_of_sq_lt_sq' h (by norm_num) |>.2

/-- The coordinates of the sphere after squashing are the coordinates of the chain. -/
theorem coe_sphereCoord_squash (t : ℝ) (ζ : ℂ) :
    (sphereCoord (t, squash 4 1 ζ) : EuclideanSpace ℝ (Fin 4)) =
      point ζ (Complex.exp (t * Complex.I)) := by
  have hz : ‖((t, squash 4 1 ζ) : ℝ × ℂ).2‖ < 4 := norm_squash_four_lt ζ
  rw [Manifold3.KeyChain.coe_sphereCoord hz]
  have hS : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hD : 0 < 1 + (ζ.re ^ 2 + ζ.im ^ 2) := by positivity
  have hr : √(1 - ((squash 4 1 ζ).re ^ 2 + (squash 4 1 ζ).im ^ 2) / 16) =
      (√(1 + (ζ.re ^ 2 + ζ.im ^ 2)))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    simp only [squash, one_mul, Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_pow, div_pow,
      Real.sq_sqrt hD.le]
    field_simp
    ring
  rw [euclidean_four_ext_iff]
  simp only [coordFun, point, hr, Complex.norm_exp_ofReal_mul_I, one_pow, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    hS, add_comm _ (1 : ℝ)]
  refine ⟨?_, ?_, trivial, trivial⟩ <;>
    simp only [squash, one_mul, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;> ring

/-- The exchanged coordinates after squashing are the coordinates of the chain, exchanged. -/
theorem coe_coSphereCoord_squash (t : ℝ) (ζ : ℂ) :
    (coSphereCoord (t, squash 4 1 ζ) : EuclideanSpace ℝ (Fin 4)) =
      point (Complex.exp (t * Complex.I)) ζ := by
  have hz : ‖((t, squash 4 1 ζ) : ℝ × ℂ).2‖ < 4 := norm_squash_four_lt ζ
  rw [Manifold3.KeyChain.coe_coSphereCoord hz, ← Manifold3.KeyChain.coe_sphereCoord hz,
    coe_sphereCoord_squash, euclidean_four_ext_iff]
  simp [point, Manifold.swapPairs_apply, add_comm]

/-- The tubes of the two outer circles. -/
theorem coe_middleLastTubeFun {i : Fin 3} (hi : i ≠ 2) (x : ℝ × ℂ) :
    (middleLastTubeFun i x : EuclideanSpace ℝ (Fin 4)) =
      point (discMap i x.2) (Complex.exp (x.1 * Complex.I)) := by
  fin_cases i
  · exact coe_sphereCoord_squash _ _
  · exact coe_sphereCoord_squash _ _
  · exact absurd rfl hi

/-- The tube of the middle circle. -/
theorem coe_middleLastTubeFun_two (x : ℝ × ℂ) :
    (middleLastTubeFun 2 x : EuclideanSpace ℝ (Fin 4)) =
      point (Complex.exp (x.1 * Complex.I)) (squash (1 / 4) 1 x.2) := by
  refine (coe_coSphereCoord_squash _ _).trans ?_
  simp [discMap, discCentre]

/-- The tubes are smooth. -/
theorem contMDiff_middleLastTubeFun (i : Fin 3) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (middleLastTubeFun i) := by
  intro x
  have h : ‖((x.1, squash 4 1 (discMap i x.2)) : ℝ × ℂ).2‖ < 4 := norm_squash_four_lt _
  have hc : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (chart i) (x.1, squash 4 1 (discMap i x.2)) := by
    fin_cases i
    exacts [Manifold3.KeyChain.contMDiffAt_sphereCoord h,
      Manifold3.KeyChain.contMDiffAt_sphereCoord h, Manifold3.KeyChain.contMDiffAt_coSphereCoord h]
  exact hc.comp x (contDiff_fst.prodMk ((Manifold3.KeyChain.contDiff_squash zero_le_one).comp
    (contDiff_const.add ((Manifold3.KeyChain.contDiff_squash zero_le_one).comp
      contDiff_snd)))).contMDiff.contMDiffAt

/-- A squashing map with a translation is smooth. -/
theorem contDiff_squashShift (k : ℝ) (c : ℂ) :
    ContDiff ℝ ∞ fun y : ℝ × ℂ => (y.1, c + squash k 1 y.2) :=
  contDiff_fst.prodMk
    (contDiff_const.add ((Manifold3.KeyChain.contDiff_squash zero_le_one).comp contDiff_snd))

/-- The tubes preserve orientation. -/
theorem preserves_middleLastTubeFun (i : Fin 3) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (middleLastTubeFun i) := fun x => by
  set p : ℝ × ℂ → ℝ × ℂ := fun y => (y.1, discCentre i + squash (1 / 4) 1 y.2) with hp
  set q : ℝ × ℂ → ℝ × ℂ := fun y => (y.1, 0 + squash 4 1 y.2) with hq
  have he : middleLastTubeFun i = chart i ∘ (q ∘ p) := funext fun y => by
    simp only [Function.comp_apply, hp, hq, zero_add]
    rfl
  have h : ‖(q (p x)).2‖ < 4 := by simpa [hq] using norm_squash_four_lt _
  have hc : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
        (Manifold.sphereOrientation 3) (chart i) ((q ∘ p) x) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (chart i) ((q ∘ p) x) := by
    fin_cases i
    exacts [⟨Manifold3.KeyChain.preservesAt_sphereCoord h,
        (Manifold3.KeyChain.contMDiffAt_sphereCoord h).mdifferentiableAt (by simp)⟩,
      ⟨Manifold3.KeyChain.preservesAt_sphereCoord h,
        (Manifold3.KeyChain.contMDiffAt_sphereCoord h).mdifferentiableAt (by simp)⟩,
      ⟨Manifold3.KeyChain.preservesAt_coSphereCoord h,
        (Manifold3.KeyChain.contMDiffAt_coSphereCoord h).mdifferentiableAt (by simp)⟩]
  have hpd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) p x :=
    ((contDiff_squashShift (1 / 4) (discCentre i)).contMDiff).mdifferentiableAt (by simp)
  have hqd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) q (p x) :=
    ((contDiff_squashShift 4 0).contMDiff).mdifferentiableAt (by simp)
  have hpo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) p x :=
    Manifold3.KeyChain.preservesAt_squash (by norm_num) zero_le_one (discCentre i) x
  have hqo : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) q (p x) :=
    Manifold3.KeyChain.preservesAt_squash (by norm_num) zero_le_one 0 (p x)
  rw [he]
  exact hc.1.comp (hqo.comp hpo hqd hpd) hc.2 (hqd.comp x hpd)

/-- The differential of a tube is injective. -/
theorem mfderiv_middleLastTubeFun_injective (i : Fin 3) (x : ℝ × ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (middleLastTubeFun i) x) := by
  obtain ⟨A, hA, -⟩ := preserves_middleLastTubeFun i x
  exact fun u v h => A.injective (by rw [hA, hA]; exact h)

/-- The tubes are periodic. -/
theorem middleLastTubeFun_add_two_pi (i : Fin 3) (t : ℝ) (w : ℂ) :
    middleLastTubeFun i (t + 2 * Real.pi, w) = middleLastTubeFun i (t, w) := by
  have he : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp (t * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_periodic]
  apply Subtype.ext
  by_cases hi : i = 2
  · subst hi
    rw [coe_middleLastTubeFun_two, coe_middleLastTubeFun_two, he]
  · rw [coe_middleLastTubeFun hi, coe_middleLastTubeFun hi, he]

/-- The tube of an outer circle misses the tube of the middle circle. -/
theorem middleLastTubeFun_ne_two {i : Fin 3} (hi : i ≠ 2) (x y : ℝ × ℂ) :
    middleLastTubeFun i x ≠ middleLastTubeFun 2 y := by
  intro h
  have h' := congrArg Subtype.val h
  rw [coe_middleLastTubeFun hi, coe_middleLastTubeFun_two] at h'
  have hz := congrArg (fun p => ‖zCoord p‖) h'
  have hw := congrArg (fun p => ‖wCoord p‖) h'
  have h1 : ‖discMap i x.2‖ ≤ 5 / 4 := by
    refine (norm_add_le _ _).trans ?_
    have := norm_squash_quarter_lt x.2
    have : ‖discCentre i‖ ≤ 1 := by fin_cases i <;> simp [discCentre]
    linarith
  have h2 := norm_squash_quarter_lt y.2
  simp only [zCoord_point, wCoord_point, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one, one_pow] at hz hw
  set a := |(√(‖discMap i x.2‖ ^ 2 + 1))⁻¹|
  set b := |(√(1 + ‖squash (1 / 4) 1 y.2‖ ^ 2))⁻¹|
  have ha : 0 < a := abs_pos.2 (inv_ne_zero (by positivity))
  have hb : 0 < b := abs_pos.2 (inv_ne_zero (by positivity))
  nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_lt_mul_of_pos_left h2 hb]

/-- Two points of the tubes agree only if they agree in one tube up to periods. -/
theorem middleLastTubeFun_eq (i j : Fin 3) (s t : ℝ) (w w' : ℂ)
    (h : middleLastTubeFun i (s, w) = middleLastTubeFun j (t, w')) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hij : i = 2 ↔ j = 2 := by
    constructor <;> intro e <;> subst e <;> by_contra hne
    · exact middleLastTubeFun_ne_two hne _ _ h.symm
    · exact middleLastTubeFun_ne_two hne _ _ h
  have key : (squash 4 1 (discMap i w) = squash 4 1 (discMap j w')) ∧
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    have a := norm_squash_four_lt (discMap i w)
    have b := norm_squash_four_lt (discMap j w')
    have hb : ∀ {z z' : ℂ}, ‖z‖ < 4 → ‖z'‖ < 4 →
        (sphereCoord (s, z) = sphereCoord (t, z') → z = z' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
        (coSphereCoord (s, z) = coSphereCoord (t, z') →
          z = z' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) := fun {z z'} hz hz' => by
      have hs : sphereCoord (s, z) = sphereCoord (t, z') →
          z = z' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun e => by
        have e' := congrArg Subtype.val e
        rw [Manifold3.KeyChain.coe_sphereCoord (show ‖((s, z) : ℝ × ℂ).2‖ < 4 from hz),
          Manifold3.KeyChain.coe_sphereCoord (show ‖((t, z') : ℝ × ℂ).2‖ < 4 from hz')] at e'
        have h0 : coordFun (s, z) 0 = coordFun (t, z') 0 := by rw [e']
        have h1 : coordFun (s, z) 1 = coordFun (t, z') 1 := by rw [e']
        have h2 : coordFun (s, z) 2 = coordFun (t, z') 2 := by rw [e']
        have h3 : coordFun (s, z) 3 = coordFun (t, z') 3 := by rw [e']
        simp only [coordFun, Matrix.cons_val] at h0 h1 h2 h3
        obtain rfl : z = z' := Complex.ext (by linarith) (by linarith)
        have hr := (Real.sqrt_pos.2 (Manifold3.KeyChain.radicand_pos hz)).ne'
        exact ⟨rfl, Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
          (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr h2) (mul_left_cancel₀ hr h3)) |>.imp
            fun k hk => by linarith⟩
      refine ⟨hs, fun e => hs ?_⟩
      have e' := congrArg Subtype.val e
      rw [Manifold3.KeyChain.coe_coSphereCoord (show ‖((s, z) : ℝ × ℂ).2‖ < 4 from hz),
        Manifold3.KeyChain.coe_coSphereCoord (show ‖((t, z') : ℝ × ℂ).2‖ < 4 from hz')] at e'
      apply Subtype.ext
      rw [Manifold3.KeyChain.coe_sphereCoord (show ‖((s, z) : ℝ × ℂ).2‖ < 4 from hz),
        Manifold3.KeyChain.coe_sphereCoord (show ‖((t, z') : ℝ × ℂ).2‖ < 4 from hz')]
      exact Manifold.swapPairs.injective e'
    by_cases hi : i = 2
    · obtain rfl := hij.1 hi
      subst hi
      exact (hb a b).2 h
    · have hj : j ≠ 2 := fun e => hi (hij.2 e)
      have hc : ∀ {l : Fin 3}, l ≠ 2 → chart l = sphereCoord := fun {l} hl => by
        fin_cases l <;> first | rfl | exact absurd rfl hl
      have h' : chart i (s, squash 4 1 (discMap i w)) = chart j (t, squash 4 1 (discMap j w')) := h
      rw [hc hi, hc hj] at h'
      exact (hb a b).1 h'
  have hd := Manifold3.KeyChain.squash_injective (by norm_num : (4 : ℝ) ≠ 0) zero_le_one key.1
  obtain rfl : i = j := by
    by_contra hne
    have h1 := norm_squash_quarter_lt w
    have h2 := norm_squash_quarter_lt w'
    have hc : ‖discCentre i - discCentre j‖ < 1 / 2 := by
      have e : discCentre i - discCentre j = squash (1 / 4) 1 w' - squash (1 / 4) 1 w := by
        simp only [discMap] at hd
        linear_combination hd
      rw [e]
      linarith [norm_sub_le (squash (1 / 4) 1 w') (squash (1 / 4) 1 w)]
    fin_cases i <;> fin_cases j <;> simp_all [discCentre] <;> norm_num at hc
  exact ⟨rfl, Manifold3.KeyChain.squash_injective (by norm_num : (1 / 4 : ℝ) ≠ 0) zero_le_one
    (add_left_cancel hd), key.2⟩

/-- The tube of the chain with its middle circle last. -/
def middleLastTube : Tube middleLast where
  toFun := middleLastTubeFun
  contMDiff' i := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_middleLastTubeFun i
  periodic' := middleLastTubeFun_add_two_pi
  mfderiv_injective' i x := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_middleLastTubeFun_injective i x
  injective' := middleLastTubeFun_eq
  core' i t := by
    apply Subtype.ext
    change (middleLastTubeFun i (t, 0) : EuclideanSpace ℝ (Fin 4)) = curve (position i) t
    have hs : (√2)⁻¹ = √2 / 2 := Real.sqrt_div_self.symm
    fin_cases i <;> simp only [middleLastTubeFun, chart, discMap, discCentre, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, squash_zero (1 / 4) 1, add_zero]
    · rw [coe_sphereCoord_squash, show position 0 = 1 from rfl, curve_one_eq]
      simp [point, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    · rw [coe_sphereCoord_squash, show position 1 = 2 from rfl, curve_two_eq]
      have h2 : √((1 : ℝ) + 1) = √2 := by norm_num
      simp [point, euclidean_four_ext_iff, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, h2, hs]
    · rw [coe_coSphereCoord_squash, show position 2 = 0 from rfl, curve_zero_eq]
      simp [point, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]

/-- The tube preserves orientation. -/
theorem preservesOrientation_middleLastTube :
    middleLastTube.PreservesOrientation (Manifold.sphereOrientation 3) :=
  preserves_middleLastTubeFun

/-- Renumbering does not change the complement. -/
theorem complement_middleLast :
    (chainLink.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      middleLast.complement := by
  ext x
  change x ∈ chainLink.complement ↔ x ∈ middleLast.complement
  rw [Link.mem_complement, Link.mem_complement]
  have hsurj : Function.Surjective position := by decide
  refine ⟨fun h i t => h (position i) t, fun h j t => ?_⟩
  obtain ⟨i, rfl⟩ := hsurj j
  exact h i t

/-- The complement is the pair of pants times the circle. -/
def pantsHomeomorph : twicePuncturedPlane × Circle ≃ₜ middleLast.complement :=
  homeomorph.trans (Homeomorph.setCongr complement_middleLast)

/-- The radius, in the coordinate of the pants, of the torus around an outer circle. -/
def meridianRadius : ℝ := 1 / (4 * √2)

/-- The radius is positive and less than `1/4`. -/
theorem meridianRadius_mem : meridianRadius ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
  have h : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨by unfold meridianRadius; positivity, ?_⟩
  unfold meridianRadius
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- On the unit circle the disc map is a rotation scaled by the radius. -/
theorem squash_quarter_circle (u : Circle) :
    squash (1 / 4) 1 u = (meridianRadius : ℂ) * u := by
  have h : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linarith
  rw [squash, one_mul, h, Complex.real_smul, meridianRadius]
  norm_num
  ring

/-- The circles on the pair of pants swept by the meridians of the outer circles and by the
parallel of the middle one. -/
def pantsCircle (i : Fin 3) : C(Circle, twicePuncturedPlane) where
  toFun u :=
    ⟨discCentre i + ((![meridianRadius, meridianRadius, meridianRadius⁻¹] i : ℝ) : ℂ) * u, by
      obtain ⟨h0, h1⟩ := meridianRadius_mem
      have h4 : 4 < meridianRadius⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) h0]
        linarith
      have hn : ∀ (z : ℂ) (r : ℝ), 0 < r → r ≠ ‖z‖ → (r : ℂ) * u ≠ z := by
        intro z r hr hz e
        refine hz ?_
        rw [← e, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
      refine mem_twicePuncturedPlane.2 ?_
      fin_cases i <;> simp only [discCentre, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, zero_add, ne_eq]
      · exact ⟨hn 0 _ h0 (by simpa using h0.ne'), hn 1 _ h0 (by simp; linarith)⟩
      · exact ⟨fun e => hn (-1) _ h0 (by simp; linarith) (by linear_combination e),
          fun e => hn 0 _ h0 (by simpa using h0.ne') (by linear_combination e)⟩
      · exact ⟨hn 0 _ (inv_pos.2 h0) (by simp [h0.ne']), hn 1 _ (inv_pos.2 h0) (by simp; linarith)⟩⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The winding numbers, on the pants and on the circle, of a loop of the twisted tube. -/
def torusWinding (k : Fin 3 → ℤ) (i : Fin 3) (p q : ℤ) : ℤ × ℤ :=
  if i = 2 then (q, p + k i * q) else (p + k i * q, q)

/-- The loops on the twists of the tube, in the coordinates of the pants times the circle. -/
theorem pantsHomeomorph_symm_torusLoop (k : Fin 3 → ℤ) (i : Fin 3) (p q : ℤ)
    (s : unitInterval) :
    pantsHomeomorph.symm ((middleLastTube.twist k).torusLoop i p q s) =
      (pantsCircle i (Circle.exp ((torusWinding k i p q).1 * (2 * Real.pi * s))),
        Circle.exp ((torusWinding k i p q).2 * (2 * Real.pi * s))) := by
  rw [Homeomorph.symm_apply_eq]
  refine Subtype.ext (Subtype.ext ?_)
  set v : Circle := Circle.exp ((p + k i * q : ℤ) * (2 * Real.pi * s)) with hv
  have hw : Complex.exp (k i * ((q * (2 * Real.pi * s) : ℝ) : ℂ) * Complex.I) *
      Complex.exp ((p : ℂ) * (2 * Real.pi * (s : ℝ)) * Complex.I) = v := by
    rw [hv, Circle.coe_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  show (middleLastTubeFun i ((q * (2 * Real.pi * s) : ℝ),
      Complex.exp (k i * ((q * (2 * Real.pi * s) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((p : ℂ) * (2 * Real.pi * (s : ℝ)) * Complex.I)) : EuclideanSpace ℝ (Fin 4)) = _
  rw [hw]
  by_cases hi : i = 2
  · subst hi
    rw [coe_middleLastTubeFun_two, squash_quarter_circle]
    show _ = point _ _
    have h0 := meridianRadius_mem.1
    have hw2 : torusWinding k 2 p q = (q, p + k 2 * q) := if_pos rfl
    rw [hw2]
    conv_rhs => rw [← point_smul h0]
    congr 1
    · simp only [pantsCircle, discCentre, ContinuousMap.coe_mk, Matrix.cons_val, zero_add,
        Complex.ofReal_inv, Circle.coe_exp]
      rw [mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 h0.ne')]
  · rw [coe_middleLastTubeFun hi]
    show _ = point _ _
    have hw2 : torusWinding k i p q = (p + k i * q, q) := if_neg hi
    rw [hw2]
    congr 1
    · simp only [discMap, squash_quarter_circle, pantsCircle, ContinuousMap.coe_mk]
      fin_cases i <;> first | exact absurd rfl hi | simp [hv]

end Knot.ChainLink
