/-
A complex coordinate transverse to the three rays whose pull-back by the corner map is a square.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.CornerMap

/-!
# The transverse coordinate of the corner map

The function `rayCoord = v (1 - v²)`, with `v` the stereographic coordinate of the direction, has
surjective derivative at the points of the three rays and vanishes on them.  At a singular point
other than the origin its composite with the corner map is a non-vanishing multiple of the square
of a transverse complex coordinate.

## Main results

* `GaugeAnalysis.WebAtlas.surjective_fderiv_rayCoord`: a coordinate transverse to the rays.
* `GaugeAnalysis.WebAtlas.exists_square_rayCoord`: its pull-back is a square.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter InstantonWeb InstantonWeb.FlatModel Complex

noncomputable section

namespace GaugeAnalysis.WebAtlas

/-- The stereographic coordinate of the direction of a point, with pole at `-e₂`. -/
def stereo (p : E3) : ℂ := ((p 0 : ℂ) - I * p 1) / ((‖p‖ + p 2 : ℝ) : ℂ)

/-- A coordinate transverse to each of the three rays. -/
def rayCoord (p : E3) : ℂ := stereo p * (1 - stereo p ^ 2)

/-- Where the coordinate is defined. -/
def rayCoordDomain : Set E3 := {p | p ≠ 0 ∧ 0 < ‖p‖ + p 2}

theorem isOpen_rayCoordDomain : IsOpen rayCoordDomain :=
  isOpen_ne.inter (isOpen_lt continuous_const (continuous_norm.add (PiLp.continuous_apply 2 _ 2)))

theorem smoothNear_ofReal {f : E3 → ℝ} {x : E3} (h : SmoothNear f x) :
    SmoothNear (fun p => (f p : ℂ)) x :=
  h.map ofRealCLM.contDiff

theorem smoothNear_stereo {p : E3} (hp : p ∈ rayCoordDomain) : SmoothNear stereo p := by
  filter_upwards [isOpen_rayCoordDomain.mem_nhds hp] with y hy
  have c := fun k => ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_apply k y)
  have hd : ContDiffAt ℝ ∞ (fun z : E3 => ((‖z‖ + z 2 : ℝ) : ℂ)) y :=
    ofRealCLM.contDiff.contDiffAt.comp y ((contDiffAt_norm ℝ hy.1).add (contDiffAt_apply 2 y))
  exact ((c 0).sub (contDiffAt_const.mul (c 1))).mul (hd.inv (by exact_mod_cast hy.2.ne'))

theorem smoothNear_rayCoord {p : E3} (hp : p ∈ rayCoordDomain) : SmoothNear rayCoord p :=
  (smoothNear_stereo hp).mono fun _ h => h.mul (contDiffAt_const.sub (h.pow 2))

theorem modelDirections_mem (k : Fin 3) {t : ℝ} (ht : 0 < t) :
    t • modelDirections k ∈ rayCoordDomain := by
  have hne : modelDirections k ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : E3 => p 0) h
    have h2 := congrArg (fun p : E3 => p 2) h
    fin_cases k <;> simp [modelDirections] at h0 h2
  refine ⟨smul_ne_zero ht.ne' hne, ?_⟩
  have hn : 0 < ‖t • modelDirections k‖ := norm_pos_iff.2 (smul_ne_zero ht.ne' hne)
  have h2 : 0 ≤ (t • modelDirections k) 2 := by fin_cases k <;> simp [modelDirections, ht.le]
  linarith

/-- The inverse of the stereographic coordinate on the sphere of radius `t`. -/
def stereoInverse (t : ℝ) (ζ : ℂ) : E3 :=
  (t / (1 + (ζ.re ^ 2 + ζ.im ^ 2))) • pt (2 * ζ.re) (-(2 * ζ.im)) (1 - (ζ.re ^ 2 + ζ.im ^ 2))

theorem norm_stereoInverse {t : ℝ} (ht : 0 < t) (ζ : ℂ) : ‖stereoInverse t ζ‖ = t := by
  refine (sq_eq_sq₀ (norm_nonneg _) ht.le).1 ?_
  rw [norm_sq_eq]
  have : 0 < 1 + (ζ.re ^ 2 + ζ.im ^ 2) := by positivity
  simp [sq3, stereoInverse]
  field_simp
  ring

theorem stereo_stereoInverse {t : ℝ} (ht : 0 < t) (ζ : ℂ) : stereo (stereoInverse t ζ) = ζ := by
  have h0 : 0 < 1 + (ζ.re ^ 2 + ζ.im ^ 2) := by positivity
  have hsum : t + stereoInverse t ζ 2 = 2 * t / (1 + (ζ.re ^ 2 + ζ.im ^ 2)) := by
    simp [stereoInverse]; field_simp; ring
  rw [stereo, norm_stereoInverse ht, hsum, Complex.ext_iff, Complex.div_ofReal_re,
    Complex.div_ofReal_im]
  simp only [stereoInverse, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, pt_zero, pt_one,
    sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, zero_mul, one_mul, mul_zero,
    sub_zero, zero_sub, zero_add]
  constructor <;> field_simp

theorem differentiable_stereoInverse (t : ℝ) : Differentiable ℝ (stereoInverse t) := by
  have hre : Differentiable ℝ fun ζ : ℂ => ζ.re := reCLM.differentiable
  have him : Differentiable ℝ fun ζ : ℂ => ζ.im := imCLM.differentiable
  have h1 : Differentiable ℝ fun ζ : ℂ => t / (1 + (ζ.re ^ 2 + ζ.im ^ 2)) := by
    intro ζ
    have h2 : DifferentiableAt ℝ (fun w : ℂ => 1 + (w.re ^ 2 + w.im ^ 2)) ζ :=
      (((hre ζ).pow 2).add ((him ζ).pow 2)).const_add (1 : ℝ)
    simp only [div_eq_mul_inv]
    exact (h2.inv (ne_of_gt (show 0 < 1 + (ζ.re ^ 2 + ζ.im ^ 2) by positivity))).const_mul t
  refine h1.smul (differentiable_euclidean.2 fun k => ?_)
  fin_cases k
  · exact (differentiable_const _).mul hre
  · exact ((differentiable_const _).mul him).neg
  · exact (differentiable_const _).sub ((hre.pow 2).add (him.pow 2))

theorem rayCoord_ray (k : Fin 3) {t : ℝ} (ht : 0 < t) :
    rayCoord (t • modelDirections k) = 0 ∧
      stereoInverse t (![0, 1, -1] k) = t • modelDirections k := by
  have e : stereoInverse t (![0, 1, -1] k) = t • modelDirections k := by
    refine coord_ext fun l => ?_
    fin_cases k <;> fin_cases l <;> simp [stereoInverse, modelDirections] <;> ring
  refine ⟨?_, e⟩
  rw [rayCoord, ← e, stereo_stereoInverse ht]
  fin_cases k <;> simp

/-- At the points of the rays the coordinate has surjective derivative. -/
theorem surjective_fderiv_rayCoord (k : Fin 3) {t : ℝ} (ht : 0 < t) :
    Function.Surjective (fderiv ℝ rayCoord (t • modelDirections k)) := by
  obtain ⟨-, e⟩ := rayCoord_ray k ht
  set ζ₀ : ℂ := ![0, 1, -1] k with hζ
  have hcomp : (fun ζ => rayCoord (stereoInverse t ζ)) = fun ζ => ζ * (1 - ζ ^ 2) :=
    funext fun ζ => by rw [rayCoord, stereo_stereoInverse ht]
  have hd : DifferentiableAt ℝ rayCoord (stereoInverse t ζ₀) :=
    e ▸ (smoothNear_rayCoord (modelDirections_mem k ht)).differentiableAt
  have h1 : HasDerivAt (fun ζ : ℂ => ζ * (1 - ζ ^ 2)) (1 - 3 * ζ₀ ^ 2) ζ₀ := by
    refine ((hasDerivAt_id ζ₀).mul ((hasDerivAt_const ζ₀ (1 : ℂ)).sub
      ((hasDerivAt_id ζ₀).pow 2))).congr_deriv ?_
    simp
    ring
  have hc : (1 : ℂ) - 3 * ζ₀ ^ 2 ≠ 0 := by rw [hζ]; fin_cases k <;> norm_num
  have h2 := (h1.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [← hcomp, fderiv_fun_comp ζ₀ hd (differentiable_stereoInverse t ζ₀)] at h2
  intro z
  refine ⟨fderiv ℝ (stereoInverse t) ζ₀ (z / (1 - 3 * ζ₀ ^ 2)), ?_⟩
  have h3 := DFunLike.congr_fun h2 (z / (1 - 3 * ζ₀ ^ 2))
  rw [e] at h3
  simp [hc] at h3
  exact h3

/-- The stereographic coordinate along the corner map. -/
theorem stereo_corner {x : E3} (hx : x ≠ 0) (hR : cW x - cq x ^ 2 ≠ 0) :
    stereo (corner x) =
      ((cA x * cB x : ℝ) + 4 * I * ((‖x‖ * (x 0 * x 1 * x 2) : ℝ) : ℂ)) /
        ((cW x - cq x ^ 2 : ℝ) : ℂ) := by
  have hW := (cW_pos hx).ne'
  have hm := (sq3_pos hx).ne'
  have hd : sq3 x + corner x 2 = 2 * sq3 x * (cW x - cq x ^ 2) / cW x := by
    simp [corner]; field_simp; ring
  rw [stereo, norm_corner, hd, Complex.ext_iff, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im]
  constructor
  · simp [corner]; field_simp
  · simp [corner]; field_simp; ring

/-- A complex function whose real and imaginary parts have as derivatives non-zero multiples of
two different coordinates has surjective derivative. -/
theorem surjective_fderiv_of_coordinates {η : E3 → ℂ} {x : E3} {j l : Fin 3} (hjl : j ≠ l)
    {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0)
    (h : HasFDerivAt η (c • ofRealCLM.comp (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) +
      d • (I • ofRealCLM.comp (EuclideanSpace.proj l : E3 →L[ℝ] ℝ))) x) :
    Function.Surjective (fderiv ℝ η x) := by
  intro z
  refine ⟨EuclideanSpace.single j (z.re / c) + EuclideanSpace.single l (z.im / d), ?_⟩
  rw [h.fderiv]
  apply Complex.ext <;> simp [hjl, hjl.symm] <;> field_simp

/-- At a singular point other than the origin, the coordinate pulled back by the corner map is a
non-vanishing multiple of the square of a transverse coordinate. -/
theorem exists_square_rayCoord {x : E3} (hx : x ≠ 0)
    (hs : ¬ IsFree (Finset.univ : Finset (Fin 3)) x) :
    ∃ η k : E3 → ℂ, SmoothNear η x ∧ SmoothNear k x ∧ η x = 0 ∧
      Function.Surjective (fderiv ℝ η x) ∧ k x ≠ 0 ∧
      ∀ᶠ r in 𝓝 x, rayCoord (corner r) = k r * η r ^ 2 := by
  obtain ⟨j, hj⟩ := exists_axis_of_not_isFree hs
  have ha : x j ≠ 0 := fun h => hx (by rw [hj, h, zero_smul])
  have hz : ∀ l, l ≠ j → x l = 0 := fun l hl => by rw [hj]; simp [hl]
  have hne := isOpen_ne.mem_nhds hx
  have hn : SmoothNear (fun r : E3 => ‖r‖) x := by
    filter_upwards [hne] with r hr using contDiffAt_norm ℝ hr
  have hcoord : ∀ i : Fin 3, SmoothNear (fun r : E3 => r i) x := fun i =>
    Eventually.of_forall fun r => contDiffAt_apply i r
  have hnd := hn.differentiableAt.hasFDerivAt
  have hp : ∀ i : Fin 3, HasFDerivAt (fun r : E3 => r i)
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hcA : SmoothNear cA x := Eventually.of_forall fun r => by
    have c := fun i => contDiffAt_apply i r
    exact ((((c 0).pow 2).add ((c 1).pow 2)).add ((c 2).pow 2)).add ((c 0).pow 2)
  have hcB : SmoothNear cB x := Eventually.of_forall fun r =>
    ((contDiffAt_apply 1 r).pow 2).sub ((contDiffAt_apply 2 r).pow 2)
  have hcq : SmoothNear cq x := Eventually.of_forall fun r =>
    ((contDiffAt_apply 1 r).pow 2).add ((contDiffAt_apply 2 r).pow 2)
  set R : E3 → ℝ := fun r => cW r - cq r ^ 2 with hR
  have hRsm : SmoothNear R x := by
    filter_upwards [hcA, hcB, hcq] with r h1 h2 h3
    exact ((h1.pow 2).add (h2.pow 2)).sub (h3.pow 2)
  have hC : SmoothNear corner x := smoothNear_corner hx
  have hv : SmoothNear (fun r => stereo (corner r)) x := by
    refine SmoothNear.comp (smoothNear_stereo ?_) hC
    rw [hj, corner_axis]
    exact modelDirections_mem j (by positivity)
  have hsq : ∀ r : E3, ‖r‖ ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 := norm_sq_eq
  have hvx : stereo (corner x) = ![0, 1, -1] j := by
    rw [hj, corner_axis]
    have e := rayCoord_ray j (show (0 : ℝ) < x j ^ 2 by positivity)
    rw [← e.2, stereo_stereoInverse (by positivity)]
  fin_cases j
  · -- the axis `0`
    simp only [Fin.zero_eta] at ha hvx
    have h1 := hz 1 (by decide)
    have h2 := hz 2 (by decide)
    obtain ⟨e, he, hea⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ 0 < e * x 0 := by
      rcases ha.lt_or_gt with h | h
      · exact ⟨-1, by norm_num, by linarith⟩
      · exact ⟨1, by norm_num, by linarith⟩
    let u : E3 → ℝ := fun r => ‖r‖ + e * r 0
    let s : E3 → ℂ := fun r => (r 1 : ℂ) + e • (I * r 2)
    let k : E3 → ℂ := fun r => ((u r : ℂ) ^ 4 + conj (s r) ^ 4) /
      ((2 * u r ^ 2 * R r : ℝ) : ℂ) * (1 - stereo (corner r) ^ 2)
    have hux : u x ≠ 0 := (add_pos_of_nonneg_of_pos (norm_nonneg _) hea).ne'
    have hRx : R x ≠ 0 := by
      simp [hR, cW, cA, cB, cq, sq3, h1, h2]
      positivity
    have hsx : s x = 0 := by simp [s, h1, h2]
    have hus : SmoothNear u x := by
      filter_upwards [hn, hcoord 0] with r a b using a.add (contDiffAt_const.mul b)
    have hss : SmoothNear s x := by
      filter_upwards [smoothNear_ofReal (hcoord 1), smoothNear_ofReal (hcoord 2)] with r a b
      exact a.add ((contDiffAt_const.mul b).const_smul e)
    refine ⟨s, k, hss, ?_, hsx, surjective_fderiv_of_coordinates (j := 1) (l := 2) (by decide)
      (one_ne_zero (α := ℝ)) (d := e) (fun h => by simp [h] at he) ?_, ?_, ?_⟩
    · filter_upwards [hus, hss, hRsm, hv,
        (hus.contDiffAt.continuousAt.eventually_ne hux).and
          (hRsm.contDiffAt.continuousAt.eventually_ne hRx)] with r a b c d hne'
      simp only [k, div_eq_mul_inv]
      refine (((ofRealCLM.contDiff.contDiffAt.comp r a).pow 4).add
        ((conjCLE.contDiff.contDiffAt.comp r b).pow 4)).mul
        ((ofRealCLM.contDiff.contDiffAt.comp r
          ((contDiffAt_const.mul (a.pow 2)).mul c)).inv ?_) |>.mul
        (contDiffAt_const.sub (d.pow 2))
      exact ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne'.1)) hne'.2)
    · have a1 := ofRealCLM.hasFDerivAt.comp x (hp 1)
      have a2 := ofRealCLM.hasFDerivAt.comp x (hp 2)
      exact ((a1.add ((a2.const_mul I).const_smul e))).congr_fderiv (by simp)
    · have : stereo (corner x) = 0 := by simpa using hvx
      simp [k, this, hsx, hux, hRx]
    · filter_upwards [hne, hus.contDiffAt.continuousAt.eventually_ne hux,
        hRsm.contDiffAt.continuousAt.eventually_ne hRx] with r hr hur hRr
      rw [rayCoord, show k r * s r ^ 2 = ((u r : ℂ) ^ 4 + conj (s r) ^ 4) * s r ^ 2 /
          ((2 * u r ^ 2 * R r : ℝ) : ℂ) * (1 - stereo (corner r) ^ 2) by simp only [k]; ring]
      congr 1
      rw [stereo_corner hr hRr, show cW r - cq r ^ 2 = R r from rfl,
        div_eq_div_iff (by exact_mod_cast hRr)
        (by exact_mod_cast mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hur)) hRr)]
      have hq := hsq r
      have he2 : (e : ℂ) ^ 2 = 1 := by exact_mod_cast he
      have hq' : (‖r‖ : ℂ) ^ 2 = (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2 := by
        exact_mod_cast hq
      have hsum : ((cA r * cB r : ℝ) : ℂ) + 4 * I * ((‖r‖ * (r 0 * r 1 * r 2) : ℝ) : ℂ) =
          (s r ^ 2 * (u r : ℂ) ^ 2 + conj (s r) ^ 2 * ((‖r‖ - e * r 0 : ℝ) : ℂ) ^ 2) / 2 := by
        simp [s, u, cA, cB, sq3, Complex.real_smul]
        linear_combination (-((r 1 : ℂ) ^ 2 + (e : ℂ) ^ 2 * I ^ 2 * (r 2 : ℂ) ^ 2)) * hq' -
          ((r 1 : ℂ) ^ 2 * (r 0 : ℂ) ^ 2 + ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2) *
            I ^ 2 * (r 2 : ℂ) ^ 2 + (e : ℂ) ^ 2 * I ^ 2 * (r 2 : ℂ) ^ 2 * (r 0 : ℂ) ^ 2 +
            I ^ 2 * (r 2 : ℂ) ^ 2 * (r 0 : ℂ) ^ 2 + 4 * I * (‖r‖ : ℂ) * r 0 * r 1 * r 2) * he2 -
          (((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2) * (r 2 : ℂ) ^ 2 +
            (r 2 : ℂ) ^ 2 * (r 0 : ℂ) ^ 2) * I_sq
      have hprod : (u r : ℂ) * ((‖r‖ - e * r 0 : ℝ) : ℂ) = conj (s r) * s r := by
        simp [s, u, Complex.real_smul]
        linear_combination hq' - ((r 0 : ℂ) ^ 2 - I ^ 2 * (r 2 : ℂ) ^ 2) * he2 +
          (r 2 : ℂ) ^ 2 * I_sq
      rw [hsum]
      push_cast at hprod ⊢
      linear_combination ((R r : ℂ) * conj (s r) ^ 2 *
        ((u r : ℂ) * ((‖r‖ : ℂ) - e * r 0) + conj (s r) * s r)) * hprod
  · -- the axis `1`
    simp only [Fin.mk_one] at ha hvx
    have h0 := hz 0 (by decide)
    have h2 := hz 2 (by decide)
    let N : E3 → ℂ := fun r =>
      ((cA r * cB r : ℝ) : ℂ) - 4 * I * ((‖r‖ * (r 0 * r 1 * r 2) : ℝ) : ℂ)
    let η : E3 → ℂ := fun r => ((r 0 * r 1 : ℝ) : ℂ) - I * ((‖r‖ * r 2 : ℝ) : ℂ)
    let k : E3 → ℂ := fun r => 2 * (N r)⁻¹ * (stereo (corner r) * (1 + stereo (corner r)))
    have hNx : N x ≠ 0 := by
      simp only [N, h0, h2, mul_zero, zero_mul, sub_zero, Complex.ofReal_zero]
      exact_mod_cast (show cA x * cB x ≠ 0 by simp [cA, cB, sq3, h0, h2, ha])
    have hNs : SmoothNear N x := by
      filter_upwards [hcA, hcB, hn, hcoord 0, hcoord 1, hcoord 2] with r a b c d e f
      exact (ofRealCLM.contDiff.contDiffAt.comp r (a.mul b)).sub (contDiffAt_const.mul
        (ofRealCLM.contDiff.contDiffAt.comp r (c.mul ((d.mul e).mul f))))
    refine ⟨η, k, ?_, ?_, by simp [η, h0, h2], surjective_fderiv_of_coordinates (j := 0) (l := 2)
      (by decide) (c := x 1) ha (d := -‖x‖) (neg_ne_zero.2 (norm_ne_zero_iff.2 hx)) ?_, ?_, ?_⟩
    · filter_upwards [hn, hcoord 0, hcoord 1, hcoord 2] with r a b c d
      exact (ofRealCLM.contDiff.contDiffAt.comp r (b.mul c)).sub
        (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp r (a.mul d)))
    · filter_upwards [hNs, hv, hNs.contDiffAt.continuousAt.eventually_ne hNx] with r a b c
      exact (contDiffAt_const.mul (a.inv c)).mul (b.mul (contDiffAt_const.add b))
    · have a1 := ofRealCLM.hasFDerivAt.comp x ((hp 0).mul (hp 1))
      have a2 := ofRealCLM.hasFDerivAt.comp x (hnd.mul (hp 2))
      refine (a1.sub (a2.const_mul I)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [h0, h2]
      ring
    · have : stereo (corner x) = 1 := by simpa using hvx
      simp only [k, this, one_mul]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero hNx)) (by norm_num)
    · have hRx : R x ≠ 0 := by simp [hR, cW, cA, cB, cq, sq3, h0, h2, ha]
      filter_upwards [hne, hNs.contDiffAt.continuousAt.eventually_ne hNx,
        hRsm.contDiffAt.continuousAt.eventually_ne hRx] with r hr hN hRr
      have hq' : (‖r‖ : ℂ) ^ 2 = (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2 := by
        exact_mod_cast hsq r
      have hv' : stereo (corner r) * N r = ((cq r : ℂ)) ^ 2 := by
        rw [stereo_corner hr hRr, div_mul_eq_mul_div, div_eq_iff (by exact_mod_cast hRr)]
        simp [N, cW, cA, cB, cq, sq3]
        linear_combination (16 * ((r 0 : ℂ) * r 1 * r 2) ^ 2) * hq' -
          (16 * ((‖r‖ : ℂ) * (r 0 * r 1 * r 2)) ^ 2) * I_sq
      have hη : N r - (cq r : ℂ) ^ 2 = 2 * η r ^ 2 := by
        simp [N, η, cA, cB, cq, sq3]
        linear_combination (2 * (r 2 : ℂ) ^ 2) * hq' - (2 * (‖r‖ : ℂ) ^ 2 * (r 2 : ℂ) ^ 2) * I_sq
      simp only [rayCoord, k]
      field_simp
      linear_combination (stereo (corner r) * (1 + stereo (corner r))) * hη -
        (stereo (corner r) * (1 + stereo (corner r))) * hv'
  · -- the axis `2`
    simp only [Fin.reduceFinMk] at ha hvx
    have h0 := hz 0 (by decide)
    have h1 := hz 1 (by decide)
    let N : E3 → ℂ := fun r =>
      ((cA r * cB r : ℝ) : ℂ) - 4 * I * ((‖r‖ * (r 0 * r 1 * r 2) : ℝ) : ℂ)
    let η : E3 → ℂ := fun r => ((‖r‖ * r 1 : ℝ) : ℂ) - I * ((r 0 * r 2 : ℝ) : ℂ)
    let k : E3 → ℂ := fun r => 2 * (N r)⁻¹ * (stereo (corner r) * (1 - stereo (corner r)))
    have hNx : N x ≠ 0 := by
      simp only [N, h0, h1, mul_zero, zero_mul, sub_zero, Complex.ofReal_zero]
      exact_mod_cast (show cA x * cB x ≠ 0 by simp [cA, cB, sq3, h0, h1, ha])
    have hNs : SmoothNear N x := by
      filter_upwards [hcA, hcB, hn, hcoord 0, hcoord 1, hcoord 2] with r a b c d e f
      exact (ofRealCLM.contDiff.contDiffAt.comp r (a.mul b)).sub (contDiffAt_const.mul
        (ofRealCLM.contDiff.contDiffAt.comp r (c.mul ((d.mul e).mul f))))
    refine ⟨η, k, ?_, ?_, by simp [η, h0, h1], surjective_fderiv_of_coordinates (j := 1) (l := 0)
      (by decide) (c := ‖x‖) (norm_ne_zero_iff.2 hx) (d := -x 2) (neg_ne_zero.2 ha) ?_, ?_, ?_⟩
    · filter_upwards [hn, hcoord 0, hcoord 1, hcoord 2] with r a b c d
      exact (ofRealCLM.contDiff.contDiffAt.comp r (a.mul c)).sub
        (contDiffAt_const.mul (ofRealCLM.contDiff.contDiffAt.comp r (b.mul d)))
    · filter_upwards [hNs, hv, hNs.contDiffAt.continuousAt.eventually_ne hNx] with r a b c
      exact (contDiffAt_const.mul (a.inv c)).mul (b.mul (contDiffAt_const.sub b))
    · have a1 := ofRealCLM.hasFDerivAt.comp x (hnd.mul (hp 1))
      have a2 := ofRealCLM.hasFDerivAt.comp x ((hp 0).mul (hp 2))
      refine (a1.sub (a2.const_mul I)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [h0, h1]
      ring
    · have : stereo (corner x) = -1 := by simpa using hvx
      simp only [k, this]
      exact mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero hNx)) (by norm_num)
    · have hRx : R x ≠ 0 := by simp [hR, cW, cA, cB, cq, sq3, h0, h1, ha]
      filter_upwards [hne, hNs.contDiffAt.continuousAt.eventually_ne hNx,
        hRsm.contDiffAt.continuousAt.eventually_ne hRx] with r hr hN hRr
      have hq' : (‖r‖ : ℂ) ^ 2 = (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2 := by
        exact_mod_cast hsq r
      have hv' : stereo (corner r) * N r = ((cq r : ℂ)) ^ 2 := by
        rw [stereo_corner hr hRr, div_mul_eq_mul_div, div_eq_iff (by exact_mod_cast hRr)]
        simp [N, cW, cA, cB, cq, sq3]
        linear_combination (16 * ((r 0 : ℂ) * r 1 * r 2) ^ 2) * hq' -
          (16 * ((‖r‖ : ℂ) * (r 0 * r 1 * r 2)) ^ 2) * I_sq
      have hη : N r + (cq r : ℂ) ^ 2 = 2 * η r ^ 2 := by
        simp [N, η, cA, cB, cq, sq3]
        linear_combination (-2 * (r 1 : ℂ) ^ 2) * hq' - (2 * (r 0 : ℂ) ^ 2 * (r 2 : ℂ) ^ 2) * I_sq
      simp only [rayCoord, k]
      field_simp
      linear_combination (stereo (corner r) * (1 - stereo (corner r))) * hη +
        (stereo (corner r) * (1 - stereo (corner r))) * hv'

end GaugeAnalysis.WebAtlas

end
