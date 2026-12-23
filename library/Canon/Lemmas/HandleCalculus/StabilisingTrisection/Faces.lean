/-
The three faces of the genus-one trisection of the 4-sphere.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.PieceMaps
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel

/-!
# The faces

The standard solid torus is a circle times a disc, by `x² + y² = 5/9 + 4/9 s`.  Two faces are the
products of the circle of `z` with a spherical cap over the circle `|u| = 1/4`, the third is the
product of a disc of `z` with the circle of `u`.

* `HandleCalculus.Stabilising.exists_face`: the faces are smoothly embedded solid tori bounded
  by the triple intersection.
-/

open Set Metric Filter Topology
open scoped Real ContDiff Manifold
open Trisection.SphereTrisection (S4 plane)

noncomputable section

namespace HandleCalculus.Stabilising

/-- Three-dimensional Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The square of the radius of a point of three-space in the first two coordinates. -/
def ringSq (q : E3) : ℝ := q 0 ^ 2 + q 1 ^ 2

/-- The coordinate in the disc of a point of the solid torus. -/
def discCoord (q : E3) : ℂ := ⟨9 / 4 * (ringSq q - 5 / 9), 9 / 4 * q 2⟩

/-- The coordinate along the circle of a point of the solid torus. -/
def circleCoord (q : E3) : ℂ := (√(ringSq q))⁻¹ • (⟨q 0, q 1⟩ : ℂ)

/-- The point of three-space with the given coordinate in the disc and direction. -/
def torusPoint (D w : ℂ) : E3 :=
  !₂[√(5 / 9 + 4 / 9 * D.re) / ‖w‖ * w.re, √(5 / 9 + 4 / 9 * D.re) / ‖w‖ * w.im, 4 / 9 * D.im]

/-- A neighbourhood of the solid torus. -/
def torusDomain : Set E3 := {q | 0 < ringSq q ∧ ‖discCoord q‖ ^ 2 < 16 / 15}

theorem continuous_discCoord : Continuous discCoord := by
  have e : discCoord = fun q => ((9 / 4 * (ringSq q - 5 / 9) : ℝ) : ℂ) +
      ((9 / 4 * q 2 : ℝ) : ℂ) * Complex.I := by
    funext q; refine Complex.ext ?_ ?_ <;> simp [discCoord]
  rw [e]; unfold ringSq; fun_prop

theorem contDiff_discCoord : ContDiff ℝ ∞ discCoord := by
  have e : discCoord = fun q => Complex.ofRealCLM (9 / 4 * (ringSq q - 5 / 9)) +
      Complex.ofRealCLM (9 / 4 * q 2) * Complex.I := by
    funext q; refine Complex.ext ?_ ?_ <;> simp [discCoord]
  rw [e]; unfold ringSq; fun_prop

theorem contDiffAt_circleCoord {q : E3} (hq : 0 < ringSq q) : ContDiffAt ℝ ∞ circleCoord q := by
  have e : (fun q : E3 => (⟨q 0, q 1⟩ : ℂ)) =
      fun q => Complex.ofRealCLM (q 0) + Complex.ofRealCLM (q 1) * Complex.I := by
    funext q; refine Complex.ext ?_ ?_ <;> simp
  have h : ContDiff ℝ ∞ fun q : E3 => (⟨q 0, q 1⟩ : ℂ) := by rw [e]; fun_prop
  have hr : ContDiff ℝ ∞ ringSq := by unfold ringSq; fun_prop
  exact ((hr.contDiffAt.sqrt hq.ne').inv (Real.sqrt_pos.2 hq).ne').smul h.contDiffAt

theorem norm_circleCoord {q : E3} (hq : 0 < ringSq q) : ‖circleCoord q‖ = 1 := by
  rw [circleCoord, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, inv_pow, Real.sq_sqrt hq.le, Complex.sq_norm, Complex.normSq_apply, one_pow,
    show q 0 * q 0 + q 1 * q 1 = ringSq q by simp [ringSq]; ring, inv_mul_cancel₀ hq.ne']

theorem isOpen_torusDomain : IsOpen torusDomain :=
  (isOpen_lt continuous_const (g := ringSq) (by unfold ringSq; fun_prop)).inter
    (isOpen_lt (continuous_discCoord.norm.pow 2) continuous_const)

theorem torusPoint_coords {q : E3} (hq : 0 < ringSq q) {t : ℝ} (ht : 0 < t) :
    torusPoint (discCoord q) (t • circleCoord q) = q := by
  have h : 5 / 9 + 4 / 9 * (discCoord q).re = ringSq q := by simp [discCoord]; ring
  have hn : ‖t • circleCoord q‖ = t := by
    rw [norm_smul, norm_circleCoord hq, mul_one, Real.norm_of_nonneg ht.le]
  have hs := (Real.sqrt_pos.2 hq).ne'
  refine PiLp.ext fun i => ?_
  rw [torusPoint, h, hn]
  fin_cases i <;> simp [circleCoord, discCoord] <;> field_simp

theorem coords_torusPoint {D w : ℂ} (hD : 0 < 5 / 9 + 4 / 9 * D.re) (hw : w ≠ 0) :
    ringSq (torusPoint D w) = 5 / 9 + 4 / 9 * D.re ∧ discCoord (torusPoint D w) = D ∧
      circleCoord (torusPoint D w) = ‖w‖⁻¹ • w := by
  have hn := norm_ne_zero_iff.2 hw
  have h1 : ringSq (torusPoint D w) = 5 / 9 + 4 / 9 * D.re := by
    have hsum : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have he : ringSq (torusPoint D w) =
        (√(5 / 9 + 4 / 9 * D.re) / ‖w‖) ^ 2 * (w.re ^ 2 + w.im ^ 2) := by
      simp [ringSq, torusPoint]; ring
    rw [he, hsum, div_pow, Real.sq_sqrt hD.le, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  refine ⟨h1, Complex.ext ?_ ?_, ?_⟩
  · simp only [discCoord, h1]; ring
  · simp [discCoord, torusPoint]
    ring
  · have hs := (Real.sqrt_pos.2 hD).ne'
    have hz : (⟨torusPoint D w 0, torusPoint D w 1⟩ : ℂ) =
        (√(5 / 9 + 4 / 9 * D.re) / ‖w‖) • w := by
      refine Complex.ext ?_ ?_ <;> simp [torusPoint]
    rw [circleCoord, h1, hz, smul_smul, ← mul_div_assoc, inv_mul_cancel₀ hs, one_div]

theorem contDiffAt_torusPoint {q : ℂ × ℂ} (hD : 0 < 5 / 9 + 4 / 9 * q.1.re) (hw : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => torusPoint q.1 q.2) q := by
  have hf : ContDiffAt ℝ ∞
      (fun q : ℂ × ℂ => √(5 / 9 + 4 / 9 * q.1.re) / ‖q.2‖) q :=
    ((contDiffAt_const.add (contDiffAt_const.mul
      (Complex.reCLM.contDiff.comp contDiff_fst).contDiffAt)).sqrt hD.ne').div
      ((contDiffAt_norm ℝ hw).comp q contDiffAt_snd) (norm_ne_zero_iff.2 hw)
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact hf.mul (Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt
  · exact hf.mul (Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt
  · exact contDiffAt_const.mul (Complex.imCLM.contDiff.comp contDiff_fst).contDiffAt

theorem mem_smoothHandlebody_one_iff (q : E3) :
    q ∈ Manifold3.smoothHandlebody 1 ↔ ‖discCoord q‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
  simp [Manifold3.smoothHandlebody, discCoord, ringSq]
  constructor <;> intro h <;> nlinarith

theorem mem_frontier_smoothHandlebody_one_iff (q : E3) :
    q ∈ frontier (Manifold3.smoothHandlebody 1) ↔ ‖discCoord q‖ = 1 := by
  rw [Manifold3.frontier_smoothHandlebody, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    Complex.sq_norm, Complex.normSq_apply]
  simp [Surface.StandardModel.carrier, Surface.StandardModel.profile, discCoord, ringSq]
  constructor <;> intro h <;> nlinarith

theorem smoothHandlebody_one_subset : Manifold3.smoothHandlebody 1 ⊆ torusDomain := fun q hq => by
  have h := (mem_smoothHandlebody_one_iff q).1 hq
  refine ⟨?_, by nlinarith [norm_nonneg (discCoord q)]⟩
  have h1 := (Complex.abs_re_le_norm (discCoord q)).trans h
  simp only [discCoord] at h1
  linarith [(abs_le.1 h1).1]

theorem re_pos_of_norm_le {D : ℂ} (h : ‖D‖ ≤ 1) : 0 < 5 / 9 + 4 / 9 * D.re := by
  linarith [(abs_le.1 ((Complex.abs_re_le_norm D).trans h)).1]

/-- The radius of the disc of `z` in the face between the pieces `2` and `0`. -/
def flatRadius : ℝ := √(1 - core ^ 2)

theorem flatRadius_pos : 0 < flatRadius := Real.sqrt_pos.2 (by norm_num [core])

theorem flatRadius_sq : flatRadius ^ 2 = 1 - core ^ 2 := Real.sq_sqrt (by norm_num [core])

/-- The height of the spherical cap over the disc of radius `1/4`. -/
def capHeight (D : ℂ) : ℝ := core * (√(4 / 3 - ‖D‖ ^ 2) - 1 / √3)

/-- The point of the cap over a point of the disc. -/
def capSpace (D : ℂ) : ℂ × ℝ := (core • D, capHeight D)

/-- The point of the flat face with given coordinates, before the sphere. -/
def flatVal (q : E3) : E5 :=
  assemble (flatRadius • discCoord q)
    (√(1 - flatRadius ^ 2 * ‖discCoord q‖ ^ 2) • circleCoord q, 0)

/-- The point of the round face with given coordinates, before the sphere. -/
def roundVal (q : E3) : E5 :=
  assemble (√(1 - heightSq (capSpace (discCoord q))) • circleCoord q) (capSpace (discCoord q))

/-- The flat face. -/
def flatFace (q : E3) : S4 := Schoenflies.sphereRetraction 4 (flatVal q)

/-- The round face. -/
def roundFace (q : E3) : S4 := Schoenflies.sphereRetraction 4 (roundVal q)

/-- The inverse of the flat face. -/
def flatInv (p : S4) : E3 :=
  torusPoint (flatRadius⁻¹ • zCoord (p : E5)) (spaceCoord (p : E5)).1

/-- The inverse of the round face. -/
def roundInv (p : S4) : E3 :=
  torusPoint (core⁻¹ • (spaceCoord (p : E5)).1) (zCoord (p : E5))

theorem flat_pos {q : E3} (hq : q ∈ torusDomain) :
    0 < 1 - flatRadius ^ 2 * ‖discCoord q‖ ^ 2 := by
  have := hq.2
  rw [flatRadius_sq]
  simp only [core]
  nlinarith

theorem cap_pos {q : E3} (hq : q ∈ torusDomain) :
    0 < 1 - heightSq (capSpace (discCoord q)) := by
  have h1 := hq.2
  have h3 : (0 : ℝ) < √3 := by positivity
  have ha : √(4 / 3 - ‖discCoord q‖ ^ 2) ≤ 3 / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by linarith [sq_nonneg ‖discCoord q‖]⟩
  have hb : 1 / √3 ≤ 1 := by
    rw [div_le_one h3]
    exact Real.one_le_sqrt.2 (by norm_num)
  have hc : 0 ≤ 1 / √3 := by positivity
  have hd := Real.sqrt_nonneg (4 / 3 - ‖discCoord q‖ ^ 2)
  simp only [heightSq, capSpace, capHeight, norm_smul, Real.norm_of_nonneg core_pos.le]
  simp only [core]
  nlinarith

theorem norm_flatVal {q : E3} (hq : q ∈ torusDomain) : ‖flatVal q‖ = 1 := by
  rw [flatVal, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_assemble_sq]
  simp only [heightSq, norm_smul, norm_circleCoord hq.1, mul_one, Real.norm_eq_abs, sq_abs,
    mul_pow]
  rw [Real.sq_sqrt (flat_pos hq).le]
  ring

theorem norm_roundVal {q : E3} (hq : q ∈ torusDomain) : ‖roundVal q‖ = 1 := by
  rw [roundVal, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_assemble_sq, norm_smul,
    norm_circleCoord hq.1, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (cap_pos hq).le]
  ring

theorem coe_flatFace {q : E3} (hq : q ∈ torusDomain) : (flatFace q : E5) = flatVal q := by
  have hn := norm_flatVal hq
  rw [flatFace, Schoenflies.coe_sphereRetraction (fun h => by simp [h] at hn), hn, inv_one,
    one_smul]

theorem coe_roundFace {q : E3} (hq : q ∈ torusDomain) : (roundFace q : E5) = roundVal q := by
  have hn := norm_roundVal hq
  rw [roundFace, Schoenflies.coe_sphereRetraction (fun h => by simp [h] at hn), hn, inv_one,
    one_smul]

theorem flatInv_flatFace {q : E3} (hq : q ∈ torusDomain) : flatInv (flatFace q) = q := by
  rw [flatInv, coe_flatFace hq, flatVal, zCoord_assemble, spaceCoord_assemble, smul_smul,
    inv_mul_cancel₀ flatRadius_pos.ne', one_smul]
  exact torusPoint_coords hq.1 (Real.sqrt_pos.2 (flat_pos hq))

theorem roundInv_roundFace {q : E3} (hq : q ∈ torusDomain) : roundInv (roundFace q) = q := by
  rw [roundInv, coe_roundFace hq, roundVal, zCoord_assemble, spaceCoord_assemble, capSpace,
    smul_smul, inv_mul_cancel₀ core_ne_zero, one_smul]
  exact torusPoint_coords hq.1 (Real.sqrt_pos.2 (cap_pos hq))

theorem contMDiffAt_flatFace {q : E3} (hq : q ∈ torusDomain) :
    ContMDiffAt (𝓡 3) (𝓡 4) ∞ flatFace q := by
  have hn := norm_flatVal hq
  have hs : ContDiffAt ℝ ∞
      (fun q : E3 => √(1 - flatRadius ^ 2 * ‖discCoord q‖ ^ 2)) q :=
    (contDiff_const.sub (contDiff_const.mul
      (contDiff_discCoord.norm_sq ℝ))).contDiffAt.sqrt (flat_pos hq).ne'
  have hv : ContDiffAt ℝ ∞ flatVal q :=
    contDiff_assemble.contDiffAt.comp q
        ((contDiff_discCoord.const_smul flatRadius).contDiffAt.prodMk
      ((hs.smul (contDiffAt_circleCoord hq.1)).prodMk contDiffAt_const))
  exact (Manifold.contMDiffAt_sphereRetraction (fun h => by simp [h] at hn)).comp q hv.contMDiffAt

theorem contMDiffAt_roundFace {q : E3} (hq : q ∈ torusDomain) :
    ContMDiffAt (𝓡 3) (𝓡 4) ∞ roundFace q := by
  have hn := norm_roundVal hq
  have hc : ContDiffAt ℝ ∞ (fun q : E3 => capSpace (discCoord q)) q :=
    (contDiff_discCoord.const_smul core).contDiffAt.prodMk
      (contDiffAt_const.mul (((contDiffAt_const.sub
        (contDiff_discCoord.norm_sq ℝ).contDiffAt).sqrt
          (by linarith [hq.2] : (0 : ℝ) < 4 / 3 - ‖discCoord q‖ ^ 2).ne').sub contDiffAt_const))
  have hv : ContDiffAt ℝ ∞ roundVal q :=
    contDiff_assemble.contDiffAt.comp q
      ((((contDiffAt_const.sub (contDiff_heightSq.contDiffAt.comp q hc)).sqrt
        (cap_pos hq).ne').smul (contDiffAt_circleCoord hq.1)).prodMk hc)
  exact (Manifold.contMDiffAt_sphereRetraction (fun h => by simp [h] at hn)).comp q hv.contMDiffAt

/-- A smooth map with a smooth left inverse near a point has injective differential there. -/
theorem injective_mfderiv_of_leftInverse {f : E3 → S4} {g : S4 → E3} {q : E3}
    (hf : ContMDiffAt (𝓡 3) (𝓡 4) ∞ f q) (hg : ContMDiffAt (𝓡 4) (𝓡 3) ∞ g (f q))
    (h : g ∘ f =ᶠ[𝓝 q] id) : Function.Injective (mfderiv (𝓡 3) (𝓡 4) f q) := by
  intro v w hvw
  have hc := mfderiv_comp q (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  rw [h.mfderiv_eq, mfderiv_id] at hc
  have hv := DFunLike.congr_fun hc v
  have hw := DFunLike.congr_fun hc w
  change v = _ at hv
  change w = _ at hw
  rw [hv, hw]
  exact congrArg (mfderiv (𝓡 4) (𝓡 3) g (f q)) hvw

theorem injective_mfderiv_flatFace {q : E3} (hq : q ∈ torusDomain) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 4) flatFace q) := by
  refine injective_mfderiv_of_leftInverse (g := flatInv) (contMDiffAt_flatFace hq) ?_ ?_
  · have hco := contMDiff_coe_sphere (n := 4) (m := ∞) (flatFace q)
    have hu : (spaceCoord (flatFace q : E5)).1 ≠ 0 := by
      rw [coe_flatFace hq, flatVal, spaceCoord_assemble]
      refine smul_ne_zero (Real.sqrt_pos.2 (flat_pos hq)).ne' fun h => ?_
      simpa [h] using norm_circleCoord hq.1
    have hD : 0 < 5 / 9 + 4 / 9 * (flatRadius⁻¹ • zCoord (flatFace q : E5)).re := by
      rw [coe_flatFace hq, flatVal, zCoord_assemble, smul_smul,
        inv_mul_cancel₀ flatRadius_pos.ne', one_smul]
      simp [discCoord]
      linarith [hq.1]
    have h : ContDiffAt ℝ ∞ (fun v : E5 => torusPoint (flatRadius⁻¹ • zCoord v) (spaceCoord v).1)
        (flatFace q : E5) :=
      ContDiffAt.comp (g := fun q : ℂ × ℂ => torusPoint q.1 q.2)
        (f := fun v : E5 => (flatRadius⁻¹ • zCoord v, (spaceCoord v).1)) (flatFace q : E5)
        (contDiffAt_torusPoint hD hu)
        ((contDiff_zCoord.const_smul flatRadius⁻¹).prodMk contDiff_spaceCoord.fst).contDiffAt
    exact h.contMDiffAt.comp _ hco
  · filter_upwards [isOpen_torusDomain.mem_nhds hq] with y hy using flatInv_flatFace hy

theorem injective_mfderiv_roundFace {q : E3} (hq : q ∈ torusDomain) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 4) roundFace q) := by
  refine injective_mfderiv_of_leftInverse (g := roundInv) (contMDiffAt_roundFace hq) ?_ ?_
  · have hco := contMDiff_coe_sphere (n := 4) (m := ∞) (roundFace q)
    have hu : zCoord (roundFace q : E5) ≠ 0 := by
      rw [coe_roundFace hq, roundVal, zCoord_assemble]
      refine smul_ne_zero (Real.sqrt_pos.2 (cap_pos hq)).ne' fun h => ?_
      simpa [h] using norm_circleCoord hq.1
    have hD : 0 < 5 / 9 + 4 / 9 * (core⁻¹ • (spaceCoord (roundFace q : E5)).1).re := by
      rw [coe_roundFace hq, roundVal, spaceCoord_assemble, capSpace, smul_smul,
        inv_mul_cancel₀ core_ne_zero, one_smul]
      simp [discCoord]
      linarith [hq.1]
    have h : ContDiffAt ℝ ∞ (fun v : E5 => torusPoint (core⁻¹ • (spaceCoord v).1) (zCoord v))
        (roundFace q : E5) :=
      ContDiffAt.comp (g := fun q : ℂ × ℂ => torusPoint q.1 q.2)
        (f := fun v : E5 => (core⁻¹ • (spaceCoord v).1, zCoord v)) (roundFace q : E5)
        (contDiffAt_torusPoint hD hu)
        ((contDiff_spaceCoord.fst.const_smul core⁻¹).prodMk contDiff_zCoord).contDiffAt
    exact h.contMDiffAt.comp _ hco
  · filter_upwards [isOpen_torusDomain.mem_nhds hq] with y hy using roundInv_roundFace hy

/-- Where two neighbouring sectors meet. -/
theorem plane_mem_rays (w : ℂ) :
    ((plane w ∈ Trisection.sector 2 ∧ plane w ∈ Trisection.sector 0) ↔ w.im = 0 ∧ 0 ≤ w.re) ∧
      ((plane w ∈ Trisection.sector 0 ∧ plane w ∈ Trisection.sector 1) ↔
        w.im = -√3 * w.re ∧ 0 ≤ w.im) := by
  obtain ⟨h1, h2, -, -⟩ := Trisection.SphereTrisection.sin_cos_third
  have h3 : (0 : ℝ) < √3 := by positivity
  refine ⟨?_, ?_⟩
  · rw [show (2 : Fin 3) = 0 + 2 from rfl, Trisection.SphereTrisection.mem_ray_iff]
    simp only [Trisection.SphereTrisection.startAngle, Fin.val_zero, Nat.cast_zero, mul_zero,
      zero_div]
    constructor
    · rintro ⟨r, hr, he⟩
      have e0 := congrArg (fun v => v.ofLp 0) he
      have e1 := congrArg (fun v => v.ofLp 1) he
      simp [plane, Trisection.polar] at e0 e1
      exact ⟨e1, e0.ge.trans' hr⟩
    · rintro ⟨hi, hr⟩
      refine ⟨w.re, hr, PiLp.ext fun i => ?_⟩
      fin_cases i <;> simp [plane, Trisection.polar, hi]
  · have key := Trisection.SphereTrisection.mem_ray_iff 1 (plane w)
    rw [show (1 : Fin 3) + 2 = 0 from rfl] at key
    rw [key]
    simp only [Trisection.SphereTrisection.startAngle, Fin.val_one, Nat.cast_one, mul_one]
    constructor
    · rintro ⟨r, hr, he⟩
      have e0 := congrArg (fun v => v.ofLp 0) he
      have e1 := congrArg (fun v => v.ofLp 1) he
      simp [plane, Trisection.polar, h1, h2] at e0 e1
      rw [e0, e1]
      exact ⟨by ring, by positivity⟩
    · rintro ⟨hi, hp⟩
      refine ⟨-2 * w.re, by nlinarith, PiLp.ext fun i => ?_⟩
      fin_cases i <;> simp [plane, Trisection.polar, h1, h2, hi] <;> ring

theorem mem_flat_iff (p : S4) :
    p ∈ piece 2 ∩ piece 0 ↔
      (spaceCoord (p : E5)).2 = 0 ∧ core ≤ ‖(spaceCoord (p : E5)).1‖ := by
  refine ((plane_mem_rays _).1).trans ?_
  simp only [bip, bipolar, heightSq]
  constructor
  · rintro ⟨h, h'⟩
    have hh : (spaceCoord (p : E5)).2 = 0 := by simpa [core_ne_zero] using h
    rw [hh] at h'
    exact ⟨hh, (sq_le_sq₀ core_pos.le (norm_nonneg _)).1 (by linarith)⟩
  · rintro ⟨h, h'⟩
    rw [h]
    exact ⟨mul_zero _, by linarith [pow_le_pow_left₀ core_pos.le h' 2]⟩

theorem mem_round_iff (p : S4) :
    p ∈ piece 0 ∩ piece 1 ↔ ‖(spaceCoord (p : E5)).1‖ ≤ core ∧
      (spaceCoord (p : E5)).2 = capHeight (core⁻¹ • (spaceCoord (p : E5)).1) := by
  refine ((plane_mem_rays _).2).trans ?_
  simp only [bip, bipolar, heightSq, capHeight, norm_smul, norm_inv,
    Real.norm_of_nonneg core_pos.le]
  generalize hu : ‖(spaceCoord (p : E5)).1‖ = r
  generalize (spaceCoord (p : E5)).2 = h
  have hr : 0 ≤ r := hu ▸ norm_nonneg _
  have h3 : (0 : ℝ) < √3 := by positivity
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : (core⁻¹ * r) ^ 2 = 16 * r ^ 2 := by simp [core]; ring
  rw [e]
  simp only [core]
  have hi : 1 / √3 = √3 / 3 := by
    field_simp
    rw [hsq]
  rw [hi]
  constructor
  · rintro ⟨heq, hpos⟩
    have hh : 0 ≤ h := by linarith
    have hle : r ≤ 1 / 4 := by
      rw [← sq_le_sq₀ hr (by norm_num)]
      nlinarith
    refine ⟨hle, ?_⟩
    have : √(4 / 3 - 16 * r ^ 2) = 4 * h + √3 / 3 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]
      have := congrArg (· * (√3 / 3)) heq
      nlinarith
    rw [this]
    ring
  · rintro ⟨hle, heq⟩
    have h4 : r ^ 2 ≤ 1 / 16 := by nlinarith
    have hS := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 4 / 3 - 16 * r ^ 2)
    have hS0 : √3 / 3 ≤ √(4 / 3 - 16 * r ^ 2) := by
      rw [Real.le_sqrt (by positivity) (by linarith), div_pow, hsq]
      linarith
    subst heq
    generalize √(4 / 3 - 16 * r ^ 2) = S at hS hS0 ⊢
    constructor <;> nlinarith

theorem bip_eq_zero_iff_flat {p : S4} (hp : p ∈ piece 2 ∩ piece 0) :
    bip p = 0 ↔ ‖(spaceCoord (p : E5)).1‖ = core := by
  obtain ⟨hh, -⟩ := (mem_flat_iff p).1 hp
  rw [← sq_eq_sq₀ (norm_nonneg _) core_pos.le]
  simp [bip, bipolar, Complex.ext_iff, heightSq, hh, sub_eq_zero]

theorem bip_eq_zero_iff_round {p : S4} (hp : p ∈ piece 0 ∩ piece 1) :
    bip p = 0 ↔ ‖(spaceCoord (p : E5)).1‖ = core := by
  obtain ⟨hle, hcap⟩ := (mem_round_iff p).1 hp
  constructor
  · intro h0
    obtain ⟨hh, hs, -⟩ := mem_of_bipolar_eq_zero (x := spaceCoord (p : E5)) h0
    simp only [heightSq, hh] at hs
    exact (sq_eq_sq₀ (norm_nonneg _) core_pos.le).1 (by linarith)
  · intro hu
    have h0 : (spaceCoord (p : E5)).2 = 0 := by
      rw [hcap, capHeight, norm_smul, hu, norm_inv, Real.norm_of_nonneg core_pos.le,
        inv_mul_cancel₀ core_ne_zero]
      rw [show (4 : ℝ) / 3 - 1 ^ 2 = 1 / 3 by norm_num, Real.sqrt_div zero_le_one,
        Real.sqrt_one, sub_self, mul_zero]
    simp [bip, bipolar, Complex.ext_iff, heightSq, h0, hu]

theorem flatFace_mem {q : E3} (hq : ‖discCoord q‖ ≤ 1) (hU : q ∈ torusDomain) :
    flatFace q ∈ piece 2 ∩ piece 0 ∧ (bip (flatFace q) = 0 ↔ ‖discCoord q‖ = 1) := by
  have hs : spaceCoord (flatFace q : E5) =
      (√(1 - flatRadius ^ 2 * ‖discCoord q‖ ^ 2) • circleCoord q, 0) := by
    rw [coe_flatFace hU, flatVal, spaceCoord_assemble]
  have hn : ‖(spaceCoord (flatFace q : E5)).1‖ ^ 2 =
      1 - flatRadius ^ 2 * ‖discCoord q‖ ^ 2 := by
    rw [hs, norm_smul, norm_circleCoord hU.1, mul_one, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (flat_pos hU).le]
  have hd := pow_le_one₀ (n := 2) (norm_nonneg _) hq
  have hf := flatRadius_sq
  have hf' : 0 < flatRadius ^ 2 := pow_pos flatRadius_pos 2
  have hm : flatFace q ∈ piece 2 ∩ piece 0 := by
    refine (mem_flat_iff _).2 ⟨by rw [hs], (sq_le_sq₀ core_pos.le (norm_nonneg _)).1 ?_⟩
    rw [hn]
    nlinarith
  refine ⟨hm, ?_⟩
  rw [bip_eq_zero_iff_flat hm, ← sq_eq_sq₀ (norm_nonneg _) core_pos.le, hn,
    ← sq_eq_sq₀ (norm_nonneg (discCoord q)) zero_le_one]
  constructor <;> intro h <;> nlinarith

theorem roundFace_mem {q : E3} (hq : ‖discCoord q‖ ≤ 1) (hU : q ∈ torusDomain) :
    roundFace q ∈ piece 0 ∩ piece 1 ∧ (bip (roundFace q) = 0 ↔ ‖discCoord q‖ = 1) := by
  have hs : spaceCoord (roundFace q : E5) = capSpace (discCoord q) := by
    rw [coe_roundFace hU, roundVal, spaceCoord_assemble]
  have hn : ‖(spaceCoord (roundFace q : E5)).1‖ = core * ‖discCoord q‖ := by
    rw [hs, capSpace, norm_smul, Real.norm_of_nonneg core_pos.le]
  have hm : roundFace q ∈ piece 0 ∩ piece 1 := by
    refine (mem_round_iff _).2 ⟨hn ▸ mul_le_of_le_one_right core_pos.le hq, ?_⟩
    rw [hs]
    simp only [capSpace]
    rw [smul_smul, inv_mul_cancel₀ core_ne_zero, one_smul]
  refine ⟨hm, ?_⟩
  rw [bip_eq_zero_iff_round hm, hn]
  exact mul_eq_left₀ core_ne_zero

theorem exists_flatFace_eq {p : S4} (hp : p ∈ piece 2 ∩ piece 0) :
    ∃ q, ‖discCoord q‖ ≤ 1 ∧ flatFace q = p := by
  obtain ⟨hh, hle⟩ := (mem_flat_iff p).1 hp
  have hz := norm_zCoord_sq p
  simp only [heightSq, hh] at hz
  have hD : ‖flatRadius⁻¹ • zCoord (p : E5)‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg flatRadius_pos.le,
      inv_mul_le_iff₀ flatRadius_pos, mul_one,
      ← sq_le_sq₀ (norm_nonneg _) flatRadius_pos.le, flatRadius_sq, hz]
    linarith [pow_le_pow_left₀ core_pos.le hle 2]
  have hu : (spaceCoord (p : E5)).1 ≠ 0 := norm_pos_iff.1 (core_pos.trans_le hle)
  obtain ⟨-, h2, h3⟩ := coords_torusPoint (re_pos_of_norm_le hD) hu
  refine ⟨flatInv p, h2.symm ▸ hD, ?_⟩
  have hU : flatInv p ∈ torusDomain := smoothHandlebody_one_subset
    ((mem_smoothHandlebody_one_iff _).2 (h2.symm ▸ hD))
  refine Subtype.ext ?_
  rw [coe_flatFace hU, flatVal, flatInv, h2, h3, smul_smul, smul_smul,
    mul_inv_cancel₀ flatRadius_pos.ne', one_smul, norm_smul, norm_inv,
    Real.norm_of_nonneg flatRadius_pos.le, ← mul_pow, ← mul_assoc,
    mul_inv_cancel₀ flatRadius_pos.ne', one_mul, hz]
  conv_rhs => rw [← assemble_eta (p : E5)]
  congr 1
  refine Prod.ext ?_ hh.symm
  simp [sub_sub_cancel, Real.sqrt_sq (norm_nonneg (spaceCoord (p : E5)).1),
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hu)]

theorem exists_roundFace_eq {p : S4} (hp : p ∈ piece 0 ∩ piece 1) :
    ∃ q, ‖discCoord q‖ ≤ 1 ∧ roundFace q = p := by
  obtain ⟨hle, hcap⟩ := (mem_round_iff p).1 hp
  have hD : ‖core⁻¹ • (spaceCoord (p : E5)).1‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg core_pos.le, inv_mul_le_iff₀ core_pos, mul_one]
    exact hle
  have hsp : capSpace (core⁻¹ • (spaceCoord (p : E5)).1) = spaceCoord (p : E5) := by
    refine Prod.ext ?_ hcap.symm
    rw [capSpace, smul_smul, mul_inv_cancel₀ core_ne_zero, one_smul]
  have hw : zCoord (p : E5) ≠ 0 := fun h => by
    have hz := norm_zCoord_sq p
    have h3 : (0 : ℝ) ≤ 1 / √3 := by positivity
    have hb : √(4 / 3 - ‖core⁻¹ • (spaceCoord (p : E5)).1‖ ^ 2) ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [sq_nonneg ‖core⁻¹ • (spaceCoord (p : E5)).1‖]⟩
    have hc : (1 : ℝ) / √3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact Real.one_le_sqrt.2 (by norm_num)
    have hd := Real.sqrt_nonneg (4 / 3 - ‖core⁻¹ • (spaceCoord (p : E5)).1‖ ^ 2)
    rw [h, norm_zero, heightSq, hcap, capHeight] at hz
    simp only [core] at hz hle hb hd ⊢
    nlinarith [norm_nonneg (spaceCoord (p : E5)).1]
  obtain ⟨-, h2, h3⟩ := coords_torusPoint (re_pos_of_norm_le hD) hw
  refine ⟨roundInv p, h2.symm ▸ hD, ?_⟩
  have hU : roundInv p ∈ torusDomain := smoothHandlebody_one_subset
    ((mem_smoothHandlebody_one_iff _).2 (h2.symm ▸ hD))
  refine Subtype.ext ?_
  rw [coe_roundFace hU, roundVal, roundInv, h2, h3, hsp, ← norm_zCoord_sq,
    Real.sqrt_sq (norm_nonneg _), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_smul,
    assemble_eta]

/-- The faces are smoothly embedded solid tori bounded by the torus. -/
theorem exists_face (c : Fin 3) :
    ∃ (h : E3 → S4) (U : Set E3),
      IsOpen U ∧ Manifold3.smoothHandlebody 1 ⊆ U ∧ ContMDiffOn (𝓡 3) (𝓡 4) ∞ h U ∧
      (∀ x ∈ Manifold3.smoothHandlebody 1, Function.Injective (mfderiv (𝓡 3) (𝓡 4) h x)) ∧
      InjOn h (Manifold3.smoothHandlebody 1) ∧
      h '' Manifold3.smoothHandlebody 1 = piece (c + 2) ∩ piece c ∧
      h '' frontier (Manifold3.smoothHandlebody 1) = {p | bip p = 0} := by
  have hsub := smoothHandlebody_one_subset
  have himg : ∀ {h : E3 → S4} {F : Set S4},
      (∀ q, ‖discCoord q‖ ≤ 1 → q ∈ torusDomain →
        h q ∈ F ∧ (bip (h q) = 0 ↔ ‖discCoord q‖ = 1)) →
      (∀ p ∈ F, ∃ q, ‖discCoord q‖ ≤ 1 ∧ h q = p) → (∀ p : S4, bip p = 0 → p ∈ F) →
      h '' Manifold3.smoothHandlebody 1 = F ∧
        h '' frontier (Manifold3.smoothHandlebody 1) = {p | bip p = 0} := by
    intro h F hmem hsurj hzero
    refine ⟨Subset.antisymm ?_ fun p hp => ?_, Subset.antisymm ?_ fun p hp => ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (hmem q ((mem_smoothHandlebody_one_iff q).1 hq) (hsub hq)).1
    · obtain ⟨q, hq, rfl⟩ := hsurj p hp
      exact ⟨q, (mem_smoothHandlebody_one_iff q).2 hq, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      have h1 := (mem_frontier_smoothHandlebody_one_iff q).1 hq
      exact (hmem q h1.le (hsub ((mem_smoothHandlebody_one_iff q).2 h1.le))).2.2 h1
    · obtain ⟨q, hq, rfl⟩ := hsurj p (hzero p hp)
      exact ⟨q, (mem_frontier_smoothHandlebody_one_iff q).2
        ((hmem q hq (hsub ((mem_smoothHandlebody_one_iff q).2 hq))).2.1 hp), rfl⟩
  have hzero : ∀ (c : Fin 3) (p : S4), bip p = 0 → p ∈ piece c := fun c p hp => by
    change plane (bip p) ∈ Trisection.sector c
    rw [hp]
    exact plane_zero_mem_sector c
  have hinj : InjOn roundFace (Manifold3.smoothHandlebody 1) := fun a ha b hb e => by
    rw [← roundInv_roundFace (hsub ha), e, roundInv_roundFace (hsub hb)]
  obtain ⟨i1, i2⟩ := himg (fun _ => roundFace_mem) (fun _ => exists_roundFace_eq)
    fun p hp => ⟨hzero 0 p hp, hzero 1 p hp⟩
  fin_cases c
  · obtain ⟨j1, j2⟩ := himg (fun _ => flatFace_mem) (fun _ => exists_flatFace_eq)
      fun p hp => ⟨hzero 2 p hp, hzero 0 p hp⟩
    exact ⟨flatFace, torusDomain, isOpen_torusDomain, hsub,
      fun q hq => (contMDiffAt_flatFace hq).contMDiffWithinAt,
      fun q hq => injective_mfderiv_flatFace (hsub hq),
      fun a ha b hb e => by rw [← flatInv_flatFace (hsub ha), e, flatInv_flatFace (hsub hb)],
      j1, j2⟩
  · exact ⟨roundFace, torusDomain, isOpen_torusDomain, hsub,
      fun q hq => (contMDiffAt_roundFace hq).contMDiffWithinAt,
      fun q hq => injective_mfderiv_roundFace (hsub hq), hinj, i1, i2⟩
  · obtain ⟨m0, m1, -⟩ := image_mirror_piece
    refine ⟨mirror ∘ roundFace, torusDomain, isOpen_torusDomain, hsub,
      fun q hq => ((contMDiff_mirror _).comp q (contMDiffAt_roundFace hq)).contMDiffWithinAt,
      fun q hq => ?_, mirrorDiffeo.injective.comp_injOn hinj, ?_, ?_⟩
    · have hb := mirrorDiffeo.isLocalDiffeomorph (roundFace q)
      rw [mfderiv_comp q ((contMDiff_mirror _).mdifferentiableAt (by simp))
        ((contMDiffAt_roundFace (hsub hq)).mdifferentiableAt (by simp))]
      exact (hb.mfderivToContinuousLinearEquiv (by simp)).injective.comp
        (injective_mfderiv_roundFace (hsub hq))
    · rw [image_comp, i1, image_inter (f := mirror) mirrorDiffeo.injective, m0, m1, inter_comm]
      rfl
    · rw [image_comp, i2]
      ext p
      constructor
      · rintro ⟨r, hr, rfl⟩
        change bip (mirror r) = 0
        rw [bip_mirror, hr, map_zero]
      · intro hp
        exact ⟨mirror p, by rw [mem_ofPred_eq, bip_mirror, show bip p = 0 from hp, map_zero],
          mirror_mirror p⟩

end HandleCalculus.Stabilising

end
