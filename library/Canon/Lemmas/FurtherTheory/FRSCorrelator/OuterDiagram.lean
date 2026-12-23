/-
The ribbons that close the disc with two boundary fields, drawn in the cube.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.OuterCurves
import Canon.Lemmas.FurtherTheory.FRSCorrelator.OuterChart
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# The closing ribbons drawn in the cube

The part of the closed straight diagram outside the unit ball, slid down far from the ball on the
side of its first coupon, is read in polar coordinates.  There its coupons are upward, so that it is
a drawing with the two ends of the diameter below.

## Main definitions

* `FurtherTheory.FRSCorrelator.slide`: the slide.
* `FurtherTheory.FRSCorrelator.unpolar`: polar coordinates in the plane of the first and third axes.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open DefectTQFT.ArcBall
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheory.FRSCorrelator

/-! ### Polar coordinates in the plane -/

/-- A positive function that is the identity from `1 / 2` on. -/
def guardSquare (t : ℝ) : ℝ :=
  smoothStep (1 / 4) (1 / 2) t * t + (1 - smoothStep (1 / 4) (1 / 2) t)

/-- A function, at most `1 / 4`, that is the identity up to `1 / 8`. -/
def guardHeight (h : ℝ) : ℝ := h * (1 - smoothStep (1 / 8) (1 / 4) h)

theorem guardSquare_of_ge {t : ℝ} (h : 1 / 2 ≤ t) : guardSquare t = t := by
  rw [guardSquare, smoothStep_of_ge (by norm_num : (1 / 4 : ℝ) < 1 / 2) h]
  ring

theorem quarter_le_guardSquare (t : ℝ) : 1 / 4 ≤ guardSquare t := by
  have h0 := smoothStep_nonneg (1 / 4) (1 / 2) t
  have h1 := smoothStep_le_one (1 / 4) (1 / 2) t
  rcases le_total t (1 / 4) with h | h
  · rw [guardSquare, smoothStep_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2) h]
    norm_num
  · rw [guardSquare]
    nlinarith

theorem guardHeight_of_le {h : ℝ} (hh : h ≤ 1 / 8) : guardHeight h = h := by
  rw [guardHeight, smoothStep_of_le (by norm_num : (1 / 8 : ℝ) < 1 / 4) hh]
  ring

theorem guardHeight_le (h : ℝ) : guardHeight h ≤ 1 / 4 := by
  have h0 := smoothStep_nonneg (1 / 8) (1 / 4) h
  have h1 := smoothStep_le_one (1 / 8) (1 / 4) h
  rcases le_total h (1 / 4) with hh | hh
  · rw [guardHeight]
    nlinarith
  · rw [guardHeight, smoothStep_of_ge (by norm_num : (1 / 8 : ℝ) < 1 / 4) hh]
    norm_num

/-- The distance to the centre, away from it. -/
def planeRadius (v : ℝ × ℝ × ℝ) : ℝ := Real.sqrt (guardSquare (v.1 ^ 2 + v.2.2 ^ 2))

theorem half_le_planeRadius (v : ℝ × ℝ × ℝ) : 1 / 2 ≤ planeRadius v :=
  Real.le_sqrt_of_sq_le ((by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 1 / 4).trans (quarter_le_guardSquare _))

theorem planeRadius_sub_pos (v : ℝ × ℝ × ℝ) : 0 < planeRadius v - guardHeight v.2.2 := by
  linarith [half_le_planeRadius v, guardHeight_le v.2.2]

/-- The point of the middle plane of the cube with given polar coordinates. -/
def unpolar (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + v.1 / (4 * (planeRadius v - guardHeight v.2.2)), 1 - (planeRadius v)⁻¹)

theorem contDiff_planeRadius : ContDiff ℝ ∞ planeRadius := by
  have h : ContDiff ℝ ∞ guardSquare :=
    ((contDiff_smoothStep _ _).mul contDiff_id).add (contDiff_const.sub (contDiff_smoothStep _ _))
  exact (h.comp (by fun_prop : ContDiff ℝ ∞ fun v : ℝ × ℝ × ℝ => v.1 ^ 2 + v.2.2 ^ 2)).sqrt
    fun v => (lt_of_lt_of_le (by norm_num) (quarter_le_guardSquare _)).ne'

theorem contDiff_unpolar : ContDiff ℝ ∞ unpolar := by
  have h : ContDiff ℝ ∞ guardHeight :=
    contDiff_id.mul (contDiff_const.sub (contDiff_smoothStep _ _))
  refine contDiff_const.prodMk (ContDiff.prodMk ?_ ?_)
  · exact contDiff_const.add (contDiff_fst.div (contDiff_const.mul (contDiff_planeRadius.sub
      (h.comp (contDiff_snd.comp contDiff_snd))))
        fun v => (mul_pos four_pos (planeRadius_sub_pos v)).ne')
  · exact contDiff_const.sub (contDiff_planeRadius.inv fun v => by
      linarith [half_le_planeRadius v])

/-- The part of the plane where the polar coordinates are exact. -/
def IsFar (v : ℝ × ℝ × ℝ) : Prop := v.2.1 = 0 ∧ 1 / 2 ≤ v.1 ^ 2 + v.2.2 ^ 2 ∧ v.2.2 ≤ 1 / 8

theorem polarMap_unpolar {v : ℝ × ℝ × ℝ} (hv : IsFar v) : polarMap (unpolar v) = v := by
  obtain ⟨u, d, h⟩ := v
  obtain ⟨rfl, hr, hh⟩ := hv
  have hρ := half_le_planeRadius (u, 0, h)
  have hd := planeRadius_sub_pos (u, 0, h)
  have hs : planeRadius (u, 0, h) ^ 2 = u ^ 2 + h ^ 2 := by
    rw [planeRadius, Real.sq_sqrt (by linarith [quarter_le_guardSquare (u ^ 2 + h ^ 2)]),
      guardSquare_of_ge hr]
  rw [unpolar]
  simp only [guardHeight_of_le hh] at hd ⊢
  set ρ := planeRadius (u, 0, h)
  have hρ0 : ρ ≠ 0 := by linarith
  have hη : 4 * (1 / 2 + u / (4 * (ρ - h))) - 2 = u / (ρ - h) := by
    field_simp
    ring
  have hη2 : (u / (ρ - h)) ^ 2 = (ρ + h) / (ρ - h) := by
    field_simp
    linarith
  simp only [polarMap, polarWeight, polarRay, hη, hη2, sub_self, sub_sub_cancel]
  have hW : 1 + (0 : ℝ) ^ 2 + (ρ + h) / (ρ - h) = 2 * ρ / (ρ - h) := by
    field_simp
    ring
  rw [hW]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, by simp, ?_⟩
  · field_simp
  · field_simp
    ring

theorem unpolar_lt (v : ℝ × ℝ × ℝ) : (unpolar v).2.2 < 1 :=
  sub_lt_self _ (inv_pos.2 (by linarith [half_le_planeRadius v]))

theorem unpolar_mem_openCube {v : ℝ × ℝ × ℝ} (h : 1 < v.1 ^ 2 + v.2.2 ^ 2) (h0 : v.2.2 ≤ 0) :
    unpolar v ∈ openCube := by
  have hs : planeRadius v ^ 2 = v.1 ^ 2 + v.2.2 ^ 2 := by
    rw [planeRadius, Real.sq_sqrt (by linarith [quarter_le_guardSquare (v.1 ^ 2 + v.2.2 ^ 2)]),
      guardSquare_of_ge (by linarith)]
  have hρ : 1 < planeRadius v := by nlinarith [half_le_planeRadius v]
  have hd : |v.1 / (4 * (planeRadius v - guardHeight v.2.2))| ≤ 1 / 4 := by
    rw [guardHeight_of_le (by linarith), abs_div, abs_of_pos (by linarith : (0 : ℝ) <
      4 * (planeRadius v - v.2.2)), div_le_iff₀ (by linarith)]
    have : |v.1| ≤ planeRadius v := abs_le_of_sq_le_sq (by nlinarith) (by linarith)
    linarith
  obtain ⟨h1, h2⟩ := abs_le.1 hd
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · norm_num [unpolar]
  · exact ⟨by simp only [unpolar]; linarith, by simp only [unpolar]; linarith⟩
  · exact sub_pos.2 (inv_lt_one_of_one_lt₀ hρ)
  · exact unpolar_lt v

/-! ### The slide -/

/-- How far the slide goes down. -/
def slideHeight (u : ℝ) : ℝ := smoothStep (13 / 12) (3 / 2) u * (15 / 2 - 2 * u)

/-- The slide: down on the side of the first coupon. -/
def slide (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1, v.2.1, v.2.2 - slideHeight v.1)

theorem slideHeight_of_le {u : ℝ} (h : u ≤ 13 / 12) : slideHeight u = 0 := by
  rw [slideHeight, smoothStep_of_le (by norm_num : (13 / 12 : ℝ) < 3 / 2) h, zero_mul]

theorem slideHeight_of_ge {u : ℝ} (h : 3 / 2 ≤ u) : slideHeight u = 15 / 2 - 2 * u := by
  rw [slideHeight, smoothStep_of_ge (by norm_num : (13 / 12 : ℝ) < 3 / 2) h, one_mul]

theorem slideHeight_nonneg {u : ℝ} (h : u ≤ 15 / 4) : 0 ≤ slideHeight u :=
  mul_nonneg (smoothStep_nonneg _ _ _) (by linarith)

theorem contDiff_slideHeight : ContDiff ℝ ∞ slideHeight :=
  (contDiff_smoothStep _ _).mul (by fun_prop)

theorem contDiff_slide : ContDiff ℝ ∞ slide :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_snd.comp contDiff_snd).sub (contDiff_slideHeight.comp contDiff_fst)))

theorem slide_injective : Function.Injective slide := fun v w h => by
  simp only [slide, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1] at h3
  exact Prod.ext h1 (Prod.ext h2 (by linarith))

theorem fderiv_slide (v w : ℝ × ℝ × ℝ) :
    fderiv ℝ slide v w = (w.1, w.2.1, w.2.2 - deriv slideHeight v.1 * w.1) := by
  have h1 := ((contDiff_slideHeight.differentiable (by simp) v.1).hasDerivAt.hasFDerivAt.comp v
    hasFDerivAt_fst)
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := v)).prodMk
    ((hasFDerivAt_fst.comp v hasFDerivAt_snd).prodMk
      ((hasFDerivAt_snd.comp v hasFDerivAt_snd).sub h1))
  rw [show slide = fun v => (v.1, v.2.1, v.2.2 - slideHeight v.1) from rfl]
  refine (DFunLike.congr_fun h.fderiv w).trans ?_
  simp [mul_comm]

theorem det3_fderiv_slide (v a b c : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ slide v a) (fderiv ℝ slide v b) (fderiv ℝ slide v c) = det3 a b c := by
  simp only [fderiv_slide, det3]
  ring

/-! ### Planar vectors in polar coordinates -/

theorem fderiv_polarMap_unpolar {v w : ℝ × ℝ × ℝ} (h0 : v.2.1 = 0) (h1 : 1 / 2 < v.1 ^ 2 + v.2.2 ^ 2)
    (h2 : v.2.2 ≤ 0) (hw : w.2.1 = 0) :
    fderiv ℝ polarMap (unpolar v) (fderiv ℝ unpolar v w) = w := by
  have hz := unpolar_lt v
  have hl : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
  have hv : v + (0 : ℝ) • w = v := by simp
  have hc := ((contDiffAt_polarMap hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) ((contDiff_unpolar.differentiable (by simp) v).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hl hv.symm) (by simp)
  refine hc.unique (hl.congr_of_eventuallyEq ?_)
  have hcont : Continuous fun t : ℝ => v + t • w := by fun_prop
  have h1' : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 < (v + t • w).1 ^ 2 + (v + t • w).2.2 ^ 2 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ =>
      (v + t • w).1 ^ 2 + (v + t • w).2.2 ^ 2)).mem_nhds (by rwa [mem_ofPred_eq, hv])
  have h2' : ∀ᶠ t in 𝓝 (0 : ℝ), (v + t • w).2.2 < 1 / 8 :=
    (isOpen_lt (by fun_prop : Continuous fun t : ℝ => (v + t • w).2.2) continuous_const).mem_nhds
      (by rw [mem_ofPred_eq, hv]; linarith)
  filter_upwards [h1', h2'] with t ht ht'
  exact polarMap_unpolar ⟨by simp [h0, hw], by linarith, ht'.le⟩

/-- A planar direction that leads away from the centre is upward. -/
theorem fderiv_unpolar_up {v w : ℝ × ℝ × ℝ} (h1 : 1 / 2 < v.1 ^ 2 + v.2.2 ^ 2)
    (h : 0 < v.1 * w.1 + v.2.2 * w.2.2) : 0 < (fderiv ℝ unpolar v w).2.2 := by
  have hv : v + (0 : ℝ) • w = v := by simp
  have e : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => (x + t * y) ^ 2) (2 * (x * y)) 0 := fun x y => by
    simpa [mul_assoc] using (((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x).fun_pow 2
  have hR : HasDerivAt (fun t : ℝ => (v + t • w).1 ^ 2 + (v + t • w).2.2 ^ 2)
      (2 * (v.1 * w.1) + 2 * (v.2.2 * w.2.2)) 0 := (e v.1 w.1).add (e v.2.2 w.2.2)
  have hp : 0 < Real.sqrt (v.1 ^ 2 + v.2.2 ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hs := (hR.sqrt (by rw [hv]; linarith)).fun_inv (by rw [hv]; exact hp.ne')
  have hz : HasDerivAt (fun t : ℝ => (unpolar (v + t • w)).2.2) (fderiv ℝ unpolar v w).2.2 0 := by
    have hl : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    exact (hasFDerivAt_snd.comp _ hasFDerivAt_snd).comp_hasDerivAt (0 : ℝ)
      ((contDiff_unpolar.differentiable (by simp) v).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hl hv.symm)
  have h1' : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 < (v + t • w).1 ^ 2 + (v + t • w).2.2 ^ 2 :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun t : ℝ =>
      (v + t • w).1 ^ 2 + (v + t • w).2.2 ^ 2)).mem_nhds (by rwa [mem_ofPred_eq, hv])
  rw [hz.unique ((hs.const_sub 1).congr_of_eventuallyEq (h1'.mono fun t ht => by
    simp only [unpolar, planeRadius]
    rw [guardSquare_of_ge (by linarith)])), hv]
  have : 0 < 2 * (v.1 * w.1) + 2 * (v.2.2 * w.2.2) := by linarith
  rw [neg_div, neg_neg]
  positivity

theorem fderiv_unpolar_fst (v w : ℝ × ℝ × ℝ) : (fderiv ℝ unpolar v w).1 = 0 := by
  have h := hasFDerivAt_fst.comp v (contDiff_unpolar.differentiable (by simp) v).hasFDerivAt
  exact DFunLike.congr_fun (h.unique ((hasFDerivAt_const (1 / 2 : ℝ) v).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => rfl))) w

theorem fderiv_polarMap_mid {p : ℝ × ℝ × ℝ} (hp : p.2.2 < 1) (h : p.1 = 1 / 2) :
    ∃ k > (0 : ℝ), fderiv ℝ polarMap p (1, 0, 0) = k • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
  have h1 : 0 < 1 - p.2.2 := by linarith
  have hW := polarWeight_pos p
  refine ⟨2 * ((1 - p.2.2) * polarWeight p)⁻¹, by positivity, ?_⟩
  rw [fderiv_polarMap hp]
  simp [polarSlope, h, mul_comm]

/-- The orientation of two planar directions with the second axis is that of their images with the
first. -/
theorem det3_fderiv_unpolar {v a b : ℝ × ℝ × ℝ} (h0 : v.2.1 = 0) (h1 : 1 / 2 < v.1 ^ 2 + v.2.2 ^ 2)
    (h2 : v.2.2 ≤ 0) (ha : a.2.1 = 0) (hb : b.2.1 = 0) (h : 0 < det3 a b (0, 1, 0)) :
    0 < det3 (fderiv ℝ unpolar v a) (fderiv ℝ unpolar v b) (1, 0, 0) := by
  have hz := unpolar_lt v
  obtain ⟨k, hk, hk'⟩ := fderiv_polarMap_mid hz rfl
  have e := det3_map (fderiv ℝ polarMap (unpolar v)) (fderiv ℝ unpolar v a) (fderiv ℝ unpolar v b)
    (1, 0, 0)
  have hd := det3_fderiv_polarMap hz
  generalize det3 (fderiv ℝ polarMap (unpolar v) (1, 0, 0)) (fderiv ℝ polarMap (unpolar v) (0, 1, 0))
    (fderiv ℝ polarMap (unpolar v) (0, 0, 1)) = d at e hd
  rw [fderiv_polarMap_unpolar h0 h1 h2 ha, fderiv_polarMap_unpolar h0 h1 h2 hb, hk'] at e
  refine (pos_iff_pos_of_mul_pos ?_).1 hd
  rw [← e]
  have : det3 a b (k • ((0, 1, 0) : ℝ × ℝ × ℝ)) = k * det3 a b (0, 1, 0) := by
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [this]
  exact mul_pos hk h

/-! ### The curves and squares -/

/-- The first coordinates along the three curves. -/
def sideParam : Fin 3 → ℝ → ℝ :=
  ![fun s => 1 + 3 / 4 * s, fun s => -(1 + 3 / 4 * s), fun s => 7 / 4 - 7 / 2 * s]

/-- Their speeds. -/
def sideRate : Fin 3 → ℝ := ![3 / 4, -(3 / 4), -(7 / 2)]

/-- The three curves, run through evenly. -/
def sideCurve (r : Fin 3) (s : ℝ) : ℝ × ℝ × ℝ := planeCurve (outerHeight r) (sideParam r s)

theorem hasDerivAt_sideParam (r : Fin 3) (s : ℝ) : HasDerivAt (sideParam r) (sideRate r) s := by
  have h : HasDerivAt (fun s : ℝ => 1 + 3 / 4 * s) (3 / 4) s := by
    simpa using ((hasDerivAt_id s).const_mul (3 / 4 : ℝ)).const_add 1
  fin_cases r
  · exact h
  · exact h.fun_neg
  · have h' : HasDerivAt (fun s : ℝ => 7 / 4 - 7 / 2 * s) (-(7 / 2)) s := by
      simpa using ((hasDerivAt_id s).const_mul (7 / 2 : ℝ)).const_sub (7 / 4)
    exact h'

theorem contDiff_sideCurve (r : Fin 3) : ContDiff ℝ ∞ (sideCurve r) := by
  have h : ContDiff ℝ ∞ (outerHeight r) := by
    fin_cases r
    · exact contDiff_leftHeight
    · exact contDiff_leftHeight
    · exact contDiff_rightHeight
  have h' : ContDiff ℝ ∞ (sideParam r) := by
    fin_cases r
    · exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => 1 + 3 / 4 * s)
    · exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => -(1 + 3 / 4 * s))
    · exact (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => 7 / 4 - 7 / 2 * s)
  exact h'.prodMk (contDiff_const.prodMk (h.comp h'))

theorem deriv_sideCurve (r : Fin 3) (s : ℝ) :
    deriv (sideCurve r) s =
      sideRate r • ((1 : ℝ), (0 : ℝ), deriv (outerHeight r) (sideParam r s)) := by
  have h := (differentiable_planeCurve (differentiable_outerHeight r)
    (sideParam r s)).hasDerivAt.scomp s (hasDerivAt_sideParam r s)
  rw [show sideCurve r = planeCurve (outerHeight r) ∘ sideParam r from rfl, h.deriv,
    deriv_planeCurve (differentiable_outerHeight r)]

/-- The parameter of the same point when the depth of the inverted ball is run through evenly. -/
def sideTime (r : Fin 3) (s : ℝ) : ℝ := if r = 2 then s else 7 / 3 * (1 - (1 + 3 / 4 * s)⁻¹)

theorem sideTime_mem (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sideTime r s ∈ Icc (0 : ℝ) 1 := by
  unfold sideTime
  split_ifs
  · exact hs
  · have h1 : (1 + 3 / 4 * s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hs.1])
    have h2 : (4 / 7 : ℝ) ≤ (1 + 3 / 4 * s)⁻¹ :=
      (le_inv_comm₀ (by norm_num) (by linarith [hs.1])).2 (by linarith [hs.2])
    constructor <;> linarith

theorem sideTime_injOn (r : Fin 3) : InjOn (sideTime r) (Icc 0 1) := by
  intro s _ s' _ h
  unfold sideTime at h
  split_ifs at h
  · exact h
  · have := inv_injective (show (1 + 3 / 4 * s)⁻¹ = (1 + 3 / 4 * s')⁻¹ by linarith)
    linarith

theorem sideTime_level (r : Fin 3) (e : Bool) : sideTime r (level e) = level e := by
  cases e <;> simp [sideTime, level]
  norm_num

theorem outerCurve_sideTime (r : Fin 3) (s : ℝ) :
    outerCurve r (sideTime r s) = sideCurve r s := by
  have h : (1 - 3 / 7 * (7 / 3 * (1 - (1 + 3 / 4 * s)⁻¹)))⁻¹ = 1 + 3 / 4 * s := by
    rw [show 1 - 3 / 7 * (7 / 3 * (1 - (1 + 3 / 4 * s)⁻¹)) = (1 + 3 / 4 * s)⁻¹ by ring, inv_inv]
  have e : outerParam r (sideTime r s) = sideParam r s := by
    fin_cases r
    · exact h
    · exact congrArg Neg.neg h
    · rfl
  rw [outerCurve, e, sideCurve]

theorem sideCurve_eq_iff {r r' : Fin 3} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : sideCurve r s = sideCurve r' s') : r = r' ∧ s = s' := by
  rw [← outerCurve_sideTime, ← outerCurve_sideTime] at h
  obtain ⟨rfl, h'⟩ := outerCurve_eq_iff (sideTime_mem r hs) (sideTime_mem r' hs') h
  exact ⟨rfl, sideTime_injOn r hs hs' h'⟩

theorem sideCurve_square {r : Fin 3} {c : Fin 2} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : sideCurve r s = outerSquare c q) :
    (c = 0 ∧ q.2 = 1 ∧ (r = 0 ∧ s = 1 ∨ r = 2 ∧ s = 0)) ∨
      (c = 1 ∧ q.2 = 0 ∧ (r = 1 ∧ s = 1 ∨ r = 2 ∧ s = 1)) := by
  rw [← outerCurve_sideTime] at h
  have h1 : ∀ e : Bool, sideTime r s = level e → s = level e := fun e he =>
    sideTime_injOn r hs (by cases e <;> simp [level]) (he.trans (sideTime_level r e).symm)
  have ht := h1 true
  have hf := h1 false
  simp only [level, if_true, Bool.false_eq_true, if_false] at ht hf
  have := outerCurve_square (sideTime_mem r hs) hq h
  tauto

theorem sideCurve_level (r : Fin 3) (e : Bool) :
    sideCurve r (level e) = outerCurve r (level e) := by
  rw [← outerCurve_sideTime, sideTime_level]

/-! ### The drawing -/

/-- A point of the plane that the slide leaves outside the open unit ball, not above its centre. -/
def IsOuter (v : ℝ × ℝ × ℝ) : Prop :=
  v.2.1 = 0 ∧ 1 ≤ (slide v).1 ^ 2 + (slide v).2.2 ^ 2 ∧ (slide v).2.2 ≤ 0

theorem outerHeight_nonpos (r : Fin 3) (u : ℝ) : outerHeight r u ≤ 0 := by
  have h1 := (leftHeight_mem u).2
  have h2 := rightHeight_le u
  fin_cases r
  · exact h1
  · exact h1
  · exact h2.trans (by norm_num)

theorem sideParam_le (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : sideParam r s ≤ 7 / 4 := by
  fin_cases r <;> simp [sideParam] <;> linarith [hs.1, hs.2]

theorem slide_sideCurve (r : Fin 3) (s : ℝ) : slide (sideCurve r s) =
    (sideParam r s, 0, outerHeight r (sideParam r s) - slideHeight (sideParam r s)) := rfl

theorem one_lt_sideCurve (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : r ≠ 2 → s ≠ 0) :
    1 < (slide (sideCurve r s)).1 ^ 2 + (slide (sideCurve r s)).2.2 ^ 2 := by
  rw [slide_sideCurve]
  by_cases hr : r = 2
  · subst hr
    have h1 := rightHeight_le (sideParam 2 s)
    have h2 := slideHeight_nonneg ((sideParam_le 2 hs).trans (by norm_num))
    have h3 : outerHeight 2 (sideParam 2 s) - slideHeight (sideParam 2 s) ≤ -4 := by
      show rightHeight _ - _ ≤ _
      linarith
    nlinarith [sq_nonneg (sideParam 2 s)]
  · have h0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm (h hr))
    have h1 : 1 < sideParam r s ^ 2 := by
      fin_cases r
      · show 1 < (1 + 3 / 4 * s) ^ 2
        nlinarith
      · show 1 < (-(1 + 3 / 4 * s)) ^ 2
        nlinarith
      · exact absurd rfl hr
    nlinarith [sq_nonneg (outerHeight r (sideParam r s) - slideHeight (sideParam r s))]

theorem isOuter_sideCurve (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsOuter (sideCurve r s) := by
  refine ⟨rfl, ?_, ?_⟩
  · by_cases h : r ≠ 2 → s ≠ 0
    · exact (one_lt_sideCurve r hs h).le
    · push Not at h
      obtain ⟨hr, rfl⟩ := h
      have h1 : sideParam r 0 ^ 2 = 1 := by
        fin_cases r
        · simp [sideParam]
        · simp [sideParam]
        · exact absurd rfl hr
      rw [slide_sideCurve]
      nlinarith [sq_nonneg (outerHeight r (sideParam r 0) - slideHeight (sideParam r 0))]
  · rw [slide_sideCurve]
    show outerHeight r (sideParam r s) - slideHeight (sideParam r s) ≤ 0
    linarith [outerHeight_nonpos r (sideParam r s),
      slideHeight_nonneg ((sideParam_le r hs).trans (by norm_num))]

theorem sideProfile_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ sideProfile t := by
  unfold sideProfile
  linarith [smoothStep_nonneg (1 / 8) (1 / 4) t]

theorem outerSquare_fst_le (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (outerSquare c q).1 ≤ 11 / 4 ∧ 1 < (outerSquare c q).1 ^ 2 := by
  have h0 := hq.2.1
  have h1 := hq.2.2
  fin_cases c
  · show 11 / 4 - q.2 ≤ 11 / 4 ∧ 1 < (11 / 4 - q.2) ^ 2
    exact ⟨by linarith, by nlinarith⟩
  · show -(7 / 4) - q.2 / 4 ≤ 11 / 4 ∧ 1 < (-(7 / 4) - q.2 / 4) ^ 2
    exact ⟨by linarith, by nlinarith⟩

theorem slide_outerSquare (c : Fin 2) (q : ℝ × ℝ) : slide (outerSquare c q) =
    ((outerSquare c q).1, 0, -sideProfile (q.1 / 2) - slideHeight (outerSquare c q).1) := by
  fin_cases c <;> rfl

theorem one_lt_outerSquare (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    1 < (slide (outerSquare c q)).1 ^ 2 + (slide (outerSquare c q)).2.2 ^ 2 := by
  have h := (outerSquare_fst_le c hq).2
  rw [slide_outerSquare]
  nlinarith [sq_nonneg (-sideProfile (q.1 / 2) - slideHeight (outerSquare c q).1)]

theorem isOuter_outerSquare (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    IsOuter (outerSquare c q) := by
  refine ⟨by fin_cases c <;> rfl, (one_lt_outerSquare c hq).le, ?_⟩
  rw [slide_outerSquare]
  show -sideProfile (q.1 / 2) - slideHeight (outerSquare c q).1 ≤ 0
  linarith [sideProfile_nonneg (div_nonneg hq.1.1 zero_le_two),
    slideHeight_nonneg ((outerSquare_fst_le c hq).1.trans (by norm_num))]

/-- The slide in polar coordinates. -/
def drawOut (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := unpolar (slide v)

theorem contDiff_drawOut : ContDiff ℝ ∞ drawOut := contDiff_unpolar.comp contDiff_slide

theorem polarMap_drawOut {v : ℝ × ℝ × ℝ} (hv : IsOuter v) : polarMap (drawOut v) = slide v :=
  polarMap_unpolar ⟨hv.1, by linarith [hv.2.1], by linarith [hv.2.2]⟩

theorem drawOut_injOn : InjOn drawOut {v | IsOuter v} := fun v hv w hw h =>
  slide_injective (by rw [← polarMap_drawOut hv, ← polarMap_drawOut hw, h])

theorem fderiv_drawOut (v w : ℝ × ℝ × ℝ) :
    fderiv ℝ drawOut v w = fderiv ℝ unpolar (slide v) (fderiv ℝ slide v w) := by
  rw [show drawOut = unpolar ∘ slide from rfl, fderiv_comp _
    (contDiff_unpolar.differentiable (by simp) _) (contDiff_slide.differentiable (by simp) _)]
  rfl

theorem fderiv_drawOut_ne_zero {v w : ℝ × ℝ × ℝ} (hv : IsOuter v) (hw : w.2.1 = 0) (h : w ≠ 0) :
    fderiv ℝ drawOut v w ≠ 0 := fun h0 => by
  have hs : (fderiv ℝ slide v w).2.1 = 0 := by rw [fderiv_slide]; exact hw
  have e := fderiv_polarMap_unpolar (v := slide v) hv.1 (by linarith [hv.2.1]) hv.2.2 hs
  rw [← fderiv_drawOut, h0, map_zero, fderiv_slide] at e
  simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at e
  refine h (Prod.ext e.1.symm (Prod.ext hw ?_))
  have := e.2.2
  rw [← e.1] at this
  simp at this
  exact this.symm

/-- A ribbon attached to a square in the plane is attached to it in polar coordinates. -/
theorem isLegAt_drawOut {γ : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (hκ : Differentiable ℝ κ) (e top : Bool) {x : ℝ} (heq : γ (level e) = κ (x, level top))
    (hv : IsOuter (κ (x, level top))) {a b : ℝ} (hb : 0 < b)
    (hvel : -outward e • deriv γ (level e) = a • fderiv ℝ κ (x, level top) (1, 0) +
      (b * outward top) • fderiv ℝ κ (x, level top) (0, 1))
    (h0 : ∀ w, (fderiv ℝ κ (x, level top) w).2.1 = 0)
    (hdet : 0 < det3 (fderiv ℝ κ (x, level top) (1, 0)) (fderiv ℝ κ (x, level top) (0, 1))
      (0, 1, 0)) :
    IsLegAt (fun s => drawOut (γ s)) (fun _ => (1, 0, 0)) (fun q => drawOut (κ q)) e top x := by
  have hd : Differentiable ℝ drawOut := contDiff_drawOut.differentiable (by simp)
  refine ⟨congrArg drawOut heq, ⟨a, b, hb, ?_⟩, ?_⟩
  · rw [deriv_comp_space (hd _) (hγ _), fderiv_comp_space (hd _) (hκ _),
      fderiv_comp_space (hd _) (hκ _), heq]
    simpa only [map_add, map_smul] using congrArg (fderiv ℝ drawOut (κ (x, level top))) hvel
  · rw [fderiv_comp_space (hd _) (hκ _), fderiv_comp_space (hd _) (hκ _), fderiv_drawOut,
      fderiv_drawOut]
    refine det3_fderiv_unpolar hv.1 (by linarith [hv.2.1]) hv.2.2 (by rw [fderiv_slide]; exact h0 _)
      (by rw [fderiv_slide]; exact h0 _) ?_
    have : fderiv ℝ slide (κ (x, level top)) (0, 1, 0) = (0, 1, 0) := by simp [fderiv_slide]
    rw [← this, det3_fderiv_slide]
    exact hdet

theorem unpolar_axis {ε u : ℝ} (hε : ε = 1 ∨ ε = -1) (hu : 1 ≤ u) :
    unpolar (ε * u, 0, 0) = (1 / 2, 1 / 2 + ε / 4, 1 - u⁻¹) := by
  have hr : planeRadius (ε * u, 0, 0) = u := by
    have h : (ε * u) ^ 2 + (0 : ℝ) ^ 2 = u ^ 2 := by rcases hε with rfl | rfl <;> ring
    simp only [planeRadius, h]
    rw [guardSquare_of_ge (by nlinarith), Real.sqrt_sq (by linarith)]
  rw [unpolar, hr, guardHeight_of_le (by norm_num)]
  simp only [Prod.mk.injEq, true_and, and_true, sub_zero, add_right_inj]
  field_simp

theorem drawOut_start (i : Fin 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 9)) :
    drawOut (sideCurve i.castSucc s) =
      (1 / 2, 1 / 2 + ribbonSign i / 4, 1 - (1 + 3 / 4 * s)⁻¹) := by
  have hz : ∀ u ∈ Icc (-(19 / 12) : ℝ) (13 / 12), leftHeight u = 0 := fun u hu => by
    simp [leftHeight, closingBump_eq_zero hu]
  have h1 : 1 + 3 / 4 * s ∈ Icc (1 : ℝ) (13 / 12) := by constructor <;> linarith [hs.1, hs.2]
  have e : slide (sideCurve i.castSucc s) = (ribbonSign i * (1 + 3 / 4 * s), 0, 0) := by
    fin_cases i
    · show (1 + 3 / 4 * s, (0 : ℝ), leftHeight (1 + 3 / 4 * s) - slideHeight (1 + 3 / 4 * s)) = _
      rw [hz _ ⟨by linarith [h1.1], h1.2⟩, slideHeight_of_le h1.2]
      simp [ribbonSign]
    · show (-(1 + 3 / 4 * s), (0 : ℝ), leftHeight (-(1 + 3 / 4 * s)) -
        slideHeight (-(1 + 3 / 4 * s))) = _
      rw [hz _ ⟨by linarith [h1.2], by linarith [h1.1]⟩, slideHeight_of_le (by linarith [h1.1])]
      simp [ribbonSign]
  rw [drawOut, e, unpolar_axis (ribbonSign_cases i) h1.1]

/-- Three ribbons and two coupons: the first coupon has its two legs on its top base, the second
on its bottom base, and the third ribbon joins them. -/
def closingGraph : RibbonGraphB where
  ribbons := 3
  coupons := 2
  dir _ := false
  annular _ := false
  legs c top := if c = 0 ∧ top = true then [(0, true), (2, false)]
    else if c = 1 ∧ top = false then [(1, true), (2, true)] else []
  legs_nodup := by decide
  legs_disjoint := by
    simp only [List.disjoint_left]
    decide
  annular_not_leg := by simp

theorem isFree_closingGraph : ∀ (r : Fin 3) (e : Bool),
    closingGraph.IsFree (r, e) ↔ r ≠ 2 ∧ e = false := by
  intro r e
  show (false = false ∧ ∀ (c : Fin 2) (top : Bool), ((r, e) : Fin 3 × Bool) ∉
    (if c = 0 ∧ top = true then [(0, true), (2, false)]
      else if c = 1 ∧ top = false then [(1, true), (2, true)] else [] : List (Fin 3 × Bool))) ↔ _
  revert r e
  decide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X Y : C}

/-- The colours. -/
def closingColouring (g : 𝟙_ C ⟶ X ⊗ Xᘁ) (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) : closingGraph.Colouring C where
  ribbon := (![X, Y, X] : Fin 3 → C)
  coupon := Fin.cases g (Fin.cases f finZeroElim)

theorem differentiable_sideCurve (r : Fin 3) : Differentiable ℝ (sideCurve r) :=
  (contDiff_sideCurve r).differentiable (by simp)

/-- A ribbon leaves a base of a coupon transversely, framed on its front. -/
theorem isLegAt_side (r : Fin 3) (e : Bool) (c : Fin 2) (top : Bool) (x : ℝ)
    (heq : outerCurve r (level e) = outerSquare c (x, level top)) (hx : x ∈ Icc (0 : ℝ) 1)
    (hsign : 0 < -outward e * sideRate r * -outward top) :
    IsLegAt (fun s => drawOut (sideCurve r s)) (fun _ => (1, 0, 0))
      (fun q => drawOut (outerSquare c q)) e top x := by
  have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare := ⟨hx, by cases top <;> simp [level]⟩
  have hm : 0 < deriv sideProfile (x / 2) / 2 := half_pos (deriv_sideProfile_pos _)
  have hκ := squareRate_pos c
  refine isLegAt_drawOut (differentiable_sideCurve r)
    ((contDiff_outerSquare c).differentiable (by simp)) e top ((sideCurve_level r e).trans heq)
    (isOuter_outerSquare c hq) (div_pos hsign hκ)
    (a := outward e * (sideRate r * deriv (outerHeight r) (sideParam r (level e))) /
      (deriv sideProfile (x / 2) / 2)) ?_ (fun w => by rw [fderiv_outerSquare]) ?_
  · rw [deriv_sideCurve, fderiv_outerSquare, fderiv_outerSquare]
    generalize deriv sideProfile (x / 2) / 2 = m at hm
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    refine ⟨?_, by ring, ?_⟩ <;> field_simp <;> cases top <;> cases e <;>
      simp [outward, mul_assoc]
  · rw [fderiv_outerSquare, fderiv_outerSquare]
    simp [det3]
    positivity

theorem deriv_slideHeight_of_lt {u : ℝ} (h : u < 13 / 12) : deriv slideHeight u = 0 := by
  have e : slideHeight =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with t ht
    exact slideHeight_of_le (le_of_lt ht)
  rw [e.deriv_eq, deriv_const]

theorem deriv_slideHeight_of_gt {u : ℝ} (h : 3 / 2 < u) : deriv slideHeight u = -2 := by
  have e : slideHeight =ᶠ[𝓝 u] fun t => 15 / 2 - 2 * t := by
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact slideHeight_of_ge (le_of_lt ht)
  rw [e.deriv_eq]
  simp

/-- The squares are upward in polar coordinates. -/
theorem upward_outerSquare (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ (fun q => drawOut (outerSquare c q)) q (0, 1)).2.2 := by
  rw [fderiv_comp_space (contDiff_drawOut.differentiable (by simp) _)
    ((contDiff_outerSquare c).differentiable (by simp) _), fderiv_drawOut, fderiv_slide,
    fderiv_outerSquare]
  refine fderiv_unpolar_up (by linarith [one_lt_outerSquare c hq]) ?_
  rw [slide_outerSquare]
  have h0 := hq.2.1
  have h1 := hq.2.2
  have hp := sideProfile_nonneg (div_nonneg hq.1.1 zero_le_two)
  fin_cases c
  · show 0 < (11 / 4 - q.2) * -(1 * 1) + (-sideProfile (q.1 / 2) - slideHeight (11 / 4 - q.2)) *
      (-(deriv sideProfile (q.1 / 2) / 2 * 0) - deriv slideHeight (11 / 4 - q.2) * -(1 * 1))
    rw [deriv_slideHeight_of_gt (by linarith), slideHeight_of_ge (by linarith)]
    nlinarith
  · show 0 < (-(7 / 4) - q.2 / 4) * -(1 / 4 * 1) +
      (-sideProfile (q.1 / 2) - slideHeight (-(7 / 4) - q.2 / 4)) *
      (-(deriv sideProfile (q.1 / 2) / 2 * 0) -
        deriv slideHeight (-(7 / 4) - q.2 / 4) * -(1 / 4 * 1))
    rw [deriv_slideHeight_of_lt (by linarith)]
    nlinarith

theorem independent_side (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (fun s => drawOut (sideCurve r s)) s, ((1, 0, 0) : ℝ × ℝ × ℝ)] := by
  have e : deriv (fun s => drawOut (sideCurve r s)) s =
      fderiv ℝ drawOut (sideCurve r s) (deriv (sideCurve r) s) :=
    deriv_comp_space (contDiff_drawOut.differentiable (by simp) _) (differentiable_sideCurve r s)
  have hd : deriv (fun s => drawOut (sideCurve r s)) s ≠ 0 := by
    rw [e, deriv_sideCurve]
    refine fderiv_drawOut_ne_zero (isOuter_sideCurve r hs) (by simp) fun h => ?_
    have : sideRate r = 0 := by simpa using congrArg Prod.fst h
    fin_cases r <;> simp [sideRate] at this
  have hd1 : (deriv (fun s => drawOut (sideCurve r s)) s).1 = 0 := by
    rw [e, fderiv_drawOut, fderiv_unpolar_fst]
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have hb : b = 0 := by simpa [hd1] using congrArg Prod.fst hab
  subst hb
  rw [zero_smul, add_zero] at hab
  exact ⟨(smul_eq_zero.1 hab).resolve_right hd, rfl⟩

theorem immersion_outerSquare (c : Fin 2) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ (fun q => drawOut (outerSquare c q)) q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_comp_space (contDiff_drawOut.differentiable (by simp) _)
    ((contDiff_outerSquare c).differentiable (by simp) _)] at hv
  by_contra hne
  refine fderiv_drawOut_ne_zero (isOuter_outerSquare c hq) (by rw [fderiv_outerSquare])
    (fun h => hne ?_) hv
  exact injective_fderiv_outerSquare c q (h.trans (map_zero _).symm)

/-- The closing ribbons and coupons in polar coordinates. -/
def outerDiagram (g : 𝟙_ C ⟶ X ⊗ Xᘁ) (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) :
    Diagram (outerPoints ![X, Y]) (Boundary.empty : Boundary C) where
  graph := closingGraph
  colouring := closingColouring g f
  strand r s := drawOut (sideCurve r s)
  framing _ _ := (1, 0, 0)
  plaque c q := drawOut (outerSquare c q)
  boundary_covered top a ha := by
    cases top
    · obtain ⟨i, rfl⟩ := ha
      refine ⟨(i.castSucc, false), (isFree_closingGraph _ _).2 ⟨by fin_cases i <;> decide, rfl⟩, ?_⟩
      refine (drawOut_start i ⟨le_rfl, by norm_num⟩).trans ?_
      simp [outerEnd, level]
    · exact (notMem_empty a ha).elim
  plaque_upward c q hq := upward_outerSquare c hq
  strand_contDiff r := contDiff_drawOut.comp (contDiff_sideCurve r)
  framing_contDiff _ := contDiff_const
  plaque_contDiff c := contDiff_drawOut.comp (contDiff_outerSquare c)
  framing_independent r s hs := independent_side r hs
  plaque_immersion c q hq := immersion_outerSquare c hq
  annular_periodic r hr := absurd hr (by simp [closingGraph])
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨h1, h2⟩ := sideCurve_eq_iff hs hs'
      (drawOut_injOn (isOuter_sideCurve r hs) (isOuter_sideCurve r' hs') h)
    exact ⟨h1, Or.inl h2⟩
  plaque_injective c c' q q' hq hq' h := outerSquare_eq_iff hq hq'
    (drawOut_injOn (isOuter_outerSquare c hq) (isOuter_outerSquare c' hq') h)
  strand_plaque r c s q hs hq h := by
    rcases sideCurve_square hs hq (drawOut_injOn (isOuter_sideCurve r hs)
      (isOuter_outerSquare c hq) h) with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨true, true, by decide, rfl, h1⟩
      · exact ⟨false, true, by decide, rfl, h1⟩
    · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨true, false, by decide, rfl, h1⟩
  legs_attached c top := by
    obtain ⟨e0, e2, e1, e3⟩ := outerCurve_ends
    have hr : sideRate 2 = -(7 / 2) := rfl
    have h14 : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have h34 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hxs : ∀ x ∈ ([1 / 4, 3 / 4] : List ℝ), x ∈ Ioo (0 : ℝ) 1 := by
      simp
      norm_num
    have hsorted : ([1 / 4, 3 / 4] : List ℝ).SortedLT :=
      List.Pairwise.sortedLT (by simp; norm_num)
    revert c top
    show ∀ (c : Fin 2) (top : Bool), _
    intro c top
    fin_cases c <;> cases top
    · exact ⟨[], List.Pairwise.sortedLT List.Pairwise.nil, by simp, List.Forall₂.nil⟩
    · exact ⟨_, hsorted, hxs,
        .cons (isLegAt_side 0 true 0 true _ e0 h14 (by norm_num [outward, sideRate]))
          (.cons (isLegAt_side 2 false 0 true _ e2 h34 (by norm_num [outward, hr])) .nil)⟩
    · exact ⟨_, hsorted, hxs,
        .cons (isLegAt_side 1 true 1 false _ e1 h14 (by norm_num [outward, sideRate]))
          (.cons (isLegAt_side 2 true 1 false _ e3 h34 (by norm_num [outward, hr])) .nil)⟩
    · exact ⟨[], List.Pairwise.sortedLT List.Pairwise.nil, by simp, List.Forall₂.nil⟩
  strand_mem_openCube r s hs h := unpolar_mem_openCube (one_lt_sideCurve r hs fun hr h0 =>
    h false ((isFree_closingGraph _ _).2 ⟨hr, rfl⟩) h0) (isOuter_sideCurve r hs).2.2
  plaque_mem_openCube c q hq :=
    unpolar_mem_openCube (one_lt_outerSquare c hq) (isOuter_outerSquare c hq).2.2
  free_end b hb := by
    obtain ⟨r, e⟩ := b
    obtain ⟨hr, he⟩ := (isFree_closingGraph _ _).1 hb
    obtain rfl : e = false := he
    change Fin 3 at r
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, i.castSucc = r := by
      fin_cases r
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd rfl hr
    refine ⟨false, outerEnd ![X, Y] i, mem_range_self i, by fin_cases i <;> rfl, rfl,
      (drawOut_start i ⟨le_rfl, by norm_num⟩).trans (by simp [outerEnd, level]), rfl, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (show level false < 1 / 9 by norm_num [level]))] with s hs hs'
    have e := drawOut_start i ⟨hs.1, le_of_lt hs'⟩
    exact ⟨congrArg Prod.fst e, congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e, rfl⟩

end FurtherTheory.FRSCorrelator

end
