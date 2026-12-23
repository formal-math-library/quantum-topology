/-
Three banded points on the sphere, one of colour two and two of colour one.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.WRT.SpherePoints
import Canon.Lemmas.FurtherTheory.PointStateSpace.Profiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The points

* `FurtherTheory.BallPoints.points`: on the sphere, a banded point of colour two on the short arc
  about the pole `(0, 0, -1)` and two of colour one on that about `(0, 0, 1)`, whose strands are
  opposite to the two strands of the first.
* `FurtherTheory.BallPoints.chart`: stereographic coordinates about the pole `(0, 0, -1)`.
-/

open scoped Manifold ContDiff
open BordismB Set WRT

noncomputable section

namespace FurtherTheory.BallPoints

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A reparametrisation which is `t / 2` on the middle half and stays strictly in the middle
half. -/
structure IsHalfInterval (φ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  deriv_pos : ∀ t, 0 < deriv φ t
  abs_lt : ∀ t ∈ Icc (-1 : ℝ) 1, |φ t| < 1 / 2
  eq_half : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), φ t = t / 2

/-- The pole of the point `i`. -/
def pole (i : Fin 3) : Fin 2 := if i = 0 then 1 else 0

/-- The colour of the point `i`. -/
def colours (i : Fin 3) : ℕ := if i = 0 then 2 else 1

/-- The place on the arc of the point `i` of the parameter `t`. -/
def place (φ : ℝ → ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  if i = 0 then -t else if i = 1 then 1 / 2 + φ t else -(1 / 2) + φ t

variable {φ : ℝ → ℝ}

/-- The places depend smoothly on the parameter. -/
theorem contDiff_place (hφ : IsHalfInterval φ) (i : Fin 3) : ContDiff ℝ ∞ (place φ i) := by
  unfold place
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceEq, Fin.isValue, if_true, if_false]
  · exact contDiff_id.neg
  · exact contDiff_const.add hφ.contDiff
  · exact contDiff_const.add hφ.contDiff

/-- The places move with non-zero speed. -/
theorem deriv_place_ne_zero (hφ : IsHalfInterval φ) (i : Fin 3) (t : ℝ) :
    deriv (place φ i) t ≠ 0 := by
  unfold place
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceEq, Fin.isValue, if_true, if_false]
  · simp
  · rw [deriv_const_add']
    exact (hφ.deriv_pos t).ne'
  · rw [deriv_const_add']
    exact (hφ.deriv_pos t).ne'

/-- The places of `[-1, 1]` lie in `[-1, 1]`. -/
theorem place_mem (hφ : IsHalfInterval φ) (i : Fin 3) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    place φ i t ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := _root_.abs_lt.1 (hφ.abs_lt t ht)
  unfold place
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.reduceEq, Fin.isValue, if_true, if_false] <;>
    constructor <;> linarith [ht.1, ht.2]

/-- The interval of the point `i`. -/
def interval (φ : ℝ → ℝ) (i : Fin 3) (t : ℝ) : SpherePoints.sphereSurface.surface.carrier :=
  SpherePoints.arc (pole i) (place φ i t)

/-- The intervals have non-zero velocity. -/
theorem mfderivWithin_interval_ne_zero (hφ : IsHalfInterval φ) (i : Fin 3) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (interval φ i) (Icc (-1) 1) t ≠ 0 := by
  intro h0
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) t :=
    (uniqueDiffOn_Icc (by norm_num) t ht).uniqueMDiffWithinAt
  have hmaps : MapsTo (place φ i) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun x hx => place_mem hφ i hx
  have hd : HasDerivWithinAt (place φ i) (deriv (place φ i) t) (Icc (-1 : ℝ) 1) t :=
    (((contDiff_place hφ i).differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt
  have hcomp := mfderivWithin_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 2) t
    (g := SpherePoints.sphereArc (pole i)) (u := Icc (-1 : ℝ) 1)
    (((SpherePoints.contMDiff_sphereArc _) _).mdifferentiableAt (by simp)).mdifferentiableWithinAt
    hd.hasFDerivWithinAt.hasMFDerivWithinAt.mdifferentiableWithinAt
    hmaps hu
  rw [hd.hasFDerivWithinAt.hasMFDerivWithinAt.mfderivWithin hu] at hcomp
  change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (SpherePoints.sphereArc (pole i) ∘ place φ i) _ t = 0 at h0
  rw [h0] at hcomp
  refine SpherePoints.mfderivWithin_sphereArc_ne_zero (pole i) (place_mem hφ i ht)
    (ContinuousLinearMap.ext_ring ?_)
  have h1 := DFunLike.congr_fun hcomp.symm (deriv (place φ i) t)⁻¹
  change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (SpherePoints.sphereArc (pole i)) (Icc (-1) 1) (place φ i t)
    ((deriv (place φ i) t)⁻¹ • deriv (place φ i) t) = 0 at h1
  rwa [smul_eq_mul, inv_mul_cancel₀ (deriv_place_ne_zero hφ i t)] at h1

/-- The intervals are embedded and disjoint. -/
theorem interval_injective (hφ : IsHalfInterval φ) {i j : Fin 3} {t s : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1)
    (h : interval φ i t = interval φ j s) : i = j ∧ t = s := by
  obtain ⟨hp, hq⟩ := SpherePoints.arc_injective (place_mem hφ i ht) (place_mem hφ j hs) h
  obtain ⟨a1, a2⟩ := _root_.abs_lt.1 (hφ.abs_lt t ht)
  obtain ⟨b1, b2⟩ := _root_.abs_lt.1 (hφ.abs_lt s hs)
  have hm : StrictMono φ := strictMono_of_deriv_pos hφ.deriv_pos
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, pole, place, Fin.reduceEq, Fin.isValue,
      if_true, if_false] at hp hq ⊢ <;>
    first
      | exact absurd hp (by decide)
      | exact ⟨trivial, by linarith⟩
      | exact ⟨trivial, hm.injective (by linarith)⟩
      | (exfalso; linarith)

/-- The three banded points. -/
def points (hφ : IsHalfInterval φ) : BandedPoints SpherePoints.sphereSurface where
  count := 3
  interval := interval φ
  colour := colours
  contMDiffOn_interval i :=
    ((SpherePoints.contMDiff_sphereArc (pole i)).comp (contDiff_place hφ i).contMDiff).contMDiffOn
  mfderivWithin_interval_ne_zero i _ ht := mfderivWithin_interval_ne_zero hφ i ht
  interval_injective _ _ _ ht _ hs h := interval_injective hφ ht hs h

/-- The centre on its arc of the strand `k` of the point `i`. -/
def strandCentre (i : Fin 3) (k : ℕ) : ℝ :=
  if i = 0 then (if k = 0 then -(1 / 2) else 1 / 2) else if i = 1 then 1 / 2 else -(1 / 2)

/-- The direction on its arc of the strands of the point `i`. -/
def direction (i : Fin 3) : ℝ := if i = 0 then -1 else 1

/-- The strands of the points lie on their arcs linearly, with half width `1/4`. -/
theorem interval_cableStrand (hφ : IsHalfInterval φ) (i : Fin 3) (k : Fin (colours i)) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    (points hφ).interval i (Skein.cableStrand (colours i) k t) =
      SpherePoints.arc (pole i) (direction i * (strandCentre i k + t / 4)) := by
  show SpherePoints.arc (pole i) (place φ i _) = _
  congr 1
  fin_cases i <;> revert k <;>
    simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, colours, place, direction, strandCentre,
      Fin.reduceEq, Fin.isValue, if_true, if_false] <;> intro k <;> fin_cases k <;>
    simp only [Skein.cableStrand, Skein.cableCentre, Fin.reduceEq, Fin.isValue, if_false,
      if_true] <;> norm_num <;>
    (try rw [hφ.eq_half _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]) <;> ring

/-- The strands of all the cables cover, on both arcs, the two windows `1/4 ≤ |T| ≤ 3/4`. -/
theorem mem_cableSet_iff (hφ : IsHalfInterval φ)
    (y : SpherePoints.sphereSurface.surface.carrier) :
    y ∈ (points hφ).cableSet ↔
      ∃ (e : Fin 2) (T : ℝ), 1 / 4 ≤ |T| ∧ |T| ≤ 3 / 4 ∧ SpherePoints.arc e T = y := by
  constructor
  · rintro ⟨j, t, ht, rfl⟩
    refine ⟨pole (finSigmaFinEquiv.symm j).1, direction (finSigmaFinEquiv.symm j).1 *
      (strandCentre (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2 + t / 4), ?_, ?_,
      (interval_cableStrand hφ _ _ ht).symm⟩ <;>
    · rw [abs_mul, show |direction (finSigmaFinEquiv.symm j).1| = 1 by
        unfold direction; split_ifs <;> norm_num, one_mul]
      unfold strandCentre
      split_ifs <;> first
        | (rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1, ht.2])
        | (rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1, ht.2])
  · rintro ⟨e, T, h1, h2, rfl⟩
    suffices h : ∃ (i : Fin 3) (k : Fin (colours i)) (t : ℝ), t ∈ Icc (-1 : ℝ) 1 ∧ pole i = e ∧
        direction i * (strandCentre i k + t / 4) = T by
      obtain ⟨i, k, t, ht, rfl, rfl⟩ := h
      refine ⟨finSigmaFinEquiv (⟨i, k⟩ : Σ i, Fin ((points hφ).colour i)), t, ht, ?_⟩
      show (points hφ).interval (finSigmaFinEquiv.symm _).1 _ = _
      rw [Equiv.symm_apply_apply]
      exact interval_cableStrand hφ i k ht
    rcases le_or_gt 0 T with hT | hT
    · rw [abs_of_nonneg hT] at h1 h2
      fin_cases e
      · exact ⟨1, ⟨0, by decide⟩, 4 * T - 2, ⟨by linarith, by linarith⟩, rfl,
          by simp [direction, strandCentre]; ring⟩
      · exact ⟨0, ⟨0, by decide⟩, -4 * T + 2, ⟨by linarith, by linarith⟩, rfl,
          by simp [direction, strandCentre]; ring⟩
    · rw [abs_of_neg hT] at h1 h2
      fin_cases e
      · exact ⟨2, ⟨0, by decide⟩, 4 * T + 2, ⟨by linarith, by linarith⟩, rfl,
          by simp [direction, strandCentre]; ring⟩
      · exact ⟨0, ⟨1, by decide⟩, -4 * T - 2, ⟨by linarith, by linarith⟩, rfl,
          by simp [direction, strandCentre]; ring⟩

/-- The vector of stereographic coordinates about the pole `(0, 0, -1)`. -/
def chartVec (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  !₂[-(2 * x.1) / (1 + x.1 ^ 2 + x.2 ^ 2), -(2 * x.2) / (1 + x.1 ^ 2 + x.2 ^ 2),
    -(1 - x.1 ^ 2 - x.2 ^ 2) / (1 + x.1 ^ 2 + x.2 ^ 2)]

/-- The stereographic coordinates land on the sphere. -/
theorem chartVec_mem (x : ℝ × ℝ) :
    chartVec x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
  simp only [chartVec, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
  have : (0 : ℝ) < 1 + x.1 ^ 2 + x.2 ^ 2 := by positivity
  field_simp
  ring

/-- Stereographic coordinates about the pole `(0, 0, -1)`. -/
def chart (x : ℝ × ℝ) : SpherePoints.sphereSurface.surface.carrier :=
  (⟨chartVec x, chartVec_mem x⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)

/-- The stereographic coordinates are smooth. -/
theorem contDiff_chartVec : ContDiff ℝ ∞ chartVec := by
  rw [contDiff_euclidean]
  intro i
  have hd : ContDiff ℝ ∞ fun x : ℝ × ℝ => 1 + x.1 ^ 2 + x.2 ^ 2 := by fun_prop
  have h0 : ∀ x : ℝ × ℝ, 1 + x.1 ^ 2 + x.2 ^ 2 ≠ 0 := fun x => by positivity
  fin_cases i
  · exact (show ContDiff ℝ ∞ fun x : ℝ × ℝ => -(2 * x.1) by fun_prop).div hd h0
  · exact (show ContDiff ℝ ∞ fun x : ℝ × ℝ => -(2 * x.2) by fun_prop).div hd h0
  · exact (show ContDiff ℝ ∞ fun x : ℝ × ℝ => -(1 - x.1 ^ 2 - x.2 ^ 2) by fun_prop).div hd h0

/-- The inverse of the coordinates. -/
def unchart (p : EuclideanSpace ℝ (Fin (2 + 1))) : ℝ × ℝ := (-p 0 / (1 - p 2), -p 1 / (1 - p 2))

/-- The inverse undoes the coordinates. -/
theorem unchart_chartVec (x : ℝ × ℝ) : unchart (chartVec x) = x := by
  have h : (1 : ℝ) + x.1 ^ 2 + x.2 ^ 2 ≠ 0 := by positivity
  have h2 : 1 - -(1 - x.1 ^ 2 - x.2 ^ 2) / (1 + x.1 ^ 2 + x.2 ^ 2) =
      2 / (1 + x.1 ^ 2 + x.2 ^ 2) := by field_simp; ring
  simp only [unchart, chartVec, Matrix.cons_val, h2]
  refine Prod.ext ?_ ?_ <;> field_simp

/-- The coordinates miss the pole `(0, 0, 1)`. -/
theorem chartVec_two_ne_one (x : ℝ × ℝ) : chartVec x 2 ≠ 1 := by
  have h : (0 : ℝ) < 1 + x.1 ^ 2 + x.2 ^ 2 := by positivity
  simp only [chartVec, Matrix.cons_val]
  rw [ne_eq, div_eq_one_iff_eq h.ne']
  linarith

/-- The chart is injective. -/
theorem injective_chart : Function.Injective chart := fun x y h => by
  rw [← unchart_chartVec x, ← unchart_chartVec y]
  exact congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 => unchart p.1) h

/-- The chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_chart : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ chart := by
  intro x
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ chart :=
    contDiff_chartVec.contMDiff.codRestrict_sphere chartVec_mem
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun y => hs y) ?_
  have hu : DifferentiableAt ℝ unchart (chartVec x) := by
    have h := sub_ne_zero.2 (chartVec_two_ne_one x).symm
    unfold unchart
    fun_prop (disch := exact h)
  have hd : DifferentiableAt ℝ chartVec x := contDiff_chartVec.differentiable (by simp) x
  have hid : fderiv ℝ (unchart ∘ chartVec) x = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [show unchart ∘ chartVec = id from funext unchart_chartVec, fderiv_id]
  rw [fderiv_comp x hu hd] at hid
  have hcomp := mfderiv_comp x
    (Manifold.mdifferentiableAt_coe_sphere (n := 2)
      (⟨chartVec x, chartVec_mem x⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1))
    (hs.mdifferentiableAt (x := x) (by simp))
  rw [mfderiv_eq_fderiv] at hcomp
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) chart x) := fun v w h => by
    have e : fderiv ℝ chartVec x v = fderiv ℝ chartVec x w :=
      (DFunLike.congr_fun hcomp v).trans ((congrArg _ h).trans (DFunLike.congr_fun hcomp w).symm)
    have e' := congrArg (fderiv ℝ unchart (chartVec x)) e
    exact (DFunLike.congr_fun hid v).symm.trans (e'.trans (DFunLike.congr_fun hid w))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)).1 hinj⟩

/-- At `(tan (T / 2), 0)` the coordinates are at the angle `T` from the pole. -/
theorem chartVec_tan {T : ℝ} (hT : Real.cos (T / 2) ≠ 0) :
    chartVec (Real.tan (T / 2), 0) = !₂[-Real.sin T, 0, -Real.cos T] := by
  have h2 : T = 2 * (T / 2) := by ring
  have hs := Real.sin_sq_add_cos_sq (T / 2)
  conv_rhs => rw [h2, Real.sin_two_mul, Real.cos_two_mul]
  rw [Real.tan_eq_sin_div_cos]
  simp only [chartVec]
  have e : 1 + (Real.sin (T / 2) / Real.cos (T / 2)) ^ 2 + (0 : ℝ) ^ 2 =
      1 / Real.cos (T / 2) ^ 2 := by
    field_simp
    linear_combination hs
  rw [e]
  ext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    field_simp
  · ring
  · linear_combination hs

/-- The chart runs along the arc about its pole. -/
theorem chart_tan {T : ℝ} (hT : Real.cos (T / 2) ≠ 0) :
    chart (Real.tan (T / 2), 0) = SpherePoints.arc 1 (-T) := by
  refine Subtype.ext ((chartVec_tan hT).trans ?_)
  show _ = SpherePoints.curve 1 (-T)
  simp [SpherePoints.curve, SpherePoints.poleSign]

end FurtherTheory.BallPoints
