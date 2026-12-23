/-
Simple arcs between two sides of a triangle are isotopic.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.FaceWebs
import Canon.Lemmas.Skein.SLnTriangle.ArcStraighten
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Simple arcs between two sides

An upward framed arc with injective projection from one side of a triangle to another is isotopic to
the straight segment between the midpoints.  First the height becomes the time.  Then the arc is
embedded whatever its projection does, and it is framed by any horizontal field without zeros, from
which the velocity differs vertically.  So the field is moved from the velocity to the secants
through the ends, and then linearly to the direction of the segment, while the projection moves
linearly to the segment.

## Main results

* `FurtherTheory.TriangleFrame.isotopic_of_arcs`: two such arcs with the same states are isotopic.
* `FurtherTheory.TriangleFrame.exists_arc`: there are such arcs, with all states.
-/

open scoped Manifold ContDiff Topology
open Set Module Surface Skein Skein.SLnTriangle

noncomputable section

namespace FurtherTheory.TriangleFrame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  [IsManifold I ∞ D] {o : Manifold.Orientation I D} {F E : Type*} {τ : IdealTriangulation D F E}
  {f : F} {g : EuclideanSpace ℝ (Fin 2) → D} {h : D → EuclideanSpace ℝ (Fin 2)} {n : ℕ}

/-! ### Slopes towards a side -/

/-- The component of the vector `v` away from the side `k`. -/
def sideSlope (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planeToTriangle v (k + 2) - planeToTriangle 0 (k + 2)

/-- The component away from a side is linear. -/
theorem sideSlope_combination (k : Fin 3) (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) :
    sideSlope k (a • v + b • w) = a * sideSlope k v + b * sideSlope k w := by
  fin_cases k <;> simp [sideSlope, planeToTriangle]
  ring

/-- The component of the vector between two points. -/
theorem sideSlope_sub (k : Fin 3) (p q : EuclideanSpace ℝ (Fin 2)) :
    sideSlope k (q - p) = planeToTriangle q (k + 2) - planeToTriangle p (k + 2) := by
  fin_cases k <;> simp [sideSlope, planeToTriangle]
  ring

/-- The component away from a side is continuous. -/
theorem continuous_sideSlope (k : Fin 3) : Continuous (sideSlope k) := by
  unfold sideSlope
  fin_cases k <;> simp [planeToTriangle] <;> fun_prop

section Secant

variable {P : ℝ → EuclideanSpace ℝ (Fin 2)} {k l : Fin 3}

/-- The secant of a plane curve, times the time between its ends, is the vector between them. -/
theorem sub_smul_secantVec (hP : ContDiffOn ℝ ∞ P (Icc 0 1)) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) : (t - s) • secantVec P s t = P t - P s := by
  ext i
  fin_cases i
  · simpa [secantVec] using sub_mul_meanSlope (contDiffOn_coord hP 0) hs ht hst
  · simpa [secantVec] using sub_mul_meanSlope (contDiffOn_coord hP 1) hs ht hst

/-- The secants from a point of the side `k` do not go towards this side. -/
theorem sideSlope_secantVec_nonneg (hP : ContDiffOn ℝ ∞ P (Icc 0 1))
    (hm : MapsTo P (Icc 0 1) (planeToTriangle ⁻¹' idealTriangle))
    (h0 : planeToTriangle (P 0) (k + 2) = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ sideSlope k (secantVec P 0 t) := by
  have hc : Continuous fun r => sideSlope k (secantVec P 0 r) := (continuous_sideSlope k).comp
    ((continuous_secantVec hP).comp (continuous_const.prodMk continuous_id))
  have hsub : closure (Ioc (0 : ℝ) 1) ⊆ {r | 0 ≤ sideSlope k (secantVec P 0 r)} := by
    refine closure_minimal (fun r hr => ?_) (isClosed_le continuous_const hc)
    have h1 := congrArg (sideSlope k)
      (sub_smul_secantVec hP ⟨le_rfl, zero_le_one⟩ (Ioc_subset_Icc_self hr) hr.1.le)
    have h2 := sideSlope_combination k (r - 0) 0 (secantVec P 0 r) 0
    rw [smul_zero, add_zero, zero_mul, add_zero] at h2
    rw [h2, sideSlope_sub, h0, sub_zero, sub_zero] at h1
    have h3 := idealTriangle_nonneg (hm (Ioc_subset_Icc_self hr)) (k + 2)
    rw [← h1] at h3
    exact nonneg_of_mul_nonneg_right h3 hr.1
  exact hsub (by rwa [closure_Ioc zero_ne_one])

/-- The secants to a point of the side `l` do not go away from this side. -/
theorem sideSlope_secantVec_nonpos (hP : ContDiffOn ℝ ∞ P (Icc 0 1))
    (hm : MapsTo P (Icc 0 1) (planeToTriangle ⁻¹' idealTriangle))
    (h1 : planeToTriangle (P 1) (l + 2) = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sideSlope l (secantVec P t 1) ≤ 0 := by
  have hc : Continuous fun r => sideSlope l (secantVec P r 1) := (continuous_sideSlope l).comp
    ((continuous_secantVec hP).comp (continuous_id.prodMk continuous_const))
  have hsub : closure (Ico (0 : ℝ) 1) ⊆ {r | sideSlope l (secantVec P r 1) ≤ 0} := by
    refine closure_minimal (fun r hr => ?_) (isClosed_le hc continuous_const)
    have h2 := congrArg (sideSlope l)
      (sub_smul_secantVec hP (Ico_subset_Icc_self hr) ⟨zero_le_one, le_rfl⟩ hr.2.le)
    have h3 := sideSlope_combination l (1 - r) 0 (secantVec P r 1) 0
    rw [smul_zero, add_zero, zero_mul, add_zero] at h3
    rw [h3, sideSlope_sub, h1, zero_sub] at h2
    have h4 := idealTriangle_nonneg (hm (Ico_subset_Icc_self hr)) (l + 2)
    have h5 : (1 - r) * sideSlope l (secantVec P r 1) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right h5 (by linarith [hr.2])
  exact hsub (by rwa [closure_Ico zero_ne_one])

/-- **The secants through the ends, moved linearly to a vector from the side `k` to the side `l`, do
not vanish.** -/
theorem secantVec_add_ne_zero (hP : ContDiffOn ℝ ∞ P (Icc 0 1))
    (hm : MapsTo P (Icc 0 1) (planeToTriangle ⁻¹' idealTriangle))
    (h0 : planeToTriangle (P 0) (k + 2) = 0) (h1 : planeToTriangle (P 1) (l + 2) = 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hk : 0 < sideSlope k v) (hl : sideSlope l v < 0) {u t : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - u) • secantVec P (slideLo 1 t) (slideHi 1 t) + u • v ≠ 0 := by
  intro h
  have hz : ∀ k, sideSlope k 0 = 0 := fun k => sub_self _
  have hs := fun k => (sideSlope_combination k (1 - u) u (secantVec P (slideLo 1 t) (slideHi 1 t))
    v).symm.trans ((congrArg (sideSlope k) h).trans (hz k))
  rcases le_total t (1 / 2) with hlt | hgt
  · have e0 : slideLo 1 t = 0 := by
      simp [slideLo, max_eq_left (show 2 * t - 1 ≤ 0 by linarith)]
    have e1 : slideHi 1 t = 2 * t := by
      simp [slideHi, min_eq_right (show 2 * t ≤ 1 by linarith)]
    have h2 := hs k
    rw [e0, e1] at h2
    have h3 := sideSlope_secantVec_nonneg hP hm h0 (t := 2 * t) ⟨by linarith [ht.1], by linarith⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hu.2) h3, mul_pos hu.1 hk]
  · have e0 : slideLo 1 t = 2 * t - 1 := by
      simp [slideLo, max_eq_right (show 0 ≤ 2 * t - 1 by linarith)]
    have e1 : slideHi 1 t = 1 := by
      simp [slideHi, min_eq_left (show 1 ≤ 2 * t by linarith)]
    have h2 := hs l
    rw [e0, e1] at h2
    have h3 := sideSlope_secantVec_nonpos hP hm h1 (t := 2 * t - 1)
      ⟨by linarith, by linarith [ht.2]⟩
    nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (neg_nonneg.2 h3), mul_pos hu.1 (neg_pos.2 hl)]

end Secant

/-! ### The standard arc -/

/-- The midpoint of the side `k`. -/
def sideMid (k : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  triangleToPlane (sideAt k (1 / 2))

/-- The barycentric coordinates of the midpoint of a side. -/
theorem planeToTriangle_sideMid (k : Fin 3) :
    planeToTriangle (sideMid k) = sideAt k (1 / 2) :=
  planeToTriangle_triangleToPlane (sideAt_mem k (by norm_num) (by norm_num))

/-- The midpoint of a side lies in the triangle. -/
theorem sideMid_mem (k : Fin 3) : sideMid k ∈ planeToTriangle ⁻¹' idealTriangle := by
  rw [mem_preimage, planeToTriangle_sideMid]
  exact sideAt_mem k (by norm_num) (by norm_num)

/-- The coordinates of the midpoint of a side that do not vanish. -/
theorem planeToTriangle_sideMid_of_ne {k l : Fin 3} (hkl : k ≠ l) :
    planeToTriangle (sideMid k) (l + 2) = 1 / 2 := by
  rw [planeToTriangle_sideMid]
  revert k l
  intro k l
  fin_cases k <;> fin_cases l <;> simp [sideAt] <;> norm_num

/-- The segment from the midpoint of the side `k` to that of the side `l`. -/
def chord (k l : Fin 3) (r : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - r) • sideMid k + r • sideMid l

/-- The barycentric coordinates are affine. -/
theorem planeToTriangle_combination (u : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    planeToTriangle ((1 - u) • p + u • q) i =
      (1 - u) * planeToTriangle p i + u * planeToTriangle q i := by
  fin_cases i <;> simp [planeToTriangle]
  ring

/-- The segment is smooth. -/
theorem contDiff_chord (k l : Fin 3) : ContDiff ℝ ∞ (chord k l) :=
  ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)

/-- The velocity of the segment. -/
theorem hasDerivAt_chord (k l : Fin 3) (r : ℝ) :
    HasDerivAt (chord k l) (sideMid l - sideMid k) r := by
  have h1 := ((hasDerivAt_id' r).const_sub 1).smul_const (sideMid k)
  have h2 := (hasDerivAt_id' r).smul_const (sideMid l)
  refine (h1.add h2).congr_deriv ?_
  module

/-- The projection of an arc that joins the side `k` of the triangle to the side `l`. -/
structure IsSideArc (k l : Fin 3) (P : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- The curve is smooth. -/
  smooth : ContDiffOn ℝ ∞ P (Icc 0 1)
  /-- The curve is injective. -/
  injOn : InjOn P (Icc 0 1)
  /-- The velocity does not vanish. -/
  regular : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin P (Icc 0 1) t ≠ 0
  /-- The curve lies in the triangle. -/
  mem : MapsTo P (Icc 0 1) (planeToTriangle ⁻¹' idealTriangle)
  /-- The tail lies on the side `k`. -/
  tail : planeToTriangle (P 0) (k + 2) = 0
  /-- The head lies on the side `l`. -/
  head : planeToTriangle (P 1) (l + 2) = 0
  /-- The other points lie in the interior. -/
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < planeToTriangle (P t) i

/-- The segment between the midpoints of two sides. -/
theorem isSideArc_chord {k l : Fin 3} (hkl : k ≠ l) : IsSideArc k l (chord k l) where
  smooth := (contDiff_chord k l).contDiffOn
  injOn r _ r' _ e := by
    have h := congrArg (fun p => planeToTriangle p (k + 2)) e
    simp only [chord, planeToTriangle_combination, planeToTriangle_sideMid_of_ne hkl.symm,
      planeToTriangle_sideMid k, sideAt_add_two] at h
    linarith
  regular t ht := by
    rw [(hasDerivAt_chord k l t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one t ht)]
    intro h
    have h1 := sideSlope_sub k (sideMid k) (sideMid l)
    rw [h, planeToTriangle_sideMid_of_ne hkl.symm, planeToTriangle_sideMid k, sideAt_add_two] at h1
    norm_num [sideSlope] at h1
  mem t ht := convex_planeTriangle (sideMid_mem k) (sideMid_mem l) (by linarith [ht.2]) ht.1
    (by ring)
  tail := by simp [chord, planeToTriangle_sideMid, sideAt_add_two]
  head := by simp [chord, planeToTriangle_sideMid, sideAt_add_two]
  interior t ht i := by
    rw [chord, planeToTriangle_combination]
    have h1 := idealTriangle_nonneg (sideMid_mem k) i
    have h2 := idealTriangle_nonneg (sideMid_mem l) i
    rcases eq_or_ne i (k + 2) with rfl | hi
    · rw [planeToTriangle_sideMid_of_ne hkl.symm]
      nlinarith [mul_nonneg (sub_nonneg.2 ht.2.le) h1, ht.1]
    · have hk : planeToTriangle (sideMid k) i = 1 / 2 := by
        have := planeToTriangle_sideMid_of_ne (k := k) (l := i + 1) (by
          rintro rfl
          exact hi (by rw [add_assoc]; exact (add_zero i).symm))
        rwa [add_assoc, show (1 + 2 : Fin 3) = 0 from rfl, add_zero] at this
      rw [hk]
      nlinarith [mul_nonneg ht.1.le h2, ht.2]

/-! ### The isotopy -/

namespace IsSideArc

variable {k l : Fin 3} {P : ℝ → EuclideanSpace ℝ (Fin 2)} (hP : IsSideArc k l P)
include hP

/-- The derivative of the curve. -/
theorem hasDerivWithinAt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt P (derivWithin P (Icc 0 1) t) (Icc 0 1) t :=
  ((hP.smooth t ht).differentiableWithinAt (by simp)).hasDerivWithinAt

/-- The curve at given heights, with upward vertical framing. -/
theorem isDrawing {η : ℝ → ℝ} (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) :
    IsDrawing k l (fun r => (P r, η r)) fun _ => upVec where
  smooth := hP.smooth.prodMk hη
  continuous_framing := continuousOn_const
  mem := hP.mem
  tail := hP.tail
  head := hP.head
  interior := hP.interior
  injOn r hr r' hr' e := hP.injOn hr hr' (congrArg Prod.fst e)
  independent t ht := by
    have h := ((hP.hasDerivWithinAt ht).prodMk
      ((hη t ht).differentiableWithinAt (by simp)).hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc_zero_one t ht)
    rw [h]
    exact linearIndependent_upVec (hP.regular t ht) _
  upward _ := ⟨1, one_pos, rfl⟩

/-- **The heights of an arc may be changed.** -/
theorem isotopic_height (hg : IsFaceChart o τ f g h) (hkl : k ≠ l) {η η' : ℝ → ℝ}
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (hη' : ContDiffOn ℝ ∞ η' (Icc 0 1)) (s t : Fin n) :
    ((hP.isDrawing hη).web hg hkl s t).Isotopic ((hP.isDrawing hη').web hg hkl s t) := by
  have hm : MapsTo (fun p : ℝ × ℝ => p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun p hp => hp.2
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, IsDrawing k l (fun r => (P r, (1 - u) * η r + u * η' r))
      fun _ => upVec := fun u _ => hP.isDrawing
    ((contDiffOn_const.mul hη).add (contDiffOn_const.mul hη'))
  have h := IsDrawing.isotopic_web hg hkl (X := fun u r => (P r, (1 - u) * η r + u * η' r))
    ((hP.smooth.comp contDiffOn_snd hm).prodMk
      (((contDiffOn_const.sub contDiffOn_fst).mul (hη.comp contDiffOn_snd hm)).add
        (contDiffOn_fst.mul (hη'.comp contDiffOn_snd hm)))) continuousOn_const hA s t
  rwa [(hP.isDrawing hη).web_eq (hA 0 ⟨le_rfl, zero_le_one⟩) (fun r _ => by simp) fun _ _ => rfl,
    (hP.isDrawing hη').web_eq (hA 1 ⟨zero_le_one, le_rfl⟩) (fun r _ => by simp) fun _ _ => rfl] at h

/-- At the ends the secant of every stage is the velocity. -/
theorem secant_endTime (m : ℝ) (b : Bool) :
    secantVec P (slideLo m (endTime b)) (slideHi m (endTime b)) =
      derivWithin P (Icc 0 1) (endTime b) := by
  have e : slideLo m (endTime b) = endTime b ∧ slideHi m (endTime b) = endTime b := by
    cases b <;> norm_num [slideLo, slideHi, endTime]
  rw [e.1, e.2, secantVec_self hP.smooth (endTime_mem b)]

/-- **An arc at the height of its time is isotopic to the segment between the midpoints.** -/
theorem isotopic_chord (hg : IsFaceChart o τ f g h) (hkl : k ≠ l) (s t : Fin n) :
    ((hP.isDrawing contDiffOn_id).web hg hkl s t).Isotopic
      (((isSideArc_chord hkl).isDrawing contDiffOn_id).web hg hkl s t) := by
  have hC := isSideArc_chord hkl
  let a : ℝ → ℝ := fun u => Real.smoothTransition (2 * u - 1)
  let m : ℝ → ℝ := fun u => min 1 (2 * u)
  let d := sideMid l - sideMid k
  let S : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun u r =>
    secantVec P (slideLo (m u) r) (slideHi (m u) r)
  let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun u r =>
    ((1 - a u) • P r + a u • chord k l r, r)
  let Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun u r =>
    ((1 - a u) • (derivWithin P (Icc 0 1) r - S u r), 1)
  have ha : ∀ u, a u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hac : ContDiff ℝ ∞ a :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hm : MapsTo (fun p : ℝ × ℝ => p.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc 0 1) :=
    fun p hp => hp.2
  have hX : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    (((contDiff_const.sub (hac.comp contDiff_fst)).contDiffOn.smul
      (hP.smooth.comp contDiffOn_snd hm)).add ((hac.comp contDiff_fst).smul
        ((contDiff_chord k l).comp contDiff_snd)).contDiffOn).prodMk contDiffOn_snd
  have hS : Continuous fun p : ℝ × ℝ => S p.1 p.2 := by
    refine (continuous_secantVec hP.smooth).comp (g := fun p : ℝ × ℝ => secantVec P p.1 p.2)
      (f := fun p : ℝ × ℝ => (slideLo (m p.1) p.2, slideHi (m p.1) p.2)) ?_
    unfold slideLo slideHi
    simp only [m]
    fun_prop
  have hΦ : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuous_const.sub (hac.continuous.comp continuous_fst)).continuousOn.smul
      (((hP.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)).comp
        continuousOn_snd hm).sub hS.continuousOn)).prodMk continuousOn_const
  have hA : ∀ u ∈ Icc (0 : ℝ) 1, IsDrawing k l (X u) (Φ u) := fun u hu => by
    have hc : ∀ r i, planeToTriangle (X u r).1 i =
        (1 - a u) * planeToTriangle (P r) i + a u * planeToTriangle (chord k l r) i := fun r i =>
      planeToTriangle_combination _ _ _ i
    refine ⟨hX.comp (f := fun r => (u, r)) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun r hr => ⟨hu, hr⟩, hΦ.comp (f := fun r => (u, r))
        (continuous_const.prodMk continuous_id).continuousOn fun r hr => ⟨hu, hr⟩,
      fun r hr => convex_planeTriangle (hP.mem hr) (hC.mem hr) (sub_nonneg.2 (ha u).2) (ha u).1
        (sub_add_cancel _ _), by rw [hc, hP.tail, hC.tail]; simp, by rw [hc, hP.head, hC.head]; simp,
      fun r hr i => ?_, fun r _ r' _ e => congrArg Prod.snd e, fun r hr => ?_,
      fun b => ⟨1, one_pos, ?_⟩⟩
    · rw [hc]
      rcases eq_or_lt_of_le (ha u).1 with h0 | h0
      · rw [← h0]
        simpa using hP.interior r hr i
      · nlinarith [mul_nonneg (sub_nonneg.2 (ha u).2) (hP.interior r hr i).le,
          mul_pos h0 (hC.interior r hr i)]
    · have hd : HasDerivWithinAt (X u) ((1 - a u) • derivWithin P (Icc 0 1) r + a u • d, 1)
          (Icc 0 1) r :=
        (((hP.hasDerivWithinAt hr).const_smul (1 - a u)).add
          ((hasDerivAt_chord k l r).hasDerivWithinAt.const_smul (a u))).prodMk
            (hasDerivWithinAt_id r _)
      rw [hd.derivWithin (uniqueDiffOn_Icc_zero_one r hr)]
      have hF : (1 - a u) • S u r + a u • d ≠ 0 := by
        rcases eq_or_lt_of_le (ha u).1 with h0 | h0
        · rw [← h0, sub_zero, one_smul, zero_smul, add_zero]
          obtain ⟨h1, h2, h3⟩ := slide_mem (u := m u) (t := r)
            ⟨le_min zero_le_one (by linarith [hu.1]), min_le_left _ _⟩ hr
          exact secantVec_ne_zero hP.smooth hP.injOn hP.regular h1 h2 h3
        · have hu' : 1 < 2 * u := by
            by_contra hle
            exact h0.ne' (Real.smoothTransition.zero_of_nonpos (by linarith))
          have hmu : m u = 1 := min_eq_left hu'.le
          simp only [S, hmu]
          refine secantVec_add_ne_zero hP.smooth hP.mem hP.tail hP.head ?_ ?_ ⟨h0, (ha u).2⟩ hr
          · rw [sideSlope_sub, planeToTriangle_sideMid_of_ne hkl.symm, planeToTriangle_sideMid k,
              sideAt_add_two]
            norm_num
          · rw [sideSlope_sub, planeToTriangle_sideMid_of_ne hkl, planeToTriangle_sideMid l,
              sideAt_add_two]
            norm_num
      have hli := linearIndependent_sub_framing
        (v := (1 - a u) • derivWithin P (Icc 0 1) r + a u • d) (one_ne_zero' ℝ) (one_ne_zero' ℝ) hF
      rwa [one_smul, show (1 - a u) • derivWithin P (Icc 0 1) r + a u • d -
        ((1 - a u) • S u r + a u • d) = (1 - a u) • (derivWithin P (Icc 0 1) r - S u r) by
          module] at hli
    · simp only [Φ, S, hP.secant_endTime, sub_self, smul_zero]
  have i := IsDrawing.isotopic_web hg hkl hX hΦ hA s t
  have a0 : a 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have a1 : a 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  rwa [(hP.isDrawing contDiffOn_id).web_eq (hA 0 ⟨le_rfl, zero_le_one⟩) (fun r _ => by simp [X, a0])
      fun r hr => by simp [Φ, a0, S, m, slideLo, slideHi, secantVec_self hP.smooth hr, upVec],
    (hC.isDrawing contDiffOn_id).web_eq (hA 1 ⟨zero_le_one, le_rfl⟩) (fun r _ => by simp [X, a1])
      fun r _ => by simp [Φ, a1, upVec]] at i

end IsSideArc

/-- **A simple arc between two sides in plane coordinates.** -/
theorem exists_isSideArc (hg : IsFaceChart o τ f g h) {k l : Fin 3} (hkl : k ≠ l)
    {W : FramedWeb I D n} {s t : Fin n}
    (hW : ∃ γ : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (D × ℝ),
      IsWebParam n (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
        W.frames = webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
        W.vertices = webVertices (fun _ : Fin 1 => γ) ∧
        W.states = webStates (fun _ : Fin 1 => γ) (fun _ b => bif b then t else s) ∧
        (γ 0).proj.1 ∈ τ.edgeSet (τ.side f k) ∧ (γ 1).proj.1 ∈ τ.edgeSet (τ.side f l) ∧
        InjOn (fun r => (γ r).proj.1) (Icc 0 1) ∧
        ∀ r ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ (γ r).2 = ((0, c) : V × ℝ)) :
    ∃ (P : ℝ → EuclideanSpace ℝ (Fin 2)) (η : ℝ → ℝ) (hP : IsSideArc k l P)
      (hη : ContDiffOn ℝ ∞ η (Icc 0 1)), W = (hP.isDrawing hη).web hg hkl s t := by
  obtain ⟨γ, hp, hf, hv, hs, h0, h1, hinj, hup⟩ := hW
  obtain ⟨⟨hsm, -, hli⟩, hint⟩ := hp.2.1 0
  choose! c hc0 hc using hup
  have hz : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun r => (γ r).proj.1) (Icc 0 1) :=
    contMDiff_fst.comp_contMDiffOn hsm
  have hface : ∀ r ∈ Icc (0 : ℝ) 1, (γ r).proj.1 ∈ τ.faceSet f := fun r hr =>
    hg.path_mem_faceSet hz.continuousOn (hg.mem_faceSet_of_mem_edgeSet h0) hr
  let P : ℝ → EuclideanSpace ℝ (Fin 2) := fun r => h (γ r).proj.1
  let η : ℝ → ℝ := fun r => (γ r).proj.2
  have hgP : ∀ r ∈ Icc (0 : ℝ) 1, g (P r) = (γ r).proj.1 := fun r hr => hg.apply_symm _ (hface r hr)
  have hm : MapsTo P (Icc 0 1) (planeToTriangle ⁻¹' idealTriangle) := fun r hr =>
    hg.symm_mem _ (hface r hr)
  have hPs : ContDiffOn ℝ ∞ P (Icc 0 1) := contMDiffOn_iff_contDiffOn.1 fun r hr =>
    (hg.contMDiffAt_symm _ (hface r hr)).comp_contMDiffWithinAt r (hz r hr)
  have hη : ContDiffOn ℝ ∞ η (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hsm)
  have hproj : ∀ r ∈ Icc (0 : ℝ) 1, (γ r).proj = (frameAt I g (P r, η r) upVec).proj :=
    fun r hr => Prod.ext (hgP r hr).symm rfl
  have hP : IsSideArc k l P := by
    refine ⟨hPs, fun r hr r' hr' e => hinj hr hr' ?_, fun r hr hd => ?_, hm, ?_, ?_,
      fun r hr i => ?_⟩
    · show (γ r).proj.1 = (γ r').proj.1
      rw [← hgP r hr, ← hgP r' hr', e]
    · have hu := uniqueDiffOn_Icc_zero_one r hr
      have e1 := (hPs.differentiableOn (by simp) r hr).hasDerivWithinAt.prodMk
        (hη.differentiableOn (by simp) r hr).hasDerivWithinAt
      have e2 : @Eq (V × ℝ) (curveVelocity γ (Icc 0 1) r) _ := (curveVelocity_congr hr hproj).trans
        (hg.curveVelocity_frameAt (φ := fun _ => upVec) hu hr e1.differentiableWithinAt hm)
      rw [e1.derivWithin hu, hd] at e2
      have e3 := e2.trans (hg.frameAt_vertical (hm hr) _)
      have e4 := LinearIndependent.pair_iff.1 (hli r hr) (c r) (-derivWithin η (Icc 0 1) r) (by
        refine (congrArg₂ (fun a b : V × ℝ => c r • a + -derivWithin η (Icc 0 1) r • b) e3
          (hc r hr)).trans ?_
        simp [mul_comm]
        rfl)
      exact (hc0 r hr).ne' e4.1
    · exact (hg.mem_edgeSet_iff (hm ⟨le_rfl, zero_le_one⟩)).1
        ((hgP 0 ⟨le_rfl, zero_le_one⟩).symm ▸ h0)
    · exact (hg.mem_edgeSet_iff (hm ⟨zero_le_one, le_rfl⟩)).1
        ((hgP 1 ⟨zero_le_one, le_rfl⟩).symm ▸ h1)
    · have hr' := Ioo_subset_Icc_self hr
      refine (idealTriangle_nonneg (hm hr') i).lt_of_ne' fun h0 => ?_
      have h2 := hint r hr
      rw [← I.compl_boundary, ← hgP r hr', mem_compl_iff, hg.mem_boundary_iff (hm hr')] at h2
      exact h2 ⟨i + 1, by rwa [add_assoc, show (1 + 2 : Fin 3) = 0 from rfl, add_zero]⟩
  have hend : ∀ y, (endFrame (fun _ : Fin 1 => γ) y).proj =
      (endFrame (fun _ : Fin 1 => fun r => frameAt I g (P r, η r) upVec) y).proj := fun y =>
    hproj _ (endTime_mem y.2)
  refine ⟨P, η, hP, hη, FramedWeb.ext (hf.trans (congrArg (_ ∪ ·) (iUnion_congr fun _ =>
    framedPoints_eq_of_framing (a := fun _ => 0) hc0 hproj fun r hr => ?_))) (hv.trans ?_)
    (hs.trans (funext fun k => ?_))⟩
  · refine (hc r hr).trans ((congrArg₂ (fun a b : V × ℝ => c r • a + b)
      (hg.frameAt_vertical (hm hr) 1) (zero_smul ℝ _)).trans ?_).symm
    simp
  · simp only [IsDrawing.web, webVertices, hend]
  · simp only [IsDrawing.web, webStates, hend]

/-- The web of a drawing with injective projection is a simple arc. -/
theorem IsSideArc.exists_param (hg : IsFaceChart o τ f g h) {k l : Fin 3} (hkl : k ≠ l)
    {P : ℝ → EuclideanSpace ℝ (Fin 2)} (hP : IsSideArc k l P) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ ∞ η (Icc 0 1)) (s t : Fin n) :
    ∃ γ : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (D × ℝ),
      IsWebParam n (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
        ((hP.isDrawing hη).web hg hkl s t).frames =
          webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
        ((hP.isDrawing hη).web hg hkl s t).vertices = webVertices (fun _ : Fin 1 => γ) ∧
        ((hP.isDrawing hη).web hg hkl s t).states =
          webStates (fun _ : Fin 1 => γ) (fun _ b => bif b then t else s) ∧
        (γ 0).proj.1 ∈ τ.edgeSet (τ.side f k) ∧ (γ 1).proj.1 ∈ τ.edgeSet (τ.side f l) ∧
        InjOn (fun r => (γ r).proj.1) (Icc 0 1) ∧
        ∀ r ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ (γ r).2 = ((0, c) : V × ℝ) :=
  ⟨_, (hP.isDrawing hη).isWebParam hg hkl n, rfl, rfl, rfl,
    (hg.mem_edgeSet_iff (hP.mem ⟨le_rfl, zero_le_one⟩)).2 hP.tail,
    (hg.mem_edgeSet_iff (hP.mem ⟨zero_le_one, le_rfl⟩)).2 hP.head,
    fun _ hr _ hr' e => hP.injOn hr hr' (hg.injOn (hP.mem hr) (hP.mem hr') e),
    fun _ hr => ⟨1, one_pos, hg.frameAt_vertical (hP.mem hr) 1⟩⟩

/-- **There are simple arcs** between any two sides of a face, with all states. -/
theorem exists_arc (hτ : τ.IsSmooth I o)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) {k l : Fin 3}
    (hkl : k ≠ l) (s t : Fin n) : ∃ (W : FramedWeb I D n)
      (γ : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (D × ℝ)),
      IsWebParam n (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
        W.frames = webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
        W.vertices = webVertices (fun _ : Fin 1 => γ) ∧
        W.states = webStates (fun _ : Fin 1 => γ) (fun _ b => bif b then t else s) ∧
        (γ 0).proj.1 ∈ τ.edgeSet (τ.side f k) ∧ (γ 1).proj.1 ∈ τ.edgeSet (τ.side f l) ∧
        InjOn (fun r => (γ r).proj.1) (Icc 0 1) ∧
        ∀ r ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ (γ r).2 = ((0, c) : V × ℝ) := by
  obtain ⟨g, h, hg⟩ := exists_isFaceChart hτ hinj f
  exact ⟨_, (isSideArc_chord hkl).exists_param hg hkl contDiffOn_id s t⟩

/-- **Simple arcs between two sides are isotopic**: two upward framed arcs with injective projection
from the side `k` of a face to another side `l`, with the same states at the tail and at the head,
are isotopic. -/
theorem isotopic_of_arcs (hτ : τ.IsSmooth I o)
    (hinj : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2) {k l : Fin 3} (hkl : k ≠ l)
    {s t : Fin n} {W : Fin 2 → FramedWeb I D n}
    (hW : ∀ i, ∃ γ : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (D × ℝ),
      IsWebParam n (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
        (W i).frames = webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
        (W i).vertices = webVertices (fun _ : Fin 1 => γ) ∧
        (W i).states = webStates (fun _ : Fin 1 => γ) (fun _ b => bif b then t else s) ∧
        (γ 0).proj.1 ∈ τ.edgeSet (τ.side f k) ∧ (γ 1).proj.1 ∈ τ.edgeSet (τ.side f l) ∧
        InjOn (fun r => (γ r).proj.1) (Icc 0 1) ∧
        ∀ r ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧ (γ r).2 = ((0, c) : V × ℝ)) :
    (W 0).Isotopic (W 1) := by
  obtain ⟨g, h, hg⟩ := exists_isFaceChart hτ hinj f
  have key : ∀ i, (W i).Isotopic (((isSideArc_chord hkl).isDrawing contDiffOn_id).web hg hkl s t) :=
    fun i => by
      obtain ⟨P, η, hP, hη, e⟩ := exists_isSideArc hg hkl (hW i)
      rw [e]
      exact .trans _ _ _ (hP.isotopic_height hg hkl hη contDiffOn_id s t)
        (hP.isotopic_chord hg hkl s t)
  exact .trans _ _ _ (key 0) (.symm _ _ (key 1))

end FurtherTheory.TriangleFrame
