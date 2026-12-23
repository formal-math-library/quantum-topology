/-
The value of a framed link with a trivial circle beside it.
-/
import Canon.Lemmas.Homfly.PlaneValue.SplitCircle
import Canon.Lemmas.Homfly.Writhe.Chart
import Canon.Lemmas.Homfly.Writhe.Circle

/-!
# The trivial circle in the standard cube

A framed link that shows the trivial circle in the standard cube is, as a set of framed points,
the link outside with one more component, the flat circle.

## Main results

* `Homfly.isSurfaceTangle_addCircle`, `Homfly.points_addCircle`: the link with the circle.
* `Homfly.planeInvariant_trivialCircle`: the relation of the trivial circle for the values.
-/

noncomputable section

namespace Homfly

open Set Function Skein
open scoped Manifold ContDiff

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {T T' : FramedCurves}

/-- The closed curves of `T` and the flat circle with the vertical field. -/
def addCircle (T : FramedCurves) : FramedCurves :=
  ⟨0, T.2.1 + 1, Fin.elim0, Fin.snoc T.2.2.2 (Writhe.circleCurve, fun _ => vertical)⟩

/-- The curves of the link with the circle. -/
theorem addCircle_curve (T : FramedCurves) :
    (fun j => ((addCircle T).2.2.2 j).1) =
      Fin.snoc (fun j => (T.2.2.2 j).1) Writhe.circleCurve := by
  funext j
  induction j using Fin.lastCases <;> simp [addCircle]

/-- The fields of the link with the circle. -/
theorem addCircle_field (T : FramedCurves) :
    (fun j => ((addCircle T).2.2.2 j).2) =
      Fin.snoc (fun j => (T.2.2.2 j).2) fun _ => vertical := by
  funext j
  induction j using Fin.lastCases <;> simp [addCircle]

/-- A link that shows nothing in the cube misses it. -/
theorem notMem_standardBall_of_showsPicture_empty (hT : IsSurfaceTangle F ∅ ∅ T)
    (h : ShowsPicture id ∅ T) (i : Fin T.2.1) (t : ℝ) :
    (T.2.2.2 i).1 t ∉ standardBall := fun hb => by
  have hq : ((T.2.2.2 i).1 t, deriv (T.2.2.2 i).1 t, (T.2.2.2 i).2 t) ∈
      T.points ∩ Prod.fst ⁻¹' (id '' standardBall) :=
    ⟨hT.mem_points_iff.2 ⟨i, t, 1, 1, 0, one_pos, one_pos, by simp⟩, by simpa using hb⟩
  rw [h] at hq
  simp at hq

/-- The curves with the circle form a framed link over the plane. -/
theorem isSurfaceTangle_addCircle (hT : IsSurfaceTangle F ∅ ∅ T)
    (hout : ∀ i t, (T.2.2.2 i).1 t ∉ standardBall) :
    IsSurfaceTangle univ ∅ ∅ (addCircle T) := by
  refine isSurfaceTangle_univ (addCircle T).2.2.2 ?_
  rw [addCircle_curve, addCircle_field]
  exact hT.isFramed.snoc_circle hout

/-- The points of the link with the circle. -/
theorem points_addCircle (hT : IsSurfaceTangle F ∅ ∅ T)
    (hU : IsSurfaceTangle univ ∅ ∅ (addCircle T)) :
    (addCircle T).points = T.points ∪ trivialCircle := by
  ext q
  rw [hU.mem_points_iff, mem_union, hT.mem_points_iff, addCircle]
  simp only [Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
  refine or_congr Iff.rfl ?_
  simp only [trivialCircle, framedPointsOn, mem_ofPred_eq, mem_univ, true_and,
    Writhe.deriv_circleCurve]
  constructor
  · rintro ⟨t, a, e, b, ha, he, rfl⟩
    exact ⟨2 * Real.pi * t, a * (2 * Real.pi), e, b * (2 * Real.pi), by positivity, he,
      by simp [Writhe.circleCurve, smul_smul]⟩
  · rintro ⟨t, a, e, b, ha, he, rfl⟩
    refine ⟨t / (2 * Real.pi), a / (2 * Real.pi), e, b / (2 * Real.pi), by positivity, he, ?_⟩
    simp [Writhe.circleCurve, smul_smul, mul_div_cancel₀ t Real.two_pi_pos.ne',
      div_mul_cancel₀ _ Real.two_pi_pos.ne']

/-- A link that shows the trivial circle, agreeing outside with one that shows nothing, has the
points of the latter and the circle. -/
theorem points_of_showsPicture_trivialCircle (h : ShowsPicture id ∅ T)
    (h' : ShowsPicture id trivialCircle T') (ha : AgreeOff id T T') :
    T'.points = T.points ∪ trivialCircle := by
  have e : (fun q : R3 × R3 × R3 => (id q.1, fderiv ℝ id q.1 q.2.1, fderiv ℝ id q.1 q.2.2)) =
      id := by
    funext q; simp
  rw [ShowsPicture, e, image_id, image_id] at h h'
  rw [AgreeOff, image_id] at ha
  have hball : trivialCircle ∩ Prod.fst ⁻¹' standardBall = trivialCircle :=
    inter_eq_left.2 fun q ⟨t, _, a, e, b, _, _, hq⟩ => by
      have := Writhe.circleCurve_mem (t / (2 * Real.pi))
      rw [Writhe.circleCurve, mul_div_cancel₀ t Real.two_pi_pos.ne'] at this
      simpa [hq] using this
  rw [hball] at h'
  rw [← inter_union_sdiff T'.points (Prod.fst ⁻¹' standardBall), h', ← ha]
  conv_rhs => rw [← inter_union_sdiff T.points (Prod.fst ⁻¹' standardBall), h]
  simp [union_comm]

/-- **The writhe of a link with a trivial circle beside it.** -/
theorem writhe_eq_of_showsPicture_trivialCircle (hT : IsSurfaceTangle F ∅ ∅ T)
    (hT' : IsSurfaceTangle F ∅ ∅ T') (h : ShowsPicture id ∅ T)
    (h' : ShowsPicture id trivialCircle T') (ha : AgreeOff id T T') :
    T'.writhe = T.writhe := by
  have hout := notMem_standardBall_of_showsPicture_empty hT h
  have hU := isSurfaceTangle_addCircle hT hout
  rw [hT'.writhe_eq hU ((points_of_showsPicture_trivialCircle h h' ha).trans
    (points_addCircle hT hU).symm)]
  show Writhe.writhe _ _ = _
  rw [addCircle_curve, addCircle_field]
  exact Writhe.writhe_snoc_circle hT.isFramed hout

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R} (hz : IsUnit z) {φ : R3 → R3}

/-- **The relation of a trivial circle** for the values of the links. -/
theorem linkValue_circle (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    {T T' : ClosedLink F} (h : ShowsPicture φ ∅ T)
    (h' : ShowsPicture φ trivialCircle T') (ha : AgreeOff φ T T') :
    z * linkValue v hz T'.2.link = ((↑v⁻¹ : R) - v) * linkValue v hz T.2.link := by
  obtain ⟨J, hJ, he, hd⟩ := exists_slide_chart hφ
  have g := isSurfaceTangle_mapCurves T.2 hJ
  have g' := isSurfaceTangle_mapCurves T'.2 hJ
  have s := showsPicture_mapCurves hJ he T.2 hd h
  have a := agreeOff_mapCurves hJ he T.2 T'.2 ha
  have hout := notMem_standardBall_of_showsPicture_empty g s
  have gU := isSurfaceTangle_addCircle g hout
  have hp := (points_of_showsPicture_trivialCircle s (showsPicture_mapCurves hJ he T'.2 hd h')
    a).trans (points_addCircle g gU).symm
  have e₁ : linkValue v hz T.2.link = linkValue v hz g.link :=
    linkValue_eq_of_equivalent v hz rfl (equivalent_link_mapCurves T.2 hJ)
  have e₂ : linkValue v hz T'.2.link = linkValue v hz gU.link :=
    (linkValue_eq_of_equivalent v hz rfl (equivalent_link_mapCurves T'.2 hJ)).trans
      (linkValue_eq_of_equivalent v hz (g'.card_eq gU hp) (g'.equivalent_link gU hp _))
  rw [e₁, e₂]
  refine linkValue_insert_circle v hz g.link gU.link (fun i t => ?_) (fun t => ?_) fun i t => ?_
  · refine (gU.link_apply i.castSucc t).trans ?_
    simp [addCircle]
  · refine (gU.link_apply (Fin.last _) t).trans ?_
    simp [addCircle, Writhe.circleCurve, mul_div_cancel₀ t Real.two_pi_pos.ne']
  · rw [g.link_apply]
    exact hout i _

/-- A trivial circle in a cube leaves the writhe unchanged. -/
theorem writhe_eq_of_trivialCircle (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    {T T' : ClosedLink F} (h : ShowsPicture φ ∅ T)
    (h' : ShowsPicture φ trivialCircle T') (ha : AgreeOff φ T T') :
    T'.1.writhe = T.1.writhe := by
  obtain ⟨J, hJ, he, hd⟩ := exists_slide_chart hφ
  rw [← writhe_mapCurves T.2 hJ, ← writhe_mapCurves T'.2 hJ]
  exact writhe_eq_of_showsPicture_trivialCircle (isSurfaceTangle_mapCurves T.2 hJ)
    (isSurfaceTangle_mapCurves T'.2 hJ) (showsPicture_mapCurves hJ he T.2 hd h)
    (showsPicture_mapCurves hJ he T'.2 hd h') (agreeOff_mapCurves hJ he T.2 T'.2 ha)

/-- **The relation of a trivial circle** for the values of framed links. -/
theorem planeInvariant_trivialCircle (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    {T T' : ClosedLink F} (h : ShowsPicture φ ∅ T)
    (h' : ShowsPicture φ trivialCircle T') (ha : AgreeOff φ T T') :
    z * planeInvariant x v hz T' = ((↑v⁻¹ : R) - v) * planeInvariant x v hz T := by
  rw [planeInvariant, planeInvariant, writhe_eq_of_trivialCircle hφ h h' ha]
  linear_combination ((((x * v⁻¹) ^ T.1.writhe : Rˣ) : R)) * linkValue_circle v hz hφ h h' ha

end Homfly
