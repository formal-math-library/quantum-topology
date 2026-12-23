import Canon.Lemmas.Tangle.Tube.Lasso
import Canon.Published.StringLink.EndMeridian

/-!
# Lassos and meridians at the end points of a string link

The top face and the bottom face of the box of a string link, punctured at the end points of the
strings, lie in the complement. The library has two loops around an end point in such a face. The
loop `TangleB.IsStringLink.lasso` starts at a chosen point in front of the end point and runs around
a circle of a chosen small radius. The loop `Published.StringLink.endMeridian` starts at the
midpoint of the front edge of the face. Up to homotopy they differ by the straight path between
their base points.

## Main results

* `Published.Links.EndMeridian.endMeridian_homotopic`: the second loop is the first one, moved along
  this path.
-/

open Set unitInterval TangleB

noncomputable section

namespace Published.Links.EndMeridian

open StringLink

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} {z d r : ℝ}

/-- The circles around an end point up to the radius of the meridian lie in the complement. -/
theorem circle_mem_complement (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) (j : Fin n)
    (hr : 0 < r) (hrg : r ≤ gap p j) (t : ℝ) :
    (p j - r * Real.sin t, -(r * Real.cos t), z) ∈ L.complement := by
  rcases hrg.eq_or_lt with rfl | h
  · exact circle_mem_complement_face hL hz j t
  · have := hL.facePoint_mem_complement j hr h hz (t / (2 * Real.pi))
    rwa [facePoint, mul_div_cancel₀ t (by positivity)] at this

/-- The straight path in a face of the box from the midpoint of the front edge to the point at the
distance `d` in front of an end point. -/
def stem (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) (j : Fin n) (hd : 0 < d)
    (hd1 : d ≤ 1) :
    Path (faceBasePoint L hz) ⟨(p j, -d, z), hL.frontPoint_mem_complement j hd hd1 hz⟩ :=
  segPath (L.width / 2, -1, z) (p j, -d, z) (segPoint_mem_complement_face hL hz
    (by rw [hL.1]; norm_num) (Ioo_subset_Icc_self (hL.point_mem j)) (by simp)
      ⟨by linarith, by linarith⟩)

/-- The loop from the midpoint of the front edge to the point at the distance `d` in front of an end
point, on to the circle of radius `r`, around it and back. -/
def loop (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) (j : Fin n) (hd : 0 < d) (hd1 : d ≤ 1)
    (hr : 0 < r) (hrg : r ≤ gap p j) : Path (faceBasePoint L hz) (faceBasePoint L hz) :=
  have hr1 : r ≤ 1 := by linarith [hL.gap_lt_left j, (hL.point_mem j).2]
  (stem hL hz j hd hd1).trans (((hL.faceStem j hd hd1 hr hr1 hz).trans
    ((circleLoop (p j) r z (circle_mem_complement hL hz j hr hrg)).trans
      (hL.faceStem j hd hd1 hr hr1 hz).symm)).trans (stem hL hz j hd hd1).symm)

/-- The loop depends on the distance and on the radius only through their values. -/
theorem loop_congr (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) (j : Fin n) {d' r' : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hrg : r ≤ gap p j) (hd' : 0 < d') (hd1' : d' ≤ 1)
    (hr' : 0 < r') (hrg' : r' ≤ gap p j) (h : d = d') (h' : r = r') :
    loop hL hz j hd hd1 hr hrg = loop hL hz j hd' hd1' hr' hrg' := by
  subst h h'
  rfl

/-- The class of the loop does not depend on the distance and on the radius. -/
theorem loop_homotopic (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) (j : Fin n) {d' r' : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hrg : r ≤ gap p j) (hd' : 0 < d') (hd1' : d' ≤ 1)
    (hr' : 0 < r') (hrg' : r' ≤ gap p j) :
    (loop hL hz j hd hd1 hr hrg).Homotopic (loop hL hz j hd' hd1' hr' hrg') := by
  have hδ (u : I) : (1 - (u : ℝ)) * d + u * d' ∈ Ioc (0 : ℝ) 1 :=
    (convex_Ioc (0 : ℝ) 1) ⟨hd, hd1⟩ ⟨hd', hd1'⟩ (sub_nonneg.2 u.2.2) u.2.1 (by ring)
  have hρ (u : I) : (1 - (u : ℝ)) * r + u * r' ∈ Ioc (0 : ℝ) (gap p j) :=
    (convex_Ioc (0 : ℝ) _) ⟨hr, hrg⟩ ⟨hr', hrg'⟩ (sub_nonneg.2 u.2.2) u.2.1 (by ring)
  have hρ1 (u : I) : (1 - (u : ℝ)) * r + u * r' ≤ 1 := by
    linarith [(hρ u).2, hL.gap_lt_left j, (hL.point_mem j).2]
  have hs : Continuous ↿fun u : I => stem hL hz j (hδ u).1 (hδ u).2 := by
    refine Continuous.subtype_mk ?_ _
    unfold segPoint
    fun_prop
  have ht : Continuous ↿fun u : I => hL.faceStem j (hδ u).1 (hδ u).2 (hρ u).1 (hρ1 u) hz := by
    refine Continuous.subtype_mk ?_ _
    unfold segPoint
    fun_prop
  have hc : Continuous ↿fun u : I =>
      circleLoop (p j) _ z (circle_mem_complement hL hz j (hρ u).1 (hρ u).2) := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h := Path.Homotopic.of_continuous_family
    (fun u : I => loop hL hz j (hδ u).1 (hδ u).2 (hρ u).1 (hρ u).2)
    (Path.trans_continuous_family _ hs _ (Path.trans_continuous_family _
      (Path.trans_continuous_family _ ht _ (Path.trans_continuous_family _ hc _
        (Path.symm_continuous_family _ ht))) _ (Path.symm_continuous_family _ hs))) 0 1
  rwa [loop_congr hL hz j (hδ 0).1 (hδ 0).2 (hρ 0).1 (hρ 0).2 hd hd1 hr hrg (by simp) (by simp),
    loop_congr hL hz j (hδ 1).1 (hδ 1).2 (hρ 1).1 (hρ 1).2 hd' hd1' hr' hrg' (by simp)
      (by simp)] at h

/-- **Meridians at the end points.** The meridian `Published.StringLink.endMeridian` of a string of
a string link in the top or bottom face is homotopic to the loop `TangleB.IsStringLink.lasso` around
the same end point, moved along the straight path between their base points. This holds for every
distance of the base point of the second loop and for every radius of its circle. -/
theorem endMeridian_homotopic (hL : L.IsStringLink p) (hz : z = 0 ∨ z = L.height) (j : Fin n)
    (hd : 0 < d) (hd1 : d ≤ 1) (hr : 0 < r) (hrg : r < gap p j) :
    (endMeridian hL hz j).Homotopic ((stem hL hz j hd hd1).trans
      ((hL.lasso j hd hd1 hr hrg hz).trans (stem hL hz j hd hd1).symm)) := by
  have hg := gap_pos hL.point_injective hL.point_mem j
  have hg1 : gap p j ≤ 1 := by linarith [hL.gap_lt_left j, (hL.point_mem j).2]
  refine Path.Homotopic.trans ?_ (loop_homotopic hL hz j hg hg1 hg le_rfl hd hd1 hr hrg.le)
  have h₁ : hL.faceStem j hg hg1 hg hg1 hz = Path.refl _ := by
    refine Path.ext (funext fun t => Subtype.ext ?_)
    change segPoint (p j, -gap p j, z) (p j, -gap p j, z) t = (p j, -gap p j, z)
    simp only [segPoint, ← add_mul, sub_add_cancel, one_mul]
  have h₂ : (stem hL hz j hg hg1).symm = segPath (p j, -gap p j, z) (L.width / 2, -1, z)
      (segPoint_mem_complement_face hL hz (Ioo_subset_Icc_self (hL.point_mem j))
        (by rw [hL.1]; norm_num) (neg_gap_mem hL j) (by simp)) := by
    refine Path.ext (funext fun t => Subtype.ext ?_)
    change segPoint (L.width / 2, -1, z) (p j, -gap p j, z) (1 - t) =
      segPoint (p j, -gap p j, z) (L.width / 2, -1, z) t
    simp only [segPoint, sub_sub_cancel, add_comm]
  rw [loop, h₁, h₂, Path.refl_symm]
  exact (Path.Homotopic.refl _).hcomp (((Path.Homotopic.trans_refl _).symm.trans
    (Path.Homotopic.refl_trans _).symm).hcomp (Path.Homotopic.refl _))

end Published.Links.EndMeridian
