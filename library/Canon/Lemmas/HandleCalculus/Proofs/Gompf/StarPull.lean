/-
The points of a triangulated space near a given point, pulled to it.
-/
import Canon.Lemmas.EulerStructure.Vect.Carrier

/-!
# Pulling the star of a point

In a triangulated space the points with barycentric coordinates close to those of a point `w` lie in
simplices that contain `w`.  They are pulled to `w` along segments, inside their open simplices.

## Main definitions

* `HandleCalculus.Gompf.coordsBall`: the points with coordinates close to those of `w`.
* `HandleCalculus.Gompf.pull`: the points of the segments to `w`.

## Main results

* `HandleCalculus.Gompf.exists_coordsBall_subset`: the balls are a basis of the neighbourhoods.
* `HandleCalculus.Gompf.carrier_pull`: a point stays in its open simplex.
-/

open Set Topology Metric AbstractSimplicialComplex
open EulerVect (coords carrier extendMap mem_carrier_iff_pos coords_injective carrier_subset_iff
  continuous_coords)

noncomputable section

namespace HandleCalculus.Gompf

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {w x : X} {r : ℝ}

variable (T) in
/-- The points with barycentric coordinates close to those of `w`. -/
def coordsBall (w : X) (r : ℝ) : Set X :=
  coords T ⁻¹' ball (coords T w) r

/-- The balls are open. -/
theorem isOpen_coordsBall : IsOpen (coordsBall T w r) :=
  isOpen_ball.preimage continuous_coords

/-- The point is in the ball. -/
theorem mem_coordsBall_self (hr : 0 < r) : w ∈ coordsBall T w r :=
  mem_ball_self hr

/-- **The balls are a basis of the neighbourhoods.** -/
theorem exists_coordsBall_subset {U : Set X} (hU : U ∈ 𝓝 w) : ∃ r > 0, coordsBall T w r ⊆ U := by
  have h : IsEmbedding (coords T) :=
    IsEmbedding.subtypeVal.comp T.toHomeomorph.symm.isEmbedding
  rw [h.nhds_eq_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hV
  exact ⟨r, hr, fun x hx => hVU (hrV hx)⟩

/-- The points near `w` lie in simplices that contain `w`. -/
theorem exists_subset_carrier (w : X) :
    ∃ r > 0, ∀ x ∈ coordsBall T w r, carrier T w ⊆ carrier T x :=
  exists_coordsBall_subset ((EulerVect.isOpen_setOf_subset_carrier _).mem_nhds
    (Finset.Subset.refl (carrier T w)))

/-- The segment lies in the simplex of `x`. -/
theorem combo_mem_closedFace (h : carrier T w ⊆ carrier T x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • coords T x + t • coords T w ∈ closedFace (carrier T x) :=
  convex_closedFace _ (carrier_subset_iff.1 subset_rfl) (carrier_subset_iff.1 h)
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel _ _)

variable [Nonempty X]

variable (T) in
/-- The point that divides the segment from `x` to `w`. -/
def pull (w : X) (t : ℝ) (x : X) : X :=
  extendMap T ((1 - t) • coords T x + t • coords T w)

/-- The coordinates of a point of the segment. -/
theorem coords_pull (h : carrier T w ⊆ carrier T x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    coords T (pull T w t x) = (1 - t) • coords T x + t • coords T w :=
  EulerVect.coords_extendMap (EulerVect.carrier_mem_faces x) (combo_mem_closedFace h ht)

/-- A point stays in its open simplex, until it arrives. -/
theorem carrier_pull (h : carrier T w ⊆ carrier T x) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    carrier T (pull T w t x) = carrier T x := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  refine Finset.Subset.antisymm (carrier_subset_iff.2 ?_) fun i hi => ?_
  · rw [coords_pull h ht']
    exact combo_mem_closedFace h ht'
  · rw [mem_carrier_iff_pos] at hi ⊢
    rw [coords_pull h ht']
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht.2) hi)
      (mul_nonneg ht.1 ((EulerVect.coords_mem_stdSimplex w).1 i))

/-- A point comes closer to `w`. -/
theorem pull_mem_coordsBall (h : carrier T w ⊆ carrier T x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {a : ℝ} (ha : (1 - t) * dist (coords T x) (coords T w) < a) :
    pull T w t x ∈ coordsBall T w a := by
  show dist _ _ < a
  rw [coords_pull h ht, dist_eq_norm, show (1 - t) • coords T x + t • coords T w - coords T w =
    (1 - t) • (coords T x - coords T w) by module, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.2 ht.2), ← dist_eq_norm]
  exact ha

/-- The pull depends continuously on the point and the parameter. -/
theorem continuousOn_pull : ContinuousOn (fun p : ℝ × X => pull T w p.1 p.2)
    (Icc 0 1 ×ˢ {x | carrier T w ⊆ carrier T x}) := by
  refine EulerVect.continuousOn_extendMap.comp (Continuous.continuousOn ?_) fun p hp =>
    closedFace_subset_realization _ (EulerVect.carrier_mem_faces p.2)
      (combo_mem_closedFace hp.2 hp.1)
  have := continuous_coords (T := T)
  fun_prop

/-- At the beginning nothing moves. -/
theorem pull_zero : pull T w 0 x = x := by
  rw [pull, sub_zero, one_smul, zero_smul, add_zero, EulerVect.extendMap_coords]

end HandleCalculus.Gompf
