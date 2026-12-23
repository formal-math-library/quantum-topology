import Canon.Lemmas.ChernSimons.CircleLevel.WindingCocycle
import Canon.Lemmas.MilnorJoin.Principal

/-!
# Triangles with the same edges and different winding numbers

The Hopf map of the disc gives a triangle in the classifying space of the circle whose edges are
those of a degenerate one. The winding numbers of the two triangles differ by one, so that the
winding numbers are not a coboundary.

## Main results

* `FurtherNotions.CircleSymmetry.exists_windingNumber_ne`
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology CircleLevel MilnorJoin Manifold
open scoped Real

noncomputable section

namespace FurtherNotions.CircleSymmetry

/-- The points of the triangle: the weights of the first two coordinates are `z₂` and `1 - z₂`, and
the second coordinate is turned by the angle `a z₁ / (1 - z₂)`. -/
def woundPoint (a : ℝ) (z : stdSimplex ℝ (Fin 3)) : Point Circle :=
  Point.mk (Pi.single 0 (z 2) + Pi.single 1 (1 - z 2))
    (Pi.mulSingle 1 (Circle.exp (a * (z 1 / (1 - z 2)))))
    (fun i => by
      have h0 : (0 : ℕ → ℝ) ≤ Pi.single 0 (z 2) := Pi.single_nonneg.2 (z.2.1 2)
      have h1 : (0 : ℕ → ℝ) ≤ Pi.single 1 (1 - z 2) :=
        Pi.single_nonneg.2 (sub_nonneg.2 (stdSimplex.le_one z 2))
      exact add_nonneg (h0 i) (h1 i))
    ((((Set.finite_singleton 0).subset Pi.support_single_subset).union
      ((Set.finite_singleton 1).subset Pi.support_single_subset)).subset
        (Function.support_add _ _))
    (by
      refine (finsum_add_distrib ((Set.finite_singleton 0).subset Pi.support_single_subset)
        ((Set.finite_singleton 1).subset Pi.support_single_subset)).trans ?_
      rw [finsum_eq_single _ 0 fun i hi => Pi.single_eq_of_ne hi _,
        finsum_eq_single _ 1 fun i hi => Pi.single_eq_of_ne hi _]
      simp)
    fun i hi => by
      rcases eq_or_ne i 1 with rfl | h
      · have h1 : 1 - z 2 = 0 := by simpa using hi
        simp [h1]
      · exact Pi.mulSingle_eq_of_ne h _

theorem continuous_woundPoint (a : ℝ) : Continuous (woundPoint a) := by
  have hc (i : Fin 3) : Continuous fun z : stdSimplex ℝ (Fin 3) => z i :=
    (continuous_apply i).comp continuous_subtype_val
  refine continuous_iff.2 fun i => ⟨?_, ?_⟩
  · exact ((continuous_apply i).comp (continuous_single 0)).comp (hc 2) |>.add
      (((continuous_apply i).comp (continuous_single 1)).comp (continuous_const.sub (hc 2)))
  · rcases eq_or_ne i 1 with rfl | h
    · refine ContinuousOn.congr (f := fun z : stdSimplex ℝ (Fin 3) =>
        Circle.exp (a * (z 1 / (1 - z 2)))) (Circle.exp.continuous.comp_continuousOn
          (continuousOn_const.mul ((hc 1).continuousOn.div
            (continuous_const.sub (hc 2)).continuousOn fun z hz => ?_)))
              fun z _ => Pi.mulSingle_eq_same (M := fun _ : ℕ => Circle) 1 _
      simpa [woundPoint] using hz
    · exact continuousOn_const.congr fun z _ => Pi.mulSingle_eq_of_ne h _

/-- Where the first weight is zero, turning by an angle moves the points by the group. -/
theorem woundPoint_eq_smul {a : ℝ} {z : stdSimplex ℝ (Fin 3)} {c : Circle} (h : z 2 = 0 ∨ c = 1)
    (hc : Circle.exp (a * (z 1 / (1 - z 2))) = c) : woundPoint a z = c • woundPoint 0 z := by
  refine Point.ext rfl (funext fun i => ?_)
  rw [smul_coord]
  split_ifs with hw
  · exact Point.coord_eq_one _ i hw
  · rcases eq_or_ne i 1 with rfl | hi
    · simp [woundPoint, hc]
    · rcases eq_or_ne i 0 with rfl | h0
      · have h2 : z 2 ≠ 0 := by simpa [woundPoint] using hw
        simp [woundPoint, h.resolve_left h2]
      · exact absurd (by simp [woundPoint, hi, h0]) hw

/-- The angle by which the second triangle is turned against the first along its edges. -/
def edgeAngle (i : Fin 3) (t : ℝ) : ℝ := (if i = 2 then 2 * π else 0) * t

/-- The coordinates of a point of a face. -/
theorem map_succAbove_apply (i j : Fin 3) (y : stdSimplex ℝ (Fin 2)) :
    stdSimplex.map i.succAbove y j =
      (if i.succAbove 0 = j then y 0 else 0) + if i.succAbove 1 = j then y 1 else 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]

/-- On the edges the points of the two triangles differ by the group. -/
theorem woundPoint_face (i : Fin 3) (y : stdSimplex ℝ (Fin 2)) :
    woundPoint (2 * π) (stdSimplex.map i.succAbove y) =
      Circle.exp (edgeAngle i (y 1)) • woundPoint 0 (stdSimplex.map i.succAbove y) := by
  have hy : y 0 + y 1 = 1 := (Fin.sum_univ_two _).symm.trans (stdSimplex.sum_eq_one y)
  fin_cases i
  · refine woundPoint_eq_smul (.inr (by simp [edgeAngle])) ?_
    have h : 1 - y 1 = y 0 := by linarith
    simp only [map_succAbove_apply]
    rcases eq_or_ne (y 0) 0 with h0 | h0 <;> simp [edgeAngle, h, h0]
  · exact woundPoint_eq_smul (.inr (by simp [edgeAngle]))
      (by simp only [map_succAbove_apply]; simp [edgeAngle])
  · exact woundPoint_eq_smul (.inl (by simp only [map_succAbove_apply]; simp))
      (by
        simp only [map_succAbove_apply]
        simp [edgeAngle, show (2 : Fin 3).succAbove 1 = 1 from rfl])

/-- The triangle in the universal space. -/
def woundSimplex (a : ℝ) : (TopCat.toSSet.obj (TopCat.of (Point Circle))) _⦋2⦌ :=
  ((TopCat.of (Point Circle)).toSSetObjEquiv (op ⦋2⦌)).symm ⟨woundPoint a, continuous_woundPoint a⟩

/-- The triangle in the classifying space. -/
def baseSimplex (a : ℝ) : (TopCat.toSSet.obj (TopCat.of (Base Circle))) _⦋2⦌ :=
  ((TopCat.of (Base Circle)).toSSetObjEquiv (op ⦋2⦌)).symm
    ⟨fun z => proj Circle (woundPoint a z), continuous_proj.comp (continuous_woundPoint a)⟩

theorem isLift_woundSimplex (a : ℝ) :
    IsLift (baseSimplex a) (proj Circle) (coordMap (woundSimplex a)) :=
  ⟨continuous_coordMap _, fun _ _ => rfl⟩

/-- The two triangles have the same edges. -/
theorem restrictSimplex_baseSimplex (i : Fin 3) :
    restrictSimplex i.succAbove (baseSimplex (2 * π)) =
      restrictSimplex i.succAbove (baseSimplex 0) :=
  congrArg ((TopCat.of (Base Circle)).toSSetObjEquiv (op ⦋1⦌)).symm (ContinuousMap.ext fun y =>
    (congrArg (proj Circle) (woundPoint_face i y)).trans
      (isPrincipalBundle_proj.map_smul _ _))

/-- **The triangles have the same edges and different winding numbers.** -/
theorem exists_windingNumber_ne :
    ∃ σ σ' : (TopCat.toSSet.obj (TopCat.of (Base Circle))) _⦋2⦌,
      (∀ i, (TopCat.toSSet.obj (TopCat.of (Base Circle))).δ i σ =
        (TopCat.toSSet.obj (TopCat.of (Base Circle))).δ i σ') ∧
      windingNumber isPrincipalBundle_proj σ ≠ windingNumber isPrincipalBundle_proj σ' := by
  refine ⟨baseSimplex (2 * π), baseSimplex 0, fun i => ?_, fun h => ?_⟩
  · rw [δ_eq_restrictSimplex, δ_eq_restrictSimplex, restrictSimplex_baseSimplex]
  choose θ hθ using fun i : Fin 3 =>
    exists_isPhase isPrincipalBundle_proj (isLift_woundSimplex 0) i.succAbove
  have hθ' (i : Fin 3) : IsPhase isPrincipalBundle_proj (baseSimplex (2 * π))
      (coordMap (woundSimplex (2 * π))) i.succAbove fun x => θ i x - edgeAngle i (x 0) := by
    refine ⟨(hθ i).1.sub (continuous_const.mul (continuous_apply 0)).continuousOn, fun x hx => ?_⟩
    rw [restrictSimplex_baseSimplex, ← (hθ i).2 x hx, coordMap_of_mem _ (affMap_mem _ hx),
      coordMap_of_mem _ (affMap_mem _ hx), toStdSimplex_affMap _ hx]
    refine (congrArg (Circle.exp _ • ·) (woundPoint_face i _)).trans ((smul_smul _ _ _).trans
      (congrArg (· • _) ((Circle.exp_add _ _).symm.trans
        (congrArg Circle.exp (sub_add_cancel _ _)))))
  have h₁ := windingNumber_spec isPrincipalBundle_proj (isLift_woundSimplex 0) hθ
  have h₂ := windingNumber_spec isPrincipalBundle_proj (isLift_woundSimplex (2 * π)) hθ'
  rw [h, ← h₁] at h₂
  simp [Fin.sum_univ_three, increment, edgeAngle, vertexPoint, Fin.tail] at h₂

end FurtherNotions.CircleSymmetry
