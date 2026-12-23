/-
The closed disc triangulated by three triangles around its centre.
-/
import Canon.Lemmas.FurtherNotions.TuraevViro.DiscTriangulation
import Canon.Lemmas.Triangulation.Realization

/-!
# The disc with three triangles

The standard disc is triangulated by the three triangles that join the sides of the triangle with
its corners on the circle to the centre of the disc.

## Main definitions

* `FurtherNotions.RoundTriangle.flatten`: the projection of the tetrahedron to its bottom triangle, the
  top vertex going to the centre.
* `FurtherNotions.RoundTriangle.coneTriangulation`: the triangulation.

## Main results

* `FurtherNotions.RoundTriangle.isPositiveOrdering_cone_iff`: the positive orderings.
* `FurtherNotions.RoundTriangle.isSmoothlyOrientable_coneTriangulation`: the triangulation is smooth.
-/

open Set Complex Module Function Manifold AbstractSimplicialComplex
open scoped ComplexConjugate Manifold ContDiff

noncomputable section

namespace FurtherNotions.RoundTriangle

/-! ### The projection of the tetrahedron -/

/-- The projection of the tetrahedron to the triangle of its first three vertices: the last vertex
goes to the centre. -/
def flatten (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![x 0 + x 3 / 3, x 1 + x 3 / 3, x 2 + x 3 / 3]

/-- The projection carries the tetrahedron to the triangle. -/
theorem flatten_mem {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    flatten x ∈ stdSimplex ℝ (Fin 3) := by
  have h0 := hx.1 0
  have h1 := hx.1 1
  have h2 := hx.1 2
  have h3 := hx.1 3
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [flatten] <;> linarith
  · have := hx.2
    rw [Fin.sum_univ_four] at this
    simp [flatten, Fin.sum_univ_three]
    linarith

/-- A point over a point of the triangle, at the height `s`. -/
def lift (g : Fin 3 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  ![g 0 - s / 3, g 1 - s / 3, g 2 - s / 3, s]

/-- The point at height `s` lies over the given one. -/
theorem flatten_lift (g : Fin 3 → ℝ) (s : ℝ) : flatten (lift g s) = g := by
  ext i
  fin_cases i <;> simp [flatten, lift]

/-- Every point of space is at the height of its last coordinate over its projection. -/
theorem lift_flatten (x : Fin 4 → ℝ) : lift (flatten x) (x 3) = x := by
  ext i
  fin_cases i <;> simp [flatten, lift]

/-- The point at height `s` is in the tetrahedron when its coordinates are not negative. -/
theorem lift_mem {g : Fin 3 → ℝ} (hg : g ∈ stdSimplex ℝ (Fin 3)) {s : ℝ} (h0 : 0 ≤ s)
    (hs : ∀ i, s / 3 ≤ g i) : lift g s ∈ stdSimplex ℝ (Fin 4) := by
  have h := hs 0
  have h1 := hs 1
  have h2 := hs 2
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [lift] <;> linarith
  · have := hg.2
    rw [Fin.sum_univ_three] at this
    simp [lift, Fin.sum_univ_four]
    linarith

/-! ### The triangulation -/

/-- The cone over the sides of the triangle: its simplices are the nonempty sets of vertices that do
not contain all three corners. -/
abbrev cone : AbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ ¬ ({0, 1, 2} : Finset (Fin 4)) ⊆ s}
  isRelLowerSet_faces _ hs := ⟨hs.1, fun _ ht hne => ⟨hne, fun h => hs.2 (h.trans ht)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by revert v; decide⟩

/-- The realisation of the cone consists of the points of the tetrahedron with a vanishing
coordinate at a corner. -/
theorem mem_cone {x : Fin 4 → ℝ} :
    x ∈ cone.stdRealization ↔ x ∈ stdSimplex ℝ (Fin 4) ∧ ∃ i : Fin 3, x i.castSucc = 0 := by
  simp only [mem_iUnion₂]
  constructor
  · rintro ⟨s, ⟨-, hs⟩, hx, h0⟩
    have key : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)), ∃ j : Fin 3, j.castSucc = i := by decide
    refine ⟨hx, by_contra fun h => hs fun i hi => by_contra fun his => ?_⟩
    obtain ⟨j, rfl⟩ := key i hi
    exact h ⟨j, h0 _ his⟩
  · rintro ⟨hx, i, hi⟩
    refine ⟨Finset.univ.erase i.castSucc, ⟨⟨3, ?_⟩, fun h => ?_⟩, hx, fun j hj => ?_⟩
    · fin_cases i <;> decide
    · have : i.castSucc ∈ ({0, 1, 2} : Finset (Fin 4)) := by fin_cases i <;> decide
      exact absurd (h this) (Finset.notMem_erase _ _)
    · rw [show j = i.castSucc by simpa using hj, hi]

/-- The projection is injective on the cone. -/
theorem eq_of_flatten_eq {x y : Fin 4 → ℝ} (hx : x ∈ cone.stdRealization)
    (hy : y ∈ cone.stdRealization) (h : flatten x = flatten y) : x = y := by
  obtain ⟨hx, i, hi⟩ := mem_cone.1 hx
  obtain ⟨hy, j, hj⟩ := mem_cone.1 hy
  have h3 : x 3 = y 3 := by
    have hxj := hx.1 j.castSucc
    have hyi := hy.1 i.castSucc
    have e : ∀ (z : Fin 4 → ℝ) (l : Fin 3), flatten z l = z l.castSucc + z 3 / 3 := fun z l => by
      fin_cases l <;> rfl
    have ei := (e x i).symm.trans ((congrFun h i).trans (e y i))
    have ej := (e x j).symm.trans ((congrFun h j).trans (e y j))
    rw [hi] at ei
    rw [hj] at ej
    linarith
  rw [← lift_flatten x, ← lift_flatten y, h, h3]

/-- The rounding on the realisation of the cone. -/
def roundCone (x : cone.stdRealization) : ℂ :=
  round (point (flatten x.1))

/-- The rounding is continuous on the cone. -/
theorem continuous_roundCone : Continuous roundCone := by
  refine continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_round (n := 0) (weight_point_pos
      (flatten_mem (mem_cone.1 x.2).1))).continuousAt.comp
        (f := fun x : cone.stdRealization => point (flatten x.1)) (Continuous.continuousAt ?_)
  have hc : ∀ i : Fin 4, Continuous fun x : cone.stdRealization => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine continuous_finsetSum _ fun i _ =>
    (?_ : Continuous fun x : cone.stdRealization => flatten x.1 i).smul continuous_const
  fin_cases i
  exacts [(hc 0).add ((hc 3).div_const 3), (hc 1).add ((hc 3).div_const 3),
    (hc 2).add ((hc 3).div_const 3)]

/-- The rounding is injective on the cone. -/
theorem injective_roundCone : Injective roundCone := fun x y h =>
  Subtype.ext (eq_of_flatten_eq x.2 y.2 (eq_of_round_eq (flatten_mem (mem_cone.1 x.2).1)
    (flatten_mem (mem_cone.1 y.2).1) h))

/-- The image of the cone is the unit disc. -/
theorem range_roundCone : range roundCone = Metric.closedBall 0 1 := by
  ext z
  rw [mem_closedBall_zero_iff]
  refine ⟨?_, fun hz => ?_⟩
  · rintro ⟨x, rfl⟩
    exact norm_round_le (flatten_mem (mem_cone.1 x.2).1)
  · obtain ⟨g, hg, rfl⟩ := exists_round_eq hz
    obtain ⟨i, hi⟩ := Finite.exists_min g
    have hm := lift_mem hg (s := 3 * g i) (mul_nonneg zero_le_three (hg.1 i))
      fun j => by have := hi j; linarith
    refine ⟨⟨lift g (3 * g i), mem_cone.2 ⟨hm, i, ?_⟩⟩, ?_⟩
    · fin_cases i <;> simp [lift]
    · exact congrArg (fun g => round (point g)) (flatten_lift g _)

variable {W : BordismB (BordismB.ClosedOrientedManifold.empty 1) BordismB.circle}
  {ι : W.carrier → ℂ} (h : BordismB.IsStandardDisc W ι)

/-- The standard disc as the realisation of the cone. -/
def coneHomeomorph : cone.stdRealization ≃ₜ W.carrier :=
  ((continuous_roundCone.isClosedEmbedding injective_roundCone).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_roundCone.trans h.2.1.symm))).trans
    (h.1.2.1.continuous.isClosedEmbedding h.1.1).isEmbedding.toHomeomorph.symm

/-- In the plane the homeomorphism is the rounding. -/
theorem coneHomeomorph_apply (x : cone.stdRealization) : ι (coneHomeomorph h x) = roundCone x :=
  congrArg Subtype.val
    ((h.1.2.1.continuous.isClosedEmbedding h.1.1).isEmbedding.toHomeomorph.apply_symm_apply
      ((Homeomorph.setCongr (range_roundCone.trans h.2.1.symm))
        ((continuous_roundCone.isClosedEmbedding injective_roundCone).isEmbedding.toHomeomorph x)))

/-- The standard disc triangulated by the triangles on the sides of the round triangle with the
centre as third vertex. -/
def coneTriangulation : TriangulationB W.carrier :=
  .ofHomeomorph cone (coneHomeomorph h)

/-- The vertices of the cone in the plane: the corners and the centre. -/
def coneVertex : Fin 4 → ℂ :=
  ![corner 0, corner 1, corner 2, 0]

/-- The projection in the plane: the last vertex lies at the centre. -/
theorem point_flatten (x : Fin 4 → ℝ) : point (flatten x) = ∑ i, x i • coneVertex i := by
  apply Complex.ext
  · rw [point_re]
    simp [flatten, coneVertex, Fin.sum_univ_four, corner]
    ring
  · rw [point_im]
    simp [flatten, coneVertex, Fin.sum_univ_four, corner]
    ring

/-- An ordering of a triangle of the cone is positive when the triangle has its corners
anticlockwise. -/
theorem isPositiveOrdering_cone_iff {s : Fin 3 → Fin 4} (hs : Injective s)
    (hm : Finset.univ.image s ∈ cone.faces) (ha : area (coneVertex ∘ s) ≠ 0) :
    (coneTriangulation h).IsPositiveOrdering W.orientation s ↔ 0 < area (coneVertex ∘ s) := by
  refine isPositiveOrdering_iff_area_pos h.1 (T := coneTriangulation h) (P := coneVertex)
    (fun x => (coneHomeomorph_apply h x).trans (congrArg round (point_flatten x.1))) hs hm
    (fun t => ?_) ha
  have hx := (stdSimplex.map s (TriangulationB.barycentric t)).2
  refine ⟨_, flatten_mem hx, fun i => ?_,
    (point_flatten _).trans (sum_map_barycentric coneVertex s t)⟩
  -- the centre is a vertex of the triangle
  obtain ⟨a, ha⟩ : ∃ a, s a = 3 := by
    have key : ∀ s : Fin 3 → Fin 4, Injective s → ¬ ({0, 1, 2} : Finset (Fin 4)) ⊆
      Finset.univ.image s → ∃ a, s a = 3 := by decide
    exact key s hs hm.2
  have h3 := map_barycentric_pos s t a
  rw [ha] at h3
  have hx0 := hx.1 i.castSucc
  have e : flatten (stdSimplex.map s (TriangulationB.barycentric t)) i =
      stdSimplex.map s (TriangulationB.barycentric t) i.castSucc +
        stdSimplex.map s (TriangulationB.barycentric t) 3 / 3 := by
    fin_cases i <;> rfl
  exact (add_pos_of_nonneg_of_pos hx0 (div_pos h3 three_pos)).trans_eq e.symm

/-- The triangles of the cone: with the centre last, the corners are in order along the circle for
the first two and against it for the third. -/
theorem area_coneVertex :
    0 < area (coneVertex ∘ ![0, 1, 3]) ∧ 0 < area (coneVertex ∘ ![1, 2, 3]) ∧
      area (coneVertex ∘ ![0, 2, 3]) < 0 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · simp [area, coneVertex, corner]
  · simp [area, coneVertex, corner]
    ring_nf
    linarith
  · simp [area, coneVertex, corner]

/-- The increasing orderings of the triangles of the cone: positive for the first two. -/
theorem isPositiveOrdering_cone :
    (coneTriangulation h).IsPositiveOrdering W.orientation (![0, 1, 3] : Fin 3 → Fin 4) ∧
      (coneTriangulation h).IsPositiveOrdering W.orientation (![1, 2, 3] : Fin 3 → Fin 4) ∧
      ¬ (coneTriangulation h).IsPositiveOrdering W.orientation (![0, 2, 3] : Fin 3 → Fin 4) := by
  obtain ⟨h0, h1, h2⟩ := area_coneVertex
  refine ⟨(isPositiveOrdering_cone_iff h (by decide) ?_ h0.ne').2 h0,
    (isPositiveOrdering_cone_iff h (by decide) ?_ h1.ne').2 h1,
    fun hp => h2.not_gt ((isPositiveOrdering_cone_iff h (by decide) ?_ h2.ne).1 hp)⟩ <;>
    exact ⟨by decide, by decide⟩

/-- The triangulation is smooth on the open triangles. -/
theorem isSmoothlyOrientable_coneTriangulation :
    (coneTriangulation h).IsSmoothlyOrientable W.orientation id 2 := by
  have hcard : ∀ s : Finset (Fin 4), ¬ ({0, 1, 2} : Finset (Fin 4)) ⊆ s → s.card ≤ 3 ∧
      (s.card = 3 → Finset.univ.image (![0, 1, 3] : Fin 3 → Fin 4) = s ∨
        Finset.univ.image (![1, 2, 3] : Fin 3 → Fin 4) = s ∨
        Finset.univ.image (![2, 0, 3] : Fin 3 → Fin 4) = s) := by decide
  have h3 : (0 : ℝ) < √3 := by positivity
  have harea : 0 < area (coneVertex ∘ ![2, 0, 3]) := by
    simp [area, coneVertex, corner]
    ring_nf
    linarith
  refine fun s hs => ⟨(hcard s hs.2).1, fun h3 => ?_⟩
  rcases (hcard s hs.2).2 h3 with rfl | rfl | rfl
  · exact ⟨_, rfl, (isPositiveOrdering_cone h).1⟩
  · exact ⟨_, rfl, (isPositiveOrdering_cone h).2.1⟩
  · exact ⟨_, rfl, (isPositiveOrdering_cone_iff h (by decide) hs harea.ne').2 harea⟩

/-- The corners of the cone are those of the triangle on the circle. -/
theorem simplex_coneTriangulation (i : Fin 3) :
    (coneTriangulation h).simplex {i.castSucc} = {W.outCollar (⟨0, le_rfl⟩, circleCorner i)} := by
  have hout : ι (W.outCollar (⟨0, le_rfl⟩, circleCorner i)) = corner i := outCollar_zero h _
  have hx : ∀ x : cone.stdRealization, x.1 ∈ closedFace {i.castSucc} →
      coneHomeomorph h x = W.outCollar (⟨0, le_rfl⟩, circleCorner i) := by
    intro x hx
    refine h.1.1 ((coneHomeomorph_apply h x).trans (Eq.trans ?_ hout.symm))
    have h1 : x.1 i.castSucc = 1 := (Fintype.sum_eq_single i.castSucc fun j hj =>
      hx.2 j (by simpa using hj)).symm.trans hx.1.2
    have hp : point (flatten x.1) = corner i := by
      rw [point_flatten, Fintype.sum_eq_single i.castSucc fun j hj => by
        rw [hx.2 j (by simpa using hj), zero_smul], h1, one_smul]
      fin_cases i <;> rfl
    rw [roundCone, hp, round_corner]
  refine eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩
  · have hm := single_mem_closedFace (Finset.mem_singleton_self i.castSucc)
    exact ⟨⟨_, mem_iUnion₂.2 ⟨{i.castSucc}, cone.singleton_mem _, hm⟩⟩, hm, hx _ hm⟩
  · rintro _ ⟨x, hm, rfl⟩
    exact hx x hm

end FurtherNotions.RoundTriangle
