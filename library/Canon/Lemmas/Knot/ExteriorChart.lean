/-
The exterior of a tube of a link in the 3-sphere, seen in a stereographic chart, and its collar.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubeProduct
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The link exterior in a stereographic chart

Let `T` be a tube around a link with at least one component in the 3-sphere.  The stereographic
projection from the point `T 0 (0, 0)` of the first core maps the exterior of the tube
homeomorphically onto a compact region of `ℝ³`.  The tube parametrizes a neighbourhood of the boundary tori: the points at radius
`1 + s / 2`, for `-1 ≤ s ≤ 1`, form a collar of the boundary in which the exterior is the
side `s ≥ 0`.

## Main definitions

* `Knot.Tube.flatChart T`: the stereographic chart from `T 0 (0, 0)`, with values in `ℝ³`.
* `Knot.Tube.collarMap T`: the collar, as a map of `(Fin n × ℝ / 2πℤ × S¹) × ℝ` to `ℝ³`.

## Main results

* `Knot.Tube.isCompact_image_flatChart_exterior`, `Knot.Tube.nonempty_exterior_homeomorph`: the
  image of the exterior is compact and homeomorphic to the exterior.
* `Knot.Tube.continuousOn_collarMap`, `Knot.Tube.injOn_collarMap`,
  `Knot.Tube.isOpen_image_collarMap`, `Knot.Tube.isOpen_union_image_collarMap`,
  `Knot.Tube.collarMap_mem_iff`: the collar map is an embedding of `B × [-1, 1]` with open image
  of `B × (-1, 1)`, and the image of the exterior is the side `s ≥ 0`.
-/

open scoped Manifold EuclideanSpace

namespace Knot.Tube

section Torus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- A point of a solid torus of a tube, given by its circle and disc coordinates, lies in the
exterior exactly if its disc coordinate has norm at least `1`. -/
theorem circleMap_mem_exterior_iff (T : Tube L) (i : Fin n) (x : AddCircle (2 * Real.pi) × ℂ) :
    T.circleMap i x ∈ T.exterior ↔ 1 ≤ ‖x.2‖ := by
  obtain ⟨a, w⟩ := x
  induction a using QuotientAddGroup.induction_on with
  | H t => exact T.apply_mem_exterior_iff

/-- Points of the solid tori of a tube with the same image lie in the same solid torus and have
the same coordinates. -/
theorem circleMap_inj (T : Tube L) {i j : Fin n} {x y : AddCircle (2 * Real.pi) × ℂ}
    (h : T.circleMap i x = T.circleMap j y) : i = j ∧ x = y := by
  obtain ⟨a, w⟩ := x
  obtain ⟨b, w'⟩ := y
  induction a using QuotientAddGroup.induction_on with
  | H s =>
    induction b using QuotientAddGroup.induction_on with
    | H t =>
      obtain ⟨rfl, -, -⟩ := T.apply_eq_iff.1 (show T i (s, w) = T j (t, w') from h)
      exact ⟨rfl, T.injective_circleMap i h⟩

/-- The disc coordinate of the point at radius `1 + s / 2` in the direction `u` has norm
`1 + s / 2`, if this number is not negative. -/
theorem norm_collar_mul (u : Circle) {s : ℝ} (hs : -2 ≤ s) :
    ‖((1 + s / 2 : ℝ) : ℂ) * (u : ℂ)‖ = 1 + s / 2 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

end Torus

variable {n : ℕ} [NeZero n]
  {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The stereographic chart of the 3-sphere from the point `T 0 (0, 0)` of the core of the
tube, with values in `ℝ³`. -/
noncomputable def flatChart (T : Tube K) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Fin 3 → ℝ :=
  EuclideanSpace.equiv (Fin 3) ℝ (stereographic' 3 (T 0 (0, 0)) x)

/-- The collar of the boundary tori in the chart `Knot.Tube.flatChart`: the point `b` of the
`i`-th torus at collar coordinate `s` is the image of the point of the tube over `b` at radius
`1 + s / 2`. -/
noncomputable def collarMap (T : Tube K) (p : (Fin n × AddCircle (2 * Real.pi) × Circle) × ℝ) :
    Fin 3 → ℝ :=
  T.flatChart (T.circleMap p.1.1 (p.1.2.1, ((1 + p.2 / 2 : ℝ) : ℂ) * (p.1.2.2 : ℂ)))

/-! ### The chart away from its centre -/

/-- The chart is continuous away from its centre. -/
theorem continuousOn_flatChart (T : Tube K) : ContinuousOn T.flatChart {T 0 (0, 0)}ᶜ := by
  have h := (stereographic' 3 (T 0 (0, 0))).continuousOn
  rw [stereographic'_source] at h
  exact (EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp_continuousOn h

/-- The chart is injective away from its centre. -/
theorem injOn_flatChart (T : Tube K) : Set.InjOn T.flatChart {T 0 (0, 0)}ᶜ := by
  intro x hx y hy hxy
  have h := (stereographic' 3 (T 0 (0, 0))).injOn
  rw [stereographic'_source] at h
  exact h hx hy ((EuclideanSpace.equiv (Fin 3) ℝ).injective hxy)

/-- The chart maps open sets that avoid its centre to open sets. -/
theorem isOpen_image_flatChart (T : Tube K)
    {s : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hs : IsOpen s)
    (hsub : s ⊆ {T 0 (0, 0)}ᶜ) : IsOpen (T.flatChart '' s) := by
  have h : IsOpen (stereographic' 3 (T 0 (0, 0)) '' s) :=
    (stereographic' 3 (T 0 (0, 0))).isOpen_image_of_subset_source hs
      (by rw [stereographic'_source]; exact hsub)
  have h2 := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isOpenMap _ h
  rw [← Set.image_comp] at h2
  exact h2

/-- A point of the solid torus whose disc coordinate is not zero is not the centre of the
chart. -/
theorem circleMap_mem_compl_center (T : Tube K) {i : Fin n} {x : AddCircle (2 * Real.pi) × ℂ}
    (hx : x.2 ≠ 0) : T.circleMap i x ∈ ({T 0 (0, 0)}ᶜ : Set _) := by
  intro h
  have h' : T.circleMap i x = T.circleMap 0 (((0 : ℝ) : AddCircle (2 * Real.pi)), 0) := h
  exact hx (congrArg Prod.snd (T.circleMap_inj h').2)

/-- The exterior does not contain the centre of the chart. -/
theorem exterior_subset_compl_center (T : Tube K) : T.exterior ⊆ {T 0 (0, 0)}ᶜ := by
  intro x hx h
  rw [Set.mem_singleton_iff] at h
  rw [h, T.apply_mem_exterior_iff, norm_zero] at hx
  exact absurd hx (by norm_num)

/-- The points of the collar are not the centre of the chart. -/
theorem collar_mem_compl_center (T : Tube K) (i : Fin n) (a : AddCircle (2 * Real.pi))
    (u : Circle) {s : ℝ} (hs : -1 ≤ s) :
    T.circleMap i (a, ((1 + s / 2 : ℝ) : ℂ) * (u : ℂ)) ∈ ({T 0 (0, 0)}ᶜ : Set _) := by
  refine T.circleMap_mem_compl_center fun h => ?_
  have hn := norm_collar_mul u (s := s) (by linarith)
  rw [show ((1 + s / 2 : ℝ) : ℂ) * (u : ℂ) = 0 from h, norm_zero] at hn
  linarith

omit [NeZero n] in
/-- The open collar is the part of the solid tori whose disc coordinate lies in the open
annulus of radii `1 / 2` and `3 / 2`. -/
theorem image_collar_eq (T : Tube K) :
    (fun p : (Fin n × AddCircle (2 * Real.pi) × Circle) × ℝ =>
        T.circleMap p.1.1 (p.1.2.1, ((1 + p.2 / 2 : ℝ) : ℂ) * (p.1.2.2 : ℂ))) ''
      (Set.univ ×ˢ Set.Ioo (-1) 1) =
    ⋃ i, T.circleMap i '' (Set.univ ×ˢ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 3 / 2}) := by
  ext x
  constructor
  · rintro ⟨⟨⟨i, a, u⟩, s⟩, ⟨-, hs⟩, rfl⟩
    have hn := norm_collar_mul u (s := s) (by linarith [hs.1])
    refine Set.mem_iUnion.2
      ⟨i, (a, ((1 + s / 2 : ℝ) : ℂ) * (u : ℂ)), ⟨Set.mem_univ _, ?_, ?_⟩, rfl⟩
    · rw [hn]
      linarith [hs.1]
    · rw [hn]
      linarith [hs.2]
  · intro hx
    obtain ⟨i, ⟨a, w⟩, ⟨-, hw1, hw2⟩, rfl⟩ := Set.mem_iUnion.1 hx
    refine ⟨((i, a, Circle.exp (Complex.arg w)), 2 * (‖w‖ - 1)), ⟨Set.mem_univ _, ?_, ?_⟩, ?_⟩
    · show -1 < 2 * (‖w‖ - 1)
      linarith
    · show 2 * (‖w‖ - 1) < 1
      linarith
    · show T.circleMap i (a, ((1 + 2 * (‖w‖ - 1) / 2 : ℝ) : ℂ) *
        (Circle.exp (Complex.arg w) : ℂ)) = T.circleMap i (a, w)
      rw [show 1 + 2 * (‖w‖ - 1) / 2 = ‖w‖ by ring, Circle.coe_exp,
        Complex.norm_mul_exp_arg_mul_I]

omit [NeZero n] in
/-- The image of the open collar in the sphere is open. -/
theorem isOpen_image_circleMap_annulus (T : Tube K) :
    IsOpen (⋃ i, T.circleMap i '' (Set.univ ×ˢ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 3 / 2})) := by
  refine isOpen_iUnion fun i => T.isOpenMap_circleMap i _ (isOpen_univ.prod ?_)
  exact (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

omit [NeZero n] in
/-- The exterior together with the open collar is the complement of the solid tori of radius
`1 / 2`. -/
theorem exterior_union_image_eq (T : Tube K) :
    (T.exterior ∪ ⋃ i, T.circleMap i '' (Set.univ ×ˢ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 3 / 2})) =
      (⋃ i, T.circleMap i '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)))ᶜ := by
  ext x
  constructor
  · intro hx hx'
    obtain ⟨j, ⟨a', w'⟩, ⟨-, hw'⟩, h⟩ := Set.mem_iUnion.1 hx'
    rw [Set.mem_union, Set.mem_iUnion] at hx
    rcases hx with hx | ⟨i, ⟨a, w⟩, ⟨-, hw1, -⟩, rfl⟩
    · rw [← h, T.circleMap_mem_exterior_iff] at hx
      rw [mem_closedBall_zero_iff] at hw'
      have hx' : 1 ≤ ‖w'‖ := hx
      linarith
    · have e : w' = w := congrArg Prod.snd (T.circleMap_inj h).2
      rw [mem_closedBall_zero_iff, e] at hw'
      linarith
  · intro hx
    by_cases hext : x ∈ T.exterior
    · exact Or.inl hext
    · refine Or.inr (Set.mem_iUnion.2 ?_)
      have hopen : x ∈ T.openTube := by
        by_contra hcon
        exact hext hcon
      obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := Set.mem_iUnion.1 hopen
      rw [mem_ball_zero_iff] at hw
      refine ⟨i, ((t : AddCircle (2 * Real.pi)), w), ⟨Set.mem_univ _, ?_, by linarith⟩, rfl⟩
      by_contra hle
      exact hx (Set.mem_iUnion.2 ⟨i, ((t : AddCircle (2 * Real.pi)), w),
        ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩, rfl⟩)

/-! ### The exterior in the chart -/

/-- The image of the exterior in the chart is compact. -/
theorem isCompact_image_flatChart_exterior (T : Tube K) :
    IsCompact (T.flatChart '' T.exterior) :=
  T.isClosed_exterior.isCompact.image_of_continuousOn
    (T.continuousOn_flatChart.mono T.exterior_subset_compl_center)

/-- The exterior is homeomorphic to its image in the chart. -/
theorem nonempty_exterior_homeomorph (T : Tube K) :
    Nonempty (↥T.exterior ≃ₜ ↥(T.flatChart '' T.exterior)) := by
  have hinj : Set.InjOn T.flatChart T.exterior :=
    T.injOn_flatChart.mono T.exterior_subset_compl_center
  have hcont : ContinuousOn T.flatChart T.exterior :=
    T.continuousOn_flatChart.mono T.exterior_subset_compl_center
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn T.flatChart T.exterior hinj) ?_⟩
  exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.1 hcont) _

/-! ### The collar -/

/-- The collar map is continuous on `B × [-1, 1]`. -/
theorem continuousOn_collarMap (T : Tube K) :
    ContinuousOn T.collarMap (Set.univ ×ˢ Set.Icc (-1) 1) := by
  have hi : ∀ i, Continuous fun p : ((AddCircle (2 * Real.pi)) × Circle) × ℝ =>
      T.circleMap i (p.1.1, ((1 + p.2 / 2 : ℝ) : ℂ) * (p.1.2 : ℂ)) := fun i => by
    refine (T.continuous_circleMap i).comp ?_
    fun_prop
  have hg : Continuous fun p : (Fin n × AddCircle (2 * Real.pi) × Circle) × ℝ =>
      T.circleMap p.1.1 (p.1.2.1, ((1 + p.2 / 2 : ℝ) : ℂ) * (p.1.2.2 : ℂ)) :=
    ((continuous_prod_of_discrete_left (f := fun x : Fin n × ((AddCircle (2 * Real.pi) × Circle)
        × ℝ) => T.circleMap x.1 (x.2.1.1, ((1 + x.2.2 / 2 : ℝ) : ℂ) * (x.2.1.2 : ℂ)))).2 hi).comp
      (show Continuous fun p : (Fin n × AddCircle (2 * Real.pi) × Circle) × ℝ =>
        (p.1.1, (p.1.2, p.2)) by fun_prop)
  exact T.continuousOn_flatChart.comp hg.continuousOn fun p hp =>
    T.collar_mem_compl_center p.1.1 p.1.2.1 p.1.2.2 hp.2.1

/-- The collar map is injective on `B × [-1, 1]`. -/
theorem injOn_collarMap (T : Tube K) : Set.InjOn T.collarMap (Set.univ ×ˢ Set.Icc (-1) 1) := by
  rintro ⟨⟨i, a, u⟩, s⟩ ⟨-, hs⟩ ⟨⟨j, a', u'⟩, s'⟩ ⟨-, hs'⟩ h
  obtain ⟨rfl, h1⟩ := T.circleMap_inj (T.injOn_flatChart (T.collar_mem_compl_center i a u hs.1)
    (T.collar_mem_compl_center j a' u' hs'.1) h)
  obtain ⟨ha, hw⟩ := Prod.mk.inj h1
  have hn := congrArg norm hw
  rw [norm_collar_mul u (s := s) (by linarith [hs.1]),
    norm_collar_mul u' (s := s') (by linarith [hs'.1])] at hn
  obtain rfl : s = s' := by linarith
  have hne : ((1 + s / 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    linarith [hs.1]
  rw [ha, Circle.ext (mul_left_cancel₀ hne hw)]

/-- The image of `B × (-1, 1)` under the collar map is open. -/
theorem isOpen_image_collarMap (T : Tube K) :
    IsOpen (T.collarMap '' (Set.univ ×ˢ Set.Ioo (-1) 1)) := by
  have e : T.collarMap '' (Set.univ ×ˢ Set.Ioo (-1) 1) = T.flatChart ''
      (⋃ i, T.circleMap i '' (Set.univ ×ˢ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 3 / 2})) := by
    rw [← T.image_collar_eq, ← Set.image_comp]
    rfl
  rw [e]
  refine T.isOpen_image_flatChart T.isOpen_image_circleMap_annulus ?_
  intro x hx
  obtain ⟨i, ⟨a, w⟩, ⟨-, hw1, -⟩, rfl⟩ := Set.mem_iUnion.1 hx
  refine T.circleMap_mem_compl_center fun h => ?_
  rw [show w = 0 from h, norm_zero] at hw1
  linarith

/-- The union of the image of the exterior and of the open collar is open. -/
theorem isOpen_union_image_collarMap (T : Tube K) :
    IsOpen (T.flatChart '' T.exterior ∪ T.collarMap '' (Set.univ ×ˢ Set.Ioo (-1) 1)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have e : T.flatChart '' T.exterior ∪ T.collarMap '' (Set.univ ×ˢ Set.Ioo (-1) 1) =
      T.flatChart '' (⋃ i, T.circleMap i '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)))ᶜ := by
    rw [← T.exterior_union_image_eq, Set.image_union, ← T.image_collar_eq, ← Set.image_comp]
    rfl
  rw [e]
  have hcomp : IsCompact (⋃ i, T.circleMap i '' (Set.univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2))) :=
    isCompact_iUnion fun i =>
      (isCompact_univ.prod (isCompact_closedBall 0 (1 / 2))).image (T.continuous_circleMap i)
  refine T.isOpen_image_flatChart hcomp.isClosed.isOpen_compl ?_
  intro x hx h
  rw [Set.mem_singleton_iff] at h
  exact hx (Set.mem_iUnion.2 ⟨0, (((0 : ℝ) : AddCircle (2 * Real.pi)), 0),
    ⟨Set.mem_univ _, Metric.mem_closedBall_self (by norm_num)⟩, h.symm⟩)

/-- A point of the collar lies in the image of the exterior exactly when its collar coordinate
is non-negative. -/
theorem collarMap_mem_iff (T : Tube K) (b : Fin n × AddCircle (2 * Real.pi) × Circle) (s : ℝ)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) : T.collarMap (b, s) ∈ T.flatChart '' T.exterior ↔ 0 ≤ s := by
  have hn := norm_collar_mul b.2.2 (s := s) (by linarith [hs.1])
  have hmem :
      T.circleMap b.1 (b.2.1, ((1 + s / 2 : ℝ) : ℂ) * (b.2.2 : ℂ)) ∈ T.exterior ↔ 0 ≤ s := by
    rw [T.circleMap_mem_exterior_iff, hn]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨x, hx, hxe⟩
    have e := T.injOn_flatChart (T.exterior_subset_compl_center hx)
      (T.collar_mem_compl_center b.1 b.2.1 b.2.2 hs.1) hxe
    rw [e] at hx
    exact hmem.1 hx
  · intro h
    exact ⟨_, hmem.2 h, rfl⟩

end Knot.Tube
