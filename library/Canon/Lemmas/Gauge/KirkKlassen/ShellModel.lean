/-
Half-infinite collars of a torus, embedded around a tube as shells.
-/
import Canon.Lemmas.Gauge.KirkKlassen.CollarModel
import Canon.Lemmas.Knot.TubeProduct

/-!
# Shells around a tube

A point of `T² × X` with a positive radius `h` of the second coordinate goes to the point of that
radius over the meridian and the parallel of a tube.  This is an embedding whenever `h` is one.

* `Gauge.CollarModel.shellMap T h`: the map, with `Gauge.CollarModel.isEmbedding_shellMap`.
* `Gauge.CollarModel.outerRadius`, `Gauge.CollarModel.innerRadius`,
  `Gauge.CollarModel.pairRadius`: radii of `T² × [0, ∞)` outside the tube, inside it, and of two
  copies of `T² × [0, ∞)` outside it.
-/

open scoped Manifold ContDiff
open Set Topology

noncomputable section

namespace Gauge.CollarModel

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1} {X : Type*}

/-- The map of `T² × X` that takes the first circle round a meridian at radius `h` and the second,
backwards, along the parallel. -/
def shellMap (T : Knot.Tube K) (h : X → ℝ) (z : (Circle × Circle) × X) : Y :=
  T 0 (-Complex.arg (z.1.2 : ℂ), (h z.2 : ℂ) * (z.1.1 : ℂ))

theorem shellMap_mem_exterior_iff (T : Knot.Tube K) {h : X → ℝ} (z : (Circle × Circle) × X)
    (hpos : 0 ≤ h z.2) : shellMap T h z ∈ T.exterior ↔ 1 ≤ h z.2 := by
  rw [shellMap, T.apply_mem_exterior_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hpos]

variable [TopologicalSpace X]

/-- A point of the circle and a positive radius as a non-zero complex number: an embedding. -/
theorem isEmbedding_polar :
    IsEmbedding fun p : Circle × Ioi (0 : ℝ) => ((p.2 : ℝ) : ℂ) * (p.1 : ℂ) := by
  have hne : ∀ p : Circle × Ioi (0 : ℝ), ((p.2 : ℝ) : ℂ) * (p.1 : ℂ) ≠ 0 := fun p =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt p.2.2)) (Circle.coe_ne_zero p.1)
  let polarInv : {w : ℂ // w ≠ 0} → Circle × Ioi (0 : ℝ) := fun w =>
    (⟨w.1 / (‖w.1‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [w.2])⟩, ⟨‖w.1‖, norm_pos_iff.2 w.2⟩)
  have hc : Continuous polarInv :=
    ((continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      fun w => by simp [w.2]).subtype_mk _).prodMk (continuous_subtype_val.norm.subtype_mk _)
  have hf : Continuous fun p : Circle × Ioi (0 : ℝ) => ((p.2 : ℝ) : ℂ) * (p.1 : ℂ) := by fun_prop
  have hl : Function.LeftInverse polarInv (Set.codRestrict _ {w : ℂ | w ≠ 0} hne) := by
    rintro ⟨u, r⟩
    have hr : ‖((r : ℝ) : ℂ) * (u : ℂ)‖ = (r : ℝ) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg r.2.le]
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext hr)
    change ((r : ℝ) : ℂ) * (u : ℂ) / (‖((r : ℝ) : ℂ) * (u : ℂ)‖ : ℂ) = u
    rw [hr, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (ne_of_gt r.2))]
  exact IsEmbedding.subtypeVal.comp (hl.isEmbedding hc (hf.codRestrict hne))

/-- A shell is an embedding when its radius is a positive embedding. -/
theorem isEmbedding_shellMap (T : Knot.Tube K) {h : X → ℝ} (hpos : ∀ x, 0 < h x)
    (hh : IsEmbedding h) : IsEmbedding (shellMap T h) := by
  let e : Circle ≃ₜ AddCircle (2 * Real.pi) :=
    AddCircle.homeomorphCircle'.symm.trans (Homeomorph.neg _)
  let swap : (Circle × Circle) × X ≃ₜ Circle × (Circle × X) :=
    ((Homeomorph.prodComm Circle Circle).prodCongr (Homeomorph.refl X)).trans
      (Homeomorph.prodAssoc Circle Circle X)
  let k : X → Ioi (0 : ℝ) := fun x => ⟨h x, hpos x⟩
  have hk : IsEmbedding k := hh.codRestrict (Ioi (0 : ℝ)) hpos
  have hg : IsEmbedding
      (fun z : (Circle × Circle) × X => (e z.1.2, ((h z.2 : ℝ) : ℂ) * (z.1.1 : ℂ))) :=
    (e.isEmbedding.prodMap (isEmbedding_polar.comp (IsEmbedding.id.prodMap hk))).comp
      swap.isEmbedding
  exact ((T.isOpenEmbedding_circleMap 0).isEmbedding).comp hg

/-- The coordinate of the half-line. -/
def halfCoord (z : EuclideanHalfSpace 1) : ℝ :=
  z.1 0

theorem continuous_halfCoord : Continuous halfCoord :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

theorem halfCoord_nonneg (z : EuclideanHalfSpace 1) : 0 ≤ halfCoord z :=
  z.2

theorem halfCoord_halfPoint (r : Icc (0 : ℝ) 1) : halfCoord (halfPoint r) = r := by
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) (halfPoint_val r)
  simpa [halfCoord] using h

/-- The point of the half-line at distance `max t 0`. -/
def halfOf (t : ℝ) : EuclideanHalfSpace 1 :=
  ⟨ray (max t 0), by simp [ray_apply]⟩

theorem continuous_halfOf : Continuous halfOf :=
  (ray.continuous.comp (continuous_id.max continuous_const)).subtype_mk _

theorem halfOf_halfCoord (z : EuclideanHalfSpace 1) : halfOf (halfCoord z) = z := by
  refine Subtype.ext ?_
  ext i
  fin_cases i
  simp [halfOf, ray_apply, halfCoord, max_eq_left (z.2)]

/-- The radius `1 + r`, outside the tube. -/
def outerRadius (z : EuclideanHalfSpace 1) : ℝ :=
  1 + halfCoord z

theorem isEmbedding_outerRadius : IsEmbedding outerRadius :=
  Function.LeftInverse.isEmbedding (f := fun t => halfOf (t - 1))
    (fun z => by simp [outerRadius, halfOf_halfCoord])
    (continuous_halfOf.comp (continuous_id.sub continuous_const))
    (continuous_const.add continuous_halfCoord)

/-- The radius `1 / (1 + r)`, inside the tube. -/
def innerRadius (z : EuclideanHalfSpace 1) : ℝ :=
  (1 + halfCoord z)⁻¹

theorem innerRadius_pos (z : EuclideanHalfSpace 1) : 0 < innerRadius z :=
  inv_pos.2 (by have := halfCoord_nonneg z; linarith)

theorem isEmbedding_innerRadius : IsEmbedding innerRadius := by
  have hf : Continuous innerRadius :=
    (continuous_const.add continuous_halfCoord).inv₀ fun z => by
      have := halfCoord_nonneg z
      show 1 + halfCoord z ≠ 0
      linarith
  have hG : Continuous fun t : Ioi (0 : ℝ) => halfOf ((t : ℝ)⁻¹ - 1) :=
    continuous_halfOf.comp ((continuous_subtype_val.inv₀ fun t => ne_of_gt t.2).sub continuous_const)
  exact IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding
    (g := Set.codRestrict innerRadius (Ioi 0) innerRadius_pos)
    (fun z => by
      show halfOf ((innerRadius z)⁻¹ - 1) = z
      simp [innerRadius, halfOf_halfCoord]) hG (hf.codRestrict _))

/-- The radii `1 + r / (1 + r)` and `3 + r` of two half-lines, both outside the tube. -/
def pairRadius : EuclideanHalfSpace 1 ⊕ EuclideanHalfSpace 1 → ℝ :=
  Sum.elim (fun z => 1 + halfCoord z / (1 + halfCoord z)) fun z => 3 + halfCoord z

theorem one_le_pairRadius (z : EuclideanHalfSpace 1 ⊕ EuclideanHalfSpace 1) :
    1 ≤ pairRadius z := by
  rcases z with z | z <;> have := halfCoord_nonneg z <;> simp only [pairRadius, Sum.elim_inl,
    Sum.elim_inr]
  · have : 0 ≤ halfCoord z / (1 + halfCoord z) := by positivity
    linarith
  · linarith

theorem pairRadius_inl_lt (z : EuclideanHalfSpace 1) : pairRadius (Sum.inl z) < 2 := by
  have := halfCoord_nonneg z
  have h : halfCoord z / (1 + halfCoord z) < 1 := by rw [div_lt_one (by linarith)]; linarith
  simp only [pairRadius, Sum.elim_inl]
  linarith

theorem isEmbedding_pairRadius : IsEmbedding pairRadius := by
  have hf : Continuous pairRadius := by
    refine (continuous_const.add (continuous_halfCoord.div
      (continuous_const.add continuous_halfCoord) fun z => ?_)).sumElim
      (continuous_const.add continuous_halfCoord)
    have := halfCoord_nonneg z
    show 1 + halfCoord z ≠ 0
    linarith
  let S : Set ℝ := Iio 2 ∪ Ioi (5 / 2)
  have hS : ∀ z, pairRadius z ∈ S := by
    rintro (z | z)
    · exact Or.inl (pairRadius_inl_lt z)
    · have := halfCoord_nonneg z
      exact Or.inr (show (5 : ℝ) / 2 < 3 + halfCoord z by linarith)
  let G : ℝ → EuclideanHalfSpace 1 ⊕ EuclideanHalfSpace 1 := fun t =>
    if t < 2 then Sum.inl (halfOf ((t - 1) / (2 - t))) else Sum.inr (halfOf (t - 3))
  have hG : ContinuousOn G S := by
    refine ContinuousOn.union_of_isOpen ?_ ?_ isOpen_Iio isOpen_Ioi
    · refine ContinuousOn.congr ((continuous_inl.comp continuous_halfOf).comp_continuousOn
        ((continuousOn_id.sub continuousOn_const).div
          (continuousOn_const.sub continuousOn_id) fun t ht => ?_)) fun t ht => if_pos ht
      have ht' : t < 2 := ht
      show (2 : ℝ) - t ≠ 0
      linarith
    · refine ContinuousOn.congr ((continuous_inr.comp continuous_halfOf).comp_continuousOn
        (continuousOn_id.sub continuousOn_const)) fun t ht => if_neg ?_
      have ht' : (5 : ℝ) / 2 < t := ht
      linarith
  refine IsEmbedding.subtypeVal.comp (Function.LeftInverse.isEmbedding
    (f := S.domRestrict G) (g := Set.codRestrict pairRadius S hS)
    ?_ hG.domRestrict (hf.codRestrict _))
  rintro (z | z) <;> have hz := halfCoord_nonneg z
  · show G (pairRadius (Sum.inl z)) = _
    rw [show G _ = _ from if_pos (pairRadius_inl_lt z)]
    congr 1
    rw [← halfOf_halfCoord z]
    congr 1
    simp only [pairRadius, Sum.elim_inl, halfOf_halfCoord]
    field_simp
    ring
  · show G (pairRadius (Sum.inr z)) = _
    rw [show G _ = _ from if_neg (by simp only [pairRadius, Sum.elim_inr]; linarith)]
    simp [pairRadius, halfOf_halfCoord]

end Gauge.CollarModel
