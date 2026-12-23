/-
The vectors of the frames of a bifold in the manifold below it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Field

/-!
# The vectors of the frames of a bifold

Off the singular points the frame of a bifold is a frame of the manifold below it.  In the charts
its vectors are the columns of a matrix, and a unit vector field is the sum of its components times
these vectors.  So the derivative of a map between manifolds below bifolds can be read in the frames
along a lift.

## Main results

* `FurtherProofs.Orbifold.Official.mfderiv_chart_sum_smul_frame`: the frame in a chart.
* `FurtherProofs.Orbifold.Official.root_mulVec_fieldValue`: unit vector fields.
* `FurtherProofs.Orbifold.Official.mfderiv_chart_vecMul`: maps from cylinders.
-/

open scoped Manifold ContDiff Matrix Topology
open Filter InstantonWeb
open FarTopology.Excision (OrbifoldField)
open FurtherProofs.InstantonKnot.Official (chartFrame column coordinates coordinates_chartFrame
  root root_mul_root transpose_root)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Frame

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}

private theorem eventuallyEq_chart (y : Over A) :
    (fun y : Over A => A.chart y.index y.coord) =ᶠ[𝓝 y] A.chart y.index ∘ Over.coord := by
  filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl] with z hz
  rw [Function.comp_apply, hz]

/-- The projection from the manifold over a bifold is differentiable where the charts are. -/
theorem mdifferentiableAt_chart {y : Over A}
    (hy : MDifferentiableAt 𝓘(ℝ, Coord n) I (A.chart y.index) y.coord) :
    MDifferentiableAt 𝓘(ℝ, Coord n) I (fun y : Over A => A.chart y.index y.coord) y :=
  (hy.comp y (Over.contMDiff_coord.mdifferentiable (by simp) y)).congr_of_eventuallyEq
    (eventuallyEq_chart y)

/-- The derivative of the projection. -/
private theorem mfderiv_chart {y : Over A}
    (hy : MDifferentiableAt 𝓘(ℝ, Coord n) I (A.chart y.index) y.coord) (v : Coord n) :
    mfderiv 𝓘(ℝ, Coord n) I (fun y : Over A => A.chart y.index y.coord) y v =
      mfderiv 𝓘(ℝ, Coord n) I (A.chart y.index) y.coord
        (coordinates (overAtlas A) y.index y v) := by
  rw [(eventuallyEq_chart y).mfderiv_eq,
    mfderiv_comp y hy (Over.contMDiff_coord.mdifferentiable (by simp) y), coordinates_over]
  rfl

variable (g : BifoldMetric A) (hA : ∀ i, Convex ℝ (A.domain i))

/-- The frame of the manifold over a bifold, in the chart. -/
theorem coordinates_overFrame (y : Over A) (j : Fin n) :
    coordinates (overAtlas A) y.index y ((overFrame g hA).frame j y) =
      column (overMetric g) y.index j y.coord := by
  have h1 : (overFrame g hA).frame j y =
      chartFrame (I := 𝓘(ℝ, Coord n)) (overMetric g) y.index j y :=
    congrArg (fun i => chartFrame (I := 𝓘(ℝ, Coord n)) (overMetric g) i j y) (baseChart_over g hA y)
  rw [h1, coordinates_chartFrame (overMetric g) (hA _) (mem_image_chart y), inv_index]

/-- The frame at a chosen point, in the chart. -/
theorem coordinates_frame_lift (ho : A.IsOriented) (p : Bifold A) (j : Fin n) :
    coordinates (overAtlas A) (Over.index (lift p)) (lift p : Over A)
      ((metricFrame g ho hA).cover.frame j (lift p)) =
        column (overMetric g) (Over.index (lift p)) j (Over.coord (lift p)) := by
  have h1 := InvariantMetric.frame_carried (isIsometry_move g ho hA) j (lift p)
  have h2 : move (base (lift p : Over A)) =ᶠ[𝓝 (lift p)] id := base_lift p
  rw [proj_lift, h2.mfderiv_eq, mfderiv_id] at h1
  exact (congrArg (coordinates (overAtlas A) (Over.index (lift p)) (lift p)) h1).trans
    (coordinates_overFrame g hA _ j)

/-- **The frame of a bifold** in the manifold below it. -/
theorem mfderiv_chart_sum_smul_frame (ho : A.IsOriented) {p : Bifold A}
    (hp : MDifferentiableAt 𝓘(ℝ, Coord n) I (A.chart (Over.index (lift p)))
      (Over.coord (lift p))) (c : Fin n → ℝ) :
    mfderiv 𝓘(ℝ, Coord n) I (fun y : Over A => A.chart y.index y.coord) (lift p)
      (∑ j, c j • ((metricFrame g ho hA).cover.frame j (lift p) : Coord n)) =
        mfderiv 𝓘(ℝ, Coord n) I (A.chart (Over.index (lift p))) (Over.coord (lift p))
          (WithLp.toLp 2
            (root (overMetric g) (Over.index (lift p)) (Over.coord (lift p)) *ᵥ c)) := by
  refine (mfderiv_chart hp _).trans (congrArg _ ?_)
  refine (map_sum (coordinates (overAtlas A) (Over.index (lift p)) (lift p)) _ _).trans
    ((Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
      (congrArg (c j • ·) (coordinates_frame_lift g hA ho p j))).trans (PiLp.ext fun μ => ?_))
  simp [column, Matrix.mulVec, dotProduct, mul_comm]

end Frame

/-- **A unit vector field** in terms of its components. -/
theorem root_mulVec_fieldValue {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [CompactSpace M] [T2Space M] {K : Set M} {A : BifoldAtlas 3 I M K}
    {g : BifoldMetric A} (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : OrbifoldField g) (p : Bifold A) :
    root (overMetric g) (Over.index (lift p)) (Over.coord (lift p)) *ᵥ fieldValue hA ξ p =
      ⇑(ξ.toFun (Over.index (lift p)) (Over.coord (lift p))) := by
  have hx := Over.coord_mem (lift p : Over A)
  have h1 : fieldValue hA ξ p =
      (root (overMetric g) (Over.index (lift p)) (Over.coord (lift p)))ᵀ *ᵥ
        g.gram (Over.index (lift p)) (Over.coord (lift p)) *ᵥ
          ⇑(ξ.toFun (Over.index (lift p)) (Over.coord (lift p))) :=
    funext fun j => congrArg (fun v : Coord 3 => ⇑v ⬝ᵥ _) (coordinates_overFrame g hA (lift p) j)
  rw [h1, transpose_root (overMetric g) hx, Matrix.mulVec_mulVec, root_mul_root (overMetric g) hx,
    Matrix.mulVec_mulVec]
  exact (congrArg (· *ᵥ _) (Matrix.nonsing_inv_mul _
    (g.posDef_gram _ _ hx).det_pos.ne'.isUnit)).trans (Matrix.one_mulVec _)

section Cylinder

private theorem sum_vecMul_smul {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V] (c : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → V) :
    ∑ k, (c ᵥ* D) k • v k = ∑ i, c i • ∑ k, D i k • v k := by
  simp only [Matrix.vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

/-- Maps from cylinders on linear combinations of the vectors of the frame. -/
private theorem mfderiv_sum_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (T' : InstantonKnot.MetricFrame I' N n) (T : InstantonKnot.MetricFrame I M (n + 1))
    (l : ℝ × N → M) (q : ℝ × N) (c : Fin (n + 1) → ℝ) :
    (mfderiv (𝓘(ℝ, ℝ).prod I') I l q
      (c 0, (∑ j : Fin n, c j.succ • (T'.frame j q.2 : E') : E')) : E) =
        ∑ k, (c ᵥ* T'.cylinder.derivMatrix T l q) k • (T.frame k (l q) : E) := by
  let L : ℝ × E' →L[ℝ] E := mfderiv (𝓘(ℝ, ℝ).prod I') I l q
  have h1 (i) : L (T'.cylinder.frame i q) =
      ∑ k, T'.cylinder.derivMatrix T l q i k • (T.frame k (l q) : E) :=
    InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cylinder T l _ i
  exact (congrArg L (InstantonKnot.sum_smul_cylinderFrame (I := I') (e := T'.frame) c q).symm).trans
    ((map_sum L _ _).trans ((Finset.sum_congr rfl fun i _ => (map_smul L _ _).trans
      (congrArg (c i • ·) (h1 i))).trans (sum_vecMul_smul (V := E) c _ _).symm))

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] {S : Set W} [LindelofSpace W] [T2Space W] {A : BifoldAtlas (n + 1) I W S}
  {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H' Y] {K : Set Y} [LindelofSpace Y] [T2Space Y] {A' : BifoldAtlas n I' Y K}
  {g' : BifoldMetric A'} {ho' : A'.IsOriented} {hA' : ∀ i, Convex ℝ (A'.domain i)}

/-- **Maps from cylinders** in the frames, along a lift `l` of the map `f`. -/
theorem mfderiv_chart_vecMul {f : ℝ × Y → W} {l : ℝ × Over A' → Over A} {q : ℝ × Bifold A'}
    {x : Bifold A} (hl : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord n)) 𝓘(ℝ, Coord (n + 1)) l
      (q.1, lift q.2)) (hx : l (q.1, lift q.2) = lift x)
    (hf : MDifferentiableAt (𝓘(ℝ, ℝ).prod I') I f (q.1, (q.2 : Y)))
    (h : ∀ᶠ y in 𝓝 (q.1, (lift q.2 : Over A')), A.chart (l y).index (l y).coord =
      f (y.1, A'.chart y.2.index y.2.coord))
    (hq : MDifferentiableAt 𝓘(ℝ, Coord n) I' (A'.chart (Over.index (lift q.2)))
      (Over.coord (lift q.2)))
    (hp : MDifferentiableAt 𝓘(ℝ, Coord (n + 1)) I (A.chart (Over.index (lift x)))
      (Over.coord (lift x))) (c : Fin (n + 1) → ℝ) :
    mfderiv 𝓘(ℝ, Coord (n + 1)) I (A.chart (Over.index (lift x))) (Over.coord (lift x))
      (WithLp.toLp 2 (root (overMetric g) (Over.index (lift x)) (Over.coord (lift x)) *ᵥ
        (c ᵥ* (metricFrame g' ho' hA').cylinder.cover.derivMatrix (metricFrame g ho hA).cover l
          (q.1, lift q.2)))) =
      mfderiv (𝓘(ℝ, ℝ).prod I') I f (q.1, (q.2 : Y)) (c 0, (mfderiv 𝓘(ℝ, Coord n) I'
        (A'.chart (Over.index (lift q.2))) (Over.coord (lift q.2)) (WithLp.toLp 2
          (root (overMetric g') (Over.index (lift q.2)) (Over.coord (lift q.2)) *ᵥ
            fun j => c j.succ)) : E')) := by
  let P : Over A → W := fun y => A.chart y.index y.coord
  let P' : Over A' → Y := fun y => A'.chart y.index y.coord
  let T := (metricFrame g ho hA).cover
  let T' := (metricFrame g' ho' hA').cover
  let v : ℝ × Coord n := (c 0, ∑ j : Fin n, c j.succ • (T'.frame j (lift q.2) : Coord n))
  have hP : MDifferentiableAt 𝓘(ℝ, Coord (n + 1)) I P (lift x) := mdifferentiableAt_chart hp
  have hP' : MDifferentiableAt 𝓘(ℝ, Coord n) I' P' (lift q.2) := mdifferentiableAt_chart hq
  have hq' : Prod.map id P' (q.1, lift q.2) = (q.1, (q.2 : Y)) :=
    Prod.ext rfl ((chart_coord _).trans (proj_lift (X := Bifold A') q.2))
  have h1 : P ∘ l =ᶠ[𝓝 (q.1, (lift q.2 : Over A'))] f ∘ Prod.map id P' := h
  have h2 := mfderiv_comp_of_eq (x := (q.1, (lift q.2 : Over A'))) hP hl hx
  rw [h1.mfderiv_eq, mfderiv_comp_of_eq (x := (q.1, (lift q.2 : Over A'))) hf
    (mdifferentiableAt_id.prodMap hP') hq'] at h2
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord n)) (𝓘(ℝ, ℝ).prod I') (Prod.map id P')
      (q.1, (lift q.2 : Over A')) = (ContinuousLinearMap.id ℝ ℝ).prodMap
        (mfderiv 𝓘(ℝ, Coord n) I' P' (lift q.2)) := by
    rw [mfderiv_prodMap mdifferentiableAt_id hP', mfderiv_id]
    rfl
  have h4 (y : ℝ × Y) (hy : y = (q.1, (q.2 : Y))) (w : ℝ × E') :
      (mfderiv (𝓘(ℝ, ℝ).prod I') I f y w : E) =
        (mfderiv (𝓘(ℝ, ℝ).prod I') I f (q.1, (q.2 : Y)) w : E) := by
    subst hy
    rfl
  refine (mfderiv_chart_sum_smul_frame g hA ho hp _).symm.trans ?_
  rw [← hx]
  refine (congrArg (mfderiv 𝓘(ℝ, Coord (n + 1)) I P (l (q.1, lift q.2)))
    (mfderiv_sum_smul T' T l (q.1, lift q.2) c).symm).trans
      ((congrArg (fun L : ℝ × Coord n →L[ℝ] E => L v) h2).symm.trans ((h4 _ hq' _).trans
        (congrArg (mfderiv (𝓘(ℝ, ℝ).prod I') I f (q.1, (q.2 : Y))) ?_)))
  exact (congrArg (fun L : ℝ × Coord n →L[ℝ] ℝ × E' => L v) h3).trans
    (Prod.ext rfl (mfderiv_chart_sum_smul_frame g' hA' ho' hq fun j => c j.succ))

end Cylinder

end FurtherProofs.Orbifold.Official
