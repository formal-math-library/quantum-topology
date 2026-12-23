/-
Vector fields over the product of the line and a bifold, and isotopies.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.CarriedFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsomorphismLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularFrame
import Canon.Lemmas.StatementNotions.ConicalBifold.CylinderData

/-!
# Vector fields over products with the line

Off the singular set the product of the line and a three-dimensional bifold is a manifold.  The
diffeomorphisms of the manifold which keep the points of the singular set carry vector fields over
the bifold to such vector fields.

## Main definition

* `FurtherProofs.Orbifold.Official.pushField`: images of vector fields in a frame.

## Main results

* `FurtherProofs.Orbifold.Official.exists_pushField_eq`: the images are given by the derivatives
  of lifts.
* `FurtherProofs.Orbifold.Official.continuousWithinAt_pushField`: **the images under an isotopy**
  are continuous.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb
open GaugeAnalysis.WebProductCylinder (atlas isFree_map)
open StatementNotions.ConicalBifold (isConicalAt_atlas)

noncomputable section

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace ConicalBifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [LindelofSpace M] {S : Set M} {A : BifoldAtlas 3 I M S}

section Points

/-- The coordinates of a point of the manifold over the product. -/
private def place (z : ℝ × Over A) : Coord 4 := timeEquiv (z.1, Over.coord z.2)

/-- The point of the product below a point of the manifold over it. -/
private def below (z : ℝ × Over A) : ℝ × M := (z.1, A.chart z.2.index z.2.coord)

private theorem isLocalDiffeomorph_place :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) ∞ (place (A := A)) :=
  isLocalDiffeomorph_timeEquiv_coord

private theorem place_mem (z : ℝ × Over A) : place z ∈ (atlas A).domain (none, z.2.index) :=
  ⟨mem_univ _, Over.coord_mem z.2⟩

private theorem below_lift (q : ℝ × Bifold A) : below (q.1, lift q.2) = q :=
  Prod.ext rfl ((chart_coord _).trans (proj_lift q.2))

private theorem isRegularPoint_place {z : ℝ × Over A} (hz : z.2 ∈ regular) :
    (atlas A).IsRegularPoint (none, z.2.index) (place z) :=
  ⟨place_mem z, isFree_map.2 (mem_regular_iff.1 hz)⟩

private theorem below_eventuallyEq (z : ℝ × Over A) :
    below =ᶠ[𝓝 z] (atlas A).chart (none, z.2.index) ∘ place := by
  filter_upwards [((Over.isOpen_index_eq z.2.index).preimage continuous_snd).mem_nhds rfl] with y hy
  have hy : Over.index y.2 = z.2.index := hy
  rw [Function.comp_apply, ← hy]
  rfl

/-- The point with given coordinates. -/
private def point (i : charts A) (x : Coord 4) : ℝ × Over A := (x 0, Over.mk i (spacePart x))

private theorem place_point {i : charts A} {x : Coord 4} (hx : x ∈ (atlas A).domain (none, i)) :
    place (point i x) = x :=
  (congrArg (fun y => timeEquiv (x 0, y)) (Over.coord_mk hx.2)).trans (timeEquiv.right_inv x)

private theorem point_place (z : ℝ × Over A) : point z.2.index (place z) = z :=
  Prod.ext rfl (Over.mk_coord z.2)

private theorem continuousAt_point {i : charts A} {x : Coord 4}
    (hx : x ∈ (atlas A).domain (none, i)) : ContinuousAt (point i) x := by
  have h1 := (Over.contMDiffOn_mk i).continuousOn.continuousAt ((A.isOpen_domain i).mem_nhds hx.2)
  have h2 : ContinuousAt (fun x : Coord 4 => x 0) x := by fun_prop
  exact h2.prodMk (h1.comp CylinderModel.spaceProj.continuous.continuousAt)

end Points

section Frames

/-- The constant frame of the space of coordinates. -/
private def flatFrame : InstantonKnot.MetricFrame 𝓘(ℝ, Coord 4) (Coord 4) 4 :=
  .ofFrame (e := fun i _ => EuclideanSpace.basisFun (Fin 4) ℝ i)
    ⟨fun _ => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent,
      fun _ => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.span_eq.ge, fun _ =>
      contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const⟩

variable (R : MetricFrame (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (ℝ × Bifold A) 4)

/-- The coordinates of the frame. -/
private def placeMatrix (z : ℝ × Over A) : Matrix (Fin 4) (Fin 4) ℝ :=
  R.cover.derivMatrix flatFrame place z

/-- The tangent vector of the product with the given components in the frame. -/
private def belowVector (z : ℝ × Over A) (w : Fin 4 → ℝ) : ℝ × E :=
  mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (𝓘(ℝ, ℝ).prod I) below z (∑ i, w i • R.cover.frame i z)

variable {R}

private theorem det_placeMatrix_ne_zero (z : ℝ × Over A) : (placeMatrix R z).det ≠ 0 :=
  have h := isLocalDiffeomorph_place z
  InstantonKnot.MetricFrame.det_derivMatrix_ne_zero (g := h.localInverse)
    (h.contMDiffAt.mdifferentiableAt (by simp))
    (h.localInverse_contMDiffAt.mdifferentiableAt (by simp)) h.localInverse_eventuallyEq_left

private theorem vecMul_placeMatrix (k : R.cover.Index) (z : ℝ × Over A) (w : Fin 4 → ℝ) :
    w ᵥ* placeMatrix R z =
      (R.cover.turn k z *ᵥ w) ᵥ* (R.cover.turn k z * placeMatrix R z) := by
  rw [← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
    InstantonKnot.transpose_mul_of_mem (R.cover.turn_mem k z), one_mul]

private theorem continuousAt_turn_mul_placeMatrix {k : R.cover.Index} {z : ℝ × Over A}
    (hz : z ∈ R.cover.source k) :
    ContinuousAt (fun z => R.cover.turn k z * placeMatrix R z) z := by
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  have h1 := InstantonKnot.MetricFrame.contMDiffAt_derivMatrix (P := ℝ) (T := flatFrame)
    (T' := R.cover) (r := fun _ => place) (isLocalDiffeomorph_place.contMDiff.comp contMDiff_snd)
    (k := ()) (q := (0, z)) (mem_univ _) hz i j
  refine (h1.continuousAt.comp (Continuous.prodMk_right (0 : ℝ)).continuousAt).congr
    (.of_forall fun z => ?_)
  exact congrFun (congrFun ((congrArg (R.cover.turn k z * placeMatrix R z * ·)
    Matrix.transpose_one).trans (Matrix.mul_one _)) i) j

/-- The coordinates of a vector. -/
private theorem mfderiv_place (z : ℝ × Over A) (w : Fin 4 → ℝ) :
    mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) place z (∑ i, w i • R.cover.frame i z) =
      WithLp.toLp 2 (w ᵥ* placeMatrix R z) := by
  refine (map_sum (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) place z) _ _).trans ?_
  have h1 (i : Fin 4) : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) place z
      (w i • R.cover.frame i z) = w i • WithLp.toLp 2 (placeMatrix R z i) := by
    refine (map_smul _ _ _).trans (congrArg (w i • ·) ?_)
    refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum R.cover flatFrame place z i).trans ?_
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (WithLp.toLp 2 (placeMatrix R z i))
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  show (∑ i, w i • (WithLp.toLp 2 (placeMatrix R z i) : Coord 4)) = _
  ext j
  simp [Matrix.vecMul, dotProduct]

private theorem mdifferentiableAt_below {z : ℝ × Over A} (hz : z.2 ∈ (regular : Set (Over A))) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (𝓘(ℝ, ℝ).prod I) below z := by
  have h1 := isRegularPoint_place hz
  exact (((atlas A).contMDiffAt_chart _ _ h1.1 h1.2).mdifferentiableAt (by simp)).comp z
    ((isLocalDiffeomorph_place z).contMDiffAt.mdifferentiableAt (by simp))
      |>.congr_of_eventuallyEq (below_eventuallyEq z)

/-- The vector in a chart. -/
private theorem mfderiv_chart_place {z : ℝ × Over A} (hz : z.2 ∈ (regular : Set (Over A)))
    (w : Fin 4 → ℝ) : mfderiv 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I) ((atlas A).chart (none, z.2.index))
      (place z) (WithLp.toLp 2 (w ᵥ* placeMatrix R z)) = belowVector R z w := by
  have h1 := isRegularPoint_place hz
  have h2 := mfderiv_comp z (((atlas A).contMDiffAt_chart _ _ h1.1 h1.2).mdifferentiableAt
    (by simp)) ((isLocalDiffeomorph_place z).contMDiffAt.mdifferentiableAt (by simp))
  refine (congrArg _ (mfderiv_place z w).symm).trans ?_
  exact (DFunLike.congr_fun ((below_eventuallyEq z).mfderiv_eq.trans h2)
    (∑ i, w i • R.cover.frame i z)).symm

/-- The image of a vector under a map which lifts. -/
private theorem belowVector_vecMul {e : ℝ × Over A → ℝ × Over A} {z : ℝ × Over A}
    (he : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) e z)
    (hz : z.2 ∈ (regular : Set (Over A))) (hez : (e z).2 ∈ (regular : Set (Over A)))
    {θ : ℝ × M → ℝ × M} (hθ : below ∘ e =ᶠ[𝓝 z] θ ∘ below)
    (hθz : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) θ (below z)) (w : Fin 4 → ℝ) :
    belowVector R (e z) (w ᵥ* R.cover.derivMatrix R.cover e z) =
      mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) θ (below z) (belowVector R z w) := by
  have h1 := mfderiv_comp z (mdifferentiableAt_below hez) he
  rw [hθ.mfderiv_eq, mfderiv_comp z hθz (mdifferentiableAt_below hz)] at h1
  refine Eq.trans (congrArg (mfderiv _ _ below (e z)) ?_)
    (DFunLike.congr_fun h1 (∑ i, w i • R.cover.frame i z)).symm
  refine Eq.trans ?_ ((map_sum (mfderiv _ _ e z) _ _).trans (Finset.sum_congr rfl fun i _ =>
    (map_smul (mfderiv _ _ e z) (w i) _).trans (congrArg (w i • ·)
      (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum R.cover R.cover e z i)))).symm
  simp only [Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

private theorem belowVector_lift {z : ℝ × Over A} (hz : z.2 ∈ (regular : Set (Over A)))
    (w : Fin 4 → ℝ) : belowVector R (z.1, lift (proj z.2 : Bifold A)) w = belowVector R z w := by
  let u : Cover (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (ℝ × Bifold A) := z
  have h1 := isMatched_base u
  have h2 : R.cover.derivMatrix R.cover (move (base u)) (lift (proj u)) = 1 := by
    refine R.cover.eq_of_sum_smul_frame_eq (x := move (base u) (lift (proj u))) fun i => ?_
    refine (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum R.cover R.cover _ _ i).symm.trans
      ((R.mfderiv_frame i h1).trans ?_)
    simp [Matrix.one_apply]
  have h3 := belowVector_vecMul (R := R) (z := (z.1, lift (proj z.2 : Bifold A))) (θ := id)
    (e := move (base u)) (((contMDiffOn_move (base u)).contMDiffAt
      ((move (base u)).open_source.mem_nhds h1.1)).mdifferentiableAt (by simp)) ?_ ?_ ?_
        mdifferentiableAt_id w
  · have h4 : belowVector R (move (base u) (lift (proj u)))
        (w ᵥ* R.cover.derivMatrix R.cover (move (base u)) (lift (proj u))) =
          belowVector R (z.1, lift (proj z.2 : Bifold A)) w :=
      h3.trans (DFunLike.congr_fun mfderiv_id _)
    rw [h2, Matrix.vecMul_one, move_base] at h4
    exact h4.symm
  · exact lift_mem_regular_iff.2 hz
  · show (move (base u) (lift (proj u)) : ℝ × Over A).2 ∈ regular
    rwa [move_base]
  · filter_upwards [(move (base u)).open_source.mem_nhds h1.1] with y hy using proj_move _ hy

private theorem belowVector_injective {z : ℝ × Over A} (hz : z.2 ∈ (regular : Set (Over A))) :
    Function.Injective (belowVector R z) := fun v w h => by
  have h1 := isRegularPoint_place hz
  have h2 := ((atlas A).bijective_mfderiv _ _ h1.1 h1.2).1
    ((mfderiv_chart_place hz v).trans (h.trans (mfderiv_chart_place hz w).symm))
  exact Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2
    (det_placeMatrix_ne_zero (R := R) z).isUnit) (WithLp.toLp_injective 2 h2)

private theorem chart_eq_below {i : charts A} {x : Coord 4} (hx : x ∈ (atlas A).domain (none, i)) :
    (atlas A).chart (none, i) x = below (point i x) := by
  have h1 : (atlas A).chart (none, (point i x).2.index) = (atlas A).chart (none, i) :=
    congrArg (fun j : charts A => (atlas A).chart (none, (j : A.Index))) (Over.index_mk i _)
  exact (congrFun h1 x).symm.trans (congrArg _ (place_point hx).symm)

/-- Vector fields in the charts. -/
private theorem mfderiv_chart_point {i : charts A} {x : Coord 4}
    (hx : (atlas A).IsRegularPoint (none, i) x) (w : ℝ × Bifold A → Fin 4 → ℝ) :
    let m := (atlas A).chart (none, i) x
    mfderiv 𝓘(ℝ, Coord 4) (𝓘(ℝ, ℝ).prod I) ((atlas A).chart (none, i)) x
      (WithLp.toLp 2 (w m ᵥ* placeMatrix R (point i x))) =
        belowVector R (m.1, lift (X := Bifold A) m.2) (w m) := by
  have h1 : (atlas A).chart (none, (point i x).2.index) = (atlas A).chart (none, i) :=
    congrArg (fun j : charts A => (atlas A).chart (none, (j : A.Index))) (Over.index_mk i _)
  have h2 := chart_eq_below hx.1
  have h3 : (point i x).2 ∈ (regular : Set (Over A)) := by
    have h3 : spacePart x ∈ A.domain i := hx.1.2
    rw [mem_regular_iff, point, Over.index_mk, Over.coord_mk h3]
    exact isFree_map.1 hx.2
  let m : ℝ × M := below (point i x)
  have h4 := mfderiv_chart_place (R := R) h3 (w m)
  rw [h1, place_point hx.1, ← belowVector_lift h3] at h4
  rw [h2]
  exact h4

private theorem isFieldOver {w : ℝ × Bifold A → Fin 4 → ℝ} (hw : ∀ k z, z ∈ R.cover.source k →
    ContinuousAt (fun z : ℝ × Over A => R.cover.turn k z *ᵥ w (z.1, proj z.2)) z) :
    IsFieldOver (A := atlas A) (fun i : charts A => (none, (i : A.Index)))
      (fun m => belowVector R (m.1, lift (X := Bifold A) m.2) (w m))
      fun i x => WithLp.toLp 2 (w ((atlas A).chart (none, i) x) ᵥ* placeMatrix R (point i x)) where
  exists_chart m _ :=
    let z : ℝ × Over A := (m.1, lift (X := Bifold A) m.2)
    ⟨z.2.index, place z, place_mem z, below_lift (A := A) m⟩
  continuousAt {i x} hx := by
    have h1 := R.cover.mem_source_index (point i x)
    refine (PiLp.continuous_toLp 2 _).continuousAt.comp ?_
    refine ((continuous_fst.matrix_vecMul continuous_snd).continuousAt.comp
      (((hw _ _ h1).comp (continuousAt_point hx)).prodMk
        ((continuousAt_turn_mul_placeMatrix h1).comp (continuousAt_point hx)))).congr ?_
    filter_upwards [((atlas A).isOpen_domain (none, i)).mem_nhds hx] with y hy
    rw [chart_eq_below hy]
    exact (vecMul_placeMatrix _ _ _).symm
  mfderiv_chart hx := mfderiv_chart_point hx w

end Frames

/-- A diffeomorphism as a map of the product of the line and the bifold. -/
def productMap (A : BifoldAtlas 3 I M S)
    (θ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)) :
    OpenPartialHomeomorph (ℝ × Bifold A) (ℝ × Bifold A) :=
  θ.toHomeomorph.toOpenPartialHomeomorph

variable {R : MetricFrame (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (ℝ × Bifold A) 4}
  {θ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)}

open scoped Classical in
/-- The components of the image of the vector field with the components `w` under `θ`.  Over the
singular set they are `w`. -/
def pushField (R : MetricFrame (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (ℝ × Bifold A) 4)
    (θ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)) (w : ℝ × Bifold A → Fin 4 → ℝ)
    (q : ℝ × Bifold A) : Fin 4 → ℝ :=
  if h : (q.2 : M) ∉ S ∧ ∃ e, OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3))
    (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (productMap A θ) (θ.symm q) e then
      w (θ.symm q) ᵥ* R.cover.derivMatrix R.cover h.2.choose
        ((θ.symm q).1, lift (X := Bifold A) (θ.symm q).2) else w q

theorem pushField_of_mem {w : ℝ × Bifold A → Fin 4 → ℝ} {q : ℝ × M} (hq : q.2 ∈ S) :
    pushField R θ w q = w q := dif_neg fun h => h.1 hq

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

private theorem isLocalDiffeomorphAt_below {z : ℝ × Over A}
    (hz : z.2 ∈ (regular : Set (Over A))) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3))
      (𝓘(ℝ, ℝ).prod I) ∞ (below (A := A)) z :=
  have := FiniteDimensional.complete ℝ E
  Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ((isLocalDiffeomorph_place z).comp _ _
    (BifoldAtlas.isLocalDiffeomorphAt_chart (isRegularPoint_place hz))) (below_eventuallyEq z).symm

variable (hθS : ∀ q, q.2 ∈ S → θ q = q)
include hθS

omit [T2Space M] [LindelofSpace M] [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem apply_notMem {q : ℝ × M} (hq : q.2 ∉ S) : (θ q).2 ∉ S := fun h =>
  hq (θ.injective (hθS _ h) ▸ h)

/-- **Diffeomorphisms** which keep the points of the singular set lift at the other ones. -/
private theorem exists_isLift_productMap {q : ℝ × M} (hq : q.2 ∉ S) :
    ∃ e, OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3))
      (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (productMap A θ) q e := by
  let z : ℝ × Over A := (q.1, lift (X := Bifold A) q.2)
  let u : ℝ × Over A := ((θ q).1, lift (X := Bifold A) (θ q).2)
  have hz : below z = q := below_lift (A := A) q
  have hu : below u = θ q := below_lift (A := A) (θ q)
  have hzr : z.2 ∈ (regular : Set (Over A)) := (lift_mem_regular_iff_notMem _).2 hq
  have hur : u.2 ∈ (regular : Set (Over A)) :=
    (lift_mem_regular_iff_notMem _).2 (apply_notMem hθS hq)
  have h1 := isLocalDiffeomorphAt_below hzr
  have h2 := isLocalDiffeomorphAt_below hur
  have h3 := (h1.comp (g := θ) _ _ (θ.isLocalDiffeomorph _)).comp (g := h2.localInverse) _ _ (by
    rw [Function.comp_apply, hz, ← hu]
    exact h2.localInverse_isLocalDiffeomorphAt)
  refine exists_isLift (mem_univ _) h3 ?_
  have h5 : Tendsto (θ ∘ below) (𝓝 z) (𝓝 (θ q)) :=
    hz ▸ θ.continuous.continuousAt.tendsto.comp h1.contMDiffAt.continuousAt
  have h6 := h2.localInverse_eventuallyEq_right
  have h7 : Tendsto (h2.localInverse ∘ θ ∘ below) (𝓝 z) (𝓝 u) := by
    have h7 := h2.localInverse_contMDiffAt.continuousAt.tendsto
    rw [h2.localInverse_left_inv h2.localInverse_mem_target, hu] at h7
    exact h7.comp h5
  rw [hu] at h6
  have hr : IsOpen {y : ℝ × Over A | y.2 ∈ regular} := isOpen_regular.preimage continuous_snd
  filter_upwards [h5.eventually h6, h7.eventually (hr.mem_nhds hur), hr.mem_nhds hzr]
    with y h8 h9 h10
  exact ⟨h8, iff_of_true ⟨mem_univ _, h9⟩ ⟨mem_univ _, h10⟩⟩

/-- **The image of a vector field** at a regular point is given by the derivative of a lift. -/
theorem exists_pushField_eq (R : MetricFrame (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (ℝ × Bifold A) 4)
    {q : ℝ × M} (hq : q.2 ∉ S) :
    ∃ e, OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3))
      (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (productMap A θ) q e ∧ ∀ w,
        pushField R θ w (θ q) =
          w q ᵥ* R.cover.derivMatrix R.cover e (q.1, lift (X := Bifold A) q.2) := by
  have h1 := exists_isLift_productMap (A := A) hθS hq
  rw [← θ.symm_apply_apply q] at h1
  have h2 : ∃ e, OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3))
      (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (productMap A θ) (θ.symm (θ q)) e ∧ ∀ w,
        pushField R θ w (θ q) = w (θ.symm (θ q)) ᵥ* R.cover.derivMatrix R.cover e
          ((θ.symm (θ q)).1, lift (X := Bifold A) (θ.symm (θ q)).2) :=
    ⟨h1.choose, h1.choose_spec, fun w => dif_pos ⟨apply_notMem hθS hq, h1⟩⟩
  rwa [θ.symm_apply_apply] at h2

/-- The image of the vector below. -/
private theorem belowVector_pushField {q : ℝ × M} (hq : q.2 ∉ S) (w : ℝ × Bifold A → Fin 4 → ℝ) :
    belowVector R ((θ q).1, lift (X := Bifold A) (θ q).2) (pushField R θ w (θ q)) =
      mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) θ q
        (belowVector R (q.1, lift (X := Bifold A) q.2) (w q)) := by
  obtain ⟨e, he, h1⟩ := exists_pushField_eq hθS R hq
  let z : ℝ × Over A := (q.1, lift (X := Bifold A) q.2)
  have h2 : e z = ((θ q).1, lift (X := Bifold A) (θ q).2) := he.apply_lift
  have h3 : z.2 ∈ (regular : Set (Over A)) := (lift_mem_regular_iff_notMem _).2 hq
  have h4 := belowVector_vecMul (R := R) (z := z) (θ := θ)
    ((he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp)) h3
    (h2 ▸ (lift_mem_regular_iff_notMem _).2 (apply_notMem hθS hq))
    (eventually_of_mem (e.open_source.mem_nhds he.lift_mem_source) fun y hy => he.proj_apply hy)
    (θ.contMDiff.mdifferentiableAt (by simp)) (w q)
  rw [h2, below_lift (A := A) q] at h4
  rw [h1]
  exact h4

/-- Where the diffeomorphism is the identity, the image is the vector field itself. -/
theorem pushField_of_eventuallyEq {q : ℝ × M} (h : θ =ᶠ[𝓝 q] id)
    (w : ℝ × Bifold A → Fin 4 → ℝ) : pushField R θ w q = w q := by
  by_cases hq : q.2 ∈ S
  · exact pushField_of_mem hq
  refine belowVector_injective (z := (q.1, lift (X := Bifold A) q.2)) (R := R)
    ((lift_mem_regular_iff_notMem _).2 hq) ?_
  refine (congrArg (fun p : ℝ × M => belowVector R (p.1, lift (X := Bifold A) p.2)
    (pushField R θ w p)) h.self_of_nhds.symm).trans ((belowVector_pushField hθS hq w).trans ?_)
  exact DFunLike.congr_fun (h.mfderiv_eq.trans mfderiv_id) _

omit hθS in
/-- **The images of a vector field under an isotopy** are continuous at the singular points, in the
limits from the regular ones. -/
theorem continuousWithinAt_pushField (hA : ∀ p ∈ S, A.IsConicalAt p)
    (hS : ∀ p ∈ S, ∃ f : M → ℂ, (∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ f y ∧
      (f y = 0 ↔ y ∈ S)) ∧ Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) f p))
    {Θ : ℝ → (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod I) ∞
      fun q : ℝ × ℝ × M => Θ q.1 q.2) (hΘS : ∀ s q, q.2 ∈ S → Θ s q = q)
    {w : ℝ × Bifold A → Fin 4 → ℝ} (hw : ∀ k z, z ∈ R.cover.source k →
      ContinuousAt (fun z : ℝ × Over A => R.cover.turn k z *ᵥ w (z.1, proj z.2)) z)
    {k : R.cover.Index} {s₀ : ℝ} {z₀ : ℝ × Over A} (hz₀ : z₀ ∈ R.cover.source k) :
    ContinuousWithinAt (fun q : ℝ × ℝ × Over A => R.cover.turn k q.2 *ᵥ
      pushField R (Θ q.1) w (q.2.1, proj q.2.2)) (univ ×ˢ {z | z.2 ∈ (regular : Set (Over A))})
        (s₀, z₀) := by
  have h1 := (isFieldOver hw).continuousWithinAt (fun p hp => isConicalAt_atlas (hA _ hp.2)) ?_ hΘ
    (fun s y hy => hΘS s y hy.2) (i := z₀.2.index) (v' := fun s x => WithLp.toLp 2
      (pushField R (Θ s) w ((atlas A).chart (none, z₀.2.index) x) ᵥ*
        placeMatrix R (point z₀.2.index x))) ?_ ?_ (s₀ := s₀) (place_mem z₀)
  · set l := 𝓝[univ ×ˢ {z | z.2 ∈ (regular : Set (Over A))}] ((s₀, z₀) : ℝ × ℝ × Over A)
    have hs : Tendsto (fun q : ℝ × ℝ × Over A => q.2) l (𝓝 z₀) :=
      continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds
    have hi : ∀ᶠ q in l, q.2.2.index = z₀.2.index :=
      hs.eventually (((Over.isOpen_index_eq z₀.2.index).preimage continuous_snd).mem_nhds rfl)
    have h2 : Tendsto (fun q : ℝ × ℝ × Over A => (q.1, place q.2)) l
        (𝓝[univ ×ˢ {x | (atlas A).IsRegularPoint (none, z₀.2.index) x}] (s₀, place z₀)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuousAt_fst.tendsto.mono_left
        nhdsWithin_le_nhds).prodMk_nhds ((isLocalDiffeomorph_place z₀).contMDiffAt.continuousAt
          |>.tendsto.comp hs), ?_⟩
      filter_upwards [hi, self_mem_nhdsWithin] with q hq hq'
      exact ⟨mem_univ _, hq ▸ isRegularPoint_place hq'.2⟩
    have hd (z : ℝ × Over A) : (R.cover.turn k z * placeMatrix R z).det ≠ 0 := by
      rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 (R.cover.turn_mem k z)).2,
        one_mul]
      exact det_placeMatrix_ne_zero z
    have key (q : ℝ × ℝ × Over A) (hq : q.2.2.index = z₀.2.index) :
        (pushField R (Θ q.1) w ((atlas A).chart (none, z₀.2.index) (place q.2)) ᵥ*
          placeMatrix R (point z₀.2.index (place q.2))) ᵥ*
            (R.cover.turn k q.2 * placeMatrix R q.2)⁻¹ =
              R.cover.turn k q.2 *ᵥ pushField R (Θ q.1) w (q.2.1, proj q.2.2) := by
      rw [← hq, point_place, vecMul_placeMatrix k, Matrix.vecMul_vecMul,
        Matrix.mul_nonsing_inv _ (hd q.2).isUnit, Matrix.vecMul_one]
      rfl
    have h3 : Tendsto (fun q : ℝ × ℝ × Over A => (R.cover.turn k q.2 * placeMatrix R q.2)⁻¹) l
        (𝓝 (R.cover.turn k z₀ * placeMatrix R z₀)⁻¹) := by
      refine (continuousAt_matrix_inv _ ?_).tendsto.comp
        ((continuousAt_turn_mul_placeMatrix hz₀).tendsto.comp hs)
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hd z₀)
    rw [ContinuousWithinAt, ← key (s₀, z₀) rfl]
    refine (((continuous_fst.matrix_vecMul continuous_snd).tendsto _).comp
      ((((PiLp.continuous_ofLp 2 _).tendsto _).comp (h1.tendsto.comp h2)).prodMk_nhds h3)).congr' ?_
    filter_upwards [hi] with q hq using key q hq
  · rintro p ⟨-, hp⟩
    obtain ⟨f, hf, hfs⟩ := hS _ hp
    refine ⟨f ∘ Prod.snd, ?_, ?_⟩
    · filter_upwards [continuousAt_snd.eventually hf] with y hy
      exact ⟨hy.1.comp y contMDiffAt_snd, hy.2.trans (by simp)⟩
    · rw [mfderiv_comp p (hf.self_of_nhds.1.mdifferentiableAt (by simp))
        (mdifferentiableAt_snd (I := 𝓘(ℝ, ℝ))), mfderiv_snd]
      exact hfs.comp Prod.snd_surjective
  · intro s x hx
    refine (mfderiv_chart_point hx (pushField R (Θ s) w)).trans ?_
    have h1 := (GaugeAnalysis.isRegularPoint_iff hx.1).1 hx
    obtain ⟨q, hq⟩ : ∃ q, Θ s q = (atlas A).chart (none, z₀.2.index) x :=
      ⟨_, (Θ s).apply_symm_apply _⟩
    rw [← hq] at h1 ⊢
    rw [Diffeomorph.symm_apply_apply]
    exact belowVector_pushField (hΘS s) (fun h2 => h1 ⟨mem_univ _, by rwa [hΘS s q h2]⟩) w
  · intro s x hx hxS
    rw [pushField_of_mem hxS.2]

end FurtherProofs.Orbifold.Official
