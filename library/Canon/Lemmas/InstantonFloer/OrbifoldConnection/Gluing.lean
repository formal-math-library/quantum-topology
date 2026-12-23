/-
Bundles with SO(3) connection from their changes of frames and forms over an open cover.
-/
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.Frames
import Canon.Lemmas.Manifold.ChernWeil.FrameForms

/-!
# Gluing of bundles with connection

A vector bundle of rank three whose coordinate changes are rotations is an oriented Euclidean
bundle.  Skew forms in its frames, which the coordinate changes carry into each other, are an
`SO(3)` connection on it.

## Main definitions

* `InstantonWeb.SO3Connection.ofFrameForms`: the bundle with connection.
* `InstantonWeb.SO3Connection.coreFrame`: its frames.
-/

open scoped Manifold ContDiff Topology
open Bundle Set ChernWeil

noncomputable section

namespace InstantonWeb.SO3Connection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {ι : Type*} {Z : VectorBundleCore ℝ N (EuclideanSpace ℝ (Fin 3)) ι} {a b : ι} {p : N}

variable (Z) in
/-- The coordinate changes of the bundle are rotations. -/
class IsRotational : Prop where
  /-- The changes are rotations. -/
  isRotation : ∀ a b p, p ∈ Z.baseSet a → p ∈ Z.baseSet b → IsRotation (Z.coordChange a b p)

/-- The fibres are normed. -/
local instance (p : N) : NormedAddCommGroup (Z.Fiber p) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 3)))

/-- The fibres are Euclidean. -/
local instance (p : N) : InnerProductSpace ℝ (Z.Fiber p) :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 3)))

/-- The trivialisations of the frames. -/
local instance (a : ι) : MemTrivializationAtlas (Z.localTriv a) := ⟨⟨a, rfl⟩⟩

variable [IsRotational Z]

/-- The inner product in coordinates. -/
theorem inner_coordinate (σ τ : ∀ p, Z.Fiber p) (ha : p ∈ Z.baseSet a) :
    inner ℝ (FrameForms.coordinate a σ p) (FrameForms.coordinate a τ p) = inner ℝ (σ p) (τ p) :=
  (IsRotational.isRotation _ a p (Z.mem_baseSet_at p) ha).toIsometry.inner_map_map (σ p) (τ p)

/-- The metric is smooth. -/
instance : IsContMDiffRiemannianBundle J ∞ (EuclideanSpace ℝ (Fin 3)) Z.Fiber := by
  let g : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ
  refine ⟨fun _ => g, fun x => ?_, fun x v w => rfl⟩
  refine (contMDiffAt_section x).2 ((contMDiffAt_const (c := g)).congr_of_eventuallyEq ?_)
  filter_upwards [(Z.isOpen_baseSet _).mem_nhds (Z.mem_baseSet_at x)] with y hy
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  rw [hom_trivializationAt_apply]
  refine (inCoordinates_apply_eq₂ hy hy (mem_univ y)).trans ?_
  have hs (v : EuclideanSpace ℝ (Fin 3)) :
      (trivializationAt (EuclideanSpace ℝ (Fin 3)) Z.Fiber x).symm y v =
      Z.coordChange (Z.indexAt x) (Z.indexAt y) y v := Z.localTriv_symm_apply (Z.indexAt x) hy v
  rw [hs, hs]
  refine Eq.trans (b := g (Z.coordChange (Z.indexAt x) (Z.indexAt y) y v)
    (Z.coordChange (Z.indexAt x) (Z.indexAt y) y w)) (by simp; rfl)
    ((IsRotational.isRotation _ _ y hy (Z.mem_baseSet_at y)).toIsometry.inner_map_map v w)

variable [IsManifold J ∞ N] [Z.IsContMDiff J ∞] {A : FrameForms J Z}

/-- The connection with skew forms preserves the metric. -/
theorem isMetricCompatible_connection (hA : ∀ a p v, star (A.form a p v) = -A.form a p v) :
    A.connection.IsMetricCompatible := by
  refine (CovariantDerivative.isMetricCompatible_iff _).2 fun {x X σ τ} hX hσ hτ => ?_
  have hi := Z.mem_baseSet_at x
  let s := FrameForms.coordinate (Z.indexAt x) σ
  let t := FrameForms.coordinate (Z.indexAt x) τ
  have h1 := mvfderiv_inner (FrameForms.mdifferentiableAt_coordinate hσ hi)
    (FrameForms.mdifferentiableAt_coordinate hτ hi) (X x)
  have h2 : (fun y => inner ℝ (σ y) (τ y)) =ᶠ[𝓝 x] fun y => inner ℝ (s y) (t y) := by
    filter_upwards [(Z.isOpen_baseSet _).mem_nhds hi] with y hy using (inner_coordinate σ τ hy).symm
  have h3 := inner_add_inner_of_skew (hA (Z.indexAt x) x (X x)) (s x) (t x)
  have h4 : inner ℝ (A.connection σ x (X x)) (τ x) + inner ℝ (σ x) (A.connection τ x (X x)) =
      inner ℝ (mvfderiv J s x (X x) + A.form (Z.indexAt x) x (X x) (s x) :
          EuclideanSpace ℝ (Fin 3)) (t x) +
        inner ℝ (s x) (mvfderiv J t x (X x) + A.form (Z.indexAt x) x (X x) (t x) :
          EuclideanSpace ℝ (Fin 3)) :=
    congrArg₂ (fun v w : EuclideanSpace ℝ (Fin 3) =>
        inner ℝ (A.connection σ x (X x) : EuclideanSpace ℝ (Fin 3)) v +
          inner ℝ w (A.connection τ x (X x) : EuclideanSpace ℝ (Fin 3)))
      (FrameForms.coordinate_indexAt (σ := τ)).symm
      (FrameForms.coordinate_indexAt (σ := σ)).symm
  refine (DFunLike.congr_fun h2.mfderiv_eq (X x)).trans (h1.trans (Eq.trans ?_ h4.symm))
  rw [inner_add_left, inner_add_right, add_add_add_comm, h3, add_zero]

variable (Z) in
open Classical in
/-- The frames. -/
def coreFrame (a : ι) (q : N) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] Z.Fiber q :=
  if h : q ∈ Z.baseSet a then
    (IsRotational.isRotation a (Z.indexAt q) q h (Z.mem_baseSet_at q)).toIsometry
  else LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))

omit [ChartedSpace H N] [IsManifold J ∞ N] [Z.IsContMDiff J ∞] in
/-- The frames in the bundle. -/
theorem coreFrame_eq (ha : p ∈ Z.baseSet a) : coreFrame Z a p =
    (IsRotational.isRotation a (Z.indexAt p) p ha (Z.mem_baseSet_at p)).toIsometry :=
  dif_pos ha

/-- The vectors of the frames. -/
theorem coreFrame_apply (ha : p ∈ Z.baseSet a) (u : EuclideanSpace ℝ (Fin 3)) :
    coreFrame Z a p u = FrameForms.constantSection a u p :=
  congrArg (fun T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) => T u)
    (coreFrame_eq ha)

/-- The changes of frames. -/
theorem coreFrame_coordChange (ha : p ∈ Z.baseSet a) (hb : p ∈ Z.baseSet b)
    (u : EuclideanSpace ℝ (Fin 3)) :
    coreFrame Z b p (Z.coordChange a b p u) = coreFrame Z a p u := by
  rw [coreFrame_apply ha, coreFrame_apply hb]
  exact Z.coordChange_comp a b _ p ⟨⟨ha, hb⟩, Z.mem_baseSet_at p⟩ u

omit [IsManifold J ∞ N] in
/-- The frames are smooth. -/
theorem contMDiffAt_coreFrame (ha : p ∈ Z.baseSet a) (u : EuclideanSpace ℝ (Fin 3)) :
    ContMDiffAt J (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun q => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) q (coreFrame Z a q u)) p := by
  have hN := (Z.isOpen_baseSet a).mem_nhds ha
  refine ((FrameForms.contMDiffOn_constantSection u).contMDiffAt hN).congr_of_eventuallyEq ?_
  filter_upwards [hN] with q hq using congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) q)
    (coreFrame_apply hq u)

/-- The frames are positive. -/
theorem map_coreFrame (ha : p ∈ Z.baseSet a) :
    Orientation.map (Fin 3) (coreFrame Z a p).toLinearEquiv standardOrientation =
      standardOrientation := by
  exact (congrArg (fun T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) =>
    Orientation.map (Fin 3) T.toLinearEquiv
    standardOrientation) (coreFrame_eq ha)).trans (IsRotation.map_toIsometry _)

variable (A) in
/-- The bundle with connection that has given coordinate changes and forms in the frames. -/
def ofFrameForms [FiniteDimensional ℝ E] (hA : ∀ a p v, star (A.form a p v) = -A.form a p v) :
    SO3Connection J N where
  Fibre := Z.Fiber
  orientation _ := standardOrientation
  exists_frame p := ⟨coreFrame Z (Z.indexAt p), by
    filter_upwards [(Z.isOpen_baseSet _).mem_nhds (Z.mem_baseSet_at p)] with q hq
    exact ⟨contMDiffAt_coreFrame hq, map_coreFrame hq⟩⟩
  cov := A.connection
  contMDiff_cov := A.contMDiff_connection
  isMetricCompatible := isMetricCompatible_connection hA

/-- The derivatives of the frames. -/
theorem connection_coreFrame (ha : p ∈ Z.baseSet a) (u : EuclideanSpace ℝ (Fin 3))
    (v : TangentSpace J p) :
    A.connection (fun q => coreFrame Z a q u) p v = coreFrame Z a p (A.form a p v u) := by
  have h1 : FrameForms.coordinate a (fun q => coreFrame Z a q u) =ᶠ[𝓝 p] fun _ => u := by
    filter_upwards [(Z.isOpen_baseSet a).mem_nhds ha] with q hq
    exact (congrArg (Z.coordChange (Z.indexAt q) a q) (coreFrame_apply hq u)).trans
      (FrameForms.coordinate_constantSection hq u)
  have h2 : A.localDeriv a (fun q => coreFrame Z a q u) p v = A.form a p v u :=
    (congrArg₂ (fun y z : EuclideanSpace ℝ (Fin 3) => y + z)
      ((DFunLike.congr_fun h1.mfderiv_eq v).trans (mvfderiv_const_apply u p v))
        (congrArg (A.form a p v) h1.self_of_nhds)).trans (zero_add _)
  have h3 := (A.coordinate_connection ((contMDiffAt_coreFrame ha u).mdifferentiableAt (by simp))
    ha v).trans h2
  rw [coreFrame_apply ha, ← h3]
  have hp := Z.mem_baseSet_at p
  exact ((Z.coordChange_comp _ a _ p ⟨⟨hp, ha⟩, hp⟩ _).trans (Z.coordChange_self _ p hp _)).symm

end InstantonWeb.SO3Connection

end
