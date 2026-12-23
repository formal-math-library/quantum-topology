/-
The ends at the fixed corners of an action.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.CassonGordon.Model.PolarBall
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Order.CompletePartialOrder

/-!
# Ends at fixed corners

Let a finite abelian group act on a compact 4-manifold, freely off finitely many fixed corners,
each with a chart in which it acts by one and the same orthogonal representation.  The space
induced from the complement of the corners has one end for each corner, with base the space
induced from the unit sphere.

## Main definitions and results

* `CassonGordon.CornerData`: the action with its corners.
-/

open Set Function Topology Metric Manifold Pointwise
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.CassonGordon

open _root_.CassonGordon
open FurtherProofs.RationalSurgery

/-- An action, free off fixed corners at which it is linear in charts. -/
structure CornerData (Γ P ι : Type) [CommGroup Γ] [TopologicalSpace P] [MulAction Γ P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] where
  /-- The charts at the corners. -/
  chart : ι → OpenPartialHomeomorph P (EuclideanSpace ℝ (Fin 4))
  /-- The charts are smooth. -/
  contMDiffOn_chart : ∀ q, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (chart q) (chart q).source
  /-- Their inverses are smooth. -/
  contMDiffOn_symm : ∀ q, ContMDiffOn (𝓡 4) (𝓡 4) ∞ (chart q).symm (chart q).target
  /-- The representation at the corners. -/
  rot : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
  /-- The corners. -/
  centre : ι → P
  /-- A corner is in its chart. -/
  centre_mem : ∀ q, centre q ∈ (chart q).source
  /-- A corner has coordinate zero. -/
  chart_centre : ∀ q, chart q (centre q) = 0
  /-- The domains of the charts are invariant. -/
  smul_mem : ∀ (h : Γ) (q : ι), ∀ x ∈ (chart q).source, h • x ∈ (chart q).source
  /-- The action in the charts. -/
  chart_smul : ∀ (h : Γ) (q : ι), ∀ x ∈ (chart q).source, chart q (h • x) = rot h (chart q x)
  /-- The domains of the charts are disjoint. -/
  disjoint : Pairwise fun q q' => Disjoint (chart q).source (chart q').source
  /-- A common radius. -/
  radius : ℝ
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The closed balls lie in the charts. -/
  closedBall_subset : ∀ q, closedBall 0 radius ⊆ (chart q).target
  /-- Off the corners the action is free. -/
  free : ∀ (h : Γ) (x : P), x ∉ range centre → h • x = x → h = 1

namespace CornerData

variable {Γ P ι : Type} [CommGroup Γ] [TopologicalSpace P] [T2Space P] [MulAction Γ P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] [Finite ι] (C : CornerData Γ P ι)

omit [T2Space P] [Finite ι] in
/-- The corners are fixed. -/
theorem smul_centre (h : Γ) (q : ι) : h • C.centre q = C.centre q :=
  (C.chart q).injOn (C.smul_mem h q _ (C.centre_mem q)) (C.centre_mem q)
    (by rw [C.chart_smul h q _ (C.centre_mem q), C.chart_centre, map_zero])

/-- The complement of the corners. -/
def puncture : TopologicalSpace.Opens P :=
  ⟨(range C.centre)ᶜ, (finite_range C.centre).isClosed.isOpen_compl⟩

/-- The complement of the corners as a space. -/
@[reducible] def Punctured : Type := ↥C.puncture

instance : MulAction Γ C.Punctured where
  smul h x := ⟨h • (x : P), fun ⟨q, e⟩ => x.2 ⟨q, by
    have h1 : h⁻¹ • C.centre q = (x : P) := by rw [e, inv_smul_smul]
    rwa [C.smul_centre] at h1⟩⟩
  one_smul x := Subtype.ext (one_smul Γ (x : P))
  mul_smul h h' x := Subtype.ext (mul_smul h h' (x : P))

instance : LocallyCompactSpace C.Punctured :=
  ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) C.Punctured

omit [T2Space P] [Finite ι] in
/-- A point of the punctured ball is in the target of the chart. -/
theorem mem_target (q : ι) (w : puncturedBall C.radius) :
    (w : EuclideanSpace ℝ (Fin 4)) ∈ (C.chart q).target :=
  C.closedBall_subset q (mem_closedBall_zero_iff.2 (norm_mem_Ioo w).2.le)

/-- The punctured ball at a corner. -/
def coord (q : ι) : C(puncturedBall C.radius, C.Punctured) where
  toFun w := ⟨(C.chart q).symm w, fun ⟨q', e⟩ => by
    have hs := (C.chart q).map_target (C.mem_target q w)
    rw [← e] at hs
    obtain rfl : q' = q := by_contra fun hne =>
      disjoint_left.1 (C.disjoint hne) (C.centre_mem q') hs
    have h1 : C.chart q' (C.centre q') = w := by rw [e, (C.chart q').right_inv (C.mem_target q' w)]
    rw [C.chart_centre] at h1
    exact (mem_puncturedBall.1 w.2).2 h1.symm⟩
  continuous_toFun := ((C.chart q).continuousOn_symm.comp_continuous continuous_subtype_val
    fun w => C.mem_target q w).subtype_mk _

/-- The coordinate of a point of the ball at a corner. -/
theorem chart_coord (q : ι) (w : puncturedBall C.radius) :
    C.chart q (C.coord q w) = (w : EuclideanSpace ℝ (Fin 4)) :=
  (C.chart q).right_inv (C.mem_target q w)

/-- A point of the ball at a corner lies in the chart. -/
theorem coord_mem (q : ι) (w : puncturedBall C.radius) :
    ((C.coord q w : C.Punctured) : P) ∈ (C.chart q).source :=
  (C.chart q).map_target (C.mem_target q w)

/-- The balls at the corners are embedded and disjoint. -/
theorem coord_eq_coord_iff {q q' : ι} {w w' : puncturedBall C.radius} :
    C.coord q w = C.coord q' w' ↔ q = q' ∧ w = w' := by
  refine ⟨fun e => ?_, fun ⟨h, h'⟩ => h ▸ h' ▸ rfl⟩
  obtain rfl : q = q' := by_contra fun hne =>
    disjoint_left.1 (C.disjoint hne) (C.coord_mem q w) (e ▸ C.coord_mem q' w')
  exact ⟨rfl, Subtype.ext (by rw [← C.chart_coord q w, e, C.chart_coord])⟩

/-- The ball at a corner is openly embedded. -/
theorem isOpenEmbedding_coord (q : ι) : IsOpenEmbedding (C.coord q) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (C.coord q).continuous
    (fun w w' e => (C.coord_eq_coord_iff.1 e).2) fun S hS => ?_
  refine isOpen_induced_iff.2 ⟨_, (C.chart q).isOpen_image_symm_of_subset_target
    ((puncturedBall C.radius).isOpen.isOpenMap_subtype_val S hS)
    (by rintro _ ⟨w, -, rfl⟩; exact C.mem_target q w), ?_⟩
  ext x
  exact ⟨fun ⟨_, ⟨w, hw, rfl⟩, e⟩ => ⟨w, hw, Subtype.ext e⟩,
    fun ⟨w, hw, e⟩ => ⟨_, ⟨w, hw, rfl⟩, congrArg Subtype.val e⟩⟩

section End

variable {G : Type} [CommGroup G]

variable [ContinuousConstSMul Γ P]

/-- The points of `P` in the shells at the corners at times in `s`. -/
def shell (s : Set ℝ) : Set P :=
  ⋃ q, (C.chart q).symm '' {w | ∃ t ∈ s, ‖w‖ = radiusAt C.radius (-t)}

omit [T2Space P] [Finite ι] [ContinuousConstSMul Γ P] in
/-- The shells of the times after `t` fill the balls. -/
theorem shell_Ioi_subset (t : ℝ) {x : P} (hx : x ∉ range C.centre)
    (h : x ∈ ⋃ q, (C.chart q).symm '' ball 0 (radiusAt C.radius (-t))) :
    x ∈ C.shell (Ioi t) := by
  obtain ⟨q, w, hw, rfl⟩ := mem_iUnion.1 h
  have hw' : ‖w‖ < radiusAt C.radius (-t) := mem_ball_zero_iff.1 hw
  have hr := radiusAt_mem_Ioo C.radius_pos (-t)
  have h0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => hx ⟨q, by
    rw [e, ← C.chart_centre q, (C.chart q).left_inv (C.centre_mem q)]⟩
  have hlog := radiusAt_log (r := C.radius) (ρ := ‖w‖) ⟨h0, hw'.trans hr.2⟩
  rw [← hlog] at hw'
  refine mem_iUnion.2 ⟨q, w, ⟨-Real.log (‖w‖ / (C.radius - ‖w‖)), ?_, ?_⟩, rfl⟩
  · have := (strictMono_radiusAt C.radius_pos).lt_iff_lt.1 hw'
    exact lt_neg_of_lt_neg this
  · rw [neg_neg, hlog]

variable [CompactSpace P] [Finite G]

omit [T2Space P] [Finite ι] [ContinuousConstSMul Γ P] [CompactSpace P] [Finite G] in
/-- The shells of the times from `t` on are the closed balls without their centres. -/
theorem mem_shell_Ici_iff (t : ℝ) {x : P} (hx : x ∉ range C.centre) :
    x ∈ C.shell (Ici t) ↔
      x ∈ ⋃ q, (C.chart q).symm '' closedBall 0 (radiusAt C.radius (-t)) := by
  constructor
  · intro hz
    obtain ⟨q, w, ⟨s, hs, hw⟩, e⟩ := mem_iUnion.1 hz
    refine mem_iUnion.2 ⟨q, w, mem_closedBall_zero_iff.2 (hw.trans_le ?_), e⟩
    exact (strictMono_radiusAt C.radius_pos).monotone (neg_le_neg hs)
  · intro hz
    obtain ⟨q, w, hw, e⟩ := mem_iUnion.1 hz
    have hw' := mem_closedBall_zero_iff.1 hw
    rcases hw'.eq_or_lt with h | h
    · exact mem_iUnion.2 ⟨q, w, ⟨t, le_refl t, h⟩, e⟩
    · obtain ⟨q', w', ⟨s, hs, hw''⟩, e'⟩ := mem_iUnion.1 (C.shell_Ioi_subset t hx
        (mem_iUnion.2 ⟨q, w, mem_ball_zero_iff.2 h, e⟩))
      exact mem_iUnion.2 ⟨q', w', ⟨s, (show s ∈ Ici t from (show t < s from hs).le), hw''⟩, e'⟩

end End

/-- The complement of the closed balls at the corners before the middle level. -/
def core : Set P :=
  (⋃ q, (C.chart q).symm '' closedBall 0 (radiusAt C.radius 0))ᶜ

/-- The core is open. -/
theorem isOpen_core : IsOpen C.core :=
  (isClosed_iUnion_of_finite fun q => ((isCompact_closedBall 0 _).image_of_continuousOn
    ((C.chart q).continuousOn_symm.mono ((closedBall_subset_closedBall
      (radiusAt_mem_Ioo C.radius_pos 0).2.le).trans (C.closedBall_subset
        q)))).isClosed).isOpen_compl

omit [T2Space P] [Finite ι] in
/-- The core misses the corners. -/
theorem not_mem_range_centre {x : P} (hx : x ∈ C.core) : x ∉ range C.centre := fun ⟨q, e⟩ =>
  hx (mem_iUnion.2 ⟨q, 0, mem_closedBall_self (radiusAt_mem_Ioo C.radius_pos 0).1.le, by
    rw [← C.chart_centre q, (C.chart q).left_inv (C.centre_mem q), e]⟩)

end CornerData

end FurtherProofs.RationalSurgery.CassonGordon
