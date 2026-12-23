/-
The circle valued cocycle of a marking along a parallel section of a flat connection.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.Frames
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The reduction of a marking along a parallel section

Off the curve of the marking data and where a parallel section of a flat connection does not
vanish, the changes between axis frames through the quaternions of the marking commute with the
axis: they are a locally constant cocycle with values in the circle.  The squares of the changes do
not depend on the quaternions and are defined across the curve too.  Near a point of the curve the
cocycle is not the coboundary of locally constant functions with these squares, as the marking
would then be the restriction of a lift across the curve.

## Main definitions

* `GaugeAnalysis.FlatSection`: a parallel section of a flat connection.
* `GaugeAnalysis.FlatSection.change`: the cocycle of the marking.
* `GaugeAnalysis.FlatSection.squareChange`: the squares of the changes of frames.

## Main results

* `GaugeAnalysis.FlatSection.not_exists_trivialisation`: the obstruction across the curve.
-/

noncomputable section

namespace GaugeAnalysis

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision.ParallelFrame

/-! ### The circle of the first axis -/

/-- The point of the unit circle with the coordinates of a quaternion on `1` and the first axis. -/
def axisCircle (q : ℍ[ℝ]) : Circle :=
  if h : ‖(⟨q.re, q.imI⟩ : ℂ)‖ = 1 then ⟨⟨q.re, q.imI⟩, mem_sphere_zero_iff_norm.2 h⟩ else 1

/-- The quaternion of a point of the unit circle. -/
def axisQuat (z : Circle) : ℍ[ℝ] := ((z : ℂ).re : ℍ[ℝ]) + (z : ℂ).im • axisUnit

/-- The components of such a quaternion. -/
theorem axisQuat_components (z : Circle) : (axisQuat z).re = (z : ℂ).re ∧
    (axisQuat z).imI = (z : ℂ).im ∧ (axisQuat z).imJ = 0 ∧ (axisQuat z).imK = 0 := by
  simp [axisQuat, axisUnit, im_re, im_imI, im_imJ, im_imK]

/-- It is a unit. -/
theorem norm_axisQuat (z : Circle) : ‖axisQuat z‖ = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := axisQuat_components z
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← Quaternion.normSq_eq_norm_mul_self,
    Quaternion.normSq_def', h0, h1, h2, h3]
  have := Circle.normSq_coe z
  rw [Complex.normSq_apply] at this
  nlinarith

/-- The coordinates of the product. -/
theorem axisQuat_mul (z w : Circle) : axisQuat (z * w) = axisQuat z * axisQuat w := by
  obtain ⟨a0, a1, a2, a3⟩ := axisQuat_components z
  obtain ⟨b0, b1, b2, b3⟩ := axisQuat_components w
  obtain ⟨c0, c1, c2, c3⟩ := axisQuat_components (z * w)
  ext <;> simp [a0, a1, a2, a3, b0, b1, b2, b3, c0, c1, c2, c3, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

/-- A unit quaternion that commutes with the axis comes from its point of the circle. -/
theorem axisQuat_axisCircle {q : ℍ[ℝ]} (hn : ‖q‖ = 1) (hc : q * axisUnit = axisUnit * q) :
    axisQuat (axisCircle q) = q := by
  obtain ⟨hj, hk⟩ := imJ_imK_of_commute_axis hc
  have h : ‖(⟨q.re, q.imI⟩ : ℂ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def', hn, hj, hk] at this
    simp only [one_pow]
    nlinarith
  rw [show axisCircle q = ⟨⟨q.re, q.imI⟩, mem_sphere_zero_iff_norm.2 h⟩ from dif_pos h]
  obtain ⟨h0, h1, h2, h3⟩ := axisQuat_components ⟨⟨q.re, q.imI⟩, mem_sphere_zero_iff_norm.2 h⟩
  ext
  · exact h0
  · exact h1
  · exact h2.trans hj.symm
  · exact h3.trans hk.symm

/-- The quaternion determines the point of the circle. -/
theorem axisQuat_injective : Function.Injective axisQuat := fun z w h => by
  obtain ⟨a0, a1, -, -⟩ := axisQuat_components z
  obtain ⟨b0, b1, -, -⟩ := axisQuat_components w
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [← a0, h, b0]
  · rw [← a1, h, b1]

/-- The quaternion of a half turn. -/
theorem axisQuat_exp_pi : axisQuat (Circle.exp π) = -1 := by
  obtain ⟨h0, h1, h2, h3⟩ := axisQuat_components (Circle.exp π)
  have he : ((Circle.exp π : Circle) : ℂ) = -1 := by rw [Circle.coe_exp, Complex.exp_pi_mul_I]
  ext <;> simp [h0, h1, h2, h3, he]

/-- Two points of the circle with equal squares have quaternions equal up to sign. -/
theorem axisQuat_eq_or_neg {z w : Circle} (h : z * z = w * w) :
    axisQuat z = axisQuat w ∨ axisQuat z = -axisQuat w := by
  obtain ⟨a0, a1, a2, a3⟩ := axisQuat_components z
  obtain ⟨b0, b1, b2, b3⟩ := axisQuat_components w
  rcases mul_self_eq_mul_self_iff.1
    (show (z : ℂ) * z = w * w by rw [← Circle.coe_mul, h, Circle.coe_mul]) with e | e
  · exact Or.inl (congrArg axisQuat (Circle.ext e))
  · right
    ext <;> simp [a0, a1, a2, a3, b0, b1, b2, b3, e]

/-- The square of the point of the circle does not see a sign. -/
theorem axisCircle_sq_of_eq_or_neg {p q : ℍ[ℝ]} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hpc : p * axisUnit = axisUnit * p) (hqc : q * axisUnit = axisUnit * q)
    (h : p = q ∨ p = -q) : axisCircle p * axisCircle p = axisCircle q * axisCircle q := by
  refine axisQuat_injective ?_
  rw [axisQuat_mul, axisQuat_mul, axisQuat_axisCircle hp hpc, axisQuat_axisCircle hq hqc]
  rcases h with rfl | rfl <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {w : Set M}

/-- Without singular points every point of a chart is free. -/
theorem isRegularPoint_of_mem {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    A.IsRegularPoint i x :=
  ⟨hx, not_not.1 fun h => (A.chart_mem_iff i x hx).2 h⟩

variable {c : MarkedConnection A univ w}

variable (c) in
include c in
/-- The complement of the curve of the marking data is open. -/
theorem isOpen_compl_curve : IsOpen wᶜ := by
  refine isOpen_iff_mem_nhds.2 fun m hm => ?_
  obtain ⟨p, hp, x, hx, rfl⟩ := c.spin.exists_piece m ⟨trivial, by simpa using hm⟩
  obtain ⟨hpo, hpm⟩ := c.spin.isOpen_piece p hp
  refine Filter.mem_of_superset ((A.isOpen_image p.1 p.2 hpo fun y hy => (hpm y hy).1.1).mem_nhds
    (mem_image_of_mem _ hx)) ?_
  rintro _ ⟨y, hy, rfl⟩
  simpa using (hpm y hy).2.2

/-- A parallel section of the adjoint bundle of a flat marked connection. -/
structure FlatSection (c : MarkedConnection A univ w) where
  /-- The section. -/
  toSection : FrameZeroForm A
  /-- It is a section. -/
  isZeroForm : c.bundle.IsZeroForm toSection
  /-- It is parallel. -/
  parallel : ∀ i, ∀ x ∈ A.domain i, ∀ μ, covDeriv c.form toSection i x μ = 0
  /-- The connection is flat. -/
  flat : ∀ i, ∀ x ∈ A.domain i, ∀ μ ν, curvature c.form i x μ ν = 0

variable (σ : FlatSection c)

namespace FlatSection

/-- The axis frames of the section. -/
abbrev Frame : Type := AxisFrame c.form σ.toSection

/-- An axis frame inside a piece of the marking. -/
structure PieceFrame where
  /-- The piece. -/
  piece : A.Index × Set (Coord 3)
  /-- It is a piece of the marking. -/
  piece_mem : piece ∈ c.spin.pieces
  /-- The frame. -/
  frame : σ.Frame
  /-- The frame is in the chart of the piece. -/
  index_eq : frame.index = piece.1
  /-- It lies in the piece. -/
  dom_subset : frame.dom ⊆ piece.2

variable {σ}

/-- The set of points over which a frame is defined. -/
def frameSet (k : σ.Frame) : Set M := A.chart k.index '' k.dom

/-- The point of a frame over a point. -/
def point (k : σ.Frame) (m : M) : Coord 3 := Function.invFunOn (A.chart k.index) k.dom m

/-- It lies in the frame over the point. -/
theorem point_spec {k : σ.Frame} {m : M} (h : m ∈ frameSet k) :
    point k m ∈ k.dom ∧ A.chart k.index (point k m) = m :=
  ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩

/-- It is the only such point. -/
theorem point_eq {k : σ.Frame} {x : Coord 3} (hx : x ∈ k.dom) :
    point k (A.chart k.index x) = x :=
  k.injOn_chart (point_spec (mem_image_of_mem _ hx)).1 hx (point_spec (mem_image_of_mem _ hx)).2

/-- Frames are defined over open sets. -/
theorem isOpen_frameSet (k : σ.Frame) : IsOpen (frameSet k) :=
  A.isOpen_image _ _ k.isOpen_dom k.subset_domain

/-- A point of a frame is free. -/
theorem isRegularPoint_dom {k : σ.Frame} {x : Coord 3} (hx : x ∈ k.dom) :
    A.IsRegularPoint k.index x :=
  isRegularPoint_of_mem (k.subset_domain hx)

variable (σ) in
/-- The points at which the section does not vanish. -/
def support : Set M := {m | ∃ i, ∃ x ∈ A.domain i, A.chart i x = m ∧ σ.toSection i x ≠ 0}

/-- The section vanishes at no representative of a point of its support. -/
theorem ne_zero_of_mem_support {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (h : A.chart i x ∈ σ.support) : σ.toSection i x ≠ 0 := by
  obtain ⟨j, y, hy, he, hne⟩ := h
  exact section_ne_zero σ.isZeroForm (isRegularPoint_of_mem hy) (isRegularPoint_of_mem hx) he hne

variable (σ) in
/-- The support is open. -/
theorem isOpen_support : IsOpen σ.support := by
  have h : σ.support = ⋃ i, A.chart i '' (A.domain i ∩ σ.toSection i ⁻¹' {0}ᶜ) := by
    ext m
    simp only [support, mem_ofPred_eq, mem_iUnion, mem_image, mem_inter_iff, mem_preimage,
      mem_compl_iff, mem_singleton_iff]
    exact exists_congr fun i => exists_congr fun x => by tauto
  rw [h]
  exact isOpen_iUnion fun i => A.isOpen_image i _
    ((σ.isZeroForm.1 i).continuousOn.isOpen_inter_preimage (A.isOpen_domain i) isOpen_compl_singleton)
    inter_subset_left

/-- Near each representative of a point of the support there is a frame. -/
theorem exists_frame {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i)
    (h : A.chart i x ∈ σ.support) {W : Set (Coord 3)} (hW : W ∈ 𝓝 x) :
    ∃ k : σ.Frame, k.index = i ∧ x ∈ k.dom ∧ k.dom ⊆ W :=
  exists_axisFrame c.isConnection (σ.flat i) σ.isZeroForm (σ.parallel i) (isRegularPoint_of_mem hx)
    (ne_zero_of_mem_support hx h) hW

/-- At each point of a piece over the support there is a frame in the piece. -/
theorem exists_pieceFrame {p : A.Index × Set (Coord 3)} (hp : p ∈ c.spin.pieces) {x : Coord 3}
    (hx : x ∈ p.2) (h : A.chart p.1 x ∈ σ.support) :
    ∃ k : σ.PieceFrame, k.piece = p ∧ x ∈ k.frame.dom := by
  obtain ⟨k, hk, hxk, hkW⟩ := exists_frame ((c.spin.isOpen_piece p hp).2 x hx).1.1 h
    ((c.spin.isOpen_piece p hp).1.mem_nhds hx)
  exact ⟨⟨p, hp, k, hk, hkW⟩, rfl, hxk⟩

/-! ### The cocycle of the marking -/

/-- The change between two frames in pieces, through the quaternion of the marking. -/
def changeQuat (a b : σ.PieceFrame) (m : M) : ℍ[ℝ] :=
  a.frame.twist b.frame (c.spin.lift a.piece b.piece (point a.frame m) (point b.frame m))
    (point a.frame m) (point b.frame m)

/-- The cocycle of the marking. -/
def change (a b : σ.PieceFrame) (m : M) : Additive Circle :=
  Additive.ofMul (axisCircle (changeQuat a b m))

/-- The quaternion of the marking between two frames lies over the change of frames. -/
theorem liftsRotation_marking {a b : σ.PieceFrame} {m : M} (ha : m ∈ frameSet a.frame)
    (hb : m ∈ frameSet b.frame) :
    LiftsRotation (c.spin.lift a.piece b.piece (point a.frame m) (point b.frame m))
      (c.bundle.transition a.frame.index b.frame.index (point a.frame m) (point b.frame m)) := by
  obtain ⟨hxa, hea⟩ := point_spec ha
  obtain ⟨hxb, heb⟩ := point_spec hb
  rw [a.index_eq, b.index_eq]
  exact c.spin.liftsRotation _ a.piece_mem _ b.piece_mem _ (a.dom_subset hxa) _
    (b.dom_subset hxb) (by rw [← a.index_eq, ← b.index_eq, hea, heb])

/-- The change is a unit that commutes with the axis. -/
theorem changeQuat_spec {a b : σ.PieceFrame} {m : M} (ha : m ∈ frameSet a.frame)
    (hb : m ∈ frameSet b.frame) :
    ‖changeQuat a b m‖ = 1 ∧ changeQuat a b m * axisUnit = axisUnit * changeQuat a b m := by
  obtain ⟨hxa, hea⟩ := point_spec ha
  obtain ⟨hxb, heb⟩ := point_spec hb
  exact ⟨AxisFrame.norm_twist hxa hxb (liftsRotation_marking ha hb).1,
    AxisFrame.twist_commute_axis σ.isZeroForm hxa hxb (isRegularPoint_dom hxa).2
      (hea.trans heb.symm) (liftsRotation_marking ha hb)⟩

/-- The quaternion of the cocycle is the change. -/
theorem axisQuat_change {a b : σ.PieceFrame} {m : M} (ha : m ∈ frameSet a.frame)
    (hb : m ∈ frameSet b.frame) : axisQuat (change a b m).toMul = changeQuat a b m :=
  axisQuat_axisCircle (changeQuat_spec ha hb).1 (changeQuat_spec ha hb).2

/-- The cocycle law. -/
theorem change_comp {a b d : σ.PieceFrame} {m : M} (ha : m ∈ frameSet a.frame)
    (hb : m ∈ frameSet b.frame) (hd : m ∈ frameSet d.frame) :
    change b d m + change a b m = change a d m := by
  refine Additive.toMul.injective (axisQuat_injective ?_)
  rw [toMul_add, axisQuat_mul, axisQuat_change hb hd, axisQuat_change ha hb, axisQuat_change ha hd]
  obtain ⟨hxa, hea⟩ := point_spec ha
  obtain ⟨hxb, heb⟩ := point_spec hb
  obtain ⟨hxd, hed⟩ := point_spec hd
  have hlaw := c.spin.lift_comp _ a.piece_mem _ b.piece_mem _ d.piece_mem _ (a.dom_subset hxa) _
    (b.dom_subset hxb) _ (d.dom_subset hxd) (by rw [← a.index_eq, ← b.index_eq, hea, heb])
    (by rw [← b.index_eq, ← d.index_eq, heb, hed])
  rw [changeQuat, changeQuat, changeQuat, AxisFrame.twist, AxisFrame.twist, AxisFrame.twist,
    ← hlaw]
  simp only [mul_assoc]
  rw [← mul_assoc (star (b.frame.gauge (point b.frame m))),
    (unit_mul_star (b.frame.isFlat _ hxb).1).2, one_mul]

/-- A change of charts between frames near a point of both, on a ball. -/
theorem exists_lift_ball {k l : σ.Frame} {m : M} (hk : m ∈ frameSet k) (hl : m ∈ frameSet l) :
    ∃ r > 0, ∃ (U : Set (Coord 3)) (ψ : Coord 3 → Coord 3), A.IsLift k.index l.index U ψ ∧
      ball (point k m) r ⊆ U ∩ k.dom ∧
      ∀ x ∈ ball (point k m) r, ψ x ∈ l.dom ∧ point k (A.chart k.index x) = x ∧
        point l (A.chart k.index x) = ψ x := by
  obtain ⟨hxk, hek⟩ := point_spec hk
  obtain ⟨hxl, hel⟩ := point_spec hl
  obtain ⟨U, ψ, hU, hxU, hUi, hψx, hψj, hψ, hch⟩ := A.exists_lift k.index l.index _
    (k.subset_domain hxk) _ (l.subset_domain hxl) (hek.trans hel.symm)
  have hnh : U ∩ k.dom ∩ ψ ⁻¹' l.dom ∈ 𝓝 (point k m) :=
    inter_mem (inter_mem (hU.mem_nhds hxU) (k.isOpen_dom.mem_nhds hxk))
      ((hψ.continuousOn.continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds
        (l.isOpen_dom.mem_nhds (hψx ▸ hxl)))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hnh
  refine ⟨r, hr, U, ψ, ⟨hU, hUi, hψj, hψ, hch⟩, fun x hx => (hsub hx).1, fun x hx =>
    ⟨(hsub hx).2, point_eq (hsub hx).1.2, ?_⟩⟩
  rw [← hch x (hsub hx).1.1]
  exact point_eq (hsub hx).2

/-- The cocycle is locally constant. -/
theorem eventually_change_eq {a b : σ.PieceFrame} {m : M} (ha : m ∈ frameSet a.frame)
    (hb : m ∈ frameSet b.frame) : ∀ᶠ z in 𝓝 m, change a b z = change a b m := by
  obtain ⟨r, hr, U, ψ, hl, hsub, hψ⟩ := exists_lift_ball ha hb
  set x₀ := point a.frame m with hx₀
  have he₀ := (point_spec ha).2
  refine Filter.mem_of_superset ((A.isOpen_image a.frame.index _ isOpen_ball
    fun x hx => hl.2.1 (hsub hx).1).mem_nhds ⟨x₀, mem_ball_self hr, he₀⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hq : ∀ t ∈ ball x₀ r, LiftsRotation (c.spin.lift a.piece b.piece t (ψ t))
      (c.bundle.transition a.frame.index b.frame.index t (ψ t)) := fun t ht => by
    have h := liftsRotation_marking (a := a) (b := b) (m := A.chart a.frame.index t)
      (mem_image_of_mem _ (hsub ht).2) ⟨ψ t, (hψ t ht).1, hl.2.2.2.2 t (hsub ht).1⟩
    rwa [(hψ t ht).2.1, (hψ t ht).2.2] at h
  have hqc : ContinuousOn (fun t => c.spin.lift a.piece b.piece t (ψ t)) (ball x₀ r) :=
    (c.spin.continuousOn_lift _ a.piece_mem _ b.piece_mem U ψ
      (by rw [← a.index_eq, ← b.index_eq]; exact hl)).mono fun t ht =>
        ⟨⟨(hsub ht).1, a.dom_subset (hsub ht).2⟩, b.dom_subset (hψ t ht).1⟩
  have key := AxisFrame.twist_const (u := σ.toSection) c.isConnection hl isOpen_ball
    (convex_ball x₀ r).isPreconnected (fun t ht => ⟨(hsub ht).1, (hsub ht).2, (hψ t ht).1,
      (isRegularPoint_dom (hsub ht).2).2⟩) hq hqc hx (mem_ball_self hr)
  have hpb : point b.frame m = ψ x₀ := by
    have := (hψ x₀ (mem_ball_self hr)).2.2
    rwa [he₀] at this
  show change a b (A.chart a.frame.index x) = change a b m
  rw [change, change, changeQuat, changeQuat, (hψ x hx).2.1, (hψ x hx).2.2, hpb, ← hx₀, key]

/-! ### The squares of the changes of frames -/

/-- A quaternion over the change of frames of the bundle, chosen where there is one. -/
def chosenQuat (k l : σ.Frame) (x y : Coord 3) : ℍ[ℝ] :=
  Classical.epsilon fun q => LiftsRotation q (c.bundle.transition k.index l.index x y)

/-- The square of the change between two frames. -/
def squareChange (k l : σ.Frame) (m : M) : Additive Circle :=
  2 • Additive.ofMul (axisCircle
    (k.twist l (chosenQuat k l (point k m) (point l m)) (point k m) (point l m)))

/-- The chosen quaternion lies over the change of frames. -/
theorem chosenQuat_spec {k l : σ.Frame} {m : M} (hk : m ∈ frameSet k) (hl : m ∈ frameSet l) :
    LiftsRotation (chosenQuat k l (point k m) (point l m))
      (c.bundle.transition k.index l.index (point k m) (point l m)) :=
  Classical.epsilon_spec (exists_lifts (c.bundle.isRotation _ _ _ _
    (isRegularPoint_dom (point_spec hk).1) (isRegularPoint_dom (point_spec hl).1)
    ((point_spec hk).2.trans (point_spec hl).2.symm)))

/-- Any quaternion over the change of frames gives the square. -/
theorem squareChange_eq {k l : σ.Frame} {m : M} (hk : m ∈ frameSet k) (hl : m ∈ frameSet l)
    {q : ℍ[ℝ]} (hq : LiftsRotation q (c.bundle.transition k.index l.index (point k m) (point l m))) :
    squareChange k l m =
      2 • Additive.ofMul (axisCircle (k.twist l q (point k m) (point l m))) := by
  obtain ⟨hxk, hek⟩ := point_spec hk
  obtain ⟨hxl, hel⟩ := point_spec hl
  have hq' := chosenQuat_spec hk hl
  refine Additive.toMul.injective ?_
  simp only [squareChange, two_nsmul, toMul_add, toMul_ofMul]
  refine axisCircle_sq_of_eq_or_neg (AxisFrame.norm_twist hxk hxl hq'.1)
    (AxisFrame.norm_twist hxk hxl hq.1)
    (AxisFrame.twist_commute_axis σ.isZeroForm hxk hxl (isRegularPoint_dom hxk).2
      (hek.trans hel.symm) hq')
    (AxisFrame.twist_commute_axis σ.isZeroForm hxk hxl (isRegularPoint_dom hxk).2
      (hek.trans hel.symm) hq) ?_
  rcases eq_or_neg_of_conj_eq hq'.1 hq.1 (fun v => (hq'.2 v).symm.trans (hq.2 v)) with e | e
  · exact Or.inl (by rw [e])
  · exact Or.inr (by simp [AxisFrame.twist, e])

/-- The square of the change of a marking. -/
theorem two_nsmul_change {a b : σ.PieceFrame} {m : M} (ha : m ∈ frameSet a.frame)
    (hb : m ∈ frameSet b.frame) : 2 • change a b m = squareChange a.frame b.frame m :=
  (squareChange_eq ha hb (liftsRotation_marking ha hb)).symm

/-- The squares compose. -/
theorem squareChange_comp {k l o : σ.Frame} {m : M} (hk : m ∈ frameSet k) (hl : m ∈ frameSet l)
    (ho : m ∈ frameSet o) : squareChange l o m + squareChange k l m = squareChange k o m := by
  obtain ⟨hxk, hek⟩ := point_spec hk
  obtain ⟨hxl, hel⟩ := point_spec hl
  obtain ⟨hxo, heo⟩ := point_spec ho
  have hkl := chosenQuat_spec hk hl
  have hlo := chosenQuat_spec hl ho
  have hko := lifts_mul hlo hkl
  rw [c.bundle.transition_comp k.index l.index o.index _ _ _ (isRegularPoint_dom hxk)
    (isRegularPoint_dom hxl) (isRegularPoint_dom hxo) (hek.trans hel.symm)
    (hel.trans heo.symm)] at hko
  rw [squareChange_eq hk ho hko, squareChange_eq hl ho hlo, squareChange_eq hk hl hkl,
    ← nsmul_add, ← ofMul_mul]
  congr 2
  have hkl' := AxisFrame.twist_commute_axis σ.isZeroForm hxk hxl (isRegularPoint_dom hxk).2
    (hek.trans hel.symm) hkl
  have hlo' := AxisFrame.twist_commute_axis σ.isZeroForm hxl hxo (isRegularPoint_dom hxl).2
    (hel.trans heo.symm) hlo
  refine axisQuat_injective ?_
  rw [axisQuat_mul, axisQuat_axisCircle (AxisFrame.norm_twist hxl hxo hlo.1) hlo',
    axisQuat_axisCircle (AxisFrame.norm_twist hxk hxl hkl.1) hkl',
    axisQuat_axisCircle (AxisFrame.norm_twist hxk hxo hko.1)
      (AxisFrame.twist_commute_axis σ.isZeroForm hxk hxo (isRegularPoint_dom hxk).2
        (hek.trans heo.symm) hko)]
  simp only [AxisFrame.twist, mul_assoc]
  rw [← mul_assoc (star (l.gauge (point l m))), (unit_mul_star (l.isFlat _ hxl).1).2, one_mul]

/-- The squares are locally constant. -/
theorem eventually_squareChange_eq {k l : σ.Frame} {m : M} (hk : m ∈ frameSet k)
    (hl : m ∈ frameSet l) : ∀ᶠ z in 𝓝 m, squareChange k l z = squareChange k l m := by
  obtain ⟨r, hr, U, ψ, hlift, hsub, hψ⟩ := exists_lift_ball hk hl
  set x₀ := point k m with hx₀
  have he₀ := (point_spec hk).2
  refine Filter.mem_of_superset ((A.isOpen_image k.index _ isOpen_ball
    fun x hx => hlift.2.1 (hsub hx).1).mem_nhds ⟨x₀, mem_ball_self hr, he₀⟩) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hq : ∀ t ∈ ball x₀ r, LiftsRotation (chosenQuat k l t (ψ t))
      (c.bundle.transition k.index l.index t (ψ t)) := fun t ht => by
    have h := chosenQuat_spec (k := k) (l := l) (m := A.chart k.index t)
      (mem_image_of_mem _ (hsub ht).2) ⟨ψ t, (hψ t ht).1, hlift.2.2.2.2 t (hsub ht).1⟩
    rwa [(hψ t ht).2.1, (hψ t ht).2.2] at h
  have key := AxisFrame.twist_sign (u := σ.toSection) c.isConnection hlift isOpen_ball
    (convex_ball x₀ r).isPreconnected (fun t ht => ⟨(hsub ht).1, (hsub ht).2, (hψ t ht).1,
      (isRegularPoint_dom (hsub ht).2).2⟩) hq hx (mem_ball_self hr)
  have hpl : point l m = ψ x₀ := by
    have := (hψ x₀ (mem_ball_self hr)).2.2
    rwa [he₀] at this
  show squareChange k l (A.chart k.index x) = squareChange k l m
  refine Additive.toMul.injective ?_
  simp only [squareChange, two_nsmul, toMul_add, toMul_ofMul, (hψ x hx).2.1, (hψ x hx).2.2, hpl,
    ← hx₀]
  have hc : ∀ t ∈ ball x₀ r, ‖k.twist l (chosenQuat k l t (ψ t)) t (ψ t)‖ = 1 ∧
      k.twist l (chosenQuat k l t (ψ t)) t (ψ t) * axisUnit =
        axisUnit * k.twist l (chosenQuat k l t (ψ t)) t (ψ t) := fun t ht =>
    ⟨AxisFrame.norm_twist (hsub ht).2 (hψ t ht).1 (hq t ht).1,
      AxisFrame.twist_commute_axis σ.isZeroForm (hsub ht).2 (hψ t ht).1
        (isRegularPoint_dom (hsub ht).2).2 (hlift.2.2.2.2 t (hsub ht).1).symm (hq t ht)⟩
  exact axisCircle_sq_of_eq_or_neg (hc x hx).1 (hc x₀ (mem_ball_self hr)).1 (hc x hx).2
    (hc x₀ (mem_ball_self hr)).2 key

/-! ### The obstruction across the curve -/

/-- The quaternion of the marking between a point and itself is one. -/
theorem lift_self {p : A.Index × Set (Coord 3)} (hp : p ∈ c.spin.pieces) {x : Coord 3}
    (hx : x ∈ p.2) : c.spin.lift p p x x = 1 := by
  have h := c.spin.lift_comp p hp p hp p hp x hx x hx x hx rfl rfl
  have hu := unit_mul_star (c.spin.liftsRotation p hp p hp x hx x hx rfl).1
  calc c.spin.lift p p x x =
        star (c.spin.lift p p x x) * (c.spin.lift p p x x * c.spin.lift p p x x) := by
        rw [← mul_assoc, hu.2, one_mul]
    _ = 1 := by rw [h, hu.2]

/-- **The marking does not trivialise across its curve.**  Near a point of the curve, inside a
frame `k₀` whose chart is injective, there are no locally constant functions that trivialise the
cocycle of the marking and whose squares are the changes to `k₀`. -/
theorem not_exists_trivialisation (k₀ : σ.Frame) {N : Set M} (hN : IsOpen N)
    (hNk : N ⊆ frameSet k₀) (hNs : N ⊆ σ.support) {m : M} (hm : m ∈ N) (hmw : m ∈ w)
    (Φ : σ.PieceFrame → M → Additive Circle)
    (hcocycle : ∀ a b : σ.PieceFrame, ∀ z ∈ N \ w, z ∈ frameSet a.frame → z ∈ frameSet b.frame →
      Φ b z + change a b z = Φ a z)
    (hsquare : ∀ a : σ.PieceFrame, ∀ z ∈ N \ w, z ∈ frameSet a.frame →
      2 • Φ a z = squareChange a.frame k₀ z) :
    ¬ ∀ a : σ.PieceFrame, ∀ z ∈ N \ w, z ∈ frameSet a.frame →
      ∀ᶠ z' in 𝓝 z, Φ a z' = Φ a z := by
  classical
  intro hloc
  set D₀ : Set (Coord 3) := k₀.dom ∩ A.chart k₀.index ⁻¹' N with hD₀
  have hD₀o : IsOpen D₀ := ((A.continuousOn_chart k₀.index).mono k₀.subset_domain).isOpen_inter_preimage
    k₀.isOpen_dom hN
  set p₀ : A.Index × Set (Coord 3) := (k₀.index, D₀) with hp₀
  have hfree : ∀ y ∈ D₀, A.IsRegularPoint k₀.index y := fun y hy => isRegularPoint_dom hy.1
  let L' : SpinLift c.bundle N :=
    { pieces := {p₀}
      isOpen_piece := by
        rintro p rfl
        exact ⟨hD₀o, fun y hy => ⟨hfree y hy, hy.2⟩⟩
      exists_piece := fun z hz => ⟨p₀, rfl, point k₀ z,
        ⟨(point_spec (hNk hz)).1, by rw [mem_preimage, (point_spec (hNk hz)).2]; exact hz⟩,
        (point_spec (hNk hz)).2⟩
      lift := fun _ _ _ _ => 1
      liftsRotation := by
        rintro p rfl q rfl x hx y hy he
        obtain rfl := k₀.injOn_chart hx.1 hy.1 he
        show LiftsRotation 1 (c.bundle.transition k₀.index k₀.index x x)
        rw [c.bundle.transition_self _ _ (hfree x hx)]
        exact liftsRotation_one
      lift_comp := by simp
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const }
  set u₁ : (A.Index × Set (Coord 3)) → Coord 3 → Coord 3 → ℍ[ℝ] := fun p x y =>
    if h : ∃ a : σ.PieceFrame, a.piece = p ∧ x ∈ a.frame.dom then
      star (k₀.gauge y) * axisQuat (Φ h.choose (A.chart p.1 x)).toMul * h.choose.frame.gauge x
    else 1 with hu₁
  have hind : ∀ (a : σ.PieceFrame) (x y : Coord 3), x ∈ a.frame.dom →
      A.chart a.piece.1 x ∈ N \ w →
      u₁ a.piece x y = star (k₀.gauge y) * axisQuat (Φ a (A.chart a.piece.1 x)).toMul *
        a.frame.gauge x := by
    intro a x y hx hz
    have h : ∃ b : σ.PieceFrame, b.piece = a.piece ∧ x ∈ b.frame.dom := ⟨a, rfl, hx⟩
    simp only [hu₁, dif_pos h]
    obtain ⟨hb, hxb⟩ := h.choose_spec
    set b := h.choose
    have hza : A.chart a.piece.1 x ∈ frameSet a.frame := ⟨x, hx, by rw [a.index_eq]⟩
    have hzb : A.chart a.piece.1 x ∈ frameSet b.frame := ⟨x, hxb, by rw [b.index_eq, hb]⟩
    have hpa : point a.frame (A.chart a.piece.1 x) = x := by rw [← a.index_eq]; exact point_eq hx
    have hpb : point b.frame (A.chart a.piece.1 x) = x := by
      rw [← hb, ← b.index_eq]; exact point_eq hxb
    have e := hcocycle a b _ hz hza hzb
    rw [← e, toMul_add, axisQuat_mul, axisQuat_change hza hzb, changeQuat, hpa, hpb, hb,
      lift_self a.piece_mem (a.dom_subset hx), AxisFrame.twist, mul_one]
    simp only [mul_assoc, (unit_mul_star (a.frame.isFlat x hx).1).2, mul_one]
  have hrep : ∀ p ∈ c.spin.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ N \ w →
      ∃ a : σ.PieceFrame, a.piece = p ∧ x ∈ a.frame.dom := fun p hp x hx hz =>
    exists_pieceFrame hp hx (hNs hz.1)
  refine (c.isMarking.2 m ⟨⟨hmw, trivial⟩, notMem_empty m⟩).2 N hN hm
    (fun z _ => ⟨trivial, notMem_empty z⟩) L' ⟨fun p _ x y => u₁ p x y, ?_, ?_, ?_⟩
  · rintro p hp q rfl x hx y hy he hT
    obtain ⟨a, rfl, hxa⟩ := hrep p hp x hx hT
    show LiftsRotation (u₁ a.piece x y) (c.bundle.transition a.piece.1 k₀.index x y * 1)
    rw [mul_one, hind a x y hxa hT]
    have hza : A.chart a.piece.1 x ∈ frameSet a.frame := ⟨x, hxa, by rw [a.index_eq]⟩
    have hz₀ : A.chart a.piece.1 x ∈ frameSet k₀ := hNk hT.1
    have hpa : point a.frame (A.chart a.piece.1 x) = x := by
      rw [← a.index_eq]; exact point_eq hxa
    have hp₀y : point k₀ (A.chart a.piece.1 x) = y := by rw [he]; exact point_eq hy.1
    have hq := chosenQuat_spec (k := a.frame) (l := k₀) hza hz₀
    rw [hpa, hp₀y] at hq
    set q₀ := chosenQuat a.frame k₀ x y
    have hsq := hsquare a _ hT hza
    rw [squareChange, hpa, hp₀y, two_nsmul, two_nsmul] at hsq
    have htw := AxisFrame.twist_commute_axis σ.isZeroForm hxa hy.1 (isRegularPoint_dom hxa).2
      (by rw [a.index_eq]; exact he) hq
    rcases axisQuat_eq_or_neg (congrArg Additive.toMul hsq) with e | e <;>
      rw [toMul_ofMul, axisQuat_axisCircle (AxisFrame.norm_twist hxa hy.1 hq.1) htw,
        AxisFrame.twist] at e
    all_goals
      have hga := unit_mul_star (a.frame.isFlat x hxa).1
      have hg₀ := unit_mul_star (k₀.isFlat y hy.1).1
      rw [a.index_eq] at hq
    · rw [e]
      simp only [← mul_assoc, hg₀.2, one_mul]
      rwa [mul_assoc, hga.2, mul_one]
    · rw [e]
      simp only [mul_neg, neg_mul, ← mul_assoc, hg₀.2, one_mul]
      rw [mul_assoc, hga.2, mul_one]
      exact ⟨by rw [norm_neg, hq.1], fun v => by rw [hq.2, star_neg, mul_neg, neg_mul, neg_mul,
        neg_neg]⟩
  · rintro p hp p' hp' q rfl q' rfl x hx x' hx' y hy y' hy' hxx hxy hxy' hT
    obtain rfl : y = y' := k₀.injOn_chart hy.1 hy'.1 (hxy.symm.trans hxy')
    have hT' : A.chart p'.1 x' ∈ N \ w := hxx ▸ hT
    obtain ⟨a, rfl, hxa⟩ := hrep p hp x hx hT
    obtain ⟨b, rfl, hxb⟩ := hrep p' hp' x' hx' hT'
    show u₁ b.piece x' y * c.spin.lift a.piece b.piece x x' = 1 * u₁ a.piece x y
    rw [one_mul, hind a x y hxa hT, hind b x' y hxb hT', ← hxx]
    set z := A.chart a.piece.1 x with hzdef
    have hza : z ∈ frameSet a.frame := ⟨x, hxa, by rw [a.index_eq]⟩
    have hzb : z ∈ frameSet b.frame := ⟨x', hxb, by rw [b.index_eq, ← hxx]⟩
    have hpa : point a.frame z = x := by rw [hzdef, ← a.index_eq]; exact point_eq hxa
    have hpb : point b.frame z = x' := by rw [hxx, ← b.index_eq]; exact point_eq hxb
    rw [← hcocycle a b z hT hza hzb, toMul_add, axisQuat_mul, axisQuat_change hza hzb, changeQuat,
      hpa, hpb, AxisFrame.twist]
    simp only [mul_assoc, (unit_mul_star (a.frame.isFlat x hxa).1).2, mul_one]
  · rintro p hp q rfl U ψ hlift
    intro r hr
    obtain ⟨⟨hrU, hrp⟩, hrq, hT⟩ := hr
    obtain ⟨a, rfl, hra⟩ := hrep p hp r hrp hT
    have hNw : IsOpen (N \ w) := hN.inter (isOpen_compl_curve c)
    have hcont : ContinuousAt (A.chart a.piece.1) r :=
      (A.continuousOn_chart _).continuousAt
        ((A.isOpen_domain _).mem_nhds ((c.spin.isOpen_piece _ hp).2 r hrp).1.1)
    have hnear : ∀ᶠ t in 𝓝 r, u₁ a.piece t (ψ t) = star (k₀.gauge (ψ t)) *
        axisQuat (Φ a (A.chart a.piece.1 r)).toMul * a.frame.gauge t := by
      have hz : A.chart a.piece.1 r ∈ frameSet a.frame := ⟨r, hra, by rw [a.index_eq]⟩
      filter_upwards [a.frame.isOpen_dom.mem_nhds hra,
        hcont.eventually (hNw.eventually_mem hT), hcont.eventually (hloc a _ hT hz)]
        with t ht htN htΦ
      rw [hind a t (ψ t) ht htN, htΦ]
    refine ContinuousAt.continuousWithinAt ?_
    refine ContinuousAt.congr ?_ (hnear.mono fun t ht => ht.symm)
    have h1 : ContinuousAt (fun t => k₀.gauge (ψ t)) r :=
      (k₀.isFlat _ hrq.1).2.continuousAt.comp
        ((hlift.2.2.2.1.continuousOn).continuousAt (hlift.1.mem_nhds hrU))
    exact (h1.star.mul continuousAt_const).mul (a.frame.isFlat r hra).2.continuousAt

end FlatSection

end GaugeAnalysis
