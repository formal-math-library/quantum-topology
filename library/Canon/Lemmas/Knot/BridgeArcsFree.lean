import Canon.Lemmas.Knot.BridgeSystem
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.FundamentalGroup.BasePoint
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# The complement of a family of arcs over the plane is free

Let `arc i` be a finite family of arcs of the plane with end points in a finite set `P`
(`Knot.IsArcFamily`), lifted to the height `ε ≥ 0`, where `ε` vanishes exactly on `P`, and let
`D` be a closed set of space below the horizontal plane that is closed under moving down and
meets the horizontal plane in `P`.  The complement of `D` and of the lifted arcs is open and path
connected, and its fundamental group is free on the arcs
(`Knot.IsArcFamily.nonempty_mulEquiv_freeGroup`).  The mirror statement, for the arcs at the
height `-ε` and a set `D` above the horizontal plane, is
`Knot.IsArcFamily.nonempty_mulEquiv_freeGroup_neg`.

The proof covers the complement by the region above the arcs (`Knot.upperRegion`), which
deforms to a point by moving up, and by one region around each arc (`Knot.lensRegion`), made of
the points over a thin neighbourhood of the open arc (`Knot.arcLens`) that are not on the lifted
arc; it deforms to a point of the arc at height `0`.  The regions around two different arcs are
disjoint, and the region around an arc meets the region above the arcs in two path connected
pieces (`Knot.lensSide`), one on each side of the arc.  The statement then follows from
`FundamentalGroup.exists_mulEquiv_freeGroup_of_sheets`.
-/

open Set Metric

section Deformation

variable {X : Type*} [TopologicalSpace X]

/-- A continuous formula on the ambient space that keeps a subset `S` invariant for the times
in `[0, 1]` gives a homotopy between its restrictions to `S` at the times `0` and `1`. -/
theorem ContinuousMap.exists_homotopic_of_forall_mem {S : Set X} {F : X × ℝ → X}
    (hF : Continuous F) (hS : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, F (x, t) ∈ S) :
    ∃ g₀ g₁ : C(S, S), (∀ x : S, (g₀ x : X) = F (x, 0)) ∧ (∀ x : S, (g₁ x : X) = F (x, 1)) ∧
      g₀.Homotopic g₁ := by
  refine ⟨⟨fun x => ⟨F (x, 0), hS x x.2 0 ⟨le_rfl, zero_le_one⟩⟩, ?_⟩,
    ⟨fun x => ⟨F (x, 1), hS x x.2 1 ⟨zero_le_one, le_rfl⟩⟩, ?_⟩, fun _ => rfl, fun _ => rfl,
    ⟨?_⟩⟩
  · exact (hF.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  · exact (hF.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  · exact
      { toFun := fun p => ⟨F (p.2, p.1), hS p.2 p.2.2 p.1 p.1.2⟩
        continuous_toFun := (hF.comp ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))).subtype_mk _
        map_zero_left := fun x => rfl
        map_one_left := fun x => rfl }

/-- A subset whose identity map is homotopic to a constant map is simply connected. -/
theorem IsSimplyConnected.of_id_homotopic_const {S : Set X} {x₀ : S}
    (h : (ContinuousMap.id S).Homotopic (ContinuousMap.const S x₀)) : IsSimplyConnected S := by
  have : ContractibleSpace S := (contractible_iff_id_nullhomotopic S).2 ⟨x₀, h⟩
  exact SimplyConnectedSpace.ofContractible S

end Deformation

namespace Knot

namespace PlaneArc

variable (a : PlaneArc)

/-- The first rotated coordinate of a point of the plane. -/
def xi (q : ℝ × ℝ) : ℝ := a.c * q.1 + a.s * q.2

/-- The second rotated coordinate of a point of the plane. -/
def eta (q : ℝ × ℝ) : ℝ := -a.s * q.1 + a.c * q.2

/-- The second rotated coordinate of a point of the plane, measured from the arc. -/
def off (q : ℝ × ℝ) : ℝ := a.eta q - a.f (a.xi q)

theorem rot_xi_eta (q : ℝ × ℝ) : a.rot (a.xi q, a.eta q) = q := by
  have h := a.sq_add_sq
  refine Prod.ext ?_ ?_
  · simp only [rot, xi, eta]
    linear_combination q.1 * h
  · simp only [rot, xi, eta]
    linear_combination q.2 * h

@[simp] theorem xi_rot (w : ℝ × ℝ) : a.xi (a.rot w) = w.1 := by
  have h := a.sq_add_sq
  simp only [rot, xi]
  linear_combination w.1 * h

@[simp] theorem eta_rot (w : ℝ × ℝ) : a.eta (a.rot w) = w.2 := by
  have h := a.sq_add_sq
  simp only [rot, eta]
  linear_combination w.2 * h

@[simp] theorem xi_point (ξ : ℝ) : a.xi (a.point ξ) = ξ := a.xi_rot _

@[simp] theorem off_point (ξ : ℝ) : a.off (a.point ξ) = 0 := by
  simp [off, point]

@[simp] theorem off_rot (w : ℝ × ℝ) : a.off (a.rot w) = w.2 - a.f w.1 := by
  simp [off]

theorem continuous_xi : Continuous a.xi := by
  unfold xi; fun_prop

theorem continuous_eta : Continuous a.eta := by
  unfold eta; fun_prop

theorem continuous_rot : Continuous a.rot := by
  unfold rot; fun_prop

theorem continuous_point : Continuous a.point :=
  a.continuous_rot.comp (continuous_id.prodMk a.continuous_f)

theorem continuous_off : Continuous a.off :=
  a.continuous_eta.sub (a.continuous_f.comp a.continuous_xi)

theorem point_xi_of_off_eq_zero {q : ℝ × ℝ} (h : a.off q = 0) : a.point (a.xi q) = q := by
  have : a.f (a.xi q) = a.eta q := by unfold off at h; linarith
  rw [point, this, rot_xi_eta]

/-- The arc is the set of points with first rotated coordinate in `[lo, hi]` that lie on the
graph. -/
theorem mem_carrier_iff {q : ℝ × ℝ} :
    q ∈ a.carrier ↔ a.xi q ∈ Icc a.lo a.hi ∧ a.off q = 0 := by
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    simpa using hξ
  · rintro ⟨h1, h2⟩
    exact ⟨a.xi q, h1, a.point_xi_of_off_eq_zero h2⟩

theorem isCompact_carrier : IsCompact a.carrier :=
  isCompact_Icc.image a.continuous_point

theorem abs_c_le_one : |a.c| ≤ 1 := by
  have h := a.sq_add_sq
  exact abs_le.2 ⟨by nlinarith [sq_nonneg a.s, sq_nonneg (a.c + 1)],
    by nlinarith [sq_nonneg a.s, sq_nonneg (a.c - 1)]⟩

theorem abs_s_le_one : |a.s| ≤ 1 := by
  have h := a.sq_add_sq
  exact abs_le.2 ⟨by nlinarith [sq_nonneg a.c, sq_nonneg (a.s + 1)],
    by nlinarith [sq_nonneg a.c, sq_nonneg (a.s - 1)]⟩

/-- A point of the plane is at most as far from the point of the graph with the same first
rotated coordinate as its second rotated coordinate is from the graph. -/
theorem dist_point_xi_le (q : ℝ × ℝ) : dist (a.point (a.xi q)) q ≤ |a.off q| := by
  have hq : dist (a.point (a.xi q)) q = dist (a.point (a.xi q)) (a.rot (a.xi q, a.eta q)) := by
    rw [rot_xi_eta]
  rw [hq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [point, rot, off]
  refine max_le ?_ ?_
  · have e : a.c * a.xi q - a.s * a.f (a.xi q) - (a.c * a.xi q - a.s * a.eta q) =
        a.s * (a.eta q - a.f (a.xi q)) := by ring
    rw [e, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) a.abs_s_le_one
  · have e : a.s * a.xi q + a.c * a.f (a.xi q) - (a.s * a.xi q + a.c * a.eta q) =
        -(a.c * (a.eta q - a.f (a.xi q))) := by ring
    rw [e, abs_neg, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) a.abs_c_le_one

/-- Half the distance to a set `Q` from the point of the graph with the same first rotated
coordinate. -/
noncomputable def rad (Q : Set (ℝ × ℝ)) (q : ℝ × ℝ) : ℝ := infDist (a.point (a.xi q)) Q / 2

theorem continuous_rad (Q : Set (ℝ × ℝ)) : Continuous (a.rad Q) :=
  ((continuous_infDist_pt Q).comp (a.continuous_point.comp a.continuous_xi)).div_const 2

theorem rad_nonneg (Q : Set (ℝ × ℝ)) (q : ℝ × ℝ) : 0 ≤ a.rad Q q :=
  div_nonneg infDist_nonneg zero_le_two

@[simp] theorem rad_rot (Q : Set (ℝ × ℝ)) (w : ℝ × ℝ) :
    a.rad Q (a.rot w) = infDist (a.point w.1) Q / 2 := by
  simp [rad]

/-- The lens around the open arc: the points with first rotated coordinate in `(lo, hi)` whose
second rotated coordinate is closer to the graph than half the distance from the graph to
`Q`. -/
def lens (Q : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q | a.xi q ∈ Ioo a.lo a.hi ∧ |a.off q| < a.rad Q q}

theorem isOpen_lens (Q : Set (ℝ × ℝ)) : IsOpen (a.lens Q) :=
  (isOpen_Ioo.preimage a.continuous_xi).inter
    (isOpen_lt (continuous_abs.comp a.continuous_off) (a.continuous_rad Q))

/-- The lens does not meet the set that it avoids. -/
theorem notMem_of_mem_lens {Q : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ a.lens Q) : q ∉ Q := by
  intro hQ
  have h1 : infDist (a.point (a.xi q)) Q ≤ dist (a.point (a.xi q)) q :=
    infDist_le_dist_of_mem hQ
  have h2 := a.dist_point_xi_le q
  have h3 : |a.off q| < infDist (a.point (a.xi q)) Q / 2 := hq.2
  have h4 : 0 ≤ infDist (a.point (a.xi q)) Q := infDist_nonneg
  linarith

/-- In the lens the radius is positive. -/
theorem rad_pos_of_mem_lens {Q : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ a.lens Q) :
    0 < a.rad Q q :=
  lt_of_le_of_lt (abs_nonneg _) hq.2

/-- The points of the lens on the arc are those on the graph. -/
theorem mem_carrier_iff_of_mem_lens {Q : Set (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ a.lens Q) :
    q ∈ a.carrier ↔ a.off q = 0 := by
  rw [mem_carrier_iff]
  exact ⟨fun h => h.2, fun h => ⟨Ioo_subset_Icc_self hq.1, h⟩⟩

/-- A point with first rotated coordinate in `(lo, hi)` lies in the lens as soon as it is close
enough to the graph. -/
theorem rot_mem_lens {Q : Set (ℝ × ℝ)} {w : ℝ × ℝ} (h1 : w.1 ∈ Ioo a.lo a.hi)
    (h2 : |w.2 - a.f w.1| < infDist (a.point w.1) Q / 2) : a.rot w ∈ a.lens Q := by
  refine ⟨by simpa using h1, ?_⟩
  simpa using h2

end PlaneArc

section Regions

variable {ι : Type} {P : Set (ℝ × ℝ)} {arc : ι → PlaneArc} {ε : ℝ × ℝ → ℝ}
  {D : Set ((ℝ × ℝ) × ℝ)}

/-! ### The lenses around the arcs of a family -/

/-- The set that the lens of the arc `i` avoids: the end points and the other arcs. -/
def arcAvoid (P : Set (ℝ × ℝ)) (arc : ι → PlaneArc) (i : ι) : Set (ℝ × ℝ) :=
  P ∪ ⋃ j ∈ {j | j ≠ i}, (arc j).carrier

theorem isClosed_arcAvoid [Finite ι] (hP : P.Finite) (i : ι) : IsClosed (arcAvoid P arc i) :=
  hP.isClosed.union
    ((Set.toFinite _).isClosed_biUnion fun j _ => (arc j).isCompact_carrier.isClosed)

theorem IsArcFamily.point_notMem_arcAvoid (h : IsArcFamily P arc) {i : ι} {ξ : ℝ}
    (hξ : ξ ∈ Ioo (arc i).lo (arc i).hi) : (arc i).point ξ ∉ arcAvoid P arc i := by
  rintro (hq | hq)
  · exact h.notMem i ξ hξ hq
  · simp only [mem_iUnion] at hq
    obtain ⟨j, hj, hq⟩ := hq
    exact h.notMem i ξ hξ
      (h.inter_subset i j (Ne.symm hj) ⟨⟨ξ, Ioo_subset_Icc_self hξ, rfl⟩, hq⟩)

theorem IsArcFamily.infDist_pos [Finite ι] (hP : P.Finite) (h : IsArcFamily P arc) {i : ι}
    {ξ : ℝ} (hξ : ξ ∈ Ioo (arc i).lo (arc i).hi) :
    0 < infDist ((arc i).point ξ) (arcAvoid P arc i) :=
  ((isClosed_arcAvoid hP i).notMem_iff_infDist_pos ⟨_, Or.inl (h.lo_mem i)⟩).1
    (h.point_notMem_arcAvoid hξ)

/-- The lens around the open arc `i` of a family: an open neighbourhood of the open arc that
meets neither the end points nor the other arcs. -/
def arcLens (P : Set (ℝ × ℝ)) (arc : ι → PlaneArc) (i : ι) : Set (ℝ × ℝ) :=
  (arc i).lens (arcAvoid P arc i)

theorem isOpen_arcLens (i : ι) : IsOpen (arcLens P arc i) := (arc i).isOpen_lens _

theorem notMem_of_mem_arcLens {i : ι} {q : ℝ × ℝ} (hq : q ∈ arcLens P arc i) : q ∉ P :=
  fun hP => (arc i).notMem_of_mem_lens hq (Or.inl hP)

theorem notMem_carrier_of_mem_arcLens {i j : ι} {q : ℝ × ℝ} (hq : q ∈ arcLens P arc i)
    (hj : j ≠ i) : q ∉ (arc j).carrier :=
  fun hc => (arc i).notMem_of_mem_lens hq (Or.inr (mem_biUnion hj hc))

theorem IsArcFamily.point_mem_arcLens [Finite ι] (hP : P.Finite) (h : IsArcFamily P arc)
    {i : ι} {ξ : ℝ} (hξ : ξ ∈ Ioo (arc i).lo (arc i).hi) :
    (arc i).point ξ ∈ arcLens P arc i :=
  (arc i).rot_mem_lens (w := (ξ, (arc i).f ξ)) hξ (by simpa using h.infDist_pos hP hξ)

/-- The lenses of two different arcs are disjoint. -/
theorem disjoint_arcLens {i j : ι} (hij : i ≠ j) :
    Disjoint (arcLens P arc i) (arcLens P arc j) := by
  rw [Set.disjoint_left]
  intro q hi hj
  have hpi : (arc i).point ((arc i).xi q) ∈ arcAvoid P arc j :=
    Or.inr (mem_biUnion (show i ∈ {k | k ≠ j} from hij)
      ⟨_, Ioo_subset_Icc_self hi.1, rfl⟩)
  have hpj : (arc j).point ((arc j).xi q) ∈ arcAvoid P arc i :=
    Or.inr (mem_biUnion (show j ∈ {k | k ≠ i} from hij.symm)
      ⟨_, Ioo_subset_Icc_self hj.1, rfl⟩)
  have h1 := infDist_le_dist_of_mem (x := (arc i).point ((arc i).xi q)) hpj
  have h2 := infDist_le_dist_of_mem (x := (arc j).point ((arc j).xi q)) hpi
  have h3 := (arc i).dist_point_xi_le q
  have h4 := (arc j).dist_point_xi_le q
  have h5 : |(arc i).off q| < infDist ((arc i).point ((arc i).xi q)) (arcAvoid P arc i) / 2 :=
    hi.2
  have h6 : |(arc j).off q| < infDist ((arc j).point ((arc j).xi q)) (arcAvoid P arc j) / 2 :=
    hj.2
  have h7 := dist_triangle ((arc i).point ((arc i).xi q)) q ((arc j).point ((arc j).xi q))
  rw [dist_comm q] at h7
  rw [dist_comm ((arc j).point ((arc j).xi q))] at h2
  linarith

/-- A point over a point of the plane outside `P`, at a nonnegative height, is not in the
curtain. -/
theorem notMem_of_nonneg (hD2 : ∀ (q : ℝ × ℝ) (z : ℝ), (q, z) ∈ D → z ≤ 0)
    (hD3 : ∀ q : ℝ × ℝ, (q, (0 : ℝ)) ∈ D ↔ q ∈ P) {q : ℝ × ℝ} (hq : q ∉ P) {z : ℝ}
    (hz : 0 ≤ z) : (q, z) ∉ D := by
  intro h
  have : z = 0 := le_antisymm (hD2 q z h) hz
  subst this
  exact hq ((hD3 q).1 h)

/-! ### The region above the arcs -/

/-- The region above the arcs: the points outside the curtain `D` that do not lie over an arc
at a height at most `ε`. -/
def upperRegion (D : Set ((ℝ × ℝ) × ℝ)) (arc : ι → PlaneArc) (ε : ℝ × ℝ → ℝ) :
    Set ((ℝ × ℝ) × ℝ) :=
  {p | p ∉ D ∧ ¬(p.1 ∈ ⋃ i, (arc i).carrier ∧ p.2 ≤ ε p.1)}

theorem isOpen_upperRegion [Finite ι] (hε : Continuous ε) (hD : IsClosed D) :
    IsOpen (upperRegion D arc ε) := by
  have h1 : IsClosed (⋃ i, (arc i).carrier) :=
    isClosed_iUnion_of_finite fun i => (arc i).isCompact_carrier.isClosed
  have h2 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1 ∈ ⋃ i, (arc i).carrier ∧ p.2 ≤ ε p.1} :=
    (h1.preimage continuous_fst).inter (isClosed_le continuous_snd (hε.comp continuous_fst))
  exact hD.isOpen_compl.inter h2.isOpen_compl

theorem mem_upperRegion_of_le
    (hD1 : ∀ (q : ℝ × ℝ) (z z' : ℝ), (q, z) ∈ D → z' ≤ z → (q, z') ∈ D)
    {p : (ℝ × ℝ) × ℝ} (hp : p ∈ upperRegion D arc ε) {z : ℝ} (hz : p.2 ≤ z) :
    (p.1, z) ∈ upperRegion D arc ε :=
  ⟨fun h => hp.1 (hD1 p.1 z p.2 h hz), fun h => hp.2 ⟨h.1, hz.trans h.2⟩⟩

/-- All points that are high enough lie in the region above the arcs. -/
theorem exists_forall_le_mem_upperRegion [Finite ι] (hε : Continuous ε)
    (hD2 : ∀ (q : ℝ × ℝ) (z : ℝ), (q, z) ∈ D → z ≤ 0) :
    ∃ H : ℝ, ∀ p : (ℝ × ℝ) × ℝ, H ≤ p.2 → p ∈ upperRegion D arc ε := by
  have hK : IsCompact (⋃ i, (arc i).carrier) :=
    isCompact_iUnion fun i => (arc i).isCompact_carrier
  obtain ⟨B, hB⟩ := (hK.image hε).bddAbove
  refine ⟨max B 0 + 1, fun p hp => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := hD2 p.1 p.2 h
    linarith [le_max_right B 0]
  · have := hB (mem_image_of_mem ε h.1)
    linarith [le_max_left B 0, h.2]

/-- The region above the arcs is simply connected: it is pushed up into a half space. -/
theorem isSimplyConnected_upperRegion [Finite ι] (hε : Continuous ε)
    (hD1 : ∀ (q : ℝ × ℝ) (z z' : ℝ), (q, z) ∈ D → z' ≤ z → (q, z') ∈ D)
    (hD2 : ∀ (q : ℝ × ℝ) (z : ℝ), (q, z) ∈ D → z ≤ 0) :
    IsSimplyConnected (upperRegion D arc ε) := by
  obtain ⟨H, hH⟩ := exists_forall_le_mem_upperRegion (arc := arc) hε hD2
  obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ :=
    ContinuousMap.exists_homotopic_of_forall_mem (S := upperRegion D arc ε)
    (F := fun x : ((ℝ × ℝ) × ℝ) × ℝ => (x.1.1, x.1.2 + x.2 * max (H - x.1.2) 0))
    (by fun_prop)
    (fun p hp t ht => mem_upperRegion_of_le hD1 hp
      (le_add_of_nonneg_right (mul_nonneg ht.1 (le_max_right _ _))))
  obtain ⟨a₂, b₂, ha₂, hb₂, h₂⟩ :=
    ContinuousMap.exists_homotopic_of_forall_mem (S := upperRegion D arc ε)
    (F := fun x : ((ℝ × ℝ) × ℝ) × ℝ =>
      ((1 - x.2) • x.1.1, (1 - x.2) * max x.1.2 H + x.2 * H))
    (by fun_prop)
    (fun p hp t ht => hH _ (by
      have h1 : H ≤ max p.2 H := le_max_right _ _
      have h2 : (1 - t) * H ≤ (1 - t) * max p.2 H :=
        mul_le_mul_of_nonneg_left h1 (by linarith [ht.2])
      show H ≤ (1 - t) * max p.2 H + t * H
      linarith))
  have e₁ : a₁ = ContinuousMap.id _ := by
    ext x : 1
    exact Subtype.ext (by rw [ha₁]; simp)
  have e₂ : b₁ = a₂ := by
    ext x : 1
    refine Subtype.ext ?_
    rw [hb₁, ha₂]
    refine Prod.ext (by simp) ?_
    rcases le_total (x : (ℝ × ℝ) × ℝ).2 H with hx | hx
    · simp [max_eq_left (sub_nonneg.2 hx), max_eq_right hx]
    · simp [max_eq_right (sub_nonpos.2 hx), max_eq_left hx]
  have e₃ : b₂ = ContinuousMap.const _ ⟨((0, 0), H), hH _ le_rfl⟩ := by
    ext x : 1
    exact Subtype.ext (by rw [hb₂]; simp [Prod.ext_iff])
  rw [e₁, e₂] at h₁
  rw [e₃] at h₂
  exact IsSimplyConnected.of_id_homotopic_const (h₁.trans h₂)

/-! ### The regions over the lenses -/

/-- The region over the lens of the arc `i`: the points over the lens, outside the curtain
`D`, that do not lie over the arc at a height at least `ε`. -/
def lensRegion (P : Set (ℝ × ℝ)) (D : Set ((ℝ × ℝ) × ℝ)) (arc : ι → PlaneArc)
    (ε : ℝ × ℝ → ℝ) (i : ι) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1 ∈ arcLens P arc i ∧ p ∉ D ∧ ¬(p.1 ∈ (arc i).carrier ∧ ε p.1 ≤ p.2)}

theorem isOpen_lensRegion (hε : Continuous ε) (hD : IsClosed D) (i : ι) :
    IsOpen (lensRegion P D arc ε i) := by
  have h2 : IsClosed {p : (ℝ × ℝ) × ℝ | p.1 ∈ (arc i).carrier ∧ ε p.1 ≤ p.2} :=
    ((arc i).isCompact_carrier.isClosed.preimage continuous_fst).inter
      (isClosed_le (hε.comp continuous_fst) continuous_snd)
  exact ((isOpen_arcLens i).preimage continuous_fst).inter
    (hD.isOpen_compl.inter h2.isOpen_compl)

theorem pos_of_mem_arcLens (hε0 : ∀ q, 0 ≤ ε q) (hεP : ∀ q, ε q = 0 ↔ q ∈ P) {i : ι}
    {q : ℝ × ℝ} (hq : q ∈ arcLens P arc i) : 0 < ε q :=
  lt_of_le_of_ne (hε0 q) fun h => notMem_of_mem_arcLens hq ((hεP q).1 h.symm)

/-- The points of height zero over the lens lie in the region over the lens. -/
theorem mem_lensRegion_zero (hε0 : ∀ q, 0 ≤ ε q) (hεP : ∀ q, ε q = 0 ↔ q ∈ P)
    (hD3 : ∀ q : ℝ × ℝ, (q, (0 : ℝ)) ∈ D ↔ q ∈ P) {i : ι} {q : ℝ × ℝ}
    (hq : q ∈ arcLens P arc i) : (q, (0 : ℝ)) ∈ lensRegion P D arc ε i :=
  ⟨hq, fun h => notMem_of_mem_arcLens hq ((hD3 q).1 h),
    fun h => not_le.2 (pos_of_mem_arcLens hε0 hεP hq) h.2⟩

/-- The region over a lens is invariant under the contraction of the heights to zero. -/
theorem mem_lensRegion_mul (hε0 : ∀ q, 0 ≤ ε q) (hεP : ∀ q, ε q = 0 ↔ q ∈ P)
    (hD1 : ∀ (q : ℝ × ℝ) (z z' : ℝ), (q, z) ∈ D → z' ≤ z → (q, z') ∈ D)
    (hD2 : ∀ (q : ℝ × ℝ) (z : ℝ), (q, z) ∈ D → z ≤ 0)
    (hD3 : ∀ q : ℝ × ℝ, (q, (0 : ℝ)) ∈ D ↔ q ∈ P) {i : ι} {p : (ℝ × ℝ) × ℝ}
    (hp : p ∈ lensRegion P D arc ε i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (p.1, (1 - t) * p.2) ∈ lensRegion P D arc ε i := by
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  refine ⟨hp.1, fun h => ?_, fun h => ?_⟩
  · rcases le_or_gt 0 p.2 with h0 | h0
    · exact notMem_of_nonneg hD2 hD3 (notMem_of_mem_arcLens hp.1) (mul_nonneg h1t h0) h
    · exact hp.2.1 (hD1 p.1 _ p.2 h (by nlinarith [ht.1]))
  · have hpos := pos_of_mem_arcLens hε0 hεP hp.1
    have hlt : p.2 < ε p.1 := by
      by_contra hcon
      exact hp.2.2 ⟨h.1, not_lt.1 hcon⟩
    rcases le_or_gt 0 p.2 with h0 | h0
    · have : (1 - t) * p.2 ≤ p.2 := by nlinarith [ht.1]
      linarith [h.2]
    · have : (1 - t) * p.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1t h0.le
      linarith [h.2]

/-- The region over a lens is simply connected: the heights are contracted to zero, then the
lens is contracted onto the arc, and the arc to its middle point. -/
theorem IsArcFamily.isSimplyConnected_lensRegion [Finite ι] (hP : P.Finite)
    (h : IsArcFamily P arc) (hε0 : ∀ q, 0 ≤ ε q) (hεP : ∀ q, ε q = 0 ↔ q ∈ P)
    (hD1 : ∀ (q : ℝ × ℝ) (z z' : ℝ), (q, z) ∈ D → z' ≤ z → (q, z') ∈ D)
    (hD2 : ∀ (q : ℝ × ℝ) (z : ℝ), (q, z) ∈ D → z ≤ 0)
    (hD3 : ∀ q : ℝ × ℝ, (q, (0 : ℝ)) ∈ D ↔ q ∈ P) (i : ι) :
    IsSimplyConnected (lensRegion P D arc ε i) := by
  have hcX : Continuous fun x : ((ℝ × ℝ) × ℝ) × ℝ => (arc i).xi x.1.1 :=
    (arc i).continuous_xi.comp (continuous_fst.comp continuous_fst)
  have hcO : Continuous fun x : ((ℝ × ℝ) × ℝ) × ℝ => (arc i).off x.1.1 :=
    (arc i).continuous_off.comp (continuous_fst.comp continuous_fst)
  have hm : ((arc i).lo + (arc i).hi) / 2 ∈ Ioo (arc i).lo (arc i).hi := by
    have := (arc i).lo_lt_hi
    constructor <;> linarith
  obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ :=
    ContinuousMap.exists_homotopic_of_forall_mem (S := lensRegion P D arc ε i)
    (F := fun x : ((ℝ × ℝ) × ℝ) × ℝ => (x.1.1, (1 - x.2) * x.1.2)) (by fun_prop)
    (fun p hp t ht => mem_lensRegion_mul hε0 hεP hD1 hD2 hD3 hp ht)
  obtain ⟨a₂, b₂, ha₂, hb₂, h₂⟩ :=
    ContinuousMap.exists_homotopic_of_forall_mem (S := lensRegion P D arc ε i)
    (F := fun x : ((ℝ × ℝ) × ℝ) × ℝ => ((arc i).rot ((arc i).xi x.1.1,
      (arc i).f ((arc i).xi x.1.1) + (1 - x.2) * (arc i).off x.1.1), (0 : ℝ)))
    (((arc i).continuous_rot.comp (hcX.prodMk (((arc i).continuous_f.comp hcX).add
      ((continuous_const.sub continuous_snd).mul hcO)))).prodMk continuous_const)
    (fun p hp t ht => mem_lensRegion_zero hε0 hεP hD3 ((arc i).rot_mem_lens hp.1.1 (by
      have h1 : |(1 - t) * (arc i).off p.1| ≤ |(arc i).off p.1| := by
        rw [abs_mul, abs_of_nonneg (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t)]
        exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])
      have h2 : |(arc i).off p.1| < infDist ((arc i).point ((arc i).xi p.1))
          (arcAvoid P arc i) / 2 := hp.1.2
      simpa using lt_of_le_of_lt h1 h2)))
  obtain ⟨a₃, b₃, ha₃, hb₃, h₃⟩ :=
    ContinuousMap.exists_homotopic_of_forall_mem (S := lensRegion P D arc ε i)
    (F := fun x : ((ℝ × ℝ) × ℝ) × ℝ => ((arc i).point
      ((1 - x.2) * (arc i).xi x.1.1 + x.2 * (((arc i).lo + (arc i).hi) / 2)), (0 : ℝ)))
    (((arc i).continuous_point.comp (((continuous_const.sub continuous_snd).mul hcX).add
      (continuous_snd.mul continuous_const))).prodMk continuous_const)
    (fun p hp t ht => mem_lensRegion_zero hε0 hεP hD3 (h.point_mem_arcLens hP
      ((convex_Ioo _ _) hp.1.1 hm (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1 (by ring))))
  have e₁ : a₁ = ContinuousMap.id _ := by
    ext x : 1
    exact Subtype.ext (by rw [ha₁]; simp)
  have e₂ : b₁ = a₂ := by
    ext x : 1
    refine Subtype.ext ?_
    rw [hb₁, ha₂]
    refine Prod.ext ?_ (by simp)
    have e : (arc i).f ((arc i).xi (x : (ℝ × ℝ) × ℝ).1) + (1 - 0) * (arc i).off (x : (ℝ × ℝ) × ℝ).1
        = (arc i).eta (x : (ℝ × ℝ) × ℝ).1 := by
      unfold PlaneArc.off
      ring
    show (x : (ℝ × ℝ) × ℝ).1 = (arc i).rot (_, _)
    rw [e, PlaneArc.rot_xi_eta]
  have e₃ : b₂ = a₃ := by
    ext x : 1
    refine Subtype.ext ?_
    rw [hb₂, ha₃]
    simp [PlaneArc.point]
  have e₄ : b₃ = ContinuousMap.const _ ⟨((arc i).point (((arc i).lo + (arc i).hi) / 2), 0),
      mem_lensRegion_zero hε0 hεP hD3 (h.point_mem_arcLens hP hm)⟩ := by
    ext x : 1
    exact Subtype.ext (by rw [hb₃]; simp)
  rw [e₁, e₂] at h₁
  rw [e₃] at h₂
  rw [e₄] at h₃
  exact IsSimplyConnected.of_id_homotopic_const ((h₁.trans h₂).trans h₃)

/-! ### The two sides of an arc -/

/-- A side of the arc `i` in the region over its lens: the points over the lens, outside the
curtain `D`, at which the sign `σ` times the second rotated coordinate measured from the arc
is positive. -/
def lensSide (P : Set (ℝ × ℝ)) (D : Set ((ℝ × ℝ) × ℝ)) (arc : ι → PlaneArc) (i : ι) (σ : ℝ) :
    Set ((ℝ × ℝ) × ℝ) :=
  {p | p.1 ∈ arcLens P arc i ∧ 0 < σ * (arc i).off p.1 ∧ p ∉ D}

theorem isOpen_lensSide (hD : IsClosed D) (i : ι) (σ : ℝ) :
    IsOpen (lensSide P D arc i σ) :=
  ((isOpen_arcLens i).preimage continuous_fst).inter
    ((isOpen_lt continuous_const
      (continuous_const.mul ((arc i).continuous_off.comp continuous_fst))).inter
      hD.isOpen_compl)

theorem disjoint_lensSide (i : ι) :
    Disjoint (lensSide P D arc i (-1)) (lensSide P D arc i 1) := by
  rw [Set.disjoint_left]
  intro p h1 h2
  have := h1.2.1
  have := h2.2.1
  linarith

/-- The part of the region over a lens that lies in the region above the arcs consists of the
two sides of the arc. -/
theorem lensRegion_inter_upperRegion (i : ι) :
    lensRegion P D arc ε i ∩ upperRegion D arc ε =
      lensSide P D arc i (-1) ∪ lensSide P D arc i 1 := by
  ext p
  constructor
  · rintro ⟨hO, hY⟩
    have hoff : (arc i).off p.1 ≠ 0 := by
      intro h0
      have hc : p.1 ∈ (arc i).carrier := ((arc i).mem_carrier_iff_of_mem_lens hO.1).2 h0
      have h1 : ε p.1 < p.2 := by
        by_contra hcon
        exact hY.2 ⟨mem_iUnion.2 ⟨i, hc⟩, not_lt.1 hcon⟩
      have h2 : p.2 < ε p.1 := by
        by_contra hcon
        exact hO.2.2 ⟨hc, not_lt.1 hcon⟩
      linarith
    rcases lt_or_gt_of_ne hoff with h | h
    · exact Or.inl ⟨hO.1, by linarith, hO.2.1⟩
    · exact Or.inr ⟨hO.1, by linarith, hO.2.1⟩
  · intro hp
    have key : p.1 ∈ arcLens P arc i ∧ (arc i).off p.1 ≠ 0 ∧ p ∉ D := by
      rcases hp with hp | hp
      · exact ⟨hp.1, fun h0 => by have := hp.2.1; rw [h0] at this; simp at this, hp.2.2⟩
      · exact ⟨hp.1, fun h0 => by have := hp.2.1; rw [h0] at this; simp at this, hp.2.2⟩
    obtain ⟨hL, hoff, hD⟩ := key
    have hc : p.1 ∉ (arc i).carrier := fun hc =>
      hoff (((arc i).mem_carrier_iff_of_mem_lens hL).1 hc)
    refine ⟨⟨hL, hD, fun h => hc h.1⟩, hD, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h.1
    by_cases hji : j = i
    · exact hc (hji ▸ hj)
    · exact notMem_carrier_of_mem_arcLens hL hji hj

/-- Each side of an arc is path connected: every point is moved up to a nonnegative height,
where the side is a product of a half lens with a half line. -/
theorem IsArcFamily.isPathConnected_lensSide [Finite ι] (hP : P.Finite)
    (h : IsArcFamily P arc)
    (hD1 : ∀ (q : ℝ × ℝ) (z z' : ℝ), (q, z) ∈ D → z' ≤ z → (q, z') ∈ D)
    (hD2 : ∀ (q : ℝ × ℝ) (z : ℝ), (q, z) ∈ D → z ≤ 0)
    (hD3 : ∀ q : ℝ × ℝ, (q, (0 : ℝ)) ∈ D ↔ q ∈ P) (i : ι) {σ : ℝ} (hσ : σ * σ = 1) :
    IsPathConnected (lensSide P D arc i σ) := by
  -- the part of the side at nonnegative heights, as the image of a convex set
  set Φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun w => ((arc i).rot (w.1.1, (arc i).f w.1.1 +
    σ * w.1.2 * (infDist ((arc i).point w.1.1) (arcAvoid P arc i) / 2)), w.2) with hΦ
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun w : (ℝ × ℝ) × ℝ => w.1.1 := continuous_fst.comp continuous_fst
    have h2 : Continuous fun w : (ℝ × ℝ) × ℝ => w.1.2 := continuous_snd.comp continuous_fst
    have h3 : Continuous fun w : (ℝ × ℝ) × ℝ =>
        infDist ((arc i).point w.1.1) (arcAvoid P arc i) / 2 :=
      ((continuous_infDist_pt _).comp ((arc i).continuous_point.comp h1)).div_const 2
    exact ((arc i).continuous_rot.comp (h1.prodMk (((arc i).continuous_f.comp h1).add
      ((continuous_const.mul h2).mul h3)))).prodMk continuous_snd
  set C : Set ((ℝ × ℝ) × ℝ) := (Ioo (arc i).lo (arc i).hi ×ˢ Ioo (0 : ℝ) 1) ×ˢ Ici (0 : ℝ)
    with hC
  have hCconv : Convex ℝ C := ((convex_Ioo _ _).prod (convex_Ioo _ _)).prod (convex_Ici _)
  have hCne : C.Nonempty :=
    ⟨((((arc i).lo + (arc i).hi) / 2, 1 / 2), 0), ⟨⟨by
      have := (arc i).lo_lt_hi
      constructor <;> linarith, by norm_num⟩, by simp⟩⟩
  have hA : IsPathConnected (Φ '' C) := (hCconv.isPathConnected hCne).image hΦc
  have hAsub : Φ '' C ⊆ lensSide P D arc i σ := by
    rintro _ ⟨w, ⟨⟨hw1, hw2⟩, hw3⟩, rfl⟩
    have hpos := h.infDist_pos hP hw1
    have hL : (arc i).rot (w.1.1, (arc i).f w.1.1 +
        σ * w.1.2 * (infDist ((arc i).point w.1.1) (arcAvoid P arc i) / 2)) ∈
        arcLens P arc i := by
      refine (arc i).rot_mem_lens hw1 ?_
      have e : (arc i).f w.1.1 + σ * w.1.2 *
          (infDist ((arc i).point w.1.1) (arcAvoid P arc i) / 2) - (arc i).f w.1.1 =
          σ * (w.1.2 * (infDist ((arc i).point w.1.1) (arcAvoid P arc i) / 2)) := by ring
      have hσ1 : |σ| = 1 := by
        have : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
        nlinarith [abs_nonneg σ]
      show |(arc i).f w.1.1 + σ * w.1.2 *
          (infDist ((arc i).point w.1.1) (arcAvoid P arc i) / 2) - (arc i).f w.1.1| < _
      rw [e, abs_mul, hσ1, one_mul, abs_of_nonneg (mul_nonneg hw2.1.le (by linarith))]
      nlinarith [hw2.2]
    refine ⟨hL, ?_, notMem_of_nonneg hD2 hD3 (notMem_of_mem_arcLens hL) hw3⟩
    show 0 < σ * (arc i).off ((arc i).rot _)
    rw [PlaneArc.off_rot]
    have e : σ * ((arc i).f w.1.1 + σ * w.1.2 *
        (infDist ((arc i).point w.1.1) (arcAvoid P arc i) / 2) - (arc i).f w.1.1) =
        (σ * σ) * (w.1.2 * (infDist ((arc i).point w.1.1) (arcAvoid P arc i) / 2)) := by ring
    rw [e, hσ, one_mul]
    exact mul_pos hw2.1 (by linarith)
  -- every point of the side is joined to this part
  have hjoin : ∀ p ∈ lensSide P D arc i σ, ∃ p' ∈ Φ '' C, JoinedIn (lensSide P D arc i σ) p' p := by
    intro p hp
    refine ⟨(p.1, max p.2 0), ?_, ?_⟩
    · have hr : 0 < (arc i).rad (arcAvoid P arc i) p.1 := (arc i).rad_pos_of_mem_lens hp.1
      have hlt : |(arc i).off p.1| < (arc i).rad (arcAvoid P arc i) p.1 := hp.1.2
      have habs : |(arc i).off p.1| = σ * (arc i).off p.1 := by
        have h1 : |σ * (arc i).off p.1| = σ * (arc i).off p.1 := abs_of_pos hp.2.1
        have hσ1 : |σ| = 1 := by
          have : |σ| * |σ| = 1 := by rw [← abs_mul, hσ, abs_one]
          nlinarith [abs_nonneg σ]
        rw [← h1, abs_mul, hσ1, one_mul]
      refine ⟨(((arc i).xi p.1, σ * (arc i).off p.1 / (arc i).rad (arcAvoid P arc i) p.1),
        max p.2 0), ⟨⟨hp.1.1, div_pos hp.2.1 hr, ?_⟩, mem_Ici.2 (le_max_right _ _)⟩, ?_⟩
      · rw [div_lt_one hr, ← habs]
        exact hlt
      · refine Prod.ext ?_ rfl
        have e : (arc i).f ((arc i).xi p.1) + σ * (σ * (arc i).off p.1 /
            (arc i).rad (arcAvoid P arc i) p.1) *
            (infDist ((arc i).point ((arc i).xi p.1)) (arcAvoid P arc i) / 2) =
            (arc i).eta p.1 := by
          have hr' : infDist ((arc i).point ((arc i).xi p.1)) (arcAvoid P arc i) / 2 =
            (arc i).rad (arcAvoid P arc i) p.1 := rfl
          rw [hr']
          have : σ * (σ * (arc i).off p.1 / (arc i).rad (arcAvoid P arc i) p.1) *
              (arc i).rad (arcAvoid P arc i) p.1 = (σ * σ) * (arc i).off p.1 := by
            field_simp
          rw [this, hσ, one_mul]
          unfold PlaneArc.off
          ring
        show (arc i).rot (_, _) = p.1
        rw [e, PlaneArc.rot_xi_eta]
    · refine JoinedIn.of_segment_subset ?_
      intro w hw
      have hw' := Prod.segment_subset (𝕜 := ℝ) _ _ hw
      have hw1 : w.1 = p.1 := by
        have := hw'.1
        rw [segment_same] at this
        exact this
      have hw2 : p.2 ≤ w.2 := by
        have := hw'.2
        rw [segment_symm, segment_eq_Icc (le_max_left _ _)] at this
        exact this.1
      refine ⟨hw1 ▸ hp.1, hw1 ▸ hp.2.1, fun hD => hp.2.2 ?_⟩
      have : (p.1, w.2) ∈ D := by rw [← hw1]; exact hD
      exact hD1 p.1 w.2 p.2 this hw2
  obtain ⟨x₀, hx₀⟩ := hA.nonempty
  refine ⟨x₀, hAsub hx₀, fun y hy => ?_⟩
  obtain ⟨y', hy', hj⟩ := hjoin y hy
  exact ((hA.joinedIn x₀ hx₀ y' hy').mono hAsub).trans hj

/-! ### The complement of the arcs over a curtain -/

/-- The complement of the curtain and of the arcs at the height `ε` is the union of the region
above the arcs and of the regions over the lenses. -/
theorem IsArcFamily.compl_union_arcGraph [Finite ι] (hP : P.Finite) (h : IsArcFamily P arc)
    (hεP : ∀ q, ε q = 0 ↔ q ∈ P)
    (hD1 : ∀ (q : ℝ × ℝ) (z z' : ℝ), (q, z) ∈ D → z' ≤ z → (q, z') ∈ D)
    (hD3 : ∀ q : ℝ × ℝ, (q, (0 : ℝ)) ∈ D ↔ q ∈ P) :
    (D ∪ arcGraph arc ε)ᶜ = upperRegion D arc ε ∪ ⋃ i, lensRegion P D arc ε i := by
  ext p
  simp only [mem_compl_iff, mem_union, not_or, mem_iUnion]
  constructor
  · rintro ⟨hD, hG⟩
    by_cases hY : p ∈ upperRegion D arc ε
    · exact Or.inl hY
    · right
      have hc : p.1 ∈ ⋃ i, (arc i).carrier ∧ p.2 ≤ ε p.1 := by
        by_contra hcon
        exact hY ⟨hD, hcon⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hc.1
      have hlt : p.2 < ε p.1 := lt_of_le_of_ne hc.2 fun he => hG ⟨hc.1, he⟩
      have hnP : p.1 ∉ P := by
        intro hPp
        have h0 : ε p.1 = 0 := (hεP p.1).2 hPp
        exact hD (hD1 p.1 0 p.2 ((hD3 p.1).2 hPp) (by linarith))
      obtain ⟨ξ, hξ, hpξ⟩ := hi
      have hξ' : ξ ∈ Ioo (arc i).lo (arc i).hi := by
        refine ⟨lt_of_le_of_ne hξ.1 ?_, lt_of_le_of_ne hξ.2 ?_⟩
        · rintro rfl
          exact hnP (hpξ ▸ h.lo_mem i)
        · rintro rfl
          exact hnP (hpξ ▸ h.hi_mem i)
      refine ⟨i, ?_, hD, fun hh => not_lt.2 hh.2 hlt⟩
      rw [← hpξ]
      exact h.point_mem_arcLens hP hξ'
  · rintro (hY | ⟨i, hO⟩)
    · exact ⟨hY.1, fun hG => hY.2 ⟨hG.1, hG.2.le⟩⟩
    · refine ⟨hO.2.1, fun hG => ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hG.1
      by_cases hji : j = i
      · subst hji
        exact hO.2.2 ⟨hj, hG.2.ge⟩
      · exact notMem_carrier_of_mem_arcLens hO.1 hji hj

end Regions

/-- The complement of the arcs of a family, lifted to the height `ε`, and of a closed curtain
`D` below the horizontal plane that hangs from the end points of the arcs, is open and path
connected, and its fundamental group is free on the arcs. -/
theorem IsArcFamily.nonempty_mulEquiv_freeGroup {ι : Type} [Finite ι] {P : Set (ℝ × ℝ)}
    (hP : P.Finite) {arc : ι → PlaneArc} (h : IsArcFamily P arc) {ε : ℝ × ℝ → ℝ}
    (hε : Continuous ε) (hε0 : ∀ q, 0 ≤ ε q) (hεP : ∀ q, ε q = 0 ↔ q ∈ P)
    {D : Set ((ℝ × ℝ) × ℝ)} (hD : IsClosed D)
    (hD1 : ∀ (q : ℝ × ℝ) (z z' : ℝ), (q, z) ∈ D → z' ≤ z → (q, z') ∈ D)
    (hD2 : ∀ (q : ℝ × ℝ) (z : ℝ), (q, z) ∈ D → z ≤ 0)
    (hD3 : ∀ q : ℝ × ℝ, (q, (0 : ℝ)) ∈ D ↔ q ∈ P) :
    IsOpen (D ∪ arcGraph arc ε)ᶜ ∧ IsPathConnected (D ∪ arcGraph arc ε)ᶜ ∧
      ∀ x : ↥(D ∪ arcGraph arc ε)ᶜ,
        Nonempty (FundamentalGroup ↥(D ∪ arcGraph arc ε)ᶜ x ≃* FreeGroup ι) := by
  rw [h.compl_union_arcGraph hP hεP hD1 hD3]
  have hYo : IsOpen (upperRegion D arc ε) := isOpen_upperRegion hε hD
  have hOo : ∀ i, IsOpen (lensRegion P D arc ε i) := fun i => isOpen_lensRegion hε hD i
  have hYsc : IsSimplyConnected (upperRegion D arc ε) := isSimplyConnected_upperRegion hε hD1 hD2
  have hOsc : ∀ i, IsSimplyConnected (lensRegion P D arc ε i) := fun i =>
    h.isSimplyConnected_lensRegion hP hε0 hεP hD1 hD2 hD3 i
  have hSc : ∀ (i : ι) (σ : ℝ), σ * σ = 1 → IsPathConnected (lensSide P D arc i σ) :=
    fun i σ hσ => h.isPathConnected_lensSide hP hD1 hD2 hD3 i hσ
  obtain ⟨y₀, hy₀⟩ := hYsc.nonempty
  have hpc : IsPathConnected (upperRegion D arc ε ∪ ⋃ i, lensRegion P D arc ε i) := by
    have hY := hYsc.isPathConnected
    refine ⟨y₀, Or.inl hy₀, ?_⟩
    rintro y (hy | hy)
    · exact (hY.joinedIn y₀ hy₀ y hy).mono subset_union_left
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      obtain ⟨z, hz⟩ := (hSc i 1 (by norm_num)).nonempty
      have hz' : z ∈ lensRegion P D arc ε i ∩ upperRegion D arc ε := by
        rw [lensRegion_inter_upperRegion]
        exact Or.inr hz
      exact ((hY.joinedIn y₀ hy₀ z hz'.2).mono subset_union_left).trans
        (((hOsc i).isPathConnected.joinedIn z hz'.1 y hi).mono
          (subset_union_of_subset_right (subset_iUnion _ i) _))
  refine ⟨hYo.union (isOpen_iUnion hOo), hpc, fun x => ?_⟩
  obtain ⟨ψ, -⟩ := FundamentalGroup.exists_mulEquiv_freeGroup_of_sheets
    (O := lensRegion P D arc ε) (Sm := fun i => lensSide P D arc i (-1))
    (Sp := fun i => lensSide P D arc i 1) hYo hOo hYsc hOsc
    (fun i j hij => Set.disjoint_left.2 fun p hi hj =>
      Set.disjoint_left.1 (disjoint_arcLens hij) hi.1 hj.1)
    (fun i => isOpen_lensSide hD i _) (fun i => isOpen_lensSide hD i _)
    (fun i => lensRegion_inter_upperRegion i) (fun i => disjoint_lensSide i)
    (fun i => hSc i (-1) (by norm_num)) (fun i => hSc i 1 (by norm_num)) hy₀
  have : PathConnectedSpace ↥(upperRegion D arc ε ∪ ⋃ i, lensRegion P D arc ε i) :=
    isPathConnected_iff_pathConnectedSpace.1 hpc
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x _).trans ψ⟩

/-- The mirror image of `Knot.IsArcFamily.nonempty_mulEquiv_freeGroup` under `(q, z) ↦ (q, -z)`:
the arcs are lifted to the height `-ε` and the curtain lies above the horizontal plane. -/
theorem IsArcFamily.nonempty_mulEquiv_freeGroup_neg {ι : Type} [Finite ι] {P : Set (ℝ × ℝ)}
    (hP : P.Finite) {arc : ι → PlaneArc} (h : IsArcFamily P arc) {ε : ℝ × ℝ → ℝ}
    (hε : Continuous ε) (hε0 : ∀ q, 0 ≤ ε q) (hεP : ∀ q, ε q = 0 ↔ q ∈ P)
    {D : Set ((ℝ × ℝ) × ℝ)} (hD : IsClosed D)
    (hD1 : ∀ (q : ℝ × ℝ) (z z' : ℝ), (q, z) ∈ D → z ≤ z' → (q, z') ∈ D)
    (hD2 : ∀ (q : ℝ × ℝ) (z : ℝ), (q, z) ∈ D → 0 ≤ z)
    (hD3 : ∀ q : ℝ × ℝ, (q, (0 : ℝ)) ∈ D ↔ q ∈ P) :
    IsOpen (D ∪ arcGraph arc fun q => -ε q)ᶜ ∧
      IsPathConnected (D ∪ arcGraph arc fun q => -ε q)ᶜ ∧
      ∀ x : ↥(D ∪ arcGraph arc fun q => -ε q)ᶜ,
        Nonempty (FundamentalGroup ↥(D ∪ arcGraph arc fun q => -ε q)ᶜ x ≃* FreeGroup ι) := by
  set σ : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ := (Homeomorph.refl (ℝ × ℝ)).prodCongr (Homeomorph.neg ℝ)
    with hσ
  have hσa : ∀ p : (ℝ × ℝ) × ℝ, σ p = (p.1, -p.2) := fun p => rfl
  obtain ⟨h1, h2, h3⟩ := h.nonempty_mulEquiv_freeGroup hP hε hε0 hεP (D := σ ⁻¹' D)
    (hD.preimage σ.continuous)
    (fun q z z' hz hzz' => hD1 q (-z) (-z') hz (neg_le_neg hzz'))
    (fun q z hz => by
      have := hD2 q (-z) hz
      linarith)
    (fun q => by
      rw [← hD3 q, mem_preimage, hσa]
      simp)
  have hiff : ∀ p : (ℝ × ℝ) × ℝ, p ∈ (σ ⁻¹' D ∪ arcGraph arc ε)ᶜ ↔
      σ p ∈ (D ∪ arcGraph arc fun q => -ε q)ᶜ := by
    intro p
    simp only [mem_compl_iff, mem_union, not_or, mem_preimage, arcGraph, Set.mem_ofPred_eq, hσa,
      neg_inj]
  have hpre : σ ⁻¹' (D ∪ arcGraph arc fun q => -ε q)ᶜ = (σ ⁻¹' D ∪ arcGraph arc ε)ᶜ := by
    ext p
    exact (hiff p).symm
  refine ⟨?_, ?_, fun x => ?_⟩
  · rw [← σ.isOpen_preimage, hpre]
    exact h1
  · rw [← σ.image_preimage (D ∪ arcGraph arc fun q => -ε q)ᶜ, hpre]
    exact h2.image σ.continuous
  · set e : ↥(σ ⁻¹' D ∪ arcGraph arc ε)ᶜ ≃ₜ ↥(D ∪ arcGraph arc fun q => -ε q)ᶜ :=
      σ.subtype hiff with he
    obtain ⟨ψ⟩ := h3 (e.symm x)
    have key : ∀ y : ↥(D ∪ arcGraph arc fun q => -ε q)ᶜ, y = x →
        Nonempty (FundamentalGroup ↥(D ∪ arcGraph arc fun q => -ε q)ᶜ y ≃* FreeGroup ι) →
        Nonempty (FundamentalGroup ↥(D ∪ arcGraph arc fun q => -ε q)ᶜ x ≃* FreeGroup ι) := by
      rintro y rfl hy
      exact hy
    exact key (e (e.symm x)) (e.apply_symm_apply x)
      ⟨(MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective e (e.symm x))).symm.trans
        ψ⟩

end Knot
