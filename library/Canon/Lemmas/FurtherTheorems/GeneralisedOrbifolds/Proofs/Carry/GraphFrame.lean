/-
Columns round the coupons and tubes round the ribbons of a graph.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.StraightBall
import Canon.Homfly.GraphBasis.Proofs.Spanning.Tubes
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.RowComparison

/-!
# Frames of graphs

A frame of a graph has a column round every coupon, in which the legs are graphs over the height
and straight at both ends, and a tube round every ribbon.  The middle of a tube begins and ends in
the straight ends of legs, or goes on to the face at a free base.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.ribbonPoints`: the points of the ribbons of a diagram.
* `FurtherTheorems.GeneralisedOrbifolds.CouponColumns`: the columns.
* `FurtherTheorems.GeneralisedOrbifolds.GraphFrame`: frames.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.GraphFrame.exists_not_isFree`: no ribbon of a graph with a
  frame is free at both ends.
-/

open CategoryTheory DGGPR.Spanning MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open scoped ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The second coordinates of the points of the row of `n` entries. -/
def legPlace (n : ℕ) (i : Fin n) : ℝ :=
  RibbonDiagramB.rowY (RibbonDiagramB.listRow (List.replicate n ((), true)))
    (i.cast (by rw [RibbonDiagramB.ends_listRow, List.length_replicate]))

/-- The heights of the legs on a base of the standard square. -/
def legHeights (top : Bool) : Set ℝ :=
  if top then Icc (2 / 3) 2 else Icc (-1) (1 / 3)

/-- The heights of the straight ends of length `δ` in the cube. -/
def endHeights (δ : ℝ) (top : Bool) : Set ℝ :=
  if top then Icc (1 - δ) 2 else Icc (-1) δ

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B)

/-- The points of the ribbons of a diagram in the open cube, with the vectors of its figure and
the number of the ribbon. -/
def ribbonPoints :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Fin D.graph.ribbons) :=
  {z | z.1 ∈ openCube ∧ ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
    z = (D.strand r s, (x * outward (D.graph.dir r)) • deriv (D.strand r) s,
      y • D.framing r s + k • deriv (D.strand r) s, r)}

/-- **Columns round the coupons** of a graph, in `O`.  In the column of a coupon the graph is the
standard square with legs that are graphs over the height, in their order, and straight over the
places of a row at both ends. -/
structure CouponColumns (O : Set (ℝ × ℝ × ℝ)) where
  /-- The length of the straight ends in the cube. -/
  δ : ℝ
  /-- The columns. -/
  region : Fin D.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- Their domains. -/
  regionDom : Fin D.graph.coupons → Set (ℝ × ℝ × ℝ)
  /-- The first coordinates of the legs over the height. -/
  legFst : ∀ c top, Fin (D.graph.legs c top).length → ℝ → ℝ
  /-- Their second coordinates. -/
  legSnd : ∀ c top, Fin (D.graph.legs c top).length → ℝ → ℝ
  /-- The slopes of their framings. -/
  legSlope : ∀ c top, Fin (D.graph.legs c top).length → ℝ → ℝ
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 3
  region_chart : ∀ c, IsChartInto O column (regionDom c) (region c)
  region_disjoint : Pairwise fun c c' => Disjoint (region c '' column) (region c' '' column)
  plaque_eq : ∀ c, ∀ q ∈ unitSquare, region c (RibbonDiagramB.square q) = D.plaque c q
  leg_smooth : ∀ c top i, ContDiff ℝ ∞ (legFst c top i) ∧ ContDiff ℝ ∞ (legSnd c top i) ∧
    ContDiff ℝ ∞ (legSlope c top i)
  /-- The legs are attached across the bases of the standard square. -/
  leg_attached : ∀ c top i, legFst c top i (1 / 3 + level top / 3) = 1 / 2 ∧
    deriv (legFst c top i) (1 / 3 + level top / 3) = 0 ∧
    legSnd c top i (1 / 3 + level top / 3) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  leg_mem : ∀ c top i, ∀ z ∈ legHeights top,
    legFst c top i z ∈ Ioo (0 : ℝ) 1 ∧ legSnd c top i z ∈ Ioo (0 : ℝ) 1
  leg_order : ∀ c top, ∀ z ∈ legHeights top, StrictMono fun i => legSnd c top i z
  leg_straight : ∀ c top i, ∀ z ∈ endHeights δ top,
    legFst c top i z = 1 / 2 ∧ legSnd c top i z = legPlace _ i ∧ legSlope c top i z = 0
  /-- The ribbons in the column of a coupon are the legs. -/
  leg_shape : ∀ c, {z ∈ ribbonPoints D | z.1 ∈ region c '' columnSlab} = push (region c) ''
    {w | ∃ top i, ∃ z ∈ legHeights top ∩ Ioo (-1) 2, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
      w = ((legFst c top i z, legSnd c top i z, z),
        (x * outward (D.graph.upward ((D.graph.legs c top).get i) !top)) •
          ((deriv (legFst c top i) z, deriv (legSnd c top i) z, 1) : ℝ × ℝ × ℝ),
        y • ((1, legSlope c top i z, 0) : ℝ × ℝ × ℝ) +
          k • ((deriv (legFst c top i) z, deriv (legSnd c top i) z, 1) : ℝ × ℝ × ℝ),
        ((D.graph.legs c top).get i).1)}

open Classical in
/-- Whether the tube of a ribbon, in its direction, goes on to a free base above or below.  For a
ribbon that is free at both ends only the base above counts. -/
def freeSide (r : Fin D.graph.ribbons) : Option Bool :=
  if D.graph.IsFree (r, D.graph.dir r) then some true
  else if D.graph.IsFree (r, !D.graph.dir r) then some false else none

/-- The heights of the middle of the tube of a ribbon, in the direction of the ribbon, with all
that follows towards a free base, on one side only. -/
def tubeMiddle (r : Fin D.graph.ribbons) : Set ℝ :=
  tubeMid (freeSide D r)

/-- The tube of a ribbon. -/
def tubeBox (r : Fin D.graph.ribbons) : Set (ℝ × ℝ × ℝ) :=
  overSquare (tubeHeights (freeSide D r))

/-- The middle of the tube, over the open square. -/
def tubeCore (r : Fin D.graph.ribbons) : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ openSquare ∧ p.2.2 ∈ tubeMiddle D r}

/-- **A frame of a graph** in `O`: columns round the coupons, tubes round the ribbons and a thin
neighbourhood, which in a tube is what lies over the open square.  Every tube goes to one face at
most, so a graph with a ribbon that is free at both ends has no frame. -/
structure GraphFrame (O : Set (ℝ × ℝ × ℝ)) extends CouponColumns D O where
  /-- A thin neighbourhood of the graph. -/
  V : Set (ℝ × ℝ × ℝ)
  /-- The tubes, along the ribbons. -/
  tube : Fin D.graph.ribbons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- Their domains. -/
  tubeDom : Fin D.graph.ribbons → Set (ℝ × ℝ × ℝ)
  isOpen_V : IsOpen V
  V_subset : V ⊆ O
  support_subset : D.support ∩ openCube ⊆ V
  /-- The neighbourhood holds short vertical tubes at the free ends. -/
  V_end : ∀ top, ∀ a ∈ (if top then B else A).pts, ∃ Q ε, IsOpen Q ∧ a.1 ∈ Q ∧ 0 < ε ∧
    ∀ q ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level top| < ε → ((q.1, q.2, t) : ℝ × ℝ × ℝ) ∈ V
  tube_chart : ∀ r, IsChartInto O (tubeBox D r) (tubeDom r) (tube r)
  tube_mem : ∀ r, ∀ p ∈ tubeBox D r, tube r p ∈ V ↔ (p.1, p.2.1) ∈ openSquare
  tube_disjoint : Pairwise fun r r' => Disjoint (tube r '' tubeBox D r) (tube r' '' tubeBox D r')
  /-- The ribbon is the axis of its tube. -/
  tube_shape : ∀ r, {z ∈ ribbonPoints D | z.1 ∈ tube r '' tubeBox D r} = push (tube r) ''
    {w | ∃ t ∈ Icc (-1 : ℝ) 2 ∪ tubeMiddle D r, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
      w = ((1 / 2, 1 / 2, t), (0, 0, x), (y, 0, k), r)}
  /-- At a free base the tube goes to the face. -/
  face_limit : ∀ r e, D.graph.IsFree (r, e) → ∀ η > (0 : ℝ), ∃ z₀ ∈ tubeMiddle D r,
    ∀ p ∈ tubeBox D r, (if e = D.graph.dir r then z₀ ≤ p.2.2 else p.2.2 ≤ z₀) →
      |(tube r p).2.2 - (D.strand r (level e)).2.2| < η
  /-- In a column the neighbourhood is in the middle of the cube or in middles of tubes. -/
  capture : ∀ c, ∀ p ∈ column, region c p ∈ V →
    p ∈ middleBox δ ∨ ∃ r, region c p ∈ tube r '' tubeCore D r
  /-- The columns and the middles of the tubes cover the neighbourhood. -/
  cover : ∀ p ∈ V, (∃ c, p ∈ region c '' columnSlab) ∨ ∃ r, p ∈ tube r '' tubeCore D r

variable {D} in
/-- In a graph with a frame no ribbon is free at both ends. -/
theorem GraphFrame.exists_not_isFree {O : Set (ℝ × ℝ × ℝ)} (F : GraphFrame D O)
    (r : Fin D.graph.ribbons) : ∃ e, ¬D.graph.IsFree (r, e) := by
  by_contra! h
  have hm : tubeMiddle D r = Ioo (3 / 8) 3 := by rw [tubeMiddle, freeSide, if_pos (h _), tubeMid]
  have hp : ((1 / 2, 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ tubeBox D r :=
    ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, Or.inl ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨top, a, -, -, -, hend, -⟩ := D.free_end _ (h !D.graph.dir r)
  have hlim : (F.tube r (1 / 2, 1 / 2, 0)).2.2 = level top := by
    refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_forall_pos_lt_add fun η hη => ?_)
      (abs_nonneg _)))
    obtain ⟨z₀, hz₀, hv⟩ := F.face_limit r (!D.graph.dir r) (h _) η hη
    rw [hm] at hz₀
    have := hv _ hp (by simpa using (show (0 : ℝ) ≤ 3 / 8 by norm_num).trans hz₀.1.le)
    rwa [hend, ← zero_add η] at this
  have hcube : F.tube r (1 / 2, 1 / 2, 0) ∈ openCube := by
    have := (F.tube_shape r).symm.subset ⟨_, ⟨0, Or.inl ⟨by norm_num, by norm_num⟩, 1, one_pos, 1,
      one_pos, 0, rfl⟩, rfl⟩
    exact this.1.1
  have := hcube.2
  rw [hlim] at this
  cases top <;> simp [level] at this

end FurtherTheorems.GeneralisedOrbifolds

end
