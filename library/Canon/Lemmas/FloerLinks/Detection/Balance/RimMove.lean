/-
Lemmas only: a rim shift is a move in the window of its two cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.RimExact
import Canon.Lemmas.FloerLinks.Detection.Balance.RimPattern
import Canon.Lemmas.FloerLinks.Detection.Balance.StackMove

/-!
# The move at a rim spot

A rim spot is the pattern of `FloerLinks.Detection.rimPattern` in coordinates of its own
(`FloerLinks.Detection.RimSpot.point`).  So its shift is a stack shift whose parts leave the
window across the edge of the rim before the first vertex: the redrawn chain is sampled and the
parities of the owned vertices change by the pieces of the three squares there
(`FloerLinks.Detection.IsRimSpot.exists_windowMove`).
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace)

/-- An octant in the coordinates along the plane normals, the sides turned. -/
def rimFrame (p q : Plane) (b b' : Bool) (o : Lattice.Octant) : Lattice.Octant :=
  (o.side (thirdPlane p q), o.side p == b, o.side q == b')

/-- An axis in these coordinates. -/
def rimFrameAxis (p q r : Plane) : Plane :=
  if r = thirdPlane p q then .yz else if r = p then .xz else .xy

/-- The frame of two planes takes axes to axes. -/
theorem isAxisChange_rimFrame {p q : Plane} (h : p ≠ q) (b b' : Bool) :
    IsAxisChange (rimFrame p q b b') (rimFrameAxis p q) := by
  refine ⟨Finite.injective_iff_bijective.1 fun o o' e => ?_,
    ⟨fun r r' e => ?_, fun r => ?_⟩, fun o r => ?_, fun o o' r => ?_⟩
  · obtain ⟨i, j, k⟩ := o
    obtain ⟨i', j', k'⟩ := o'
    cases p <;> cases q <;> first
      | exact absurd rfl h
      | (revert e; cases b <;> cases b' <;>
          simp [rimFrame, thirdPlane, Lattice.Octant.side] <;> tauto)
  · cases p <;> cases q <;> first
      | exact absurd rfl h
      | (cases r <;> cases r' <;> simp [rimFrameAxis, thirdPlane] at e ⊢)
  · cases p <;> cases q <;> first
      | exact absurd rfl h
      | (cases r <;> first | exact ⟨.xy, rfl⟩ | exact ⟨.xz, rfl⟩ | exact ⟨.yz, rfl⟩)
  · obtain ⟨i, j, k⟩ := o
    cases p <;> cases q <;> first
      | exact absurd rfl h
      | (cases r <;> cases b <;> cases b' <;>
          simp [rimFrame, rimFrameAxis, thirdPlane, Lattice.Octant.side, Lattice.Octant.flip])
  · cases p <;> cases q <;> first
      | exact absurd rfl h
      | (cases r <;> cases b <;> cases b' <;>
          simp [rimFrame, rimFrameAxis, thirdPlane, Lattice.Octant.side])

/-- A vertex is a corner of the cubes just when one of its cubes is among them. -/
theorem mem_cubeVertices_iff {K : Finset Vertex} {v : Vertex} :
    v ∈ cubeVertices K ↔ ∃ o, Lattice.octantCube v o ∈ K := by
  simp only [cubeVertices, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, ⟨i, j, k⟩, rfl⟩
    refine ⟨(!i, !j, !k), ?_⟩
    convert hc using 1
    cases i <;> cases j <;> cases k <;> simp [Lattice.octantCube, cubeCorner]
  · rintro ⟨⟨i, j, k⟩, ho⟩
    refine ⟨_, ho, (!i, !j, !k), ?_⟩
    cases i <;> cases j <;> cases k <;> simp [Lattice.octantCube, cubeCorner]

/-- Whether a square at a vertex is between two colours is seen from the octants. -/
theorem shown_octantFace (colour : Vertex → Fin 3) (v : Vertex) (o : Lattice.Octant) (p : Plane) :
    colour ((octantFace v o p).cubeOn true) ≠ colour ((octantFace v o p).cubeOn false) ↔
      IsShown (fun o => colour (Lattice.octantCube v o)) (o, p) := by
  have h₁ := Lattice.cubeOn_octantFace v o p
  have h₂ := Lattice.cubeOn_octantFace v (o.flip p) p
  rw [Lattice.octantFace_flip, Lattice.Octant.side_flip_self] at h₂
  simp only [IsShown, ← h₁, ← h₂]
  cases o.side p <;> simp [ne_comm]

namespace RimSpot

variable (F : RimSpot)

/-- The change to the coordinates of the spot on the octants at a vertex. -/
def frame : Lattice.Octant → Lattice.Octant :=
  rimFrame F.doublePlane F.singlePlane F.offDouble F.offSingle

/-- The change to the coordinates of the spot on the axes. -/
def frameAxis : Plane → Plane := rimFrameAxis F.doublePlane F.singlePlane

/-- The frame of a spot takes axes to axes. -/
theorem isAxisChange : IsAxisChange F.frame F.frameAxis := isAxisChange_rimFrame F.ne _ _

/-- The vertex with given coordinates. -/
def point (x : ℤ × ℤ × ℤ) : Vertex :=
  ⟨F.start.x + x.1 * F.axis.normal.x + dirSign F.offDouble * x.2.1 * F.doublePlane.normal.x +
      dirSign F.offSingle * x.2.2 * F.singlePlane.normal.x,
    F.start.y + x.1 * F.axis.normal.y + dirSign F.offDouble * x.2.1 * F.doublePlane.normal.y +
      dirSign F.offSingle * x.2.2 * F.singlePlane.normal.y,
    F.start.z + x.1 * F.axis.normal.z + dirSign F.offDouble * x.2.1 * F.doublePlane.normal.z +
      dirSign F.offSingle * x.2.2 * F.singlePlane.normal.z⟩

/-- The coordinates of a vertex. -/
def localPoint (v : Vertex) : ℤ × ℤ × ℤ :=
  ((planeCoords F.axis (relativeTo F.start v)).1,
    dirSign F.offDouble * (planeCoords F.doublePlane (relativeTo F.start v)).1,
    dirSign F.offSingle * (planeCoords F.singlePlane (relativeTo F.start v)).1)

/-- The coordinates determine the vertex and are determined by it. -/
theorem point_localPoint :
    (∀ v, F.point (F.localPoint v) = v) ∧ ∀ x, F.localPoint (F.point x) = x := by
  obtain ⟨⟨a, b, d⟩, p, q, hpq, up, out, _, _, _⟩ := F
  constructor <;> rintro ⟨x, y, z⟩ <;> cases p <;> cases q <;> first
    | exact absurd rfl hpq
    | (cases up <;> cases out <;>
        simp [point, localPoint, axis, thirdPlane, planeCoords, relativeTo, Plane.normal, dirSign])

/-- Different coordinates give different vertices. -/
theorem point_injective : Function.Injective F.point :=
  Function.LeftInverse.injective F.point_localPoint.2

/-- The cubes at a point in the coordinates of the spot. -/
theorem localCube_octantCube (x : ℤ × ℤ × ℤ) (o : Lattice.Octant) :
    F.localCube (Lattice.octantCube (F.point x) o) =
      (x.1 - (if (F.frame o).1 then 0 else 1), x.2.1 - (if (F.frame o).2.1 then 0 else 1),
        x.2.2 - (if (F.frame o).2.2 then 0 else 1)) := by
  obtain ⟨⟨a, b, d⟩, p, q, hpq, up, out, _, _, _⟩ := F
  obtain ⟨i, j, k⟩ := o
  obtain ⟨x, y, z⟩ := x
  cases p <;> cases q <;> first
    | exact absurd rfl hpq
    | (cases up <;> cases out <;> cases i <;> cases j <;> cases k <;>
        simp [point, localCube, axis, frame, rimFrame, thirdPlane, orientedCoord, planeCoords,
          relativeTo, Plane.normal, dirSign, Lattice.octantCube, Lattice.Octant.side] <;>
        omega)

/-- A step between points is a step along an axis. -/
theorem point_pointStep (x : ℤ × ℤ × ℤ) (o : Lattice.Octant) (r : Plane) :
    F.point (pointStep x (F.frameAxis r) ((F.frame o).side (F.frameAxis r))) =
      axisStep (F.point x) r (o.side r) := by
  have hsign : ∀ b o : Bool, dirSign b * dirSign (o == b) = dirSign o := by decide
  obtain ⟨⟨a, b, d⟩, p, q, hpq, up, out, _, _, _⟩ := F
  obtain ⟨i, j, k⟩ := o
  obtain ⟨x, y, z⟩ := x
  cases p <;> cases q <;> first
    | exact absurd rfl hpq
    | (cases r <;>
        simp [point, axis, frame, frameAxis, rimFrame, rimFrameAxis, thirdPlane, pointStep,
          Plane.normal, axisStep, Lattice.Octant.side, mul_add, hsign, add_assoc])

/-- The first vertex has the coordinates `0`. -/
theorem point_zero : F.point (0, 0, 0) = F.start := by
  simp [point]

/-- The axis of the rim is the first one. -/
theorem frameAxis_axis : F.frameAxis F.axis = .yz := if_pos rfl

/-- The corners of the moved cubes are the twelve points. -/
theorem mem_cubeVertices_cubes {v : Vertex} :
    v ∈ cubeVertices F.cubes ↔ ∃ x ∈ rimPoints, F.point x = v := by
  have hpts : ∀ x : ℤ × ℤ × ℤ, x ∈ rimPoints ↔ (x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) ∧
      (x.2.1 = 0 ∨ x.2.1 = 1) ∧ (x.2.2 = 0 ∨ x.2.2 = 1) := fun ⟨i, j, k⟩ => by
    refine ⟨fun h => ?_, ?_⟩
    · revert h
      have : ∀ x ∈ rimPoints, (x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) ∧ (x.2.1 = 0 ∨ x.2.1 = 1) ∧
          (x.2.2 = 0 ∨ x.2.2 = 1) := by decide
      exact this _
    · dsimp only
      rintro ⟨rfl | rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> decide
  rw [mem_cubeVertices_iff]
  constructor
  · rintro ⟨o, ho⟩
    refine ⟨F.localPoint v, (hpts _).2 ?_, F.point_localPoint.1 v⟩
    rw [RimSpot.mem_cubes, ← F.point_localPoint.1 v, F.localCube_octantCube] at ho
    generalize F.frame o = f at ho
    obtain ⟨i, j, k⟩ := f
    cases i <;> cases j <;> cases k <;> simp at ho <;> omega
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := (hpts x).1 hx
    obtain ⟨o, ho⟩ := F.isAxisChange.bijective.2
      (decide (x.1 = 0), decide (x.2.1 = 0), decide (x.2.2 = 0))
    refine ⟨o, ?_⟩
    rw [RimSpot.mem_cubes, F.localCube_octantCube, ho]
    simp only [decide_eq_true_eq]
    split_ifs <;> omega

/-- The colours as a pattern in the coordinates of the spot. -/
theorem colours_eq (x : ℤ × ℤ × ℤ) :
    (fun o => F.colour (Lattice.octantCube (F.point x) o)) =
        rimPattern F.low F.mixed false x ∘ F.frame ∧
      (fun o => F.movedColour (Lattice.octantCube (F.point x) o)) =
        rimPattern F.low F.mixed true x ∘ F.frame := by
  constructor <;> funext o
  · simp [colour, rimPattern, shiftedRimColour, F.localCube_octantCube]
  · simp only [movedColour, colour, rimPattern, shiftedRimColour, RimSpot.mem_cubes,
      F.localCube_octantCube, Function.comp_apply, true_and]

/-- Colours given by a pattern at the points are stacks, each part linked. -/
theorem isStackWindow_of_pattern {col : Vertex → Fin 3} {moved : Bool}
    (hcol : ∀ x, (fun o => col (Lattice.octantCube (F.point x) o)) =
      rimPattern F.low F.mixed moved x ∘ F.frame) :
    IsStackWindow col (cubeVertices F.cubes) := by
  refine ⟨fun v hv => ?_, fun P v hv w hw hsv hsw => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := F.mem_cubeVertices_cubes.1 hv
    rw [hcol x]
    exact F.isAxisChange.isStackColouring
      (stackCheck_rimPattern _ _ _ x hx).isStackColouring
  set g : ℤ × ℤ × ℤ → Lattice.Octant → Fin 3 := rimPattern F.low F.mixed moved with hg
  have hshown : ∀ (x : ℤ × ℤ × ℤ) (o : Lattice.Octant) (p : Plane),
      IsPartSquare col P (F.point x) (octantFace (F.point x) o p) ↔
        (F.frame o, F.frameAxis p) ∈ partViews (g x) P := by
    intro x o p
    rw [IsPartSquare, shown_octantFace, squarePart_octantFace, hcol x,
      F.isAxisChange.isShown_iff, F.isAxisChange.viewPart_eq]
    simp [partViews, Lattice.mem_allFaces, squareVertices_octantFace, hg]
  have hpart : ∀ x ∈ rimPoints, (∃ s, IsPartSquare col P (F.point x) s) →
      x ∈ partPoints F.low F.mixed moved P := by
    rintro x hx ⟨s, hs⟩
    obtain ⟨b, rfl, -⟩ := exists_view_of_mem col hs.1
    exact List.mem_filter.2 ⟨hx, by
      simpa using List.ne_nil_of_mem ((hshown x b.1 b.2).1 hs)⟩
  have hstep : ∀ x ∈ rimPoints, ∀ y ∈ rimPoints, PointLink F.low F.mixed moved P x y →
      PartNeighbour col (cubeVertices F.cubes) P (F.point x) (F.point y) := by
    rintro x hx y hy ⟨⟨o', p'⟩, hb, r', -, hr, he⟩
    obtain ⟨o, rfl⟩ := F.isAxisChange.bijective.2 o'
    obtain ⟨p, rfl⟩ := F.isAxisChange.bijectiveAxis.2 p'
    obtain ⟨r, rfl⟩ := F.isAxisChange.bijectiveAxis.2 r'
    have hs := (hshown x o p).2 hb
    have hbd : (octantFace (F.point x) o p).boundary (F.point x) (F.point y) ≠ 0 := by
      rw [← he, F.point_pointStep]
      rcases boundary_octantFace_units (v := F.point x)
        (show p ≠ r from fun e => hr (by rw [e])) o with e | e <;> rw [e] <;> norm_num
    exact ⟨F.mem_cubeVertices_cubes.2 ⟨x, hx, rfl⟩, F.mem_cubeVertices_cubes.2 ⟨y, hy, rfl⟩,
      _, hs, (mem_squareVertices_of_boundary hbd).2, hs.2⟩
  obtain ⟨x, hx, rfl⟩ := F.mem_cubeVertices_cubes.1 hv
  obtain ⟨y, hy, rfl⟩ := F.mem_cubeVertices_cubes.1 hw
  have hxp := hpart x hx hsv
  obtain ⟨z, hz⟩ : ∃ z, z ∈ (partPoints F.low F.mixed moved P).take 1 := by
    cases hl : partPoints F.low F.mixed moved P with
    | nil => simp [hl] at hxp
    | cons z l => exact ⟨z, by simp⟩
  have hzr : z ∈ rimPoints := (List.mem_filter.1 (List.mem_of_mem_take hz)).1
  suffices hgrow : ∀ n u, u ∈ (growPoints F.low F.mixed moved P)^[n] [z] → u ∈ rimPoints ∧
      ReflTransGen (PartNeighbour col (cubeVertices F.cubes) P) (F.point z) (F.point u) from
    (ReflTransGen.mono (fun _ _ ⟨a, b, s, hs, hs'⟩ => ⟨b, a, s, hs', hs⟩) _ _
      (hgrow 5 x (linked_rimPattern _ _ _ P z hz x hxp)).2.swap).trans
      (hgrow 5 y (linked_rimPattern _ _ _ P z hz y (hpart y hy hsw))).2
  intro n
  induction n with
  | zero => intro u hu; rw [List.mem_singleton.1 hu]; exact ⟨hzr, .refl⟩
  | succ n ih =>
    intro u hu
    rw [Function.iterate_succ_apply', growPoints, List.mem_filter] at hu
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, decide_eq_true_eq] at hu
    have hur : u ∈ rimPoints := (List.mem_filter.1 hu.1).1
    rcases hu.2 with hu' | ⟨t, ht, hlink⟩
    · exact ih u hu'
    · obtain ⟨htr, hsteps⟩ := ih t ht
      exact ⟨hur, hsteps.tail (hstep t htr u hur hlink)⟩

open Classical in
/-- **The shift of a spot is a stack shift**, its parts leaving the window across the edge of the
rim before the first vertex. -/
theorem isStackShift : IsStackShift F.colour F.movedColour (cubeVertices F.cubes) F.start
    (axisStep F.start F.axis false) where
  before := F.isStackWindow_of_pattern fun x => (F.colours_eq x).1
  after := F.isStackWindow_of_pattern fun x => (F.colours_eq x).2
  corners d hd := Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.singleton_subset_iff.2
    (by_contra fun hn => hd (if_neg hn)))
  mem := F.mem_cubeVertices_cubes.2 ⟨_, by decide, F.point_zero⟩
  notMem hw := by
    obtain ⟨x, hx, he⟩ := F.mem_cubeVertices_cubes.1 hw
    obtain ⟨o, ho⟩ := F.isAxisChange.bijective.2 (false, false, false)
    have hside : (F.frame o).1 = o.side F.axis := rfl
    have h := F.point_pointStep (0, 0, 0) o F.axis
    rw [F.point_zero, ← hside, F.frameAxis_axis, ho, ← he] at h
    obtain rfl := F.point_injective h
    revert hx
    decide
  exit P := by
    obtain ⟨⟨o', p'⟩, -, hne, hback, hs, hP, -⟩ := exits_rimPattern F.low F.mixed P
    obtain ⟨o, rfl⟩ := F.isAxisChange.bijective.2 o'
    obtain ⟨p, rfl⟩ := F.isAxisChange.bijectiveAxis.2 p'
    have hpa : p ≠ F.axis := fun e => hne (by rw [e, F.frameAxis_axis])
    have hside : o.side F.axis = false := hback
    refine ⟨octantFace F.start o p, ?_, ?_, ?_⟩
    · rcases boundary_octantFace_units (v := F.start) hpa o with e | e <;>
        rw [hside] at e <;> rw [e] <;> norm_num
    · rw [shown_octantFace, ← F.point_zero, (F.colours_eq _).1, F.isAxisChange.isShown_iff]
      exact hs
    · rw [squarePart_octantFace, ← F.point_zero, (F.colours_eq _).1, F.isAxisChange.viewPart_eq]
      exact hP
  odd P := by
    have hW : cubeVertices F.cubes = rimPoints.toFinset.image F.point := Finset.ext fun v => by
      simp [F.mem_cubeVertices_cubes]
    have hcount : ∀ (col : Vertex → Fin 3) (moved : Bool),
        (∀ x, (fun o => col (Lattice.octantCube (F.point x) o)) =
          rimPattern F.low F.mixed moved x ∘ F.frame) →
        ((cubeVertices F.cubes).filter
          fun v => IsFreePart (fun o => col (Lattice.octantCube v o)) P).card =
          rimPoints.countP fun x => decide (FreePartCheck (rimPattern F.low F.mixed moved x) P) := by
      intro col moved hcol
      rw [hW, Finset.filter_image, Finset.card_image_of_injective _ F.point_injective,
        List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (List.Nodup.filter _ (by decide)), List.toFinset_filter]
      refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
      rw [hcol, F.isAxisChange.isFreePart_iff, isFreePart_iff_check, decide_eq_true_iff]
    rw [hcount _ _ fun x => (F.colours_eq x).2, hcount _ _ fun x => (F.colours_eq x).1,
      ← ZMod.natCast_mod, odd_rimPattern F.low F.mixed P, Nat.cast_one]

end RimSpot

variable {lo hi : Vertex} {X : Finset Square} {F : RimSpot} {m m' : ℕ} {c : TongueState Square}

/-- **A spot is the same on states alike at its vertices.** -/
theorem IsRimSpot.of_agreeAt (h : IsRimSpot X c.τ c.lev F m m') {X' : Finset Square}
    {c' : TongueState Square} (hag : ∀ v ∈ cubeVertices F.cubes, AgreeAt X c X' c' v) :
    IsRimSpot X' c'.τ c'.lev F m m' := by
  intro s hs
  obtain ⟨h₁, h₂⟩ := h s hs
  obtain ⟨v, hv, hvs⟩ := hs
  refine ⟨((hag v hv).mem s hvs).trans h₁, fun hX' => ?_⟩
  have hX := ((hag v hv).mem s hvs).1 hX'
  obtain ⟨e₁, e₂⟩ := (hag v hv).tags s hX hvs
  rw [e₁, e₂]
  exact h₂ hX

open Classical in
/-- **A rim shift is a move in its window.**  The redrawn chain is sampled, and it has owners for
which the pieces seen from outside are kept and the parities change by the pieces of the squares
at the edge of the rim before the first vertex. -/
theorem IsRimSpot.exists_windowMove (hspot : IsRimSpot X c.τ c.lev F m m')
    (h : IsSampledChain lo hi c.S c.next (Subtype.val : X → Square) (fun t => c.τ t.1)
      fun t => c.lev t.1)
    (hlt : max m 1 < m') (hS : ∀ v ∈ cubeVertices F.cubes, v ∉ c.S)
    (hroom : ∀ v ∈ cubeVertices F.cubes, ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    {own : Vertex → Option Square} (hown : IsOwning X c own) :
    IsSampledChain lo hi c.S c.next
        (Subtype.val : recolouredSquares X F.movedColour (cubeVertices F.cubes) → Square)
        (fun t => recolouredSign c.τ F.movedColour (cubeVertices F.cubes) t.1)
        (fun t => recolouredLevel c.lev (F.partLevel m m') F.movedColour (cubeVertices F.cubes)
          t.1) ∧
      ∃ own', IsOwning (recolouredSquares X F.movedColour (cubeVertices F.cubes))
          (recolouredState c (F.partLevel m m') F.movedColour (cubeVertices F.cubes)) own' ∧
        IsWindowMove (cubeVertices F.cubes)
          (X.filter fun s => s.boundary F.start (axisStep F.start F.axis false) ≠ 0).toList X c own
          (recolouredSquares X F.movedColour (cubeVertices F.cubes))
          (recolouredState c (F.partLevel m m') F.movedColour (cubeVertices F.cubes)) own' := by
  have hone : F.upperPart ≠ 1 := by cases hb : F.bottomLow <;> simp [RimSpot.upperPart, hb]
  have hlow : F.partLevel m m' 1 = m := if_neg hone.symm
  refine ⟨F.isStackShift.isSampledChain h hspot hone
      (fun P hP => (if_neg hP).trans hlow.symm) (by rw [hlow]; simpa [RimSpot.partLevel] using hlt)
      hS hroom fun ε neg hneg => ?_,
    F.isStackShift.exists_windowMove h.curve hspot hS hown⟩
  have hrange : ∀ Y : Finset Square, Set.range (Subtype.val : Y → Square) = (Y : Set Square) :=
    fun Y => Subtype.range_coe
  rw [hrange]
  refine hspot.isCubeExact_shift hroom ε
    (neg := fun s => s.negSide (ε * c.τ s)) (fun _ _ => rfl) (fun s hs => hneg ⟨s, hs⟩) ?_
  have hex := h.exact ε (fun s => s.negSide (ε * c.τ s)) fun _ => rfl
  rw [hrange] at hex
  exact hex

end FloerLinks.Detection
