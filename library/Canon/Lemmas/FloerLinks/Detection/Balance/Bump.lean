/-
Lemmas only: a bump on a flat spot keeps a chain sampled.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.CubeMove
import Canon.Lemmas.FloerLinks.Detection.Balance.CutMove
import Canon.Lemmas.FloerLinks.Detection.Balance.MoveVertices

/-!
# Bumps

A *bump* moves the two by two cubes on one side of a flat spot of a sheet to the other side
(`FloerLinks.Detection.bumpCubes`): the centre of the spot leaves the squares and nine vertices
above the spot join them.  Near the spot the new squares are a smooth cut, linked along their
edges, so the chain stays sampled (`FloerLinks.Detection.IsSampledChain.bump`), exactness
being given.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace)

/-- A smooth colouring has a body as the colour `true`. -/
theorem IsSmoothColouring.isDownBody {col : Lattice.Octant → Bool} (hcol : IsSmoothColouring col) :
    Lattice.isDownBody col = true := by
  simp only [Lattice.isDownBody, List.all_eq_true, List.any_eq_true]
  intro p _
  obtain ⟨t, ht⟩ : ∃ t : Bool, ∀ o, col o = true → o.side p ≠ t → col (o.flip p) = true := by
    by_cases he : ∃ o, col o = true ∧ col (o.flip p) = false
    · obtain ⟨o, ho, hf⟩ := he
      exact ⟨o.side p, fun a ha hne => by
        by_contra hn
        exact hne (hcol.1 a o p (ha.trans ho.symm) (fun e => hn (e.symm.trans ha)) (by simp [ho, hf]))⟩
    · exact ⟨true, fun a ha _ => by
        by_contra hn
        exact he ⟨a, ha, by simpa using hn⟩⟩
  refine ⟨t, by cases t <;> simp, fun f _ => ?_⟩
  by_cases hf : f.2 = p ∧ col f.1 = true ∧ f.1.side p ≠ t
  · simp [ht f.1 hf.2.1 hf.2.2]
  · simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
      bne_eq_false_iff_eq]
    left
    rcases Classical.em (f.2 = p) with h₁ | h₁ <;> cases h₂ : col f.1 <;> simp_all

variable {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ} {v : Vertex}
  {col : Lattice.Octant → Bool} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- **The squares of a smooth cut at one vertex pass to one another.** -/
theorem IsCutAt.linked (h : IsCutAt X τ v col) (hcol : IsSmoothColouring col)
    (hcurve : IsCurve S next) (hv : v ∉ S) {t t' : X} (ht : v ∈ squareVertices t.1)
    (ht' : v ∈ squareVertices t'.1) :
    ReflTransGen (TonguePasses S next (Subtype.val : X → Square) fun t => τ t.1) t t' := by
  set R := TonguePasses S next (Subtype.val : X → Square) fun t => τ t.1
  -- every square is seen from an octant of colour `true`
  have hbody : ∀ x : X, v ∈ squareVertices x.1 → ∃ o, octantFace v o x.1.plane = x.1 ∧
      (o, x.1.plane) ∈ Lattice.bodyFaces col := by
    intro x hx
    obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hx) true
    have hexp := (h o _).1.1 (by rw [hface]; exact x.2)
    simp only [Lattice.bodyFaces, List.mem_filter, Lattice.mem_allFaces, true_and,
      Bool.and_eq_true, Bool.not_eq_true']
    cases hc : col o
    · refine ⟨o.flip x.1.plane, by rw [Lattice.octantFace_flip]; exact hface, ?_, ?_⟩
      · rw [hc] at hexp
        simpa using hexp.symm
      · rw [Lattice.Octant.flip_flip, hc]
    · refine ⟨o, hface, hc, ?_⟩
      rw [hc] at hexp
      simpa using hexp.symm
  obtain ⟨o, hface, hf⟩ := hbody t ht
  obtain ⟨o', hface', hf'⟩ := hbody t' ht'
  have hchain := Lattice.reflTransGen_edgeStepIn hcol.isDownBody hf hf'
  suffices key : ∀ g, ReflTransGen (Lattice.EdgeStepIn (Lattice.bodyFaces col)) (o, t.1.plane) g →
      ∀ x : X, x.1 = octantFace v g.1 g.2 → ReflTransGen R t x from key _ hchain t' hface'.symm
  intro g hg
  induction hg with
  | refl =>
    intro x hx
    obtain rfl : x = t := Subtype.ext (hx.trans hface)
    exact .refl
  | @tail a b _ hab ih =>
    intro x hx
    obtain ⟨hb, ha, hshare⟩ := hab
    simp only [Lattice.bodyFaces, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at ha
    obtain ⟨y, hy⟩ : ∃ y : X, y.1 = octantFace v a.1 a.2 :=
      ⟨⟨_, (h a.1 a.2).1.2 (by simp [ha.2.1, ha.2.2])⟩, rfl⟩
    refine (ih y hy).trans ?_
    by_cases hxy : y = x
    · subst hxy
      exact .refl
    simp only [Lattice.sharesEdge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hshare
    obtain ⟨r, -, ⟨hra, hrb⟩, hs⟩ := hshare
    have hby : y.1.boundary v (axisStep v r (a.1.side r)) ≠ 0 := by
      rw [hy]
      rcases boundary_octantFace_units (v := v) hra a.1 with e | e <;> rw [e] <;> norm_num
    have hbx : x.1.boundary v (axisStep v r (a.1.side r)) ≠ 0 := by
      rw [hx, hs]
      rcases boundary_octantFace_units (v := v) hrb b.1 with e | e <;> rw [e] <;> norm_num
    exact .single (h.tonguePasses hcol hcurve hv hxy hby hbx)

/-- The normal and the two planar coordinates of a vertex relative to the plane. -/
def planeCoords : Plane → Vertex → ℤ × ℤ × ℤ
  | .xy, c => (c.z, c.x, c.y)
  | .xz, c => (c.y, c.x, c.z)
  | .yz, c => (c.x, c.y, c.z)

/-- A cube relative to the lowest vertex of a spot. -/
def relativeTo (b c : Vertex) : Vertex := ⟨c.x - b.x, c.y - b.y, c.z - b.z⟩

/-- A cube of the block on the side `up` of a spot at the origin of the plane. -/
def inBlock (p : Plane) (up : Bool) (c : Vertex) : Bool :=
  decide ((planeCoords p c).1 = (if up then 0 else -1) ∧ 0 ≤ (planeCoords p c).2.1 ∧
    (planeCoords p c).2.1 ≤ 1 ∧ 0 ≤ (planeCoords p c).2.2 ∧ (planeCoords p c).2.2 ≤ 1)

/-- The negative side after a bump at the origin of the plane, `n` the negative side before. -/
def bumpedSide (p : Plane) (up n : Bool) (c : Vertex) : Bool :=
  (decide (0 ≤ (planeCoords p c).1) == n) != inBlock p up c

/-- The vertex at `i`, `j` on the spot, or above it on the side `up` when `off`. -/
def bumpPoint (s₀ : Square) (up : Bool) (i j : ℕ) (off : Bool) : Vertex :=
  if off then axisStep (s₀.corner i j) s₀.plane up else s₀.corner i j

/-- The cubes of a bump: the two by two cubes on one side of the spot at `s₀`. -/
def bumpCubes (s₀ : Square) (up : Bool) : Finset Vertex :=
  {(s₀.shift 0 0).cubeOn up, (s₀.shift 0 1).cubeOn up, (s₀.shift 1 0).cubeOn up,
    (s₀.shift 1 1).cubeOn up}

/-- The cubes of a bump in coordinates. -/
theorem mem_bumpCubes {s₀ : Square} {up : Bool} {c : Vertex} :
    c ∈ bumpCubes s₀ up ↔ inBlock s₀.plane up (relativeTo s₀.base c) = true := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s₀
  obtain ⟨a, b, d⟩ := c
  cases p <;> cases up <;>
    simp [bumpCubes, inBlock, relativeTo, planeCoords, Square.shift, Square.corner, Square.cubeOn,
      Plane.normal] <;>
    omega

/-- The vertices of a bump. -/
theorem exists_bumpPoint {s₀ : Square} {up : Bool} (h : v ∈ cubeVertices (bumpCubes s₀ up)) :
    ∃ i j : ℕ, ∃ off : Bool, i ≤ 2 ∧ j ≤ 2 ∧ v = bumpPoint s₀ up i j off := by
  obtain ⟨c, hc, hv⟩ := Finset.mem_biUnion.1 h
  obtain ⟨⟨a, b, d⟩, -, rfl⟩ := Finset.mem_image.1 hv
  rw [mem_bumpCubes] at hc
  obtain ⟨⟨x, y, z⟩, p⟩ := s₀
  obtain ⟨e, f, g⟩ := c
  cases p <;>
    simp only [inBlock, relativeTo, planeCoords] at hc
  · refine ⟨(e - x).toNat + a.toNat, (f - y).toNat + b.toNat, d == up, ?_⟩
    cases a <;> cases b <;> cases d <;> cases up <;>
      simp [bumpPoint, axisStep, Square.corner, cubeCorner, Plane.normal, dirSign] at hc ⊢ <;> omega
  · refine ⟨(e - x).toNat + a.toNat, (g - z).toNat + d.toNat, b == up, ?_⟩
    cases a <;> cases b <;> cases d <;> cases up <;>
      simp [bumpPoint, axisStep, Square.corner, cubeCorner, Plane.normal, dirSign] at hc ⊢ <;> omega
  · refine ⟨(f - y).toNat + b.toNat, (g - z).toNat + d.toNat, a == up, ?_⟩
    cases a <;> cases b <;> cases d <;> cases up <;>
      simp [bumpPoint, axisStep, Square.corner, cubeCorner, Plane.normal, dirSign] at hc ⊢ <;> omega

/-- The cubes at a vertex of a bump, relative to the spot. -/
theorem relativeTo_octantCube (s₀ : Square) (up : Bool) (i j : ℕ) (off : Bool)
    (o : Lattice.Octant) :
    relativeTo s₀.base (Lattice.octantCube (bumpPoint s₀ up i j off) o) =
      Lattice.octantCube (bumpPoint ⟨⟨0, 0, 0⟩, s₀.plane⟩ up i j off) o := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s₀
  cases p <;> cases off <;>
    simp [Vertex.ext_iff, relativeTo, Lattice.octantCube, bumpPoint, axisStep, Square.corner,
      Plane.normal] <;>
    omega

/-- The colours round the vertices of a bump are smooth. -/
theorem isSmoothColouring_bumpedSide :
    ∀ p ∈ [Plane.xy, Plane.xz, Plane.yz], ∀ up n : Bool, ∀ i ≤ 2, ∀ j ≤ 2, ∀ off : Bool,
      IsSmoothColouring fun o => bumpedSide p up n
        (Lattice.octantCube (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off) o) := by
  decide +kernel

/-- Every vertex of a bump on the new squares is on one with the vertex above it, and that one on
one with the middle vertex above the spot. -/
theorem exists_parent_bumpedSide :
    ∀ p ∈ [Plane.xy, Plane.xz, Plane.yz], ∀ up n : Bool, ∀ i ≤ 2, ∀ j ≤ 2, ∀ off : Bool,
      (∃ b ∈ Lattice.allFaces, bumpedSide p up n
          (Lattice.octantCube (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off) b.1) ≠
        bumpedSide p up n
          (Lattice.octantCube (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off) (b.1.flip b.2))) →
      ∃ b ∈ Lattice.allFaces, bumpedSide p up n
          (Lattice.octantCube (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off) b.1) ≠
        bumpedSide p up n
          (Lattice.octantCube (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off) (b.1.flip b.2)) ∧
        (if off then bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up 1 1 true
          else bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j true) ∈
          squareVertices (octantFace (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off) b.1 b.2) := by
  decide +kernel

/-- The vertices of a bump move with the spot. -/
theorem relativeTo_bumpPoint (s₀ : Square) (up : Bool) (i j : ℕ) (off : Bool) :
    relativeTo s₀.base (bumpPoint s₀ up i j off) = bumpPoint ⟨⟨0, 0, 0⟩, s₀.plane⟩ up i j off := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s₀
  cases p <;> cases off <;>
    simp [relativeTo, bumpPoint, axisStep, Square.corner, Plane.normal]

/-- Where a vertex lies in a face is invariant under translations. -/
theorem mem_squareVertices_relativeTo (b v w : Vertex) (o : Lattice.Octant) (q : Plane) :
    relativeTo b w ∈ squareVertices (octantFace (relativeTo b v) o q) ↔
      w ∈ squareVertices (octantFace v o q) := by
  have hinj : ∀ u : Vertex, relativeTo b w = relativeTo b u ↔ w = u := fun u => by
    simp [relativeTo, Vertex.ext_iff]
  have hface : octantFace (relativeTo b v) o q =
      ⟨relativeTo b (octantFace v o q).base, q⟩ := by
    cases q <;> simp [octantFace, relativeTo, sub_right_comm]
  have hq : (octantFace v o q).plane = q := by cases q <;> rfl
  rw [mem_squareVertices, mem_squareVertices, hface]
  generalize octantFace v o q = s at hq ⊢
  obtain ⟨u, p⟩ := s
  subst hq
  cases p <;>
    simp [← hinj, Square.top, Square.middle₁, Square.middle₂] <;>
    simp [relativeTo, Vertex.ext_iff, sub_add_eq_add_sub]

/-- Near the spot at `s₀` the squares are those of its plane, of level `m`, with the negative side
`n`. -/
def IsFlatSpot (X : Finset Square) (τ : Square → ℤˣ) (lev : Square → ℕ) (s₀ : Square) (up n : Bool)
    (m : ℕ) : Prop :=
  ∀ s, (∃ v ∈ cubeVertices (bumpCubes s₀ up), v ∈ squareVertices s) →
    (s ∈ X ↔ s.plane = s₀.plane ∧ (planeCoords s₀.plane (relativeTo s₀.base s.base)).1 = 0) ∧
    (s ∈ X → lev s = m ∧ s.negSide (τ s) = n)

/-- The negative side before a bump. -/
def flatSide (s₀ : Square) (n : Bool) (c : Vertex) : Bool :=
  decide (0 ≤ (planeCoords s₀.plane (relativeTo s₀.base c)).1) == n

variable {s₀ : Square} {up n : Bool} {m : ℕ}

/-- The cubes of a bump are on one side before it. -/
theorem flatSide_of_mem {c : Vertex} (hc : c ∈ bumpCubes s₀ up) :
    flatSide s₀ n c = decide (up = n) := by
  rw [mem_bumpCubes] at hc
  simp only [inBlock, decide_eq_true_eq] at hc
  cases up <;> cases n <;> simp [flatSide, hc.1]

/-- The negative side after a bump. -/
theorem bumpedSide_relativeTo (c : Vertex) :
    bumpedSide s₀.plane up n (relativeTo s₀.base c) =
      (flatSide s₀ n c != decide (c ∈ bumpCubes s₀ up)) := by
  simp only [bumpedSide, flatSide, mem_bumpCubes, Bool.decide_eq_true]

/-- Near a flat spot the squares separate the two sides, with the negative one on their negative
sides. -/
theorem IsFlatSpot.flatSide_iff (h : IsFlatSpot X τ lev s₀ up n m) {s : Square}
    (hs : ∃ v ∈ cubeVertices (bumpCubes s₀ up), v ∈ squareVertices s) :
    (s ∈ X ↔ flatSide s₀ n (s.cubeOn true) ≠ flatSide s₀ n (s.cubeOn false)) ∧
      (s ∈ X → flatSide s₀ n (s.cubeOn n) = true) := by
  rw [(h s hs).1]
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨a, b, c⟩, p₀⟩ := s₀
  cases p₀ <;> cases p <;> cases n <;>
    simp [flatSide, planeCoords, relativeTo, Square.cubeOn, Plane.normal] <;> omega

/-- Near a flat spot the moved squares separate the bumped sides. -/
theorem IsFlatSpot.mem_cubeMove_iff (h : IsFlatSpot X τ lev s₀ up n m) {s : Square}
    (hs : ∃ v ∈ cubeVertices (bumpCubes s₀ up), v ∈ squareVertices s) :
    s ∈ cubeMove X lev m (bumpCubes s₀ up) ↔
      bumpedSide s₀.plane up n (relativeTo s₀.base (s.cubeOn true)) ≠
        bumpedSide s₀.plane up n (relativeTo s₀.base (s.cubeOn false)) := by
  have hmove : s ∈ cubeMove X lev m (bumpCubes s₀ up) ↔
      ¬(s ∈ X ↔ s ∈ outerFaces (bumpCubes s₀ up)) := by
    by_cases hX : s ∈ X
    · simp [cubeMove, hX, ((h s hs).2 hX).1]
    · simp [cubeMove, hX]
  have houter : s ∈ outerFaces (bumpCubes s₀ up) ↔ decide (s.cubeOn true ∈ bumpCubes s₀ up) ≠
      decide (s.cubeOn false ∈ bumpCubes s₀ up) := by
    rw [mem_outerFaces]
    simp
  rw [hmove, houter, (h.flatSide_iff hs).1, bumpedSide_relativeTo, bumpedSide_relativeTo]
  cases flatSide s₀ n (s.cubeOn true) <;> cases flatSide s₀ n (s.cubeOn false) <;>
    cases decide (s.cubeOn true ∈ bumpCubes s₀ up) <;>
      cases decide (s.cubeOn false ∈ bumpCubes s₀ up) <;> decide

/-- Near a flat spot the moved squares have the bumped negative side. -/
theorem IsFlatSpot.bumpedSide_negSide (h : IsFlatSpot X τ lev s₀ up n m) {s : Square}
    (hs : ∃ v ∈ cubeVertices (bumpCubes s₀ up), v ∈ squareVertices s)
    (hmv : s ∈ cubeMove X lev m (bumpCubes s₀ up)) :
    bumpedSide s₀.plane up n (relativeTo s₀.base
      (s.cubeOn (s.negSide (moveSign X τ (bumpCubes s₀ up) (decide (up = n)) s)))) = true := by
  have hside := fun c (hc : c ∈ bumpCubes s₀ up) => flatSide_of_mem (n := n) hc
  obtain ⟨hX, hneg⟩ := h.flatSide_iff hs
  have hne := (h.mem_cubeMove_iff hs).1 hmv
  rw [bumpedSide_relativeTo]
  rw [bumpedSide_relativeTo, bumpedSide_relativeTo] at hne
  by_cases hsX : s ∈ X
  · rw [moveSign, if_pos hsX, ((h s hs).2 hsX).2, hneg hsX]
    have hd := hX.1 hsX
    have hn := hneg hsX
    suffices s.cubeOn n ∉ bumpCubes s₀ up by simp [this]
    intro hc
    have hu := (hside _ hc).symm.trans hn
    by_cases hother : s.cubeOn (!n) ∈ bumpCubes s₀ up
    · refine hd ?_
      have e := (hside _ hother).trans (hside _ hc).symm
      cases n
      exacts [e, e.symm]
    · revert hne hd hn
      cases n <;> simp only [Bool.not_true, Bool.not_false] at hother <;>
        simp only [hc, hother, decide_true, decide_false] <;>
        generalize flatSide s₀ _ (s.cubeOn true) = a <;>
        generalize flatSide s₀ _ (s.cubeOn false) = b <;>
        cases a <;> cases b <;> simp
  · have heq := not_not.1 fun hne' => hsX (hX.2 hne')
    set f : Vertex → Bool := fun d =>
      if decide (up = n) then decide (d ∈ bumpCubes s₀ up) else decide (d ∉ bumpCubes s₀ up)
    have hK : decide (s.cubeOn true ∈ bumpCubes s₀ up) ≠
        decide (s.cubeOn false ∈ bumpCubes s₀ up) := fun e => hne (by rw [heq, e])
    have hf : f (s.cubeOn (s.negSide (sideSign f s))) = false := (side_sideSign (by
      cases hb : decide (up = n) <;> by_cases h1 : s.cubeOn true ∈ bumpCubes s₀ up <;>
        by_cases h2 : s.cubeOn false ∈ bumpCubes s₀ up <;>
          simp [f, hb, h1, h2] at hK ⊢)).1
    rw [show moveSign X τ (bumpCubes s₀ up) (decide (up = n)) s = sideSign f s from if_neg hsX]
    obtain ⟨up', hup'⟩ : ∃ b, s.cubeOn b ∈ bumpCubes s₀ up := by
      by_contra hn'
      push Not at hn'
      exact hK (by simp [hn'])
    have hconst : ∀ b, flatSide s₀ n (s.cubeOn b) = decide (up = n) := fun b => by
      have := hside _ hup'
      cases b <;> cases up' <;> first | exact this | exact heq.trans this | exact heq ▸ this
    rw [hconst]
    revert hf
    cases hb : decide (up = n) <;>
      by_cases hc : s.cubeOn (s.negSide (sideSign f s)) ∈ bumpCubes s₀ up <;>
      simp [f, hb]

/-- **Round a bump the moved squares are a smooth cut.** -/
theorem IsFlatSpot.isCutAt (h : IsFlatSpot X τ lev s₀ up n m)
    (hv : v ∈ cubeVertices (bumpCubes s₀ up)) :
    IsSmoothColouring (fun o => bumpedSide s₀.plane up n
        (relativeTo s₀.base (Lattice.octantCube v o))) ∧
      IsCutAt (cubeMove X lev m (bumpCubes s₀ up))
        (moveSign X τ (bumpCubes s₀ up) (decide (up = n))) v
        (fun o => bumpedSide s₀.plane up n (relativeTo s₀.base (Lattice.octantCube v o))) := by
  refine ⟨?_, fun o p => ?_⟩
  · obtain ⟨i, j, off, hi, hj, rfl⟩ := exists_bumpPoint hv
    simp only [relativeTo_octantCube]
    exact isSmoothColouring_bumpedSide s₀.plane (by cases s₀.plane <;> simp) up n i hi j hj off
  · have hs : ∃ w ∈ cubeVertices (bumpCubes s₀ up), w ∈ squareVertices (octantFace v o p) :=
      ⟨v, hv, squareVertices_octantFace v o p⟩
    have hcube := Lattice.cubeOn_octantFace v o p
    have hflip : Lattice.octantCube v (o.flip p) =
        (octantFace v o p).cubeOn (!o.side p) := by
      rw [← Lattice.octantFace_flip, ← Lattice.Octant.side_flip_self, Lattice.cubeOn_octantFace]
    refine ⟨?_, fun hmv => ?_⟩
    · rw [h.mem_cubeMove_iff hs]
      simp only [← hcube, hflip]
      cases o.side p
      · exact ne_comm
      · exact Iff.rfl
    · have h1 := h.bumpedSide_negSide hs hmv
      have h2 := (h.mem_cubeMove_iff hs).1 hmv
      simp only [← hcube]
      revert h1 h2
      generalize (octantFace v o p).negSide _ = b
      generalize hT : bumpedSide s₀.plane up n (relativeTo s₀.base ((octantFace v o p).cubeOn true))
        = T
      generalize hF : bumpedSide s₀.plane up n (relativeTo s₀.base ((octantFace v o p).cubeOn false))
        = F
      cases o.side p <;> cases b <;> cases T <;> cases F <;> simp [hT, hF]

/-- The vertices on and above a spot are vertices of its bump. -/
theorem bumpPoint_mem {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (off : Bool) :
    bumpPoint s₀ up i j off ∈ cubeVertices (bumpCubes s₀ up) := by
  refine Finset.mem_biUnion.2 ⟨(s₀.shift (i - 1) (j - 1)).cubeOn up, ?_, ?_⟩
  · rcases (show (i - 1 = 0 ∨ i - 1 = 1) by omega) with e | e <;>
      rcases (show (j - 1 = 0 ∨ j - 1 = 1) by omega) with e' | e' <;>
      simp [bumpCubes, e, e']
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool]
    obtain ⟨⟨x, y, z⟩, p⟩ := s₀
    interval_cases i <;> interval_cases j <;> cases p <;> cases up <;> cases off <;>
      simp [cubeCorner, bumpPoint, axisStep, Square.shift, Square.corner, Square.cubeOn,
        Plane.normal, dirSign] <;>
      omega

/-- **The moved squares at a bump pass to one another**, through the middle vertex above it. -/
theorem IsFlatSpot.linked (h : IsFlatSpot X τ lev s₀ up n m) (hcurve : IsCurve S next)
    (hS : ∀ v ∈ cubeVertices (bumpCubes s₀ up), v ∉ S)
    {t t' : cubeMove X lev m (bumpCubes s₀ up)}
    (ht : ∃ v ∈ cubeVertices (bumpCubes s₀ up), v ∈ squareVertices t.1)
    (ht' : ∃ v ∈ cubeVertices (bumpCubes s₀ up), v ∈ squareVertices t'.1) :
    ReflTransGen (TonguePasses S next
      (Subtype.val : cubeMove X lev m (bumpCubes s₀ up) → Square)
      fun t => moveSign X τ (bumpCubes s₀ up) (decide (up = n)) t.1) t t' := by
  let R := TonguePasses S next
    (Subtype.val : cubeMove X lev m (bumpCubes s₀ up) → Square)
    fun t => moveSign X τ (bumpCubes s₀ up) (decide (up = n)) t.1
  have hat : ∀ {v : Vertex}, v ∈ cubeVertices (bumpCubes s₀ up) →
      ∀ a b : cubeMove X lev m (bumpCubes s₀ up), v ∈ squareVertices a.1 →
        v ∈ squareVertices b.1 → ReflTransGen R a b := fun {v} hv a b ha hb =>
    (h.isCutAt hv).2.linked (h.isCutAt hv).1 hcurve (hS v hv) ha hb
  -- up to the vertex above, then to the middle
  have hup : ∀ {i j : ℕ} {off : Bool}, i ≤ 2 → j ≤ 2 → ∀ a : cubeMove X lev m (bumpCubes s₀ up),
      bumpPoint s₀ up i j off ∈ squareVertices a.1 →
        ∃ b : cubeMove X lev m (bumpCubes s₀ up), ReflTransGen R a b ∧ ReflTransGen R b a ∧
          (if off then bumpPoint s₀ up 1 1 true else bumpPoint s₀ up i j true) ∈
            squareVertices b.1 := by
    intro i j off hi hj a ha
    have hv := bumpPoint_mem (s₀ := s₀) (up := up) hi hj off
    have hc := (h.isCutAt hv).2
    obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 ha) true
    have hexp := (hc o a.1.plane).1.1 (by rw [hface]; exact a.2)
    simp only [relativeTo_octantCube] at hexp
    have hp : s₀.plane ∈ [Plane.xy, Plane.xz, Plane.yz] := by cases s₀.plane <;> simp
    have hviews := Lattice.mem_allFaces (o, a.1.plane)
    obtain ⟨b, -, hb, hbmem⟩ :=
      exists_parent_bumpedSide s₀.plane hp up n i hi j hj off ⟨_, hviews, hexp⟩
    have hbX : octantFace (bumpPoint s₀ up i j off) b.1 b.2 ∈
        cubeMove X lev m (bumpCubes s₀ up) := (hc b.1 b.2).1.2 (by
      simp only [relativeTo_octantCube]
      exact hb)
    have hmid := squareVertices_octantFace (bumpPoint s₀ up i j off) b.1 b.2
    refine ⟨⟨_, hbX⟩, hat hv _ _ ha hmid, hat hv _ _ hmid ha, ?_⟩
    cases off <;> simp only [Bool.false_eq_true, if_false, if_true] at hbmem ⊢ <;>
      exact (mem_squareVertices_relativeTo s₀.base ..).1 (by
        rwa [relativeTo_bumpPoint, relativeTo_bumpPoint])
  have htop : ∀ a : cubeMove X lev m (bumpCubes s₀ up),
      (∃ v ∈ cubeVertices (bumpCubes s₀ up), v ∈ squareVertices a.1) →
        ∃ b : cubeMove X lev m (bumpCubes s₀ up), ReflTransGen R a b ∧ ReflTransGen R b a ∧
          bumpPoint s₀ up 1 1 true ∈ squareVertices b.1 := by
    rintro a ⟨v, hv, hva⟩
    obtain ⟨i, j, off, hi, hj, rfl⟩ := exists_bumpPoint hv
    obtain ⟨b, h₁, h₂, h₃⟩ := hup hi hj a hva
    cases off
    · obtain ⟨c, g₁, g₂, g₃⟩ := hup (off := true) hi hj b h₃
      exact ⟨c, h₁.trans g₁, g₂.trans h₂, g₃⟩
    · exact ⟨b, h₁, h₂, h₃⟩
  obtain ⟨b, h₁, -, h₃⟩ := htop t ht
  obtain ⟨b', -, g₂, g₃⟩ := htop t' ht'
  exact h₁.trans ((hat (bumpPoint_mem (by omega) (by omega) true) b b' h₃ g₃).trans g₂)

open Classical in
/-- **A bump keeps a chain sampled.**  Round the spot the squares are those of its plane, of one
level and one negative side, and off the curve; exactness of the moved chain is given. -/
theorem IsSampledChain.bump {lo hi : Vertex}
    (h : IsSampledChain lo hi S next (Subtype.val : X → Square) (fun t => τ t.1) fun t => lev t.1)
    (hflat : IsFlatSpot X τ lev s₀ up n m)
    (hS : ∀ v ∈ cubeVertices (bumpCubes s₀ up), v ∉ S)
    (hroom : ∀ v ∈ cubeVertices (bumpCubes s₀ up), ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (hexact : ∀ ε : ℤˣ, ∀ neg : Square → Bool,
      (∀ t : cubeMove X lev m (bumpCubes s₀ up),
        neg t.1 = t.1.negSide (ε * moveSign X τ (bumpCubes s₀ up) (decide (up = n)) t.1)) →
      ∀ A : Square → ℚ,
        (∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ, IsCubeCoboundary lo hi
          (Set.range (Subtype.val : cubeMove X lev m (bumpCubes s₀ up) → Square)) neg A u
            fun s => s.IsRowEnd b) →
        ∃ G, IsCubeCoboundary lo hi
          (Set.range (Subtype.val : cubeMove X lev m (bumpCubes s₀ up) → Square)) neg A G
            fun _ => True) :
    IsSampledChain lo hi S next
      (Subtype.val : cubeMove X lev m (bumpCubes s₀ up) → Square)
      (fun t => moveSign X τ (bumpCubes s₀ up) (decide (up = n)) t.1)
      fun t => moveLevel X lev m t.1 := by
  have hmeets : ∃ v ∈ cubeVertices (bumpCubes s₀ up), v ∈ squareVertices s₀ :=
    ⟨_, bumpPoint_mem (i := 0) (j := 0) (by omega) (by omega) false, by
      obtain ⟨⟨x, y, z⟩, p⟩ := s₀
      cases p <;> simp [bumpPoint, Square.corner, mem_squareVertices]⟩
  refine h.of_cut (cubeVertices (bumpCubes s₀ up)) hS (fun s hs => ?_)
    (fun v hv => ⟨_, (hflat.isCutAt hv).1, (hflat.isCutAt hv).2⟩) m (fun s _ v hv hvs => ?_) hroom
    ⟨s₀, (hflat s₀ hmeets).1.2 ⟨rfl, by cases s₀.plane <;> simp [planeCoords, relativeTo]⟩, hmeets⟩
    (fun t t' ht ht' => hflat.linked h.curve hS ht ht') hexact
  · have hno : s ∉ outerFaces (bumpCubes s₀ up) := fun hf =>
      hs (squareVertices_subset_cubeVertices hf)
    exact ⟨mem_cubeMove_of_notMem hno,
      fun hX => ⟨by simp [moveSign, hX], by simp [moveLevel, hX]⟩⟩
  · by_cases hX : s ∈ X
    · rw [moveLevel, if_pos hX]
      exact ((hflat s ⟨v, hv, hvs⟩).2 hX).1
    · simp [moveLevel, hX]

end FloerLinks.Detection
