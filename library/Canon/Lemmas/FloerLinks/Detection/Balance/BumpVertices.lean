/-
Lemmas only: what a bump on a flat spot does to the vertices of a chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.Bump

/-!
# The vertices after a bump

After a bump on a flat spot the vertices of the squares there are all corners of the block but the
middle of the spot (`FloerLinks.Detection.IsFlatSpot.mem_vertices_cubeMove_iff`).  So the count
of the first level stays
(`FloerLinks.Detection.IsFlatSpot.firstLevelCount_cubeMove`), and two new neighbours are always
joined by a side of a new square that is sole free at both
(`FloerLinks.Detection.IsFlatSpot.exists_square_of_adjacent`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace)

variable {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ} {s₀ : Square} {up n : Bool}
  {m : ℕ}

/-- A face at a vertex of a bump at the origin separates the bumped sides. -/
def exposedAt (p : Plane) (up n : Bool) (i j : ℕ) (off : Bool) (b : Lattice.Octant × Plane) :
    Bool :=
  bumpedSide p up n (Lattice.octantCube (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off) b.1) !=
    bumpedSide p up n (Lattice.octantCube (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off) (b.1.flip b.2))

/-- Just the middle of a spot is on no new square. -/
theorem exists_exposedAt_table :
    ∀ p ∈ [Plane.xy, Plane.xz, Plane.yz], ∀ up n : Bool, ∀ i ≤ 2, ∀ j ≤ 2, ∀ off : Bool,
      (∃ b ∈ Lattice.allFaces, exposedAt p up n i j off b = true) ↔ ¬(i = 1 ∧ j = 1 ∧ off = false) := by
  decide +kernel

/-- The squares of the plane of a spot at its vertices. -/
theorem exists_planeFace_table :
    ∀ p ∈ [Plane.xy, Plane.xz, Plane.yz], ∀ up : Bool, ∀ i ≤ 2, ∀ j ≤ 2, ∀ off : Bool,
      (∃ b ∈ Lattice.allFaces, b.2 = p ∧
        (planeCoords p (octantFace (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off) b.1 b.2).base).1 = 0) ↔
        off = false := by
  decide +kernel

/-- The distance of two lattice points along the axes. -/
def axisDistance (v w : Vertex) : ℕ :=
  (v.x - w.x).natAbs + (v.y - w.y).natAbs + (v.z - w.z).natAbs

/-- Two new neighbours at a bump have a new square. -/
theorem exists_commonFace_table :
    ∀ p ∈ [Plane.xy, Plane.xz, Plane.yz], ∀ up n : Bool, ∀ q q' : Fin 3 × Fin 3 × Bool,
      let i := (q.1 : ℕ); let j := (q.2.1 : ℕ); let off := q.2.2
      let i' := (q'.1 : ℕ); let j' := (q'.2.1 : ℕ); let off' := q'.2.2
      axisDistance (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off)
          (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i' j' off') = 1 →
        ¬(i = 1 ∧ j = 1 ∧ off = false) → ¬(i' = 1 ∧ j' = 1 ∧ off' = false) →
          ∃ b ∈ Lattice.allFaces, exposedAt p up n i j off b = true ∧
            bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i' j' off' ∈
              squareVertices (octantFace (bumpPoint ⟨⟨0, 0, 0⟩, p⟩ up i j off) b.1 b.2) := by
  decide +kernel

/-- Two vertices of a square one step apart are the ends of a side. -/
theorem boundary_ne_zero_of_adjacent {s : Square} {v w : Vertex} (hv : v ∈ squareVertices s)
    (hw : w ∈ squareVertices s) (h : Adjacent v w) : s.boundary v w ≠ 0 := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  simp only [mem_squareVertices] at hv hw
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;> cases p <;>
    simp [Adjacent, Square.top, Square.middle₁, Square.middle₂] at h ⊢ <;>
    simp [Square.boundary, edgeChain, Square.top, Square.middle₁, Square.middle₂]

/-- The coordinates of a vertex of a bump are unique. -/
theorem bumpPoint_injective {i j i' j' : ℕ} {off off' : Bool}
    (h : bumpPoint s₀ up i j off = bumpPoint s₀ up i' j' off') :
    i = i' ∧ j = j' ∧ off = off' := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s₀
  cases p <;> cases off <;> cases off' <;> cases up <;>
    simp [bumpPoint, axisStep, Square.corner, Plane.normal, dirSign, Vertex.ext_iff] at h ⊢ <;>
    omega

/-- Before a bump the vertices of the squares at the block are those of the spot. -/
theorem IsFlatSpot.mem_vertices_iff (h : IsFlatSpot X τ lev s₀ up n m) {i j : ℕ} {off : Bool}
    (hi : i ≤ 2) (hj : j ≤ 2) :
    bumpPoint s₀ up i j off ∈ X.biUnion squareVertices ↔ off = false := by
  have hp : s₀.plane ∈ [Plane.xy, Plane.xz, Plane.yz] := by cases s₀.plane <;> simp
  rw [← exists_planeFace_table s₀.plane hp up i hi j hj off]
  have key : ∀ o q, octantFace (bumpPoint s₀ up i j off) o q ∈ X ↔ q = s₀.plane ∧
      (planeCoords s₀.plane (octantFace (bumpPoint ⟨⟨0, 0, 0⟩, s₀.plane⟩ up i j off) o q).base).1
        = 0 := by
    intro o q
    rw [(h _ ⟨_, bumpPoint_mem hi hj off, squareVertices_octantFace _ o q⟩).1,
      ← relativeTo_bumpPoint]
    have e : relativeTo s₀.base (octantFace (bumpPoint s₀ up i j off) o q).base =
        (octantFace (relativeTo s₀.base (bumpPoint s₀ up i j off)) o q).base := by
      cases q <;> simp [octantFace, relativeTo, sub_right_comm]
    have e' : (octantFace (bumpPoint s₀ up i j off) o q).plane = q := by cases q <;> rfl
    rw [e, e']
  constructor
  · intro hv
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hvs) true
    exact ⟨(o, s.plane), Lattice.mem_allFaces _, (key o s.plane).1 (by rw [hface]; exact hs)⟩
  · rintro ⟨b, -, hb⟩
    exact Finset.mem_biUnion.2 ⟨_, (key b.1 b.2).2 hb, squareVertices_octantFace _ b.1 b.2⟩

/-- **After a bump the vertices of the squares at the block are all corners but the middle of the
spot.** -/
theorem IsFlatSpot.mem_vertices_cubeMove_iff (h : IsFlatSpot X τ lev s₀ up n m) {i j : ℕ}
    {off : Bool} (hi : i ≤ 2) (hj : j ≤ 2) :
    bumpPoint s₀ up i j off ∈ (cubeMove X lev m (bumpCubes s₀ up)).biUnion squareVertices ↔
      ¬(i = 1 ∧ j = 1 ∧ off = false) := by
  have hp : s₀.plane ∈ [Plane.xy, Plane.xz, Plane.yz] := by cases s₀.plane <;> simp
  rw [← exists_exposedAt_table s₀.plane hp up n i hi j hj off]
  have hc := (h.isCutAt (bumpPoint_mem hi hj off)).2
  constructor
  · intro hv
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hvs) true
    have he := (hc o s.plane).1.1 (by rw [hface]; exact hs)
    simp only [relativeTo_octantCube] at he
    exact ⟨(o, s.plane), Lattice.mem_allFaces _, bne_iff_ne.2 he⟩
  · rintro ⟨b, -, hb⟩
    refine Finset.mem_biUnion.2 ⟨_, (hc b.1 b.2).1.2 ?_, squareVertices_octantFace _ b.1 b.2⟩
    simp only [relativeTo_octantCube]
    exact bne_iff_ne.1 hb

/-- **Two new neighbours at a bump have a new square with their edge, sole free at both.** -/
theorem IsFlatSpot.exists_square_of_adjacent (h : IsFlatSpot X τ lev s₀ up n m) {v w : Vertex}
    (hv : v ∈ cubeVertices (bumpCubes s₀ up)) (hw : w ∈ cubeVertices (bumpCubes s₀ up))
    (hv' : v ≠ bumpPoint s₀ up 1 1 false) (hw' : w ≠ bumpPoint s₀ up 1 1 false)
    (hadj : Adjacent v w) :
    ∃ t : cubeMove X lev m (bumpCubes s₀ up), (t.1).boundary v w ≠ 0 ∧
      IsSoleFreeAt (Subtype.val : cubeMove X lev m (bumpCubes s₀ up) → Square)
        (fun t => moveSign X τ (bumpCubes s₀ up) (decide (up = n)) t.1) t v ∧
      IsSoleFreeAt (Subtype.val : cubeMove X lev m (bumpCubes s₀ up) → Square)
        (fun t => moveSign X τ (bumpCubes s₀ up) (decide (up = n)) t.1) t w := by
  obtain ⟨i, j, off, hi, hj, rfl⟩ := exists_bumpPoint hv
  obtain ⟨i', j', off', hi', hj', rfl⟩ := exists_bumpPoint hw
  have hp : s₀.plane ∈ [Plane.xy, Plane.xz, Plane.yz] := by cases s₀.plane <;> simp
  have hd : axisDistance (bumpPoint ⟨⟨0, 0, 0⟩, s₀.plane⟩ up i j off)
      (bumpPoint ⟨⟨0, 0, 0⟩, s₀.plane⟩ up i' j' off') = 1 := by
    rw [← relativeTo_bumpPoint, ← relativeTo_bumpPoint, ← (hadj : _ = 1)]
    simp [axisDistance, relativeTo]
  obtain ⟨b, -, hb, hwb⟩ := exists_commonFace_table s₀.plane hp up n
    (⟨i, by omega⟩, ⟨j, by omega⟩, off) (⟨i', by omega⟩, ⟨j', by omega⟩, off') hd
    (fun ⟨e₁, e₂, e₃⟩ => hv'
      (by rw [show i = 1 from e₁, show j = 1 from e₂, show off = false from e₃]))
    fun ⟨e₁, e₂, e₃⟩ => hw'
      (by rw [show i' = 1 from e₁, show j' = 1 from e₂, show off' = false from e₃])
  obtain ⟨hcol, hc⟩ := h.isCutAt hv
  have hX : octantFace (bumpPoint s₀ up i j off) b.1 b.2 ∈
      cubeMove X lev m (bumpCubes s₀ up) := (hc b.1 b.2).1.2 (by
    simp only [relativeTo_octantCube]
    exact bne_iff_ne.1 hb)
  have hwt : bumpPoint s₀ up i' j' off' ∈
      squareVertices (octantFace (bumpPoint s₀ up i j off) b.1 b.2) :=
    (mem_squareVertices_relativeTo s₀.base ..).1 (by
      rwa [relativeTo_bumpPoint, relativeTo_bumpPoint])
  have hvt := squareVertices_octantFace (bumpPoint s₀ up i j off) b.1 b.2
  obtain ⟨hcol', hc'⟩ := h.isCutAt hw
  exact ⟨⟨_, hX⟩, boundary_ne_zero_of_adjacent hvt hwt hadj, hc.isSoleFreeAt hcol ⟨_, hX⟩ hvt,
    hc'.isSoleFreeAt hcol' ⟨_, hX⟩ hwt⟩

/-- The outer faces of a bump at the origin: sixteen, four of them in the plane of the spot. -/
theorem card_outerFaces_table :
    ∀ p ∈ [Plane.xy, Plane.xz, Plane.yz], ∀ up : Bool,
      let O := outerFaces (bumpCubes ⟨⟨0, 0, 0⟩, p⟩ up)
      O.card = 16 ∧ (O.filter fun s => s.plane = p ∧ (planeCoords p s.base).1 = 0).card = 4 := by
  decide +kernel

/-- The outer faces of a bump: sixteen, four of them in the plane of the spot. -/
theorem card_outerFaces_bumpCubes :
    (outerFaces (bumpCubes s₀ up)).card = 16 ∧
      ((outerFaces (bumpCubes s₀ up)).filter fun s => s.plane = s₀.plane ∧
        (planeCoords s₀.plane (relativeTo s₀.base s.base)).1 = 0).card = 4 := by
  have hp : s₀.plane ∈ [Plane.xy, Plane.xz, Plane.yz] := by cases s₀.plane <;> simp
  obtain ⟨hall, hplane⟩ := card_outerFaces_table s₀.plane hp up
  let e : Square ≃ Square :=
    { toFun := fun s => ⟨relativeTo s₀.base s.base, s.plane⟩
      invFun := fun s => ⟨s₀.base.translate s.base, s.plane⟩
      left_inv := fun s => by simp [relativeTo, Vertex.translate]
      right_inv := fun s => by simp [relativeTo, Vertex.translate] }
  have hcube : ∀ (s : Square) b, (e s).cubeOn b = relativeTo s₀.base (s.cubeOn b) := by
    rintro ⟨⟨x, y, z⟩, q⟩ b
    cases q <;> cases b <;>
      simp [e, relativeTo, Square.cubeOn, Plane.normal, sub_right_comm]
  have hbump : ∀ c, relativeTo s₀.base c ∈ bumpCubes ⟨⟨0, 0, 0⟩, s₀.plane⟩ up ↔
      c ∈ bumpCubes s₀ up := fun c => by
    simp only [mem_bumpCubes]
    simp [relativeTo]
  have houter : ∀ s, s ∈ outerFaces (bumpCubes s₀ up) ↔
      e s ∈ outerFaces (bumpCubes ⟨⟨0, 0, 0⟩, s₀.plane⟩ up) := fun s => by
    simp only [mem_outerFaces, hcube, hbump]
  constructor
  · rw [← hall]
    exact Finset.card_equiv e houter
  · rw [← hplane]
    exact Finset.card_equiv e fun s => by
      simp only [Finset.mem_filter]
      rw [houter s]
      rfl

open Classical in
/-- **A bump keeps the count of the first level.** -/
theorem IsFlatSpot.firstLevelCount_cubeMove (h : IsFlatSpot X τ lev s₀ up n m) (S : Finset Vertex) :
    firstLevelCount S (Subtype.val : cubeMove X lev m (bumpCubes s₀ up) → Square)
        (fun t => moveLevel X lev m t.1) =
      firstLevelCount S (Subtype.val : X → Square) fun t => lev t.1 := by
  have hval : ∀ (Y : Finset Square) (l : Square → ℕ),
      firstLevelCount S (Subtype.val : Y → Square) (fun t => l t.1) =
        (((Y.filter fun s => l s = 0).biUnion squareVertices).card : ℚ) -
          (Y.filter fun s => l s = 0).card - (S.card : ℚ) / 2 := fun Y l => by
    have e : Y.filter (fun s => l s = 0) = (Finset.univ.filter fun t : Y => l t.1 = 0).map
        (Function.Embedding.subtype _) := by
      ext s
      simp [and_comm]
    rw [e, Finset.card_map, Finset.map_eq_image, Finset.image_biUnion]
    rfl
  rw [hval, hval]
  set K := bumpCubes s₀ up
  set X₀ := X.filter fun s => lev s = 0
  set X₀' := (cubeMove X lev m K).filter fun s => moveLevel X lev m s = 0
  by_cases hm : m = 0
  swap
  · have e : X₀' = X₀ := by
      ext s
      by_cases hs : s ∈ X <;> simp [X₀, X₀', cubeMove, moveLevel, hs, hm]
      exact fun h _ => by omega
    rw [e]
  subst hm
  have hmeet : ∀ s ∈ outerFaces K, ∃ v ∈ cubeVertices K, v ∈ squareVertices s := fun s hs =>
    ⟨s.base, squareVertices_subset_cubeVertices hs (mem_squareVertices.2 (.inl rfl)),
      mem_squareVertices.2 (.inl rfl)⟩
  -- four squares go and twelve come
  have hold : X₀.filter (fun s => s ∈ outerFaces K) = (outerFaces K).filter fun s =>
      s.plane = s₀.plane ∧ (planeCoords s₀.plane (relativeTo s₀.base s.base)).1 = 0 := by
    ext s
    simp only [X₀, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hs, -⟩, hK⟩
      exact ⟨hK, (h s (hmeet s hK)).1.1 hs⟩
    · rintro ⟨hK, hp⟩
      have hs := (h s (hmeet s hK)).1.2 hp
      exact ⟨⟨hs, ((h s (hmeet s hK)).2 hs).1⟩, hK⟩
  have hnew : X₀' = X₀.filter (fun s => s ∉ outerFaces K) ∪
      (outerFaces K \ X₀.filter (fun s => s ∈ outerFaces K)) := by
    ext s
    by_cases hK : s ∈ outerFaces K
    · by_cases hs : s ∈ X
      · simp [X₀, X₀', cubeMove, moveLevel, hs, hK, ((h s (hmeet s hK)).2 hs).1]
      · simp [X₀, X₀', cubeMove, moveLevel, hs, hK]
    · by_cases hs : s ∈ X <;> simp [X₀, X₀', cubeMove, moveLevel, hs, hK]
  have hsquares : X₀'.card = X₀.card + 8 := by
    have hdis : Disjoint (X₀.filter fun s => s ∉ outerFaces K)
        (outerFaces K \ X₀.filter (fun s => s ∈ outerFaces K)) :=
      Finset.disjoint_left.2 fun s hs hs' =>
        (Finset.mem_filter.1 hs).2 (Finset.mem_sdiff.1 hs').1
    have hsplit := Finset.card_filter_add_card_filter_not (s := X₀) fun s => s ∈ outerFaces K
    rw [hnew, Finset.card_union_of_disjoint hdis, hold,
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    rw [hold] at hsplit
    have h16 : (outerFaces K).card = 16 := card_outerFaces_bumpCubes.1
    have h4 : ((outerFaces K).filter fun s => s.plane = s₀.plane ∧
        (planeCoords s₀.plane (relativeTo s₀.base s.base)).1 = 0).card = 4 :=
      card_outerFaces_bumpCubes.2
    omega
  -- the middle goes and nine vertices come
  set c := bumpPoint s₀ up 1 1 false
  set T := (Finset.univ : Finset (Fin 3 × Fin 3)).image fun q => bumpPoint s₀ up q.1 q.2 true
  have hin : ∀ {v}, v ∈ cubeVertices K → (v ∈ X₀.biUnion squareVertices ↔
      v ∈ X.biUnion squareVertices) ∧ (v ∈ X₀'.biUnion squareVertices ↔
      v ∈ (cubeMove X lev 0 K).biUnion squareVertices) := fun {v} hv => by
    simp only [X₀, X₀', Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨⟨fun ⟨s, hs, hvs⟩ => ⟨s, hs.1, hvs⟩,
      fun ⟨s, hs, hvs⟩ => ⟨s, ⟨hs, ((h s ⟨v, hv, hvs⟩).2 hs).1⟩, hvs⟩⟩,
      ⟨fun ⟨s, hs, hvs⟩ => ⟨s, hs.1, hvs⟩, fun ⟨s, hs, hvs⟩ => ⟨s, ⟨hs, ?_⟩, hvs⟩⟩⟩
    by_cases hX : s ∈ X
    · rw [moveLevel, if_pos hX]
      exact ((h s ⟨v, hv, hvs⟩).2 hX).1
    · simp [moveLevel, hX]
  have hout : ∀ {v}, v ∉ cubeVertices K →
      (v ∈ X₀'.biUnion squareVertices ↔ v ∈ X₀.biUnion squareVertices) := fun {v} hv => by
    have hno : ∀ s, v ∈ squareVertices s → s ∉ outerFaces K := fun s hvs hK =>
      hv (squareVertices_subset_cubeVertices hK hvs)
    simp only [hnew, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨s, hs, hvs⟩ => ⟨s, hs.elim And.left fun hs => absurd hs.1 (hno s hvs), hvs⟩,
      fun ⟨s, hs, hvs⟩ => ⟨s, .inl ⟨hs, hno s hvs⟩, hvs⟩⟩
  have hc : c ∈ X₀.biUnion squareVertices :=
    ((hin (bumpPoint_mem (by omega) (by omega) false)).1).2
      ((h.mem_vertices_iff (by omega) (by omega)).2 rfl)
  have hV : X₀'.biUnion squareVertices = (X₀.biUnion squareVertices).erase c ∪ T := by
    ext v
    by_cases hv : v ∈ cubeVertices K
    · obtain ⟨i, j, off, hi, hj, rfl⟩ := exists_bumpPoint hv
      have hnewv : bumpPoint s₀ up i j off ∈ (cubeMove X lev 0 K).biUnion squareVertices ↔
          ¬(i = 1 ∧ j = 1 ∧ off = false) := h.mem_vertices_cubeMove_iff hi hj
      simp only [Finset.mem_union, Finset.mem_erase, (hin hv).1, (hin hv).2,
        hnewv, h.mem_vertices_iff hi hj, T, Finset.mem_image,
        Finset.mem_univ, true_and, c, ne_eq]
      cases off
      · refine ⟨fun hne => .inl ⟨fun e => hne ?_, rfl⟩, fun h' he => ?_⟩
        · obtain ⟨e₁, e₂, -⟩ := bumpPoint_injective e
          exact ⟨e₁, e₂, rfl⟩
        · rcases h' with ⟨hne, -⟩ | ⟨q, hq⟩
          · exact hne (by rw [he.1, he.2.1])
          · exact Bool.noConfusion (bumpPoint_injective hq).2.2
      · exact ⟨fun _ => .inr ⟨(⟨i, by omega⟩, ⟨j, by omega⟩), rfl⟩, fun _ he => by simp at he⟩
    · have hT : v ∉ T := fun hT => hv (by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hT
        exact bumpPoint_mem (by omega) (by omega) true)
      have hvc : v ≠ c := fun e => hv (e ▸ bumpPoint_mem (by omega) (by omega) false)
      simp [hout hv, hT, hvc]
  have hverts : (X₀'.biUnion squareVertices).card = (X₀.biUnion squareVertices).card + 8 := by
    have hdis : Disjoint ((X₀.biUnion squareVertices).erase c) T :=
      Finset.disjoint_left.2 fun v hv hT => by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hT
        have hq := bumpPoint_mem (s₀ := s₀) (up := up) (i := q.1) (j := q.2) (by omega) (by omega)
          true
        have := (h.mem_vertices_iff (by omega) (by omega)).1
          ((hin hq).1.1 (Finset.mem_of_mem_erase hv))
        simp at this
    have hT : T.card = 9 := by
      rw [Finset.card_image_of_injective _ fun q q' e => ?_]
      · rfl
      · obtain ⟨e₁, e₂, -⟩ := bumpPoint_injective e
        exact Prod.ext (Fin.ext e₁) (Fin.ext e₂)
    rw [hV, Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hc, hT]
    have := Finset.card_pos.2 ⟨c, hc⟩
    omega
  rw [hsquares, hverts]
  push_cast
  ring

end FloerLinks.Detection
