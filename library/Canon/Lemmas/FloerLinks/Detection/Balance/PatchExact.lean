/-
A finite check that a local change of sheets keeps the exactness on the cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.StarClosure
import Canon.Lemmas.FloerLinks.Detection.Balance.Window

/-!
# Exact patches

A local change of sheets is described on a model patch, the vertices of a small box at the
origin: for each pair of neighbouring cubes at them the cube on the negative side of the square
between, if it is in the sheets, before and after; the pairs that change; and the cubes all of
whose pairs change.  If the stars of the odd vertices close up on the window round the changed
pairs and the values at those cubes can be refitted (`FloerLinks.Detection.IsExactPatch`,
decided quickly by the kernel), then exactness on the cubes passes from the old to the new sheets
wherever a map sends the model (`FloerLinks.Detection.isCubeExact_of_patch`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The integers from `a` on, `n` of them. -/
def intervalList (a : ℤ) (n : ℕ) : List ℤ := (List.range n).map fun i : ℕ => a + (i : ℤ)

/-- The corners of a cube, listed. -/
def cornerList (c : Vertex) : List Vertex :=
  (intervalList c.x 2).flatMap fun i => (intervalList c.y 2).flatMap fun j =>
    (intervalList c.z 2).map fun k => ⟨i, j, k⟩

/-- The cubes at a vertex, listed. -/
def cubeList (v : Vertex) : List Vertex :=
  (intervalList (v.x - 1) 2).flatMap fun i => (intervalList (v.y - 1) 2).flatMap fun j =>
    (intervalList (v.z - 1) 2).map fun k => ⟨i, j, k⟩

/-- The neighbours after a cube, one on each axis. -/
def nextCubes (c : Vertex) : List Vertex :=
  [⟨c.x + 1, c.y, c.z⟩, ⟨c.x, c.y + 1, c.z⟩, ⟨c.x, c.y, c.z + 1⟩]

/-- The neighbours before a cube, one on each axis. -/
def prevCubes (c : Vertex) : List Vertex :=
  [⟨c.x - 1, c.y, c.z⟩, ⟨c.x, c.y - 1, c.z⟩, ⟨c.x, c.y, c.z - 1⟩]

/-- The cube has a corner in the box of vertices from the origin to `size`. -/
def inPatch (size : Vertex) (c : Vertex) : Bool :=
  -1 ≤ c.x && c.x ≤ size.x && -1 ≤ c.y && c.y ≤ size.y && -1 ≤ c.z && c.z ≤ size.z

/-- The cubes of a patch. -/
def patchCubes (size : Vertex) : List Vertex :=
  (intervalList (-1) (size.x + 2).toNat).flatMap fun i =>
    (intervalList (-1) (size.y + 2).toNat).flatMap fun j =>
      (intervalList (-1) (size.z + 2).toNat).map fun k => ⟨i, j, k⟩

/-- The pairs of neighbouring cubes among given ones. -/
def pairsAmong (L : List Vertex) (p : Vertex → Bool) : List (Vertex × Vertex) :=
  L.flatMap fun x => ((nextCubes x).filter fun y => p x && p y).map fun y => (x, y)

/-- The vertices of the cubes of a patch that are odd, counted from a level `e`. -/
def patchOddVertices (e : ℤ) (size : Vertex) : List Vertex :=
  ((intervalList (-1) (size.x + 3).toNat).flatMap fun i =>
    (intervalList (-1) (size.y + 3).toNat).flatMap fun j =>
      (intervalList (-1) (size.z + 3).toNat).map fun k => (⟨i, j, k⟩ : Vertex)).filter
    fun v => (v.level + e) % 2 == 1

/-- The pairs of a patch at a vertex. -/
def pairsAt (size : Vertex) (v : Vertex) : List (Vertex × Vertex) :=
  ((intervalList (v.y - 1) 2).flatMap fun j => (intervalList (v.z - 1) 2).map fun k =>
      ((⟨v.x - 1, j, k⟩, ⟨v.x, j, k⟩) : Vertex × Vertex)) ++
    (((intervalList (v.x - 1) 2).flatMap fun i => (intervalList (v.z - 1) 2).map fun k =>
      ((⟨i, v.y - 1, k⟩, ⟨i, v.y, k⟩) : Vertex × Vertex)) ++
    ((intervalList (v.x - 1) 2).flatMap fun i => (intervalList (v.y - 1) 2).map fun j =>
      ((⟨i, j, v.z - 1⟩, ⟨i, j, v.z⟩) : Vertex × Vertex))) |>.filter fun p =>
    inPatch size p.1 && inPatch size p.2

/-- The common corners of a pair that are odd, counted from a level `e`. -/
def oddEnds (e : ℤ) (p : Vertex × Vertex) : List Vertex :=
  (cornerList p.1).filter fun v => (v.level + e) % 2 == 1 &&
    ((p.2.x == v.x || p.2.x + 1 == v.x) && (p.2.y == v.y || p.2.y + 1 == v.y) &&
      (p.2.z == v.z || p.2.z + 1 == v.z))

/-- The cubes of the window round changed pairs. -/
def patchWindow (e : ℤ) (C : List (Vertex × Vertex)) : List Vertex :=
  (C.flatMap (oddEnds e)).eraseDups.flatMap cubeList

/-- The number of a node: `0` for the base. -/
def nodeCode : Option Vertex → ℕ
  | none => 0
  | some d => ((d.x + 1) * 256 + (d.y + 1) * 16 + (d.z + 1)).toNat + 1

/-- The cube with a number. -/
def cubeOfCode (n : ℕ) : Vertex :=
  ⟨((n - 1) / 256 : ℕ) - 1, ((n - 1) / 16 % 16 : ℕ) - 1, ((n - 1) % 16 : ℕ) - 1⟩

/-- The number of a pair. -/
def pairCode (p : Vertex × Vertex) : ℕ :=
  3 * nodeCode (some p.1) +
    if p.2.x ≠ p.1.x then 0 else if p.2.y ≠ p.1.y then 1 else 2

/-- The pair with a number. -/
def pairOfCode (n : ℕ) : Vertex × Vertex :=
  (cubeOfCode (n / 3), (nextCubes (cubeOfCode (n / 3))).getD (n % 3) ⟨0, 0, 0⟩)

/-- The nodes of a pair: its cubes off the sheets, the negative one and the base on a sheet. -/
def pairEnds (side : Vertex → Vertex → Option Vertex) (p : Vertex × Vertex) :
    Option Vertex × Option Vertex :=
  match side p.1 p.2 with
  | none => (some p.2, some p.1)
  | some d => (some d, none)

/-- The numbers of the nodes of a numbered pair. -/
def codeEnds (side : Vertex → Vertex → Option Vertex) (n : ℕ) : ℕ × ℕ :=
  (nodeCode (pairEnds side (pairOfCode n)).1, nodeCode (pairEnds side (pairOfCode n)).2)

/-- Pairs with the numbers of their nodes. -/
def codeTriples (side : Vertex → Vertex → Option Vertex) (L : List (Vertex × Vertex)) :
    List (ℕ × ℕ × ℕ) :=
  L.map fun p => (pairCode p, codeEnds side (pairCode p))

/-- The nodes linked to a node along given pairs. -/
def linkedCodes (T : List (ℕ × ℕ × ℕ)) (a : ℕ) : ℕ :=
  (spreadStar (T.foldl (fun m t => addBit m t.1) 0) T)^[6] (addBit 0 a)

/-- A node after the moved cubes are replaced by `r`. -/
def movedNode (M : List Vertex) (r : Option Vertex) : Option Vertex → Option Vertex
  | some d => if M.contains d then r else some d
  | none => none

/-- The pairs of a patch inside the window round changed pairs. -/
def windowPairs (e : ℤ) (size : Vertex) (C : List (Vertex × Vertex)) : List (Vertex × Vertex) :=
  let mask := (patchWindow e C).foldl (fun m z => addBit m (nodeCode (some z))) 0
  (pairsAmong (patchCubes size) (inPatch size)).filter fun p =>
    mask.testBit (nodeCode (some p.1)) && mask.testBit (nodeCode (some p.2))

/-- The finite check of a change of sheets: the pairs `C` change, the pairs at the cubes of `M` are
among them and those cubes are refitted to the node `r`; parities are counted from a level `e`. -/
def IsExactPatch (e : ℤ) (size : Vertex) (C : List (Vertex × Vertex)) (M : List Vertex)
    (r : Option Vertex) (old new : Vertex → Vertex → Option Vertex) : Prop :=
  (∀ p ∈ pairsAmong (patchCubes size) (inPatch size), pairOfCode (pairCode p) = p ∧
      cubeOfCode (nodeCode (some p.1)) = p.1 ∧ cubeOfCode (nodeCode (some p.2)) = p.2 ∧
      ∀ side ∈ [old p.1 p.2, new p.1 p.2], side = none ∨ side = some p.1 ∨ side = some p.2) ∧
    (∀ m ∈ M, (∀ y ∈ nextCubes m, (m, y) ∈ C) ∧ ∀ x ∈ prevCubes m, (x, m) ∈ C) ∧
    (∀ x, r = some x → cubeOfCode (nodeCode (some x)) = x) ∧
    (∀ p ∈ C, inPatch size p.1 ∧ inPatch size p.2 ∧ p.2 ∈ nextCubes p.1) ∧
    (∀ z ∈ patchWindow e C, inPatch size z ∧ cubeOfCode (nodeCode (some z)) = z) ∧
    (let good := (starClosure (codeTriples new (pairsAmong (patchCubes size) (inPatch size)))
      ((patchOddVertices e size).map fun v => codeTriples new (pairsAt size v)) 2).2
    let window := windowPairs e size C
    (∀ p ∈ window, good.testBit (pairCode p) = true) ∧
      let T := codeTriples old window
      ∀ p ∈ C, (linkedCodes T (nodeCode (movedNode M r (pairEnds new p).1))).testBit
        (nodeCode (movedNode M r (pairEnds new p).2)) = true)

instance (e : ℤ) (size : Vertex) (C : List (Vertex × Vertex)) (M : List Vertex)
    (r : Option Vertex) (old new : Vertex → Vertex → Option Vertex) :
    Decidable (IsExactPatch e size C M r old new) := by
  have : Decidable (∀ x, r = some x → cubeOfCode (nodeCode (some x)) = x) :=
    match r with
    | none => .isTrue (fun _ h => nomatch h)
    | some d => decidable_of_iff (cubeOfCode (nodeCode (some d)) = d)
        ⟨fun h _ e => by cases e; exact h, fun h => h d rfl⟩
  unfold IsExactPatch
  infer_instance

/-- A map of the model into the lattice: cubes go to cubes by `f` and vertices to vertices by `g`,
keeping corners and neighbours, with parities counted from the level `e`. -/
structure IsPatchMap (e : ℤ) (f g : Vertex → Vertex) : Prop where
  /-- Parities are those counted from `e`. -/
  level : ∀ v, (g v).level % 2 = (v.level + e) % 2
  /-- Corners go to corners. -/
  hasCorner : ∀ x v, HasCorner (f x) (g v) ↔ HasCorner x v
  /-- Different cubes go to different cubes. -/
  injective : Function.Injective f
  /-- Every cube is an image. -/
  surjective : Function.Surjective f
  /-- Every vertex is an image. -/
  surjective_vertex : Function.Surjective g
  /-- Neighbours go to neighbours, and come from neighbours. -/
  adjacent : ∀ x y, (∃ (s : Square) (up : Bool), s.cubeOn up = f x ∧ s.cubeOn (!up) = f y) ↔
    y ∈ nextCubes x ∨ x ∈ nextCubes y

variable {lo hi : Vertex} {sheets sheets' : Set Square} {neg neg' : Square → Bool}
  {e : ℤ} {f g : Vertex → Vertex} {size : Vertex}

/-- The squares between the images of the pairs of a patch have the given sides. -/
def HasPatchSides (sheets : Set Square) (neg : Square → Bool) (f : Vertex → Vertex)
    (size : Vertex) (side : Vertex → Vertex → Option Vertex) : Prop :=
  ∀ x y, inPatch size x → inPatch size y → y ∈ nextCubes x → ∀ (s : Square) (up : Bool),
    s.cubeOn up = f y → s.cubeOn (!up) = f x →
      (s ∈ sheets ↔ side x y ≠ none) ∧ ∀ d, side x y = some d → s.cubeOn (neg s) = f d

/-- A listed corner is a corner. -/
theorem mem_cornerList {c v : Vertex} : v ∈ cornerList c ↔ HasCorner c v := by
  obtain ⟨a, b, d⟩ := c
  obtain ⟨x, y, z⟩ := v
  simp [cornerList, intervalList, HasCorner, List.range_succ, Vertex.ext_iff]
  constructor
  · omega
  · rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> simp

/-- A listed cube at a vertex has it as a corner. -/
theorem mem_cubeList {c v : Vertex} : c ∈ cubeList v ↔ HasCorner c v := by
  obtain ⟨a, b, d⟩ := c
  obtain ⟨x, y, z⟩ := v
  simp [cubeList, intervalList, HasCorner, List.range_succ, Vertex.ext_iff]
  constructor
  · omega
  · rintro ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> simp

/-- A cube with a corner in the box of a patch is listed. -/
theorem mem_patchCubes {c : Vertex} : c ∈ patchCubes size ↔ inPatch size c = true := by
  obtain ⟨x, y, z⟩ := c
  simp only [patchCubes, intervalList, inPatch, List.mem_flatMap, List.mem_map, List.mem_range,
    Vertex.ext_iff, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨i, hi', rfl⟩, _, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, rfl, rfl, rfl⟩
    omega
  · exact fun h => ⟨x, ⟨(x + 1).toNat, by omega, by omega⟩, y, ⟨(y + 1).toNat, by omega, by omega⟩,
      z, ⟨(z + 1).toNat, by omega, by omega⟩, rfl, rfl, rfl⟩

/-- A cube of a patch has a corner in its box. -/
theorem exists_corner_of_inPatch (hsize : 0 ≤ size.x ∧ 0 ≤ size.y ∧ 0 ≤ size.z) {c : Vertex}
    (h : inPatch size c = true) : ∃ v : Vertex, HasCorner c v ∧
      0 ≤ v.x ∧ v.x ≤ size.x ∧ 0 ≤ v.y ∧ v.y ≤ size.y ∧ 0 ≤ v.z ∧ v.z ≤ size.z := by
  simp only [inPatch, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨⟨max c.x 0, max c.y 0, max c.z 0⟩, ?_⟩
  simp only [HasCorner]
  omega

/-- A listed pair among cubes. -/
theorem mem_pairsAmong {L : List Vertex} {q : Vertex → Bool} {p : Vertex × Vertex} :
    p ∈ pairsAmong L q ↔ p.1 ∈ L ∧ p.2 ∈ nextCubes p.1 ∧ q p.1 = true ∧ q p.2 = true := by
  simp only [pairsAmong, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨x, hx, y, ⟨hy, h₁, h₂⟩, rfl⟩
    exact ⟨hx, hy, h₁, h₂⟩
  · exact fun ⟨hx, hy, h₁, h₂⟩ => ⟨p.1, hx, p.2, ⟨hy, h₁, h₂⟩, rfl⟩

/-- A listed pair at a vertex. -/
theorem mem_pairsAt {v : Vertex} {p : Vertex × Vertex} (h : p ∈ pairsAt size v) :
    p.2 ∈ nextCubes p.1 ∧ (inPatch size p.1 = true ∧ HasCorner p.1 v) ∧
      (inPatch size p.2 = true ∧ HasCorner p.2 v) := by
  obtain ⟨a, b, c⟩ := v
  simp only [pairsAt, List.mem_filter, Bool.and_eq_true] at h
  obtain ⟨hm, h₁, h₂⟩ := h
  simp [intervalList, List.range_succ] at hm
  refine ⟨?_, ⟨h₁, ?_⟩, ⟨h₂, ?_⟩⟩ <;>
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [nextCubes, HasCorner]

/-- A square with the cubes of another is that square. -/
theorem eq_of_cubeOn {s t : Square} {up up' : Bool} (h : s.cubeOn up = t.cubeOn up')
    (h' : s.cubeOn (!up) = t.cubeOn (!up')) : s = t := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  obtain ⟨⟨x', y', z'⟩, q⟩ := t
  cases p <;> cases q <;> cases up <;> cases up' <;>
    simp [Square.cubeOn, Plane.normal, Vertex.ext_iff] at h h' ⊢ <;> omega

/-- **An exact patch keeps exactness.**  The squares between the images of the pairs of the patch
have the sides of the model, and all squares off the changed pairs are unchanged. -/
theorem isCubeExact_of_patch {C : List (Vertex × Vertex)} {M : List Vertex} {r : Option Vertex}
    {old new : Vertex → Vertex → Option Vertex} (hmap : IsPatchMap e f g)
    (hsize : 0 ≤ size.x ∧ 0 ≤ size.y ∧ 0 ≤ size.z)
    (hpatch : IsExactPatch e size C M r old new)
    (hbox : ∀ v : Vertex, 0 ≤ v.x → v.x ≤ size.x → 0 ≤ v.y → v.y ≤ size.y → 0 ≤ v.z →
      v.z ≤ size.z → ∀ x, HasCorner x v → IsBoxCube lo hi (f x))
    (hold : HasPatchSides sheets neg f size old) (hnew : HasPatchSides sheets' neg' f size new)
    (hsame : ∀ s : Square, s.IsInner lo hi →
      (¬∃ p ∈ C, ∃ up, s.cubeOn up = f p.2 ∧ s.cubeOn (!up) = f p.1) →
        (s ∈ sheets' ↔ s ∈ sheets) ∧ (s ∈ sheets → neg' s = neg s))
    (hexact : IsCubeExact lo hi sheets neg) : IsCubeExact lo hi sheets' neg' := by
  classical
  obtain ⟨hcodes, hM, -, hC, hWin, hwin, hr⟩ := hpatch
  set P := pairsAmong (patchCubes size) (inPatch size) with hP
  set W := patchWindow e C with hWdef
  have hmemP : ∀ {p : Vertex × Vertex},
      inPatch size p.1 → inPatch size p.2 → p.2 ∈ nextCubes p.1 → p ∈ P := fun h₁ h₂ h₃ =>
    mem_pairsAmong.2 ⟨mem_patchCubes.2 h₁, h₃, h₁, h₂⟩
  have hin : ∀ {p : Vertex × Vertex}, p ∈ P → ∀ {s : Square} {up : Bool},
      s.cubeOn up = f p.2 → s.cubeOn (!up) = f p.1 → s.IsInner lo hi := by
    intro p hp s up h₁ h₂ up'
    obtain ⟨-, -, hp₁, hp₂⟩ := mem_pairsAmong.1 hp
    rcases Bool.eq_or_eq_not up' up with rfl | rfl
    · obtain ⟨v, hv, a, b, c, d, i, j⟩ := exists_corner_of_inPatch hsize hp₂
      exact h₁ ▸ hbox v a b c d i j _ hv
    · obtain ⟨v, hv, a, b, c, d, i, j⟩ := exists_corner_of_inPatch hsize hp₁
      exact h₂ ▸ hbox v a b c d i j _ hv
  have hwinP : ∀ {p}, p ∈ windowPairs e size C → p ∈ P ∧ p.1 ∈ W ∧ p.2 ∈ W := by
    intro p hp
    simp only [windowPairs, List.mem_filter, Bool.and_eq_true] at hp
    obtain ⟨hpP, h₁, h₂⟩ := hp
    obtain ⟨-, hc₁, hc₂, -⟩ := hcodes p hpP
    have hmem : ∀ x, cubeOfCode (nodeCode (some x)) = x →
        ((patchWindow e C).foldl (fun m z => addBit m (nodeCode (some z))) 0).testBit
          (nodeCode (some x)) = true → x ∈ W := by
      intro x hx hbit
      obtain ⟨z, hz, e⟩ := (exists_of_testBit_foldl (fun z => nodeCode (some z))
        (patchWindow e C) 0 hbit).resolve_left (by simp)
      rw [← hx, ← e, (hWin z hz).2]
      exact hz
    exact ⟨hpP, hmem _ hc₁ h₁, hmem _ hc₂ h₂⟩
  -- a node of a pair decodes to itself
  have hends : ∀ {side : Vertex → Vertex → Option Vertex} {p : Vertex × Vertex}, p ∈ P →
      side = old ∨ side = new → codeEnds side (pairCode p) =
        (nodeCode (pairEnds side p).1, nodeCode (pairEnds side p).2) := by
    intro side p hp _
    rw [codeEnds, (hcodes p hp).1]
  let node : (Vertex → ℚ) → ℕ → ℚ := fun u n => if n = 0 then 0 else u (f (cubeOfCode n))
  have hnode : ∀ (u : Vertex → ℚ) {p : Vertex × Vertex}, p ∈ P → ∀ x, x = p.1 ∨ x = p.2 →
      node u (nodeCode (some x)) = u (f x) := by
    intro u p hp x hx
    obtain ⟨-, h₁, h₂, -⟩ := hcodes p hp
    have : cubeOfCode (nodeCode (some x)) = x := by rcases hx with rfl | rfl <;> assumption
    show (if _ then _ else _) = _
    rw [if_neg (by simp [nodeCode]), this]
  have hnode' : ∀ (u : Vertex → ℚ) {side : Vertex → Vertex → Option Vertex} {p : Vertex × Vertex},
      p ∈ P → side = old ∨ side = new →
      (side p.1 p.2 = none → node u (nodeCode (pairEnds side p).1) = u (f p.2) ∧
        node u (nodeCode (pairEnds side p).2) = u (f p.1)) ∧
      ∀ d, side p.1 p.2 = some d → node u (nodeCode (pairEnds side p).1) = u (f d) ∧
        node u (nodeCode (pairEnds side p).2) = 0 := by
    intro u side p hp hs
    refine ⟨fun h => ?_, fun d h => ?_⟩
    · simp only [pairEnds, h]
      exact ⟨hnode u hp _ (.inr rfl), hnode u hp _ (.inl rfl)⟩
    · have hd : d = p.1 ∨ d = p.2 := by
        rcases (hcodes p hp).2.2.2 (side p.1 p.2) (by rcases hs with rfl | rfl <;> simp) with
          e | e | e <;> rw [h] at e
        · simp at e
        · exact .inl (Option.some.inj e)
        · exact .inr (Option.some.inj e)
      simp only [pairEnds, h]
      exact ⟨hnode u hp _ hd, rfl⟩
  have hsquare : ∀ p ∈ P, ∃ (s : Square) (up : Bool),
      s.cubeOn up = f p.2 ∧ s.cubeOn (!up) = f p.1 :=
    fun p hp => (hmap.adjacent _ _).2 (.inr (mem_pairsAmong.1 hp).2.1)
  -- a square between two cubes of the window is a pair of it
  have hpair : ∀ s : Square, (∀ up, ∃ z ∈ W, f z = s.cubeOn up) →
      ∃ p ∈ windowPairs e size C, ∃ up,
        s.cubeOn up = f p.2 ∧ s.cubeOn (!up) = f p.1 := by
    intro s h
    obtain ⟨x, hx, hfx⟩ := h true
    obtain ⟨y, hy, hfy⟩ := h false
    have hw : ∀ {a b}, a ∈ W → b ∈ W → b ∈ nextCubes a →
        (a, b) ∈ windowPairs e size C := fun {a b} ha hb hab => by
      simp only [windowPairs, List.mem_filter, Bool.and_eq_true]
      exact ⟨hmemP (hWin a ha).1 (hWin b hb).1 hab,
        testBit_foldl_of_mem (fun z => nodeCode (some z)) ha 0,
        testBit_foldl_of_mem (fun z => nodeCode (some z)) hb 0⟩
    rcases (hmap.adjacent x y).1 ⟨s, true, hfx.symm, hfy.symm⟩ with h | h
    · exact ⟨(x, y), hw hx hy h, false, hfy.symm, hfx.symm⟩
    · exact ⟨(y, x), hw hy hx h, true, hfx.symm, hfy.symm⟩
  refine isCubeExact_of_window {d | ∃ z ∈ W, f z = d}
    {s | ∃ p ∈ C, ∃ up, s.cubeOn up = f p.2 ∧ s.cubeOn (!up) = f p.1}
    (fun s hs hC' => hsame s hs hC') ?_ (fun A hA => ?_) (fun G hconst hzero => ?_) hexact
  · rintro s ⟨p, hp, up, h₁, h₂⟩ b hb t - htb up'
    obtain ⟨v, rfl⟩ := hmap.surjective_vertex b
    obtain ⟨z, hz⟩ := hmap.surjective (t.cubeOn up')
    refine ⟨z, ?_, hz⟩
    obtain ⟨-, -, l₁, l₂⟩ := s.level_ends
    have hl : (g v).level % 2 = 1 := by rcases hb with e | e <;> rw [← e] <;> assumption
    have hx := (hmap.hasCorner p.1 v).1 (h₂ ▸ s.hasCorner_cubeOn (!up) hb)
    have hy := (hmap.hasCorner p.2 v).1 (h₁ ▸ s.hasCorner_cubeOn up hb)
    have hzv := (hmap.hasCorner z v).1 (hz ▸ t.hasCorner_cubeOn up' htb)
    simp only [hWdef, patchWindow, List.mem_eraseDups, List.mem_flatMap]
    refine ⟨v, ⟨p, hp, ?_⟩, mem_cubeList.2 hzv⟩
    simp only [oddEnds, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨mem_cornerList.2 hx, by rw [← hmap.level]; exact hl, ⟨hy.1, hy.2.1⟩, hy.2.2⟩
  · -- the stars close up
    let sq : Vertex × Vertex → Square × Bool := fun p =>
      if h : ∃ (s : Square) (up : Bool), s.cubeOn up = f p.2 ∧ s.cubeOn (!up) = f p.1 then
        (h.choose, h.choose_spec.choose) else (⟨⟨0, 0, 0⟩, .xy⟩, true)
    let w : ℕ → ℚ := fun n =>
      let p := pairOfCode n
      if new p.1 p.2 = none ∧ (sq p).2 = false then -A (sq p).1 else A (sq p).1
    -- `w` is the difference along a pair of any potential fitting its square
    have hw : ∀ p ∈ P, ∀ (s : Square) (up : Bool), s.cubeOn up = f p.2 →
        s.cubeOn (!up) = f p.1 → ∀ u : Vertex → ℚ,
        (w (pairCode p) = node u (nodeCode (pairEnds new p).1) -
            node u (nodeCode (pairEnds new p).2)) ↔
          (s ∉ sheets' → A s = u (s.cubeOn true) - u (s.cubeOn false)) ∧
            (s ∈ sheets' → A s = u (s.cubeOn (neg' s))) := by
      intro p hp s up h₁ h₂ u
      have h : ∃ (s : Square) (up : Bool), s.cubeOn up = f p.2 ∧ s.cubeOn (!up) = f p.1 :=
        ⟨s, up, h₁, h₂⟩
      obtain ⟨g₁, g₂⟩ := h.choose_spec.choose_spec
      have hse : h.choose = s := eq_of_cubeOn (g₁.trans h₁.symm) (g₂.trans h₂.symm)
      have hue : h.choose_spec.choose = up := by
        rcases Bool.eq_or_eq_not h.choose_spec.choose up with e | e
        · exact e
        · have : f p.2 = f p.1 := g₁.symm.trans ((congrArg₂ Square.cubeOn hse e).trans h₂)
          rw [← h₁, ← h₂] at this
          cases up <;> exact absurd this (by
            obtain ⟨⟨x, y, z⟩, q⟩ := s
            cases q <;> simp [Square.cubeOn, Plane.normal, Vertex.ext_iff] <;> omega)
      obtain ⟨-, -, hp₁, hp₂⟩ := mem_pairsAmong.1 hp
      obtain ⟨hs, hd⟩ := hnew p.1 p.2 hp₁ hp₂ (mem_pairsAmong.1 hp).2.1 s up h₁ h₂
      have hsq : sq p = (s, up) := by
        simp only [sq, dif_pos h]
        exact Prod.ext hse hue
      simp only [w, (hcodes p hp).1, hsq]
      obtain ⟨hnone, hsome⟩ := hnode' u (side := new) hp (.inr rfl)
      cases hside : new p.1 p.2 with
      | none =>
        have hns : s ∉ sheets' := fun hh => hs.1 hh hside
        rw [(hnone hside).1, (hnone hside).2, ← h₁, ← h₂]
        simp only [hns, not_false_eq_true, true_implies, false_implies, and_true, true_and]
        cases up <;> simp only [Bool.not_false, Bool.not_true, reduceCtorEq, if_true, if_false] <;>
          exact ⟨fun _ => by linarith, fun _ => by linarith⟩
      | some d =>
        have hm : s ∈ sheets' := hs.2 (by simp [hside])
        rw [(hsome d hside).1, (hsome d hside).2, ← hd d hside]
        simp [hm]
    obtain ⟨φ, hφ0, hφ⟩ := exists_potential_of_starClosure (ends := codeEnds new) (w := w)
      (edges := codeTriples new P)
      (stars := (patchOddVertices e size).map fun v => codeTriples new (pairsAt size v)) (n := 2)
      (fun t ht => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
        rfl)
      (fun st hst => by
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hst
        simp only [patchOddVertices, List.mem_filter, beq_iff_eq] at hv
        obtain ⟨u, hu⟩ := hA (g v) (by rw [hmap.level]; exact hv.2)
        refine ⟨fun t ht => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht; rfl, node u, fun t ht => ?_⟩
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        obtain ⟨hnext, hpx, hpy⟩ := mem_pairsAt hp
        have hpP : p ∈ P := hmemP hpx.1 hpy.1 hnext
        obtain ⟨s, up, h₁, h₂⟩ := hsquare p hpP
        dsimp only
        rw [hends hpP (.inr rfl)]
        refine (hw p hpP s up h₁ h₂ u).2 ?_
        refine hu s (hin hpP h₁ h₂) (s.isRowEnd_of_vertex (by rw [hmap.level]; exact hv.2) ?_)
        have hy : HasCorner (s.cubeOn up) (g v) :=
          h₁ ▸ (hmap.hasCorner _ _).2 (hpy.2)
        have hx : HasCorner (s.cubeOn (!up)) (g v) :=
          h₂ ▸ (hmap.hasCorner _ _).2 (hpx.2)
        cases up
        exacts [s.vertex_of_hasCorner hx hy, s.vertex_of_hasCorner hy hx])
    refine ⟨fun d => φ (nodeCode (some (Function.surjInv hmap.surjective d))), fun s hs hsW => ?_⟩
    obtain ⟨p, hp, up, h₁, h₂⟩ := hpair s hsW
    have hpP := (hwinP hp).1
    refine (hw p hpP s up h₁ h₂
      fun d => φ (nodeCode (some (Function.surjInv hmap.surjective d)))).1 ?_
    rw [hφ _ (hwin p hp), hends hpP (.inr rfl)]
    have key : ∀ x, node (fun d => φ (nodeCode (some (Function.surjInv hmap.surjective d))))
        (nodeCode (some x)) = φ (nodeCode (some x)) ∨ cubeOfCode (nodeCode (some x)) ≠ x := by
      intro x
      by_cases hx : cubeOfCode (nodeCode (some x)) = x
      · left
        show (if _ then _ else _) = _
        rw [if_neg (by simp [nodeCode]), hx]
        exact congrArg (fun z => φ (nodeCode (some z)))
          (Function.leftInverse_surjInv ⟨hmap.injective, hmap.surjective⟩ x)
      · exact .inr hx
    obtain ⟨hc, hc₁, hc₂, hsd⟩ := hcodes p hpP
    have k₁ := (key p.1).resolve_right (not_not.2 hc₁)
    have k₂ := (key p.2).resolve_right (not_not.2 hc₂)
    simp only [pairEnds]
    rcases hsd _ (List.mem_cons_of_mem _ List.mem_cons_self) with e | e | e <;> simp only [e]
    · rw [k₁, k₂]
    · rw [k₁]; simp [node, nodeCode, hφ0]
    · rw [k₂]; simp [node, nodeCode, hφ0]
  · -- refit the moved cubes
    set T := codeTriples old (windowPairs e size C) with hT
    have hlink : ∀ t ∈ T, (0 : ℚ) = node G t.2.1 - node G t.2.2 := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      obtain ⟨hpP, hxW, hyW⟩ := hwinP hp
      obtain ⟨s, up, h₁, h₂⟩ := hsquare p hpP
      obtain ⟨-, hnext, hp₁, hp₂⟩ := mem_pairsAmong.1 hpP
      obtain ⟨hs, hd⟩ := hold p.1 p.2 hp₁ hp₂ hnext s up h₁ h₂
      have hmemW : ∀ up', s.cubeOn up' ∈ {d | ∃ z ∈ W, f z = d} := fun up' => by
        rcases Bool.eq_or_eq_not up' up with rfl | rfl
        exacts [⟨p.2, hyW, h₁.symm⟩, ⟨p.1, hxW, h₂.symm⟩]
      dsimp only
      rw [hends hpP (.inl rfl)]
      obtain ⟨hnone, hsome⟩ := hnode' G (side := old) hpP (.inl rfl)
      cases hside : old p.1 p.2 with
      | none =>
        rw [(hnone hside).1, (hnone hside).2, ← h₁, ← h₂, eq_comm, sub_eq_zero]
        exact hconst _ _ (Relation.ReflTransGen.single ⟨hmemW up, hmemW (!up), s,
          fun hh => hs.1 hh hside, hin hpP h₁ h₂, up, rfl, rfl⟩)
      | some d =>
        rw [(hsome d hside).1, (hsome d hside).2, ← hd d hside, sub_zero, eq_comm]
        exact hzero s (hs.2 (by simp [hside])) (hin hpP h₁ h₂) hmemW
    have hcomp : ∀ a b, (linkedCodes T a).testBit b = true → node G a = node G b := by
      intro a b hab
      have := eq_of_testBit_spreadStar (ends := codeEnds old) (w := fun _ => 0) (φ := fun _ => 0)
        (u := node G) (fun t ht => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht; rfl) hlink
        (fun _ _ => by simp) (x := a) 6 _ (fun z hz => by
          rcases testBit_addBit.1 hz with h | rfl
          · simp at h
          · rfl) b hab
      simpa [eq_comm] using this
    let G' : Vertex → ℚ := fun d => if ∃ m ∈ M, f m = d then node G (nodeCode r) else G d
    refine ⟨G', fun s hs hsC up => if_neg ?_, ?_⟩
    · rintro ⟨m, hm, e⟩
      obtain ⟨z, hz⟩ := hmap.surjective (s.cubeOn (!up))
      obtain ⟨hM₁, hM₂⟩ := hM m hm
      rcases (hmap.adjacent m z).1 ⟨s, up, e.symm, hz.symm⟩ with h | h
      · exact hsC ⟨(m, z), hM₁ z h, !up, hz.symm, by rw [Bool.not_not]; exact e.symm⟩
      · refine hsC ⟨(z, m), hM₂ z ?_, up, e.symm, hz.symm⟩
        obtain ⟨a, b, c⟩ := z
        obtain ⟨i, j, k⟩ := m
        simp [nextCubes, prevCubes, Vertex.ext_iff] at h ⊢
        omega
    rintro s ⟨p, hp, up, h₁, h₂⟩ -
    obtain ⟨hc₁, hc₂, hnext⟩ := hC p hp
    have hpP := hmemP hc₁ hc₂ hnext
    obtain ⟨hs, hd⟩ := hnew p.1 p.2 hc₁ hc₂ hnext s up h₁ h₂
    have heq := hcomp _ _ (hr p hp)
    have hG' : ∀ x, x = p.1 ∨ x = p.2 →
        node G (nodeCode (movedNode M r (some x))) = G' (f x) := by
      intro x hx
      by_cases hxM : x ∈ M
      · rw [show G' (f x) = node G (nodeCode r) from if_pos ⟨x, hxM, rfl⟩]
        simp [movedNode, hxM]
      · rw [show G' (f x) = G (f x) from if_neg fun ⟨m, hm, e⟩ => hxM (hmap.injective e ▸ hm)]
        simp only [movedNode, List.contains_iff_mem, hxM, if_false]
        exact hnode G hpP x hx
    have hzero' : node G (nodeCode (movedNode M r none)) = 0 := rfl
    cases hside : new p.1 p.2 with
    | none =>
      simp only [pairEnds, hside, hG' _ (.inr rfl), hG' _ (.inl rfl)] at heq
      refine ⟨fun _ => ?_, fun hh => absurd hside (hs.1 hh)⟩
      cases up <;> simp only [Bool.not_false, Bool.not_true] at h₂ <;> rw [h₁, h₂]
      exacts [heq.symm, heq]
    | some d =>
      have hd' : d = p.1 ∨ d = p.2 := by
        rcases (hcodes p hpP).2.2.2 _ (List.mem_cons_of_mem _ List.mem_cons_self) with e | e | e <;>
          rw [hside] at e
        · simp at e
        · exact .inl (Option.some.inj e)
        · exact .inr (Option.some.inj e)
      simp only [pairEnds, hside, hG' _ hd', hzero'] at heq
      exact ⟨fun hns => absurd (hs.2 (by simp [hside])) hns, fun _ => by rw [hd d hside, heq]⟩

end FloerLinks.Detection
