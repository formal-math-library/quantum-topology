/-
Lemmas only: recolouring a window of stacked colours is a move in that window.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.EvenMoves
import Canon.Lemmas.FloerLinks.Detection.Balance.LocalMove
import Canon.Lemmas.FloerLinks.Detection.Balance.Recolour
import Canon.Lemmas.FloerLinks.Detection.Balance.StackColouring

/-!
# Recolouring as a move in a window

In a window of stacked colours (`FloerLinks.Detection.IsStackWindow`) the squares of one part
are one chain.  When colours change inside it so that the window stays one and all three parts come
out of it across one edge (`FloerLinks.Detection.IsStackShift`), the redrawn chain is sampled,
exactness being given, its pieces seen from outside are the old ones, and the parities of the owned
vertices change by the pieces of the squares at that edge.
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace)

/-- The square is between two colours and in the part `P`, with `v` at a corner. -/
def IsPartSquare (colour : Vertex → Fin 3) (P : Fin 3) (v : Vertex) (s : Square) : Prop :=
  v ∈ squareVertices s ∧ colour (s.cubeOn true) ≠ colour (s.cubeOn false) ∧
    squarePart colour s = P

/-- Two vertices of the window on one square of the part. -/
def PartNeighbour (colour : Vertex → Fin 3) (W : Finset Vertex) (P : Fin 3) (v w : Vertex) :
    Prop :=
  v ∈ W ∧ w ∈ W ∧ ∃ s, IsPartSquare colour P v s ∧ IsPartSquare colour P w s

/-- The colours are stacked at all vertices of the window and every part is connected in it. -/
structure IsStackWindow (colour : Vertex → Fin 3) (W : Finset Vertex) : Prop where
  /-- Every vertex sees a stack of colours. -/
  stack : ∀ v ∈ W, IsStackColouring fun o => colour (Lattice.octantCube v o)
  /-- The vertices of a part are connected by its squares. -/
  linked : ∀ P, ∀ v ∈ W, ∀ w ∈ W, (∃ s, IsPartSquare colour P v s) →
    (∃ s, IsPartSquare colour P w s) → ReflTransGen (PartNeighbour colour W P) v w

open Classical in
/-- A change of colours inside a window that keeps it one of stacked colours, with all parts
leaving it at the edge from `v₀` to `w₀` and each of them gaining or losing the free squares of an
odd number of vertices. -/
structure IsStackShift (colour colour' : Vertex → Fin 3) (W : Finset Vertex) (v₀ w₀ : Vertex) :
    Prop where
  /-- The colours before are stacked. -/
  before : IsStackWindow colour W
  /-- The colours after are stacked. -/
  after : IsStackWindow colour' W
  /-- The window holds the corners of the changed cubes. -/
  corners : ∀ d, colour' d ≠ colour d → cubeVertices {d} ⊆ W
  /-- The edge starts in the window. -/
  mem : v₀ ∈ W
  /-- The edge ends outside it. -/
  notMem : w₀ ∉ W
  /-- Every part has a square at the edge. -/
  exit : ∀ P, ∃ s : Square, s.boundary v₀ w₀ ≠ 0 ∧
    colour (s.cubeOn true) ≠ colour (s.cubeOn false) ∧ squarePart colour s = P
  /-- Every part changes at an odd number of vertices. -/
  odd : ∀ P, (((W.filter fun v => IsFreePart (fun o => colour' (Lattice.octantCube v o)) P).card +
    (W.filter fun v => IsFreePart (fun o => colour (Lattice.octantCube v o)) P).card : ℕ) :
      ZMod 2) = 1

/-- The state after redrawing. -/
def recolouredState (c : TongueState Square) (lv : Fin 3 → ℕ) (colour : Vertex → Fin 3)
    (W : Finset Vertex) : TongueState Square :=
  ⟨c.S, c.next, recolouredSign c.τ colour W, recolouredLevel c.lev lv colour W⟩

variable {X X' : Finset Square} {τ τ' : Square → ℤˣ} {lev : Square → ℕ} {lv : Fin 3 → ℕ}
  {colour colour' : Vertex → Fin 3} {W : Finset Vertex} {S : Finset Vertex}
  {next : Equiv.Perm Vertex}

/-- The two cubes of a face at a vertex are those of its octants. -/
theorem squarePart_octantFace (colour : Vertex → Fin 3) (v : Vertex) (o : Lattice.Octant)
    (p : Plane) :
    squarePart colour (octantFace v o p) =
      viewPart (fun o => colour (Lattice.octantCube v o)) (o, p) := by
  have h₁ := Lattice.cubeOn_octantFace v o p
  have h₂ := Lattice.cubeOn_octantFace v (o.flip p) p
  rw [Lattice.octantFace_flip, Lattice.Octant.side_flip_self] at h₂
  simp only [squarePart, viewPart, ← h₁, ← h₂]
  cases o.side p <;> simp [add_comm]

/-- **Near stacked colours every vertex of the window is a stack.** -/
theorem IsStackNear.isStackAt (h : IsStackNear X τ lev lv colour W) {v : Vertex} (hv : v ∈ W) :
    IsStackAt X τ lev lv v fun o => colour (Lattice.octantCube v o) := fun o p => by
  obtain ⟨h₁, h₂⟩ := h (octantFace v o p) ⟨v, hv, squareVertices_octantFace v o p⟩
  have e₁ := Lattice.cubeOn_octantFace v o p
  have e₂ := Lattice.cubeOn_octantFace v (o.flip p) p
  rw [Lattice.octantFace_flip, Lattice.Octant.side_flip_self] at e₂
  refine ⟨h₁.trans ?_, fun hX => ⟨?_, ?_⟩⟩
  · simp only [IsShown, ← e₁, ← e₂]
    cases o.side p <;> simp [ne_comm]
  · have hlt := (h₂ hX).1
    simp only [← e₁, ← e₂]
    generalize (octantFace v o p).negSide _ = n at hlt ⊢
    cases o.side p <;> cases n <;> simp at hlt ⊢ <;> first | exact hlt | exact hlt.le
  · rw [(h₂ hX).2, squarePart_octantFace]

/-- A square at a vertex of the window, seen as a part of it. -/
theorem IsStackNear.isPartSquare (h : IsStackNear X τ lev lv colour W) {v : Vertex} (hv : v ∈ W)
    {t : X} (ht : v ∈ squareVertices t.1) :
    IsPartSquare colour (squarePart colour t.1) v t.1 :=
  ⟨ht, (h t.1 ⟨v, hv, ht⟩).1.1 t.2, rfl⟩

/-- The part of a square in any view of it. -/
theorem exists_view_of_mem (colour : Vertex → Fin 3) {v : Vertex} {s : Square}
    (h : v ∈ squareVertices s) : ∃ b : Lattice.Octant × Plane, s = octantFace v b.1 b.2 ∧
      viewPart (fun o => colour (Lattice.octantCube v o)) b = squarePart colour s := by
  obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 h) true
  exact ⟨(o, s.plane), hface.symm, by rw [← squarePart_octantFace, hface]⟩

/-- **The squares of one part in a window are one chain**, both of steps and of passes. -/
theorem IsStackNear.linked (h : IsStackNear X τ lev lv colour W) (hW : IsStackWindow colour W)
    (hcurve : IsCurve S next) (hS : ∀ v ∈ W, v ∉ S) {x y : X}
    (hx : ∃ v ∈ W, v ∈ squareVertices x.1) (hy : ∃ v ∈ W, v ∈ squareVertices y.1)
    (hP : squarePart colour x.1 = squarePart colour y.1) :
    ReflTransGen (IsPieceStep S next (Subtype.val : X → Square) fun t => τ t.1) x y ∧
      ReflTransGen (TonguePasses S next (Subtype.val : X → Square) fun t => τ t.1) x y := by
  obtain ⟨v, hv, hvx⟩ := hx
  obtain ⟨w, hw, hwy⟩ := hy
  have hpath := hW.linked (squarePart colour x.1) v hv w hw ⟨_, h.isPartSquare hv hvx⟩
    ⟨y.1, hwy, (h.isPartSquare hw hwy).2.1, hP.symm⟩
  have hat : ∀ {u : Vertex}, u ∈ W → ∀ {a b : X}, u ∈ squareVertices a.1 →
      u ∈ squareVertices b.1 → squarePart colour a.1 = squarePart colour b.1 →
      ReflTransGen (IsPieceStep S next (Subtype.val : X → Square) fun t => τ t.1) a b ∧
        ReflTransGen (TonguePasses S next (Subtype.val : X → Square) fun t => τ t.1) a b := by
    intro u hu a b ha hb hab
    obtain ⟨i, hi, hpi⟩ := exists_view_of_mem colour ha
    obtain ⟨j, hj, hpj⟩ := exists_view_of_mem colour hb
    exact (h.isStackAt hu).linked (hW.stack u hu) hcurve (hS u hu) hi hj
      (hpi.trans (hab.trans hpj.symm))
  suffices key : ∀ u, ReflTransGen (PartNeighbour colour W (squarePart colour x.1)) v u → u ∈ W →
      ∀ z : X, u ∈ squareVertices z.1 → squarePart colour z.1 = squarePart colour x.1 →
      ReflTransGen (IsPieceStep S next (Subtype.val : X → Square) fun t => τ t.1) x z ∧
        ReflTransGen (TonguePasses S next (Subtype.val : X → Square) fun t => τ t.1) x z from
    key w hpath hw y hwy hP.symm
  intro u hu
  induction hu with
  | refl => exact fun _ z hz hPz => hat hv hvx hz hPz.symm
  | @tail a b _ hab ih =>
    intro hb z hz hPz
    obtain ⟨ha, -, s, hsa, hsb⟩ := hab
    have hX := (h s ⟨a, ha, hsa.1⟩).1.2 hsa.2.1
    obtain ⟨i₁, i₂⟩ := ih ha ⟨s, hX⟩ hsa.1 hsa.2.2
    obtain ⟨j₁, j₂⟩ := hat hb (a := ⟨s, hX⟩) hsb.1 hz (hsa.2.2.trans hPz.symm)
    exact ⟨i₁.trans j₁, i₂.trans j₂⟩

/-- A pass in a window stays in its part or leaves part `1`. -/
theorem IsStackNear.part_of_passes (h : IsStackNear X τ lev lv colour W)
    (hW : IsStackWindow colour W) {u v : Vertex} (hu : u ∈ W) {a b : X}
    (ha : edgeSign Subtype.val (fun t => τ t.1) a u v ≠ 0)
    (hb : edgeSign Subtype.val (fun t => τ t.1) b u v =
      -edgeSign Subtype.val (fun t => τ t.1) a u v)
    (halone : ∀ e : X, edgeSign Subtype.val (fun t => τ t.1) e u v =
      edgeSign Subtype.val (fun t => τ t.1) a u v → e = a) :
    squarePart colour a.1 = squarePart colour b.1 ∨ squarePart colour a.1 = 1 := by
  have hb0 : edgeSign Subtype.val (fun t => τ t.1) b u v ≠ 0 := by rw [hb]; exact neg_ne_zero.2 ha
  obtain ⟨i, hi, hpi⟩ := exists_view_of_mem colour
    (mem_squareVertices_of_boundary (right_ne_zero_of_mul ha)).1
  obtain ⟨j, hj, hpj⟩ := exists_view_of_mem colour
    (mem_squareVertices_of_boundary (right_ne_zero_of_mul hb0)).1
  rw [← hpi, ← hpj]
  exact (h.isStackAt hu).part_of_passes (hW.stack u hu) ha hb halone hi hj

/-- A piece step in a window stays in its part. -/
theorem IsStackNear.part_of_step (h : IsStackNear X τ lev lv colour W)
    (hW : IsStackWindow colour W) {u v : Vertex} (hu : u ∈ W) {a b : X}
    (ha : edgeSign Subtype.val (fun t => τ t.1) a u v ≠ 0)
    (hb : edgeSign Subtype.val (fun t => τ t.1) b u v ≠ 0)
    (hall : ∀ e : X, edgeSign Subtype.val (fun t => τ t.1) e u v ≠ 0 → e = a ∨ e = b) :
    squarePart colour a.1 = squarePart colour b.1 := by
  obtain ⟨i, hi, hpi⟩ := exists_view_of_mem colour
    (mem_squareVertices_of_boundary (right_ne_zero_of_mul ha)).1
  obtain ⟨j, hj, hpj⟩ := exists_view_of_mem colour
    (mem_squareVertices_of_boundary (right_ne_zero_of_mul hb)).1
  rw [← hpi, ← hpj]
  exact (h.isStackAt hu).part_of_alone (hW.stack u hu) ha hb hall hi hj

open Classical in
/-- **Pieces seen from outside pass over**: if two families agree off `W`, near it both are
stacked, with the same parts outside, pieces of the first are in pieces of the second. -/
theorem samePiece_of_stackNear {c c' : TongueState Square} {lev' : Square → ℕ} {lv' : Fin 3 → ℕ}
    (hcurve : IsCurve c'.S c'.next) (hS : ∀ v ∈ W, v ∉ c'.S)
    (hnext : c'.S = c.S ∧ c'.next = c.next)
    (hsame : ∀ s, ¬ squareVertices s ⊆ W → (s ∈ X' ↔ s ∈ X) ∧ (s ∈ X → c'.τ s = c.τ s))
    (hnear : IsStackNear X c.τ lev lv colour W)
    (hnear' : IsStackNear X' c'.τ lev' lv' colour' W) (hW : IsStackWindow colour W)
    (hW' : IsStackWindow colour' W)
    (hpart : ∀ s, ¬ squareVertices s ⊆ W → squarePart colour' s = squarePart colour s)
    (hexit : ∀ P, ∃ s ∈ X', ¬ squareVertices s ⊆ W ∧ (∃ v ∈ W, v ∈ squareVertices s) ∧
      squarePart colour' s = P)
    {a b : Square} (ha : IsOutside W a) (hb : IsOutside W b) (hab : SamePiece X c a b) :
    SamePiece X' c' a b := by
  obtain ⟨haX, hbX, hpath⟩ := hab
  have hout : ∀ {s}, IsOutside W s → ¬ squareVertices s ⊆ W := fun ⟨v, hv, hvW⟩ hsub => hvW (hsub hv)
  choose ex hexX hexout hexmeet hexpart using hexit
  let φ : X → Square := fun s =>
    if squareVertices s.1 ⊆ W then ex (squarePart colour s.1) else s.1
  have hφX : ∀ s : X, φ s ∈ X' := fun s => by
    simp only [φ]
    split_ifs with hs
    exacts [hexX _, (hsame _ hs).1.2 s.2]
  have hφ : ∀ s : X, (∃ v ∈ W, v ∈ squareVertices s.1) →
      (∃ v ∈ W, v ∈ squareVertices (φ s)) ∧ squarePart colour' (φ s) = squarePart colour s.1 :=
    fun s hs => by
    simp only [φ]
    split_ifs with hsub
    exacts [⟨hexmeet _, hexpart _⟩, ⟨hs, hpart _ hsub⟩]
  suffices key : ∀ s : X, ReflTransGen
      (IsPieceStep c.S c.next (Subtype.val : X → Square) fun t => c.τ t.1) ⟨a, haX⟩ s →
        SamePiece X' c' a (φ s) by
    simpa [φ, hout hb] using key ⟨b, hbX⟩ hpath
  intro s hs
  induction hs with
  | refl =>
    have hX' := (hsame a (hout ha)).1.2 haX
    show SamePiece X' c' a (φ ⟨a, haX⟩)
    rw [show φ ⟨a, haX⟩ = a from if_neg (hout ha)]
    exact ⟨hX', hX', .refl⟩
  | @tail x y _ hxy ih =>
    obtain ⟨u, v, hc, hx, hy, hall⟩ := hxy
    have mx := (mem_squareVertices_of_boundary (right_ne_zero_of_mul hx)).1
    have my := (mem_squareVertices_of_boundary (right_ne_zero_of_mul hy)).1
    refine ih.trans ⟨hφX x, hφX y, ?_⟩
    by_cases hu : u ∈ W
    · obtain ⟨m₁, p₁⟩ := hφ x ⟨u, hu, mx⟩
      obtain ⟨m₂, p₂⟩ := hφ y ⟨u, hu, my⟩
      exact (hnear'.linked hW' hcurve hS (x := ⟨φ x, hφX x⟩) (y := ⟨φ y, hφX y⟩) m₁ m₂
        (p₁.trans ((hnear.part_of_step hW hu hx hy hall).trans p₂.symm))).1
    have hkeep : ∀ {z : Square}, z.boundary u v ≠ 0 →
        (z ∈ X' ↔ z ∈ X) ∧ (z ∈ X → c'.τ z = c.τ z) := fun hz =>
      hsame _ fun hsub => hu (hsub (mem_squareVertices_of_boundary hz).1)
    have ex' : φ x = x.1 := if_neg fun hsub => hu (hsub mx)
    have ey' : φ y = y.1 := if_neg fun hsub => hu (hsub my)
    have hsign : ∀ (z : X) (z' : X'), z'.1 = z.1 → (z.1).boundary u v ≠ 0 →
        edgeSign Subtype.val (fun t => c'.τ t.1) z' u v =
          edgeSign Subtype.val (fun t => c.τ t.1) z u v := fun z z' e hz => by
      simp only [edgeSign, e, (hkeep hz).2 z.2]
    refine .single ⟨u, v, by rw [hnext.1, hnext.2]; exact hc, ?_, ?_, fun e he => ?_⟩
    · rw [hsign x ⟨φ x, hφX x⟩ ex' (right_ne_zero_of_mul hx)]
      exact hx
    · rw [hsign y ⟨φ y, hφX y⟩ ey' (right_ne_zero_of_mul hy)]
      exact hy
    have heX := (hkeep (right_ne_zero_of_mul he)).1.1 e.2
    rcases hall ⟨e.1, heX⟩ (by
      rw [← hsign ⟨e.1, heX⟩ e rfl (right_ne_zero_of_mul he)]; exact he) with h' | h'
    exacts [.inl (Subtype.ext (((congrArg Subtype.val h')).trans ex'.symm)),
      .inr (Subtype.ext (((congrArg Subtype.val h')).trans ey'.symm))]

/-- Off the window the squares are kept. -/
theorem mem_recolouredSquares_of_not_subset {s : Square} (hs : ¬ squareVertices s ⊆ W) :
    s ∈ recolouredSquares X colour' W ↔ s ∈ X := by
  simp only [mem_recolouredSquares, if_neg hs]

/-- Off the window signs and levels are kept. -/
theorem recolouredState_eq {c : TongueState Square} {s : Square} (hs : ¬ squareVertices s ⊆ W) :
    (recolouredState c lv colour' W).τ s = c.τ s ∧
      (recolouredState c lv colour' W).lev s = c.lev s :=
  ⟨if_neg hs, if_neg hs⟩

/-- An outside square has a vertex off the window. -/
theorem IsOutside.not_subset {s : Square} (h : IsOutside W s) : ¬ squareVertices s ⊆ W :=
  fun hsub => let ⟨_, hv, hvW⟩ := h; hvW (hsub hv)

variable {v₀ w₀ : Vertex} {c : TongueState Square}

/-- The squares at the edge where the parts leave the window. -/
structure IsExitFamily (X : Finset Square) (colour colour' : Vertex → Fin 3) (W : Finset Vertex)
    (v₀ w₀ : Vertex) (ex : Fin 3 → Square) : Prop where
  /-- They are squares of the family, also after redrawing. -/
  mem : ∀ P, ex P ∈ X ∧ ex P ∈ recolouredSquares X colour' W
  /-- They are at the edge. -/
  boundary : ∀ P, (ex P).boundary v₀ w₀ ≠ 0
  /-- They reach out of the window. -/
  outside : ∀ P, IsOutside W (ex P)
  /-- They are of their parts before and after. -/
  part : ∀ P, squarePart colour (ex P) = P ∧ squarePart colour' (ex P) = P

/-- **The parts leave the window.** -/
theorem IsStackShift.exists_exitFamily (hσ : IsStackShift colour colour' W v₀ w₀)
    (hnear : IsStackNear X τ lev lv colour W) :
    ∃ ex, IsExitFamily X colour colour' W v₀ w₀ ex := by
  choose ex hexb hexshown hexpart using hσ.exit
  have hv := fun P => mem_squareVertices_of_boundary (hexb P)
  have hsub : ∀ P, ¬ squareVertices (ex P) ⊆ W := fun P hs => hσ.notMem (hs (hv P).2)
  have hX : ∀ P, ex P ∈ X := fun P => (hnear _ ⟨v₀, hσ.mem, (hv P).1⟩).1.2 (hexshown P)
  refine ⟨ex, fun P => ⟨hX P, ?_⟩, hexb, fun P => ⟨w₀, (hv P).2, hσ.notMem⟩,
    fun P => ⟨hexpart P, ?_⟩⟩
  · rw [mem_recolouredSquares, if_neg (hsub P)]
    exact hX P
  · rw [squarePart, colour_cubeOn_eq hσ.corners (hsub P), colour_cubeOn_eq hσ.corners (hsub P)]
    exact hexpart P

variable {β : Fin 3} {lo hi : Vertex}

open Classical in
/-- **A stack shift keeps a chain sampled**, exactness of the redrawn chain being given. -/
theorem IsStackShift.isSampledChain (hσ : IsStackShift colour colour' W v₀ w₀)
    (h : IsSampledChain lo hi c.S c.next (Subtype.val : X → Square) (fun t => c.τ t.1)
      fun t => c.lev t.1)
    (hnear : IsStackNear X c.τ c.lev lv colour W) (hβ : β ≠ 1)
    (hlv : ∀ P, P ≠ β → lv P = lv 1) (hhigh : max (lv 1) 1 < lv β)
    (hS : ∀ v ∈ W, v ∉ c.S) (hroom : ∀ v ∈ W, ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (hexact : ∀ ε : ℤˣ, ∀ neg : Square → Bool,
      (∀ t : recolouredSquares X colour' W,
        neg t.1 = t.1.negSide (ε * recolouredSign c.τ colour' W t.1)) → ∀ A : Square → ℚ,
        (∀ b : Vertex, b.level % 2 = 1 → ∃ f : Vertex → ℚ, IsCubeCoboundary lo hi
          (Set.range (Subtype.val : recolouredSquares X colour' W → Square)) neg A f
            fun s => s.IsRowEnd b) →
        ∃ G, IsCubeCoboundary lo hi
          (Set.range (Subtype.val : recolouredSquares X colour' W → Square)) neg A G
            fun _ => True) :
    IsSampledChain lo hi c.S c.next (Subtype.val : recolouredSquares X colour' W → Square)
      (fun t => recolouredSign c.τ colour' W t.1)
      fun t => recolouredLevel c.lev lv colour' W t.1 := by
  set X' := recolouredSquares X colour' W
  set c' := recolouredState c lv colour' W
  have hnear' : IsStackNear X' c'.τ c'.lev lv colour' W := hnear.recolour hσ.corners
  have hsame : ∀ s, ¬ squareVertices s ⊆ W →
      (s ∈ X' ↔ s ∈ X) ∧ (s ∈ X → c'.τ s = c.τ s ∧ c'.lev s = c.lev s) := fun s hs =>
    ⟨mem_recolouredSquares_of_not_subset hs, fun _ => recolouredState_eq hs⟩
  have hpart : ∀ s, ¬ squareVertices s ⊆ W → squarePart colour' s = squarePart colour s :=
    fun s hs => by simp only [squarePart, colour_cubeOn_eq hσ.corners hs]
  obtain ⟨ex, hex⟩ := hσ.exists_exitFamily hnear
  have hexb := hex.boundary
  have hexv := fun P => mem_squareVertices_of_boundary (hexb P)
  have hexX := fun P => (hex.mem P).1
  have hexX' := fun P => (hex.mem P).2
  have hexpart := fun P => (hex.part P).1
  have hexpart' := fun P => (hex.part P).2
  have hfree : ∀ v ∈ W, ∀ t : X', v ∈ squareVertices t.1 →
      ∃ r : X', IsSoleFreeAt (Subtype.val : X' → Square) (fun t => c'.τ t.1) r v :=
    fun v hv t ht => by
    obtain ⟨r, -, -, -, hsole⟩ :=
      (hnear'.isStackAt hv).exists_isSoleFreeAt (hσ.after.stack v hv) ht
    exact ⟨r, hsole⟩
  refine h.of_local W hS hsame hroom
    (fun v hv => (hnear'.isStackAt hv).isAcuteAt (hσ.after.stack v hv))
    (fun v hv t ht => hfree v hv t ht)
    (fun u hu v t ht => (hnear'.isStackAt hu).edges (hσ.after.stack u hu) hβ hlv hhigh ht)
    (1 : Fin 3) (squarePart colour) (squarePart colour') (fun s _ hs _ => hpart s hs)
    (fun a b u hu v ha hb halone => hnear.part_of_passes hσ.before hu ha hb halone)
    (fun t t' ht ht' hP => ?_)
    ⟨ex 1, hexX 1, ⟨v₀, hσ.mem, (hexv 1).1⟩, hexpart 1⟩ hexact
  by_cases he : squarePart colour' t.1 = squarePart colour' t'.1
  · exact (hnear'.linked hσ.after h.curve hS ht ht' he).2
  have h1 := hP.resolve_left he
  -- out of part `1` across the edge at which the parts leave
  obtain ⟨i, hi, hpi⟩ := exists_view_of_mem colour' (hexv 1).1
  obtain ⟨j, hj, hpj⟩ := exists_view_of_mem colour' (hexv (squarePart colour' t'.1)).1
  refine ((hnear'.linked hσ.after h.curve hS (y := ⟨_, hexX' 1⟩) ht ⟨v₀, hσ.mem, (hexv 1).1⟩
    (h1.trans (hexpart' 1).symm)).2.tail
    ((hnear'.isStackAt hσ.mem).passes_of_one (hσ.after.stack v₀ hσ.mem) h.curve (hS _ hσ.mem)
      (w := w₀) (y := ⟨_, hexX' (squarePart colour' t'.1)⟩) (mul_ne_zero (Units.ne_zero _) (hexb 1))
      (mul_ne_zero (Units.ne_zero _) (hexb _)) hi hj (hpi.trans (hexpart' 1))
      (by rw [hpj, hexpart']; exact fun e => he (h1.trans e.symm)))).trans
    (hnear'.linked hσ.after h.curve hS (x := ⟨_, hexX' (squarePart colour' t'.1)⟩)
      ⟨v₀, hσ.mem, (hexv _).1⟩ ht' (hexpart' _)).2

/-- **A stack shift keeps the pieces seen from outside.** -/
theorem IsStackShift.samePiece_iff (hσ : IsStackShift colour colour' W v₀ w₀)
    (hcurve : IsCurve c.S c.next) (hnear : IsStackNear X c.τ c.lev lv colour W)
    (hS : ∀ v ∈ W, v ∉ c.S) {t r : Square} (hto : IsOutside W t) (hro : IsOutside W r) :
    SamePiece (recolouredSquares X colour' W) (recolouredState c lv colour' W) t r ↔
      SamePiece X c t r := by
  obtain ⟨ex, hex⟩ := hσ.exists_exitFamily hnear
  have hexv := fun P => mem_squareVertices_of_boundary (hex.boundary P)
  have hpart : ∀ s, ¬ squareVertices s ⊆ W → squarePart colour' s = squarePart colour s :=
    fun s hs => by simp only [squarePart, colour_cubeOn_eq hσ.corners hs]
  set c' := recolouredState c lv colour' W with hc'
  have hnear' : IsStackNear (recolouredSquares X colour' W) c'.τ c'.lev lv colour' W :=
    hnear.recolour hσ.corners
  exact ⟨samePiece_of_stackNear (c := c') (c' := c) hcurve hS ⟨rfl, rfl⟩
      (fun s hs => ⟨(mem_recolouredSquares_of_not_subset hs).symm,
        fun _ => (recolouredState_eq hs).1.symm⟩)
      hnear' hnear hσ.after hσ.before (fun s hs => (hpart s hs).symm)
      (fun P => ⟨ex P, (hex.mem P).1, (hex.outside P).not_subset, ⟨v₀, hσ.mem, (hexv P).1⟩,
        (hex.part P).1⟩) hto hro,
    samePiece_of_stackNear (c := c) (c' := c') hcurve hS ⟨rfl, rfl⟩
      (fun s hs => ⟨mem_recolouredSquares_of_not_subset hs,
        fun _ => (recolouredState_eq hs).1⟩)
      hnear hnear' hσ.before hσ.after hpart
      (fun P => ⟨ex P, (hex.mem P).2, (hex.outside P).not_subset, ⟨v₀, hσ.mem, (hexv P).1⟩,
        (hex.part P).2⟩) hto hro⟩

/-- **The free squares at the window after a shift can be made its owners.** -/
theorem IsStackShift.exists_owning (hσ : IsStackShift colour colour' W v₀ w₀)
    (hnear : IsStackNear X c.τ c.lev lv colour W) (hS : ∀ v ∈ W, v ∉ c.S)
    {own : Vertex → Option Square} (hown : IsOwning X c own) :
    ∃ own', IsOwning (recolouredSquares X colour' W) (recolouredState c lv colour' W) own' ∧
      (∀ v ∉ W, own' v = own v) ∧
      ∀ v ∈ W, v ∈ (recolouredSquares X colour' W).biUnion squareVertices →
        ∃ z ∈ recolouredSquares X colour' W, own' v = some z ∧ v ∈ squareVertices z ∧
          IsFreePart (fun o => colour' (Lattice.octantCube v o)) (squarePart colour' z) := by
  classical
  set X' := recolouredSquares X colour' W
  set c' := recolouredState c lv colour' W
  have hnear' : IsStackNear X' c'.τ c'.lev lv colour' W := hnear.recolour hσ.corners
  have hex : ∀ v, ∃ z, v ∈ W → v ∈ X'.biUnion squareVertices → ∃ h : z ∈ X',
      v ∈ squareVertices z ∧
        IsFreePart (fun o => colour' (Lattice.octantCube v o)) (squarePart colour' z) ∧
        IsSoleFreeAt (Subtype.val : X' → Square) (fun t => c'.τ t.1) ⟨z, h⟩ v := fun v => by
    by_cases hv : v ∈ W ∧ v ∈ X'.biUnion squareVertices
    · obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv.2
      obtain ⟨r, b, hr, hP, hsole⟩ := (hnear'.isStackAt hv.1).exists_isSoleFreeAt
        (hσ.after.stack v hv.1) (t := ⟨s, hs⟩) hvs
      exact ⟨r.1, fun _ _ => ⟨r.2, hr ▸ squareVertices_octantFace v b.1 b.2,
        by rw [hr, squarePart_octantFace]; exact hP, hsole⟩⟩
    · exact ⟨⟨v, .xy⟩, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hv⟩
  choose z hz using hex
  have hat : ∀ {v r}, own v = some r → v ∈ squareVertices r := fun {v r} hr => by
    obtain ⟨-, hX, hsole⟩ := hown.1 v r hr
    obtain ⟨o, p, e, -⟩ := hsole.isFreeAt
    exact (show r = octantFace v o p from e) ▸ squareVertices_octantFace v o p
  refine ⟨fun v => if v ∈ W then (if v ∈ X'.biUnion squareVertices then some (z v) else none)
    else own v, ⟨fun v r hr => ?_, fun s hs v hvs hvS => ?_⟩, fun v hv => if_neg hv,
    fun v hv hV => ?_⟩
  · simp only at hr
    split_ifs at hr with hv hV
    · cases hr
      obtain ⟨h₁, -, -, h₂⟩ := hz v hv hV
      exact ⟨hS v hv, h₁, h₂⟩
    · obtain ⟨hvS, hX, hsole⟩ := hown.1 v r hr
      have hns : ¬ squareVertices r ⊆ W := fun hsub => hv (hsub (hat hr))
      refine ⟨hvS, (mem_recolouredSquares_of_not_subset hns).2 hX,
        hsole.of_same (t := ⟨r, hX⟩) (τ' := c'.τ) (fun o p => ?_) rfl⟩
      have hns' : ¬ squareVertices (octantFace v o p) ⊆ W := fun hsub =>
        hv (hsub (squareVertices_octantFace v o p))
      exact ⟨mem_recolouredSquares_of_not_subset hns', fun _ => (recolouredState_eq hns').1⟩
  · by_cases hv : v ∈ W
    · have hV : v ∈ X'.biUnion squareVertices := Finset.mem_biUnion.2 ⟨s, hs, hvs⟩
      simp [hv, hV]
    · simp only [if_neg hv]
      exact hown.2 s ((mem_recolouredSquares_of_not_subset fun hsub => hv (hsub hvs)).1 hs) v hvs hvS
  · obtain ⟨h₁, h₂, h₃, -⟩ := hz v hv hV
    exact ⟨z v, h₁, by simp [hv, hV], h₂, h₃⟩

open Classical in
/-- **The owned parities change by the pieces of the parts.** -/
theorem IsStackShift.ownedParity_eq (hσ : IsStackShift colour colour' W v₀ w₀)
    (hcurve : IsCurve c.S c.next) (hnear : IsStackNear X c.τ c.lev lv colour W)
    (hS : ∀ v ∈ W, v ∉ c.S) {own own' : Vertex → Option Square} (hown : IsOwning X c own)
    (hkeep : ∀ v ∉ W, own' v = own v)
    (hnew : ∀ v ∈ W, v ∈ (recolouredSquares X colour' W).biUnion squareVertices →
      ∃ z ∈ recolouredSquares X colour' W, own' v = some z ∧ v ∈ squareVertices z ∧
        IsFreePart (fun o => colour' (Lattice.octantCube v o)) (squarePart colour' z))
    {ex : Fin 3 → Square} (hex : IsExitFamily X colour colour' W v₀ w₀ ex) {t : Square}
    (hto : IsOutside W t) :
    ownedParity (recolouredSquares X colour' W) (recolouredState c lv colour' W) own' t =
      ownedParity X c own t + ∑ P, if SamePiece X c t (ex P) then 1 else 0 := by
  set X' := recolouredSquares X colour' W with hX'
  set c' := recolouredState c lv colour' W with hc'
  have hnear' : IsStackNear X' c'.τ c'.lev lv colour' W := hnear.recolour hσ.corners
  have hexv := fun P => mem_squareVertices_of_boundary (hex.boundary P)
  have hat : ∀ {v r}, own v = some r → v ∈ squareVertices r ∧ r ∈ X := fun {v r} hr => by
    obtain ⟨-, hX, hsole⟩ := hown.1 v r hr
    obtain ⟨o, p, e, -⟩ := hsole.isFreeAt
    exact ⟨(show r = octantFace v o p from e) ▸ squareVertices_octantFace v o p, hX⟩
  let ind : Fin 3 → ZMod 2 := fun P => if SamePiece X c t (ex P) then 1 else 0
  let f₀ : Vertex → ZMod 2 := fun v =>
    if v ∈ X.biUnion squareVertices \ c.S ∧ ∃ z, own v = some z ∧ SamePiece X c t z then 1 else 0
  let f₁ : Vertex → ZMod 2 := fun v =>
    if v ∈ X'.biUnion squareVertices \ c.S ∧ ∃ z, own' v = some z ∧ SamePiece X' c' t z then 1
    else 0
  have hoff : ∀ v ∉ W, f₁ v = f₀ v := fun v hv => by
    refine if_congr (and_congr ?_ ?_) rfl rfl
    · simp only [Finset.mem_sdiff, Finset.mem_biUnion]
      refine and_congr_left' ⟨fun ⟨s, hs, hvs⟩ =>
        ⟨s, (mem_recolouredSquares_of_not_subset fun hsub => hv (hsub hvs)).1 hs, hvs⟩,
        fun ⟨s, hs, hvs⟩ =>
        ⟨s, (mem_recolouredSquares_of_not_subset fun hsub => hv (hsub hvs)).2 hs, hvs⟩⟩
    · rw [hkeep v hv]
      exact exists_congr fun z => and_congr_right fun hz =>
        hσ.samePiece_iff hcurve hnear hS hto ⟨v, (hat hz).1, hv⟩
  -- at a vertex of the window only the free part counts
  have hcount : ∀ (g : Lattice.Octant → Fin 3) (P₀ : Fin 3), IsStackColouring g →
      IsFreePart g P₀ → (∑ P, if IsFreePart g P then ind P else 0) = ind P₀ :=
    fun g P₀ hg hP₀ => by
    rw [Finset.sum_eq_single P₀ (fun P _ hne => if_neg fun hP => hne (hg.freePart_unique hP hP₀))
      (by simp), if_pos hP₀]
  have hnone : ∀ {Y : Finset Square} {σ : Square → ℤˣ} {l : Square → ℕ} {col : Vertex → Fin 3}
      {v : Vertex}, IsStackNear Y σ l lv col W → v ∈ W → v ∉ Y.biUnion squareVertices →
      ∀ P, ¬ IsFreePart (fun o => col (Lattice.octantCube v o)) P := by
    rintro Y σ l col v hY hv hnot P ⟨b, hb, -⟩
    exact hnot (Finset.mem_biUnion.2 ⟨_, ((hY.isStackAt hv) b.1 b.2).1.2 hb,
      squareVertices_octantFace v b.1 b.2⟩)
  have h₀ : ∀ v ∈ W, f₀ v =
      ∑ P, if IsFreePart (fun o => colour (Lattice.octantCube v o)) P then ind P else 0 := by
    intro v hv
    by_cases hV : v ∈ X.biUnion squareVertices
    · obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hV
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hown.2 s hs v hvs (hS v hv))
      obtain ⟨-, hzX, hsole⟩ := hown.1 v z hz
      obtain ⟨b, hb, hP⟩ :=
        (hnear.isStackAt hv).part_of_isFreeAt (hσ.before.stack v hv) hsole.isFreeAt
      rw [show viewPart _ b = squarePart colour z by
        rw [← squarePart_octantFace, ← show z = _ from hb]] at hP
      have hlink : SamePiece X c z (ex (squarePart colour z)) :=
        ⟨hzX, (hex.mem _).1, (hnear.linked hσ.before hcurve hS (x := ⟨z, hzX⟩)
          (y := ⟨_, (hex.mem _).1⟩) ⟨v, hv, (hat hz).1⟩ ⟨v₀, hσ.mem, (hexv _).1⟩
          (hex.part _).1.symm).1⟩
      rw [hcount _ _ (hσ.before.stack v hv) hP]
      refine if_congr ⟨fun ⟨_, z', hz', hp⟩ => ?_, fun hp => ⟨Finset.mem_sdiff.2 ⟨hV, hS v hv⟩,
        z, hz, hp.trans hlink.symm⟩⟩ rfl rfl
      rw [hz, Option.some.injEq] at hz'
      subst hz'
      exact hp.trans hlink
    · exact (if_neg fun hh => hV (Finset.mem_sdiff.1 hh.1).1).trans
        (Finset.sum_eq_zero fun P _ => if_neg (hnone hnear hv hV P)).symm
  have h₁ : ∀ v ∈ W, f₁ v =
      ∑ P, if IsFreePart (fun o => colour' (Lattice.octantCube v o)) P then ind P else 0 := by
    intro v hv
    by_cases hV : v ∈ X'.biUnion squareVertices
    · obtain ⟨z, hzX, hz, hvz, hP⟩ := hnew v hv hV
      have hlink : SamePiece X' c' z (ex (squarePart colour' z)) :=
        ⟨hzX, (hex.mem _).2, (hnear'.linked hσ.after hcurve hS (x := ⟨z, hzX⟩)
          (y := ⟨_, (hex.mem _).2⟩) ⟨v, hv, hvz⟩ ⟨v₀, hσ.mem, (hexv _).1⟩
          (hex.part _).2.symm).1⟩
      rw [hcount _ _ (hσ.after.stack v hv) hP]
      have hiff := hσ.samePiece_iff hcurve hnear hS hto (hex.outside (squarePart colour' z))
      refine if_congr ⟨fun ⟨_, z', hz', hp⟩ => hiff.1 ?_, fun hp =>
        ⟨Finset.mem_sdiff.2 ⟨hV, hS v hv⟩, z, hz, (hiff.2 hp).trans hlink.symm⟩⟩ rfl rfl
      rw [hz, Option.some.injEq] at hz'
      subst hz'
      exact hp.trans hlink
    · exact (if_neg fun hh => hV (Finset.mem_sdiff.1 hh.1).1).trans
        (Finset.sum_eq_zero fun P _ => if_neg (hnone hnear' hv hV P)).symm
  have hsum : ∀ (Y : Finset Square) (c₀ : TongueState Square) (o : Vertex → Option Square),
      ∀ U : Finset Vertex, Y.biUnion squareVertices ⊆ U → ownedParity Y c₀ o t =
        ∑ v ∈ U, if v ∈ Y.biUnion squareVertices \ c₀.S ∧ ∃ z, o v = some z ∧ SamePiece Y c₀ t z
          then 1 else 0 := fun Y c₀ o U hU => by
    rw [ownedParity, ← Finset.natCast_card_filter]
    refine congrArg Nat.cast (congrArg Finset.card ?_)
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun hv => ⟨hU (Finset.mem_sdiff.1 hv.1).1, hv⟩, fun hv => hv.2⟩
  set U := (X'.biUnion squareVertices ∪ X.biUnion squareVertices) ∪ W with hU
  rw [hsum X' c' own' U (Finset.subset_union_left.trans Finset.subset_union_left),
    hsum X c own U (Finset.subset_union_right.trans Finset.subset_union_left)]
  change ∑ v ∈ U, f₁ v = ∑ v ∈ U, f₀ v + ∑ P, ind P
  have hdiff : ∑ v ∈ W, (f₁ v + f₀ v) = ∑ P, ind P := by
    rw [Finset.sum_congr rfl fun v hv => by rw [h₁ v hv, h₀ v hv, ← Finset.sum_add_distrib],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    generalize ind P = x
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, ← add_nsmul, nsmul_eq_mul, hσ.odd P, one_mul]
  have hrest : ∑ v ∈ U, (f₁ v + f₀ v) = ∑ v ∈ W, (f₁ v + f₀ v) :=
    (Finset.sum_subset Finset.subset_union_right fun v _ hv => by
      rw [hoff v hv]; exact CharTwo.add_self_eq_zero _).symm
  rw [← hdiff, ← hrest, Finset.sum_add_distrib, add_comm (∑ v ∈ U, f₁ v), ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

open Classical in
/-- **The squares at the exit edge** are one of each part. -/
theorem IsExitFamily.edge_eq {ex : Fin 3 → Square} (hex : IsExitFamily X colour colour' W v₀ w₀ ex)
    (hσ : IsStackShift colour colour' W v₀ w₀) (hnear : IsStackNear X τ lev lv colour W) :
    X.filter (fun s => s.boundary v₀ w₀ ≠ 0) = Finset.univ.image ex ∧ Function.Injective ex := by
  refine ⟨?_, fun P Q e => by rw [← (hex.part P).1, e, (hex.part Q).1]⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hzX, hzb⟩ => ⟨squarePart colour z, ?_⟩,
    fun ⟨P, e⟩ => e ▸ ⟨(hex.mem P).1, hex.boundary P⟩⟩
  by_contra hne
  obtain ⟨i, hi, hpi⟩ := exists_view_of_mem colour (mem_squareVertices_of_boundary hzb).1
  obtain ⟨j, hj, hpj⟩ := exists_view_of_mem colour
    (mem_squareVertices_of_boundary (hex.boundary (squarePart colour z))).1
  have honly := ((hnear.isStackAt hσ.mem).two_at_edge (hσ.before.stack v₀ hσ.mem) (w := w₀)
    (x := ⟨z, hzX⟩) (y := ⟨_, (hex.mem (squarePart colour z)).1⟩)
    (mul_ne_zero (Units.ne_zero _) hzb) (mul_ne_zero (Units.ne_zero _) (hex.boundary _)) hi hj
    (fun e => hne (congrArg Subtype.val e).symm) (by rw [hpi, hpj, (hex.part _).1])).2
  have hthird : ∀ P : Fin 3, ∃ Q : Fin 3, Q ≠ P := by decide
  obtain ⟨Q, hQ⟩ := hthird (squarePart colour z)
  rcases honly ⟨ex Q, (hex.mem Q).1⟩ (mul_ne_zero (Units.ne_zero _) (hex.boundary Q)) with e | e
  · have e' : ex Q = z := congrArg Subtype.val e
    exact hQ (by rw [← (hex.part Q).1, e'])
  · have e' : ex Q = ex (squarePart colour z) := congrArg Subtype.val e
    exact hQ (by rw [← (hex.part Q).1, e', (hex.part _).1])

open Classical in
/-- **A stack shift is a move in its window**: there are owners after it, the pieces seen from
outside are kept and the owned parities change by the pieces of the squares at the exit edge. -/
theorem IsStackShift.exists_windowMove (hσ : IsStackShift colour colour' W v₀ w₀)
    (hcurve : IsCurve c.S c.next) (hnear : IsStackNear X c.τ c.lev lv colour W)
    (hS : ∀ v ∈ W, v ∉ c.S) {own : Vertex → Option Square} (hown : IsOwning X c own) :
    ∃ own', IsOwning (recolouredSquares X colour' W) (recolouredState c lv colour' W) own' ∧
      IsWindowMove W (X.filter fun s => s.boundary v₀ w₀ ≠ 0).toList X c own
        (recolouredSquares X colour' W) (recolouredState c lv colour' W) own' := by
  obtain ⟨own', hown', hkeep, hnew⟩ := hσ.exists_owning hnear hS hown
  obtain ⟨ex, hex⟩ := hσ.exists_exitFamily hnear
  refine ⟨own', hown', fun v hv => ⟨?_, ?_, Iff.rfl, fun _ => rfl⟩,
    fun t _ r _ hto hro => hσ.samePiece_iff hcurve hnear hS hto hro, fun s hs => ?_,
    fun t _ hto => ?_⟩
  · exact fun s hvs => mem_recolouredSquares_of_not_subset fun hsub => hv (hsub hvs)
  · exact fun s _ hvs => recolouredState_eq fun hsub => hv (hsub hvs)
  · by_cases hsub : squareVertices s ⊆ W
    · have hb : s.base ∈ squareVertices s := mem_squareVertices.2 (.inl rfl)
      exact ⟨_, (hex.mem _).1, hex.outside (squarePart colour' s), hs, (hex.mem _).2,
        ((hnear.recolour hσ.corners).linked hσ.after hcurve hS (x := ⟨s, hs⟩)
          (y := ⟨_, (hex.mem _).2⟩) ⟨s.base, hsub hb, hb⟩
          ⟨v₀, hσ.mem, (mem_squareVertices_of_boundary (hex.boundary _)).1⟩ (hex.part _).2.symm).1⟩
    · exact ⟨s, (mem_recolouredSquares_of_not_subset hsub).1 hs, Finset.not_subset.1 hsub, hs, hs,
        .refl⟩
  · rw [hσ.ownedParity_eq hcurve hnear hS hown hkeep hnew hex hto]
    congr 1
    obtain ⟨hlist, hinj⟩ := hex.edge_eq hσ hnear
    rw [hlist]
    simp only [pieceParity]
    rw [← Multiset.coe_countP, Finset.coe_toList, Multiset.countP_eq_card_filter,
      ← Finset.filter_val, Finset.card_val, ← Finset.sum_boole, Finset.sum_image hinj.injOn]

end FloerLinks.Detection
