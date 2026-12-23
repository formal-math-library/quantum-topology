/-
Lemmas only: a copy of the development in Detection/Balance/RefinedBendSpot
over the quick check of stars.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.BendMove
import Canon.Lemmas.FloerLinks.Detection.Balance.RefinedCut
import Canon.Lemmas.FurtherTheory.GrigsbyNi.RefinedPieces
import Canon.Lemmas.FloerLinks.Detection.Balance.RefinedWindows
import Canon.Lemmas.FloerLinks.Detection.Forest.DeadSides
import Canon.Lemmas.FloerLinks.Detection.Forest.DoorChart
import Canon.Lemmas.FloerLinks.Detection.Forest.MiddleShares
import Canon.Lemmas.FloerLinks.Detection.Tongue.FinsetChain

/-!
# Bends at refined edges of the curve

When a chain is refined `13` times, every edge of the curve has in the middle a vertex of even
level at which the curve can be bent across two of the subdividing squares of level `0`.  All that
such a bend asks of the chain besides exactness holds at every later state that is as the refined
one at the six vertices of the bend.

## Main definitions

* `FurtherTheory.GrigsbyNi.IsBendReady`

## Main results

* `FurtherTheory.GrigsbyNi.IsBendReady.move`
* `FurtherTheory.GrigsbyNi.IsSampledChain.exists_bend_refined`
-/

open Grid.Cubical Relation Finset
open scoped Manifold

namespace FurtherTheory.GrigsbyNi

open FloerLinks FloerLinks.Detection

/-- What a bend of the curve from `u` across `t` and `t'` onto `p`, `q` and `d` asks besides
exactness: the squares, the curve, a smooth sheet at the six vertices, and links to `a` and `b`. -/
structure IsBendReady {X : Finset Square} (c : TongueState Square) (W : Finset Vertex)
    (a b : Square) (t t' : X) (u p q d : Vertex) : Prop where
  /-- The squares have level `0`. -/
  lev_eq : c.lev t.1 = 0 ∧ c.lev t'.1 = 0
  /-- The bend begins on the curve and goes off it. -/
  curve : u ∈ c.S ∧ p ∉ c.S ∧ q ∉ c.S ∧ d ∉ c.S
  /-- The new vertices are different. -/
  ne : p ≠ q ∧ d ≠ p ∧ d ≠ q
  /-- The middle vertex is even. -/
  even : (c.next u).level % 2 = 0
  /-- The first square runs along the curve. -/
  circle : ∀ x y, edgeSign Subtype.val (fun s => c.τ s.1) t x y =
    edgeChain u (c.next u) x y + edgeChain (c.next u) q x y + edgeChain q p x y +
      edgeChain p u x y
  /-- So does the second. -/
  circle' : ∀ x y, edgeSign Subtype.val (fun s => c.τ s.1) t' x y =
    edgeChain q (c.next u) x y + edgeChain (c.next u) (c.next (c.next u)) x y +
      edgeChain (c.next (c.next u)) d x y + edgeChain d q x y
  /-- The two first levels are one smooth sheet at the six vertices. -/
  cut : ∀ x, x = u ∨ x = c.next u ∨ x = c.next (c.next u) ∨ x = p ∨ x = q ∨ x = d →
    ∃ col, IsSmoothColouring col ∧ IsCutAt X (sheetSign c.τ c.lev) x col
  /-- The two squares are those of level `0` at the middle vertex. -/
  only : ∀ r : X, c.lev r.1 = 0 → c.next u ∈ squareVertices r.1 → r = t ∨ r = t'
  /-- The six vertices are in the window. -/
  window : ∀ x, x = u ∨ x = c.next u ∨ x = c.next (c.next u) ∨ x = p ∨ x = q ∨ x = d → x ∈ W
  /-- The two other squares are not the retagged ones. -/
  notMem : a ∉ ({t.1, t'.1} : Finset Square) ∧ b ∉ ({t.1, t'.1} : Finset Square)
  /-- The other squares at the new vertices are linked to the first. -/
  linkA : ∀ r ∈ X, r ∉ ({t.1, t'.1} : Finset Square) →
    p ∈ squareVertices r ∨ q ∈ squareVertices r ∨ d ∈ squareVertices r →
      ReflTransGen (StepsAway X c {t.1, t'.1}) r a
  /-- The other squares at the middle vertex are linked to the second. -/
  linkB : ∀ r ∈ X, r ∉ ({t.1, t'.1} : Finset Square) → c.next u ∈ squareVertices r →
    ReflTransGen (StepsAway X c {t.1, t'.1}) r b
  /-- The other squares are outside the window. -/
  outside : ∀ r ∈ X, r ∉ ({t.1, t'.1} : Finset Square) → IsOutside W r

open Classical in
/-- **A bend that is ready and exact is a move in its window.** -/
theorem IsBendReady.move {X : Finset Square} {c : TongueState Square} {W : Finset Vertex}
    {a b : Square} {t t' : X} {u p q d : Vertex} (hr : IsBendReady c W a b t t' u p q d)
    {lo hi : Vertex}
    (h : IsSampledChain lo hi c.S c.next (Subtype.val : X → Square) (fun s => c.τ s.1)
      fun s => c.lev s.1)
    (hexact : ∀ T : Finset Square, T = {t.1} ∨ T = {t.1, t'.1} → ∀ ε : ℤˣ, ∀ neg : Square → Bool,
      (∀ r : X, neg r.1 = r.1.negSide (ε * retagSign T c.τ r.1)) → ∀ A : Square → ℚ,
        (∀ b : Vertex, b.level % 2 = 1 → ∃ f : Vertex → ℚ,
          IsCubeCoboundary lo hi (Set.range (Subtype.val : X → Square)) neg A f fun s =>
            s.IsRowEnd b) →
        ∃ G, IsCubeCoboundary lo hi (Set.range (Subtype.val : X → Square)) neg A G fun _ => True)
    {own : Vertex → Option Square} (hown : IsOwning X c own) :
    ∃ (c' : TongueState Square) (own' : Vertex → Option Square), c'.S.Nonempty ∧
      IsSampledChain lo hi c'.S c'.next (Subtype.val : X → Square) (fun s => c'.τ s.1)
        (fun s => c'.lev s.1) ∧
      firstLevelCount c'.S (Subtype.val : X → Square) (fun s => c'.lev s.1) =
        firstLevelCount c.S (Subtype.val : X → Square) (fun s => c.lev s.1) ∧
      (∀ {l : ℕ} {L : Knot.Link 𝓘(ℝ, PolyLink.R3) PolyLink.R3 l},
        HasCurveClass c.S c.next L → HasCurveClass c'.S c'.next L) ∧
      IsOwning X c' own' ∧ IsWindowMove W [a, b] X c own X c' own' := by
  obtain ⟨c', own', ⟨hS, -, -⟩, h', hcount, hclass, hown', hmove⟩ :=
    h.bendMove hr.lev_eq.1 hr.lev_eq.2 hr.curve.1 hr.curve.2.1 hr.curve.2.2.1 hr.curve.2.2.2
      hr.ne.1 hr.ne.2.1 hr.ne.2.2 hr.circle hr.circle' hr.cut hr.only hexact hr.window hown
      hr.notMem.1 hr.notMem.2 hr.linkA hr.linkB
      fun s hs hsT => ⟨s, hs, hr.outside s hs hsT, hs, hs, .refl⟩
  exact ⟨c', own', ⟨d, by simp [hS]⟩, h', hcount, hclass, hown', hmove⟩

variable {ι : Type*} {k : ℕ} {sq : ι → Square}

section

variable {a : TongueState ι} {hS : IsCurve a.S a.next}
  {P : FlatPatch (refinedSquare k sq) (refinedState k a hS) k} {t : ι} {U V : CellSide → Vertex}

/-- The corners of a cell are on it. -/
theorem FlatPatch.mem_squareVertices_cell {c p : ℕ × ℕ} (hc : c.1 < k ∧ c.2 < k)
    (hp : IsCellCorner c p) :
    P.point p ∈ squareVertices (refinedSquare k sq (P.cell c)) := by
  obtain ⟨i, rfl⟩ : ∃ i, cellRound c .bottom i = p := by
    obtain ⟨x, y⟩ := p
    obtain ⟨rfl | rfl, rfl | rfl⟩ := hp
    exacts [⟨0, rfl⟩, ⟨3, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  refine mem_squareVertices_of_boundary_ne_zero (v := P.point (cellRound c .bottom (i + 1))) ?_
  rw [← edgeSign_ne_zero_iff (refinedState k a hS).τ, P.edgeSign_round hc .bottom i]
  split <;> decide

/-- A point inside a chart is one inside the subdivided square. -/
theorem IsChartOf.exists_subdivisionPoint (h : IsChartOf t P U V) (hsq : Function.Injective sq)
    (hk : 0 < k) {p : ℕ × ℕ} (hp : IsInnerPoint k p) :
    ∃ p', IsInnerPoint k p' ∧ P.point p = subdivisionPoint k (sq t) p' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hp
  have hstd := isChartOf_refinedPatch hS hsq hk t
  obtain ⟨p', hp₁, hp₂, e⟩ := hstd.exists_point_of_mem (h.fst_cell p)
    ((FlatPatch.mem_squareVertices_cell (P := P)) ⟨h₂, h₄⟩ (by simp [IsCellCorner] : IsCellCorner p p))
  refine ⟨p', ?_, e⟩
  by_contra hin
  obtain ⟨f, m, hm, rfl⟩ : ∃ f m, m ≤ k ∧ p' = borderPoint k f m := by
    obtain ⟨x, y⟩ := p'
    simp only [IsInnerPoint] at hin
    rcases (show x = 0 ∨ x = k ∨ y = 0 ∨ y = k by omega) with rfl | rfl | rfl | rfl
    exacts [⟨.left, y, hp₂, rfl⟩, ⟨.right, y, hp₂, rfl⟩, ⟨.bottom, x, hp₁, rfl⟩,
      ⟨.top, x, hp₁, rfl⟩]
  rw [hstd.point f m hm] at e
  have hborder : ∀ f' n, n ≤ k → P.point p ≠ P.point (borderPoint k f' n) := fun f' n hn e' => by
    have hb : (borderPoint k f' n).1 ≤ k ∧ (borderPoint k f' n).2 ≤ k := by
      cases f' <;> simp [borderPoint, hn]
    have := P.point_inj _ _ h₂.le h₄.le hb.1 hb.2 e'
    cases f' <;> simp [borderPoint] at this <;> simp [this] at h₁ h₂ h₃ h₄
  obtain ⟨f', ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩⟩ := h.exists_side _ _ (hstd.side f)
  · exact hborder f' m hm (by rw [h.point f' m hm, e, e₁, e₂])
  · exact hborder f' (k - m) (Nat.sub_le k m) (by
      rw [h.point f' _ (Nat.sub_le k m), e, e₁, e₂, edgePoint_swap hm])

end

/-- A point two steps from the middle of an edge is in its window. -/
theorem mem_edgeWindow_of_adjacent {a b : Vertex} {P : Plane} {c : Vertex}
    (hends : (a = c ∧ b = P.normal.translate c) ∨ (b = c ∧ a = P.normal.translate c)) {m : ℕ}
    (hm : m = 6 ∨ m = 7) {v y : Vertex} (hv : v = edgePoint 13 a b m)
    (hy : y = v ∨ Adjacent v y ∨ ∃ z, Adjacent v z ∧ Adjacent z y) :
    y ∈ edgeWindow (c, P) := by
  rw [mem_edgeWindow]
  obtain ⟨cx, cy, cz⟩ := c
  obtain ⟨vx, vy, vz⟩ := v
  obtain ⟨yx, yy, yz⟩ := y
  have hdist : -2 ≤ yx - vx ∧ yx - vx ≤ 2 ∧ -2 ≤ yy - vy ∧ yy - vy ≤ 2 ∧ -2 ≤ yz - vz ∧
      yz - vz ≤ 2 := by
    rcases hy with e | e | ⟨⟨zx, zy, zz⟩, e, e'⟩
    · simp only [Vertex.ext_iff] at e
      omega
    · simp only [Adjacent] at e
      omega
    · simp only [Adjacent] at e e'
      omega
  intro q
  rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm with rfl | rfl <;>
    simp only [edgePoint, Vertex.ext_iff] at hv <;> cases P <;> cases q <;>
    simp [windowLow, windowHigh, Lattice.coordinate, Plane.normal, Vertex.translate] at hv ⊢ <;>
    omega

variable [Fintype ι] {lo hi : Vertex} {a : TongueState ι}

/-- The six vertices of a bend in a chart, its middle at the bottom point `n + 2`. -/
def bendVertices (point : ℕ × ℕ → Vertex) (n : ℕ) : Finset Vertex :=
  {point (n + 1, 0), point (n + 2, 0), point (n + 3, 0), point (n + 1, 1), point (n + 2, 1),
    point (n + 3, 1)}

open Classical in
/-- Two squares at an edge off the curve from a vertex where the sheet is a smooth cut are a
step. -/
theorem stepsAway_of_cut {X : Finset Square} {c : TongueState Square} {T : Finset Square}
    {x y : Vertex} {r r' : Square}
    (hcut : ∃ col, IsSmoothColouring col ∧ IsCutAt X (sheetSign c.τ c.lev) x col)
    (hzero : curveChain c.S c.next x y = 0) (hr : r ∈ X ∧ r ∉ T) (hr' : r' ∈ X ∧ r' ∉ T)
    (hne : r ≠ r') (hb : r.boundary x y ≠ 0) (hb' : r'.boundary x y ≠ 0) :
    StepsAway X c T r r' := by
  refine ⟨hr.2, hr'.2, hr.1, hr'.1, x, y, hzero, (edgeSign_ne_zero_iff _ _ _ _).2 hb,
    (edgeSign_ne_zero_iff _ _ _ _).2 hb', fun e he => or_iff_not_imp_left.2 fun her => ?_⟩
  obtain ⟨col, hcol, hcx⟩ := hcut
  exact hcx.eq_of_edgeSign_ne_zero hcol (t := ⟨r, hr.1⟩)
    ((edgeSign_ne_zero_iff _ _ _ _).2 hb)
    ((edgeSign_ne_zero_iff _ _ _ _).2 ((edgeSign_ne_zero_iff _ _ _ _).1 he))
    ((edgeSign_ne_zero_iff _ _ _ _).2 hb') her fun e => hne (congrArg Subtype.val e).symm

open Classical in
/-- **A bend is ready at a state that agrees with the refined one at its six vertices.** -/
theorem IsSampledChain.isBendReady_of_agree
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    {P₀ P₁ : FlatPatch (refinedSquare 13 sq) (refinedState 13 a h.curve) 13}
    (ho₀ : P₀.orient = true) (ho₁ : P₁.orient = true) {n : ℕ} (hn : n + 4 < 13)
    (hl₀ : ∀ c, a.lev (P₀.cell c).1 = 0) (hl₁ : ∀ c, a.lev (P₁.cell c).1 = 1)
    (heven : (P₀.point (n + 2, 0)).level % 2 = 0)
    (hbottom : ∀ i, i ≤ n + 3 → P₀.point (i, 0) ∈ (refinedState 13 a h.curve).S)
    (hnext : ∀ i, i < n + 3 →
      (refinedState 13 a h.curve).next (P₀.point (i, 0)) = P₀.point (i + 1, 0))
    (hmid : P₁.point (n + 2, 0) = P₀.point (n + 2, 0))
    (hy : P₁.point (n + 2, 1) ∉ bendVertices P₀.point n)
    (hatv : ∀ y, P₀.point (n + 2, 0) ∈ squareVertices (refinedSquare 13 sq y) →
      y = P₀.cell (n + 1, 0) ∨ y = P₀.cell (n + 2, 0) ∨ y = P₁.cell (n + 1, 0) ∨
        y = P₁.cell (n + 2, 0))
    (hcut : ∀ x ∈ bendVertices P₀.point n, ∃ col, IsSmoothColouring col ∧
      IsCutAt (univ.image (refinedSquare 13 sq))
        (sheetSign (squareState (refinedSquare 13 sq) (refinedState 13 a h.curve)).τ
          (squareState (refinedSquare 13 sq) (refinedState 13 a h.curve)).lev) x col)
    {X : Finset Square} {c : TongueState Square} (hcurve : IsCurve c.S c.next)
    (hagree : ∀ v ∈ bendVertices P₀.point n, AgreeAt (univ.image (refinedSquare 13 sq))
      (squareState (refinedSquare 13 sq) (refinedState 13 a h.curve)) X c v) :
    ∃ (t t' : X) (u p q d : Vertex),
      IsBendReady c (bendVertices P₀.point n) (refinedSquare 13 sq (P₀.cell (n + 1, 1)))
        (refinedSquare 13 sq (P₁.cell (n + 1, 0))) t t' u p q d := by
  have hinj : Function.Injective (refinedSquare 13 sq) := (h.refined_of_odd (k := 13) rfl).injective
  set W := bendVertices P₀.point n with hWdef
  set u' := P₀.point (n + 1, 0)
  set v := P₀.point (n + 2, 0)
  set w' := P₀.point (n + 3, 0)
  set pp := P₀.point (n + 1, 1)
  set qq := P₀.point (n + 2, 1)
  set dd := P₀.point (n + 3, 1)
  have hWmem : ∀ x, x ∈ W ↔ x = u' ∨ x = v ∨ x = w' ∨ x = pp ∨ x = qq ∨ x = dd := by
    simp [hWdef, bendVertices, u', v, w', pp, qq, dd]
  obtain ⟨wu, wv, ww, wp, wq, wd⟩ :
      u' ∈ W ∧ v ∈ W ∧ w' ∈ W ∧ pp ∈ W ∧ qq ∈ W ∧ dd ∈ W := by simp [hWmem]
  have htag : ∀ y, (squareState (refinedSquare 13 sq) (refinedState 13 a h.curve)).τ
      (refinedSquare 13 sq y) = a.τ y.1 ∧
      (squareState (refinedSquare 13 sq) (refinedState 13 a h.curve)).lev
          (refinedSquare 13 sq y) = a.lev y.1 :=
    fun y => by simp [squareState, refinedState, hinj.extend_apply]
  have hX₀ : ∀ {x s}, x ∈ W → x ∈ squareVertices s → s ∈ X →
      ∃ y, refinedSquare 13 sq y = s ∧ c.τ s = a.τ y.1 ∧ c.lev s = a.lev y.1 :=
          fun {x s} hx hxs hs => by
    have hs₀ := ((hagree x hx).mem s hxs).1 hs
    obtain ⟨y, -, rfl⟩ := mem_image.1 hs₀
    obtain ⟨eτ, el⟩ := (hagree x hx).tags _ hs₀ hxs
    exact ⟨y, rfl, eτ.trans (htag y).1, el.trans (htag y).2⟩
  have hcellX : ∀ {x} (y : ι × Fin 13 × Fin 13),
      x ∈ W → x ∈ squareVertices (refinedSquare 13 sq y) →
      refinedSquare 13 sq y ∈ X ∧ c.τ (refinedSquare 13 sq y) = a.τ y.1 ∧
          c.lev (refinedSquare 13 sq y) = a.lev y.1 := fun {x} y hx hxy => by
    have h₀ : refinedSquare 13 sq y ∈ univ.image (refinedSquare 13 sq) := mem_image_of_mem _
        (mem_univ y)
    obtain ⟨eτ, el⟩ := (hagree x hx).tags _ h₀ hxy
    exact ⟨((hagree x hx).mem _ hxy).2 h₀, eτ.trans (htag y).1, el.trans (htag y).2⟩
  have hn₁ : c.next u' = v := ((hagree u' wu).next (hbottom _ (by omega))).trans
    (hnext (n + 1) (by omega))
  have hn₂ : c.next v = w' := ((hagree v wv).next (hbottom _ (by omega))).trans
    (hnext (n + 2) (by omega))
  have huS : u' ∈ c.S := (hagree u' wu).curve.2 (hbottom _ (by omega))
  have hoffS : ∀ i, 0 < i → i < 13 → P₀.point (i, 1) ∈ W → P₀.point (i, 1) ∉ c.S :=
    fun i h₁ h₂ hx hS =>
      P₀.notMem (i, 1) ⟨h₁, h₂, by norm_num, by norm_num⟩ ((hagree _ hx).curve.1 hS)
  have hzero : ∀ {i} (y : Vertex), 0 < i → i < 13 → P₀.point (i, 1) ∈ W →
      curveChain c.S c.next (P₀.point (i, 1)) y = 0 := fun y h₁ h₂ hx =>
    curveChain_eq_zero_of_notMem hcurve (.inl (hoffS _ h₁ h₂ hx))
  have hcutX : ∀ x ∈ W,
      ∃ col, IsSmoothColouring col ∧ IsCutAt X (sheetSign c.τ c.lev) x col := fun x hx => by
    obtain ⟨col, hcol, hc⟩ := hcut x hx
    refine ⟨col, hcol, fun o π => ?_⟩
    have hf := squareVertices_octantFace x o π
    refine ⟨((hagree x hx).mem _ hf).trans (hc o π).1, fun hs => ?_⟩
    have hs₀ := ((hagree x hx).mem _ hf).1 hs
    obtain ⟨eτ, el⟩ := (hagree x hx).tags _ hs₀ hf
    have := (hc o π).2 hs₀
    simpa only [sheetSign, eτ, el] using this
  obtain ⟨tX, etτ, etl⟩ := hcellX (P₀.cell (n + 1, 0)) wu
    ((FlatPatch.mem_squareVertices_cell (P := P₀)) ⟨by dsimp only; omega, by norm_num⟩ (by simp [IsCellCorner]))
  obtain ⟨tX', etτ', etl'⟩ := hcellX (P₀.cell (n + 2, 0)) ww
    ((FlatPatch.mem_squareVertices_cell (P := P₀)) ⟨by dsimp only; omega, by norm_num⟩ (by simp [IsCellCorner]))
  set T : Finset Square := {refinedSquare 13 sq (P₀.cell (n + 1, 0)),
    refinedSquare 13 sq (P₀.cell (n + 2, 0))} with hTdef
  have hnotT₀ : ∀ c : ℕ × ℕ, c.1 < 13 → c.2 < 13 → c ≠ (n + 1, 0) → c ≠ (n + 2, 0) →
      (refinedSquare 13 sq) (P₀.cell c) ∉ T := fun c h₁ h₂ hne hne' hc => by
    rcases mem_insert.1 hc with e | e
    · exact hne (P₀.cell_inj _ _ h₁ h₂ (by dsimp only; omega) (by norm_num) (hinj e))
    · exact hne' (P₀.cell_inj _ _ h₁ h₂ (by dsimp only; omega) (by norm_num)
        (hinj (mem_singleton.1 e)))
  have hnotT₁ : ∀ c : ℕ × ℕ, (refinedSquare 13 sq) (P₁.cell c) ∉ T := fun c hc => by
    have hl := hl₁ c
    rcases mem_insert.1 hc with e | e
    · rw [hinj e, hl₀] at hl; omega
    · rw [hinj (mem_singleton.1 e), hl₀] at hl; omega
  have hside : ∀ (P : FlatPatch (refinedSquare 13 sq) (refinedState 13 a h.curve) 13),
      P.orient = true → ∀ (c : ℕ × ℕ) (i : Fin 4),
      c.1 < 13 → c.2 < 13 →
      (refinedSquare 13 sq (P.cell c)).boundary (P.point (cellRound c .bottom i))
          (P.point (cellRound c .bottom (i + 1))) ≠ 0 ∧
        (refinedSquare 13 sq (P.cell c)).boundary (P.point (cellRound c .bottom (i + 1)))
          (P.point (cellRound c .bottom i)) ≠ 0 := fun P ho c i h₁ h₂ => by
    have e := P.edgeSign_round (c := c) ⟨h₁, h₂⟩ .bottom i
    rw [ho, if_pos rfl] at e
    have hb := (edgeSign_ne_zero_iff (refinedState 13 a h.curve).τ (P.cell c) _ _).1
        (by rw [e]; decide)
    exact ⟨hb, by rw [boundary_swap]; exact neg_ne_zero.2 hb⟩
  -- the steps between the other squares at the new vertices
  have hlink : ∀ (c₁ c₂ : ℕ × ℕ) (i₁ i₂ : Fin 4) (i : ℕ), 0 < i → i < 13 → P₀.point (i, 1) ∈ W →
      cellRound c₁ .bottom i₁ = (i, 1) → cellRound c₂ .bottom (i₂ + 1) = (i, 1) →
      cellRound c₁ .bottom (i₁ + 1) = cellRound c₂ .bottom i₂ →
      c₁.1 < 13 → c₁.2 < 13 → c₂.1 < 13 → c₂.2 < 13 → c₁ ≠ c₂ →
      c₁ ≠ (n + 1, 0) → c₁ ≠ (n + 2, 0) → c₂ ≠ (n + 1, 0) → c₂ ≠ (n + 2, 0) →
      StepsAway X c T (refinedSquare 13 sq (P₀.cell c₁)) (refinedSquare 13 sq (P₀.cell c₂)) := by
    intro c₁ c₂ i₁ i₂ i hi hi' hiW e₁ e₂ e₃ h₁ h₂ h₃ h₄ hne g₁ g₂ g₃ g₄
    have b₁ := (hside P₀ ho₀ c₁ i₁ h₁ h₂).1
    have b₂ := (hside P₀ ho₀ c₂ i₂ h₃ h₄).2
    rw [e₁] at b₁
    rw [e₂, ← e₃] at b₂
    exact stepsAway_of_cut (hcutX _ hiW) (hzero _ hi hi' hiW)
      ⟨(hcellX _ hiW (mem_squareVertices_of_boundary_ne_zero b₁)).1, hnotT₀ _ h₁ h₂ g₁ g₂⟩
      ⟨(hcellX _ hiW (mem_squareVertices_of_boundary_ne_zero b₂)).1, hnotT₀ _ h₃ h₄ g₃ g₄⟩
      (fun e => hne (P₀.cell_inj _ _ h₁ h₂ h₃ h₄ (hinj e))) b₁ b₂
  have l₁ : StepsAway X c T (refinedSquare 13 sq (P₀.cell (n,
      0))) (refinedSquare 13 sq (P₀.cell (n, 1))) := by
    refine hlink _ _ 2 0 (n + 1) (by omega) (by omega) wp rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp <;> omega
  have l₂ : StepsAway X c T (refinedSquare 13 sq (P₀.cell (n,
      1))) (refinedSquare 13 sq (P₀.cell (n + 1, 1))) := by
    refine hlink _ _ 1 3 (n + 1) (by omega) (by omega) wp rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp <;> omega
  have l₃ : StepsAway X c T (refinedSquare 13 sq (P₀.cell (n + 1,
      1))) (refinedSquare 13 sq (P₀.cell (n + 2, 1))) := by
    refine hlink _ _ 1 3 (n + 2) (by omega) (by omega) wq rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp <;> omega
  have l₄ : StepsAway X c T (refinedSquare 13 sq (P₀.cell (n + 2,
      1))) (refinedSquare 13 sq (P₀.cell (n + 3, 1))) := by
    refine hlink _ _ 1 3 (n + 3) (by omega) (by omega) wd rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp <;> omega
  have l₅ : StepsAway X c T (refinedSquare 13 sq (P₀.cell (n + 3,
      1))) (refinedSquare 13 sq (P₀.cell (n + 3, 0))) := by
    refine hlink _ _ 0 2 (n + 3) (by omega) (by omega) wd rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp <;> omega
  have lB : StepsAway X c T (refinedSquare 13 sq (P₁.cell (n + 2,
      0))) (refinedSquare 13 sq (P₁.cell (n + 1, 0))) := by
    have b₁ := (hside P₁ ho₁ (n + 2, 0) 3 (by dsimp only; omega) (by norm_num)).2
    have b₂ := (hside P₁ ho₁ (n + 1, 0) 1 (by dsimp only; omega) (by norm_num)).1
    change (refinedSquare 13 sq (P₁.cell (n + 2, 0))).boundary (P₁.point (n + 2, 0))
      (P₁.point (n + 2, 1)) ≠ 0 at b₁
    change (refinedSquare 13 sq (P₁.cell (n + 1, 0))).boundary (P₁.point (n + 2, 0))
      (P₁.point (n + 2, 1)) ≠ 0 at b₂
    rw [hmid] at b₁ b₂
    have h₁ : c.next v ≠ P₁.point (n + 2, 1) := fun e => hy (e ▸ hn₂ ▸ ww)
    have h₂ : ¬(P₁.point (n + 2, 1) ∈ c.S ∧ c.next (P₁.point (n + 2, 1)) = v) :=
      fun ⟨_, e⟩ => hy (c.next.injective (e.trans hn₁.symm) ▸ wu)
    exact stepsAway_of_cut (hcutX _ wv)
      (show curveChain c.S c.next v (P₁.point (n + 2, 1)) = 0 by simp [curveChain, h₁, h₂])
      ⟨(hcellX _ wv (mem_squareVertices_of_boundary_ne_zero b₁)).1, hnotT₁ _⟩
      ⟨(hcellX _ wv (mem_squareVertices_of_boundary_ne_zero b₂)).1, hnotT₁ _⟩
      (fun e => by
        simpa using P₁.cell_inj _ _ (by dsimp only; omega) (by norm_num) (by dsimp only; omega)
          (by norm_num) (hinj e)) b₁ b₂
  -- the squares at the vertices of the bend
  have hnear : ∀ r ∈ X, r ∉ T → ∀ x, x = pp ∨ x = qq ∨ x = dd → x ∈ squareVertices r →
      ∃ i j, r = (refinedSquare 13 sq) (P₀.cell (i, j)) ∧ i < 13 ∧ j < 13 ∧
        ((i = n ∧ j = 0) ∨ (i = n ∧ j = 1) ∨ (i = n + 1 ∧ j = 1) ∨ (i = n + 2 ∧ j = 1) ∨
          (i = n + 3 ∧ j = 1) ∨ (i = n + 3 ∧ j = 0)) := by
    intro r hr hrT x hx hxr
    obtain ⟨k, hk, rfl⟩ : ∃ k, (k = n + 1 ∨ k = n + 2 ∨ k = n + 3) ∧ x = P₀.point (k, 1) := by
      rcases hx with e | e | e
      exacts [⟨_, .inl rfl, e⟩, ⟨_, .inr (.inl rfl), e⟩, ⟨_, .inr (.inr rfl), e⟩]
    have hkW : P₀.point (k, 1) ∈ W := by
      rcases hk with rfl | rfl | rfl
      exacts [wp, wq, wd]
    obtain ⟨y, rfl, -, -⟩ := hX₀ hkW hxr hr
    obtain ⟨⟨i, j⟩, hi, hj, rfl, hcor⟩ :=
      P₀.squares y (k, 1) ⟨by dsimp only; omega, by dsimp only; omega, by norm_num, by norm_num⟩
        hxr
    simp only [IsCellCorner] at hcor
    refine ⟨i, j, rfl, hi, hj, ?_⟩
    have h₁ : ¬(i = n + 1 ∧ j = 0) := fun e => hrT (by simp [hTdef, e.1, e.2])
    have h₂ : ¬(i = n + 2 ∧ j = 0) := fun e => hrT (by simp [hTdef, e.1, e.2])
    omega
  -- a point of the chart off the six
  have hoff : ∀ p : ℕ × ℕ, p.1 ≤ 13 → p.2 ≤ 13 → (2 ≤ p.2 ∨ p.1 ≤ n ∨ n + 4 ≤ p.1) →
      P₀.point p ∉ W := fun p h₁ h₂ hp => by
    have hne : ∀ i r, i ≤ n + 3 → n + 1 ≤ i → r ≤ 1 → P₀.point p ≠ P₀.point (i, r) :=
      fun i r h₃ h₄ h₅ e => by
        have := P₀.point_inj p (i, r) h₁ h₂ (by dsimp only; omega) (by dsimp only; omega) e
        subst this
        dsimp only at hp
        omega
    simp only [hWmem, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply hne <;> omega
  have hsix : ∀ x, x = u' ∨ x = c.next u' ∨ x = c.next (c.next u') ∨ x = pp ∨ x = qq ∨ x = dd →
      x ∈ W := by
    rw [hn₁, hn₂]
    exact fun x hx => (hWmem x).2 hx
  refine ⟨⟨_, tX⟩, ⟨_, tX'⟩, u', pp, qq, dd, ⟨by simp [etl, hl₀], by simp [etl', hl₀]⟩,
    ⟨huS, hoffS _ (by omega) (by omega) wp, hoffS _ (by omega) (by omega) wq,
      hoffS _ (by omega) (by omega) wd⟩,
    ⟨?_, ?_, ?_⟩, by rw [hn₁]; exact heven, fun x y => ?_, fun x y => ?_,
    fun x hx => hcutX x (hsix x hx), fun r hr hvr => ?_, hsix,
    ⟨hnotT₀ _ (by dsimp only; omega) (by norm_num) (by simp) (by simp), hnotT₁ _⟩,
    fun r hr hrT hx => ?_, fun r hr hrT hx => ?_, fun r hr hrT => ?_⟩
  · exact fun e => by
      simpa using P₀.point_inj _ _ (by dsimp only; omega) (by norm_num) (by dsimp only; omega)
        (by norm_num) e
  · exact fun e => by
      simpa using P₀.point_inj _ _ (by dsimp only; omega) (by norm_num) (by dsimp only; omega)
        (by norm_num) e
  · exact fun e => by
      simpa using P₀.point_inj _ _ (by dsimp only; omega) (by norm_num) (by dsimp only; omega)
        (by norm_num) e
  · have e := P₀.circle (n + 1, 0) (by dsimp only; omega) (by norm_num) x y
    rw [hn₁]
    simp only [edgeSign] at e ⊢
    rw [etτ]
    refine e.trans ?_
    simp only [ho₀, if_pos, one_mul, zero_add]
    rfl
  · have e := P₀.circle (n + 2, 0) (by dsimp only; omega) (by norm_num) x y
    rw [hn₁, hn₂]
    simp only [edgeSign] at e ⊢
    rw [etτ']
    refine e.trans ?_
    simp only [ho₀, if_pos, one_mul, zero_add]
    change edgeChain v w' x y + edgeChain w' dd x y + edgeChain dd qq x y + edgeChain qq v x y = _
    ring
  · rw [hn₁] at hvr
    obtain ⟨y, e, -, el⟩ := hX₀ wv hvr r.2
    rw [el] at hr
    rcases hatv y (e ▸ hvr) with rfl | rfl | rfl | rfl
    · exact .inl (Subtype.ext e.symm)
    · exact .inr (Subtype.ext e.symm)
    · rw [hl₁] at hr; omega
    · rw [hl₁] at hr; omega
  · obtain ⟨x, hx', hxr⟩ : ∃ x, (x = pp ∨ x = qq ∨ x = dd) ∧ x ∈ squareVertices r := by
      rcases hx with e | e | e
      exacts [⟨_, .inl rfl, e⟩, ⟨_, .inr (.inl rfl), e⟩, ⟨_, .inr (.inr rfl), e⟩]
    obtain ⟨i, j, rfl, -, -, hcases⟩ := hnear r hr hrT x hx' hxr
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [(ReflTransGen.single l₁).tail l₂, .single l₂, .refl,
      reflTransGen_stepsAway_symm (.single l₃),
      reflTransGen_stepsAway_symm ((ReflTransGen.single l₃).tail l₄),
      reflTransGen_stepsAway_symm (((ReflTransGen.single l₃).tail l₄).tail l₅)]
  · rw [hn₁] at hx
    obtain ⟨y, rfl, -, -⟩ := hX₀ wv hx hr
    rcases hatv y hx with rfl | rfl | rfl | rfl
    exacts [absurd (by simp) hrT, absurd (by simp) hrT, .refl, .single lB]
  · by_contra hin
    simp only [IsOutside, not_exists, not_and, not_not] at hin
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ squareVertices r, x = v ∨ x = pp ∨ x = qq ∨ x = dd := by
      by_contra hno
      push Not at hno
      have h2 : squareVertices r ⊆ ({u', w'} : Finset Vertex) := fun x hx => by
        obtain ⟨k₁, k₂, k₃, k₄⟩ := hno x hx
        rcases (hWmem x).1 (hin x hx) with e | e | e | e | e | e
        exacts [mem_insert.2 (.inl e), absurd e k₁, mem_insert.2 (.inr (mem_singleton.2 e)),
          absurd e k₂, absurd e k₃, absurd e k₄]
      obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := corners_ne r
      have h4 : (squareVertices r).card = 4 := by
        simp [squareVertices, c₁, c₂, c₃, c₄, c₅, c₆]
      have := (card_le_card h2).trans card_le_two
      omega
    rcases hx' with rfl | hx'
    · obtain ⟨y, rfl, -, -⟩ := hX₀ wv hx hr
      rcases hatv y hx with rfl | rfl | rfl | rfl
      exacts [hrT (by simp), hrT (by simp),
        hy (hin _ ((FlatPatch.mem_squareVertices_cell (P := P₁)) ⟨by dsimp only; omega, by norm_num⟩
          (by simp [IsCellCorner]))),
        hy (hin _ ((FlatPatch.mem_squareVertices_cell (P := P₁)) ⟨by dsimp only; omega, by norm_num⟩
          (by simp [IsCellCorner])))]
    · obtain ⟨i, j, rfl, hi, hj, hcases⟩ := hnear r hr hrT x hx' hx
      rcases (show i ≤ n ∨ n + 3 ≤ i ∨ j = 1 by omega) with hi' | hi' | hj'
      · exact hoff (i, j) hi.le hj.le (.inr (.inl hi'))
          (hin _ ((FlatPatch.mem_squareVertices_cell (P := P₀)) ⟨hi, hj⟩ (by simp [IsCellCorner])))
      · exact hoff (i + 1, j) hi (hj.le) (.inr (.inr (by dsimp only; omega)))
          (hin _ ((FlatPatch.mem_squareVertices_cell (P := P₀)) ⟨hi, hj⟩ (by simp [IsCellCorner])))
      · exact hoff (i, j + 1) hi.le hj (.inl (by dsimp only; omega))
          (hin _ ((FlatPatch.mem_squareVertices_cell (P := P₀)) ⟨hi, hj⟩ (by simp [IsCellCorner])))

open Classical in
/-- **A bend at every refined edge of the curve.** -/
theorem IsSampledChain.exists_bend_refined
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) {u : Vertex} (hu : u ∈ a.S) :
    ∃ (e : Vertex × Plane) (W : Finset Vertex) (ya yb : ι × Fin 13 × Fin 13),
      ((u = e.1 ∧ a.next u = e.2.normal.translate e.1) ∨
        (a.next u = e.1 ∧ u = e.2.normal.translate e.1)) ∧
      W ⊆ edgeWindow e ∧
      (∃ z ∈ squareVertices (refinedSquare 13 sq ya), z ∈ edgeWindow e ∧ z ∉ W) ∧
      (∃ z ∈ squareVertices (refinedSquare 13 sq yb), z ∈ edgeWindow e ∧ z ∉ W) ∧
      (∃ p p', IsPiece 13 u (a.next u) p p' ∧ ∀ q : ι × Fin 13 × Fin 13 → ZMod 2,
        (∀ y y', IsPieceStep (refinedCurve 13 a.S a.next) (refinedNext 13 h.curve)
          (refinedSquare 13 sq) (fun x => a.τ x.1) y y' → q y = q y') →
        ([ya, yb].map q).sum = ∑ y ∈ univ.filter fun y =>
          edgeSign (refinedSquare 13 sq) (fun x => a.τ x.1) y p p' ≠ 0, q y) ∧
      ∀ (X : Finset Square) (c : TongueState Square), IsCurve c.S c.next →
        (∀ v ∈ W, AgreeAt (univ.image (refinedSquare 13 sq))
          (squareState (refinedSquare 13 sq) (refinedState 13 a h.curve)) X c v) →
        ∃ (t t' : X) (u' p q d : Vertex),
          IsBendReady c W (refinedSquare 13 sq ya) (refinedSquare 13 sq yb) t t' u' p q d := by
  set w := a.next u with hw
  have hcc : curveChain a.S a.next u w = 1 := by
    simp [curveChain, hu, hw, h.curve.not_back u hu]
  obtain ⟨t₀, t₁, hl₀, hl₁, he₀, he₁, hall⟩ := h.knot u w (by rw [hcc]; decide)
  rw [hcc] at he₀ he₁
  have hsq := h.injective
  have h' := h.refined_of_odd (k := 13) rfl
  set sq' := refinedSquare 13 sq with hsq'
  set b₀ := refinedState 13 a h.curve with hb₀
  set c₀ := squareState sq' b₀ with hc₀
  obtain ⟨P₀, U₀, V₀, hP₀, hu₀, hv₀, ho₀⟩ :=
    exists_doorChart (k := 13) h.curve hsq (by norm_num) he₀
  obtain ⟨P₁, U₁, V₁, hP₁, hu₁, hv₁, ho₁⟩ :=
    exists_doorChart (k := 13) h.curve hsq (by norm_num) he₁
  -- the middle vertex of even level
  obtain ⟨m, hm, heven⟩ : ∃ m, (m = 6 ∨ m = 7) ∧ (edgePoint 13 u w m).level % 2 = 0 := by
    have hadj := h.curve.adjacent u hu
    rw [← hw] at hadj
    by_cases hp : u.level % 2 = 0
    · refine ⟨6, .inl rfl, ?_⟩
      simp only [Adjacent] at hadj
      simp only [edgePoint, Vertex.level] at hp ⊢
      omega
    · refine ⟨7, .inr rfl, ?_⟩
      simp only [Adjacent] at hadj
      simp only [edgePoint, Vertex.level] at hp ⊢
      omega
  have hm5 : 6 ≤ m ∧ m ≤ 7 := by omega
  have hbot₀ : ∀ n, n ≤ 13 → P₀.point (n, 0) = edgePoint 13 u w n := fun n hn => by
    rw [← hu₀, ← hv₀]; exact hP₀.point .bottom n hn
  have hbot₁ : ∀ n, n ≤ 13 → P₁.point (n, 0) = edgePoint 13 u w n := fun n hn => by
    rw [← hu₁, ← hv₁]; exact hP₁.point .bottom n hn
  set u' := edgePoint 13 u w (m - 1) with hu'
  set v := edgePoint 13 u w m with hv
  set w' := edgePoint 13 u w (m + 1) with hw'
  set pp := P₀.point (m - 1, 1) with hpp
  set qq := P₀.point (m, 1) with hqq
  set dd := P₀.point (m + 1, 1) with hdd
  set W : Finset Vertex := {u', v, w', pp, qq, dd} with hW
  have hWmem : ∀ x, x ∈ W ↔ x = u' ∨ x = v ∨ x = w' ∨ x = pp ∨ x = qq ∨ x = dd := by
    simp [hW]
  have hinj : Function.Injective sq' := h'.injective
  have htag : ∀ y, c₀.τ (sq' y) = a.τ y.1 ∧ c₀.lev (sq' y) = a.lev y.1 := fun y =>
    by simp [c₀, squareState, b₀, refinedState, hinj.extend_apply]
  have hlev₀ : ∀ c : ℕ × ℕ, a.lev (P₀.cell c).1 = 0 := fun c => by rw [hP₀.fst_cell, hl₀]
  have hlev₁ : ∀ c : ℕ × ℕ, a.lev (P₁.cell c).1 = 1 := fun c => by rw [hP₁.fst_cell, hl₁]
  have hinner : ∀ n, 0 < n → n < 13 → IsInnerPoint 13 (n, 1) := fun n h₁ h₂ =>
    ⟨h₁, h₂, by norm_num, by norm_num⟩
  -- the steps of the charts
  have hsteps : ∀ (P : FlatPatch sq' b₀ 13), P.orient = true → ∀ p : ℕ × ℕ, p.1 < 13 → p.2 < 13 →
      Adjacent (P.point p) (P.point (p.1 + 1, p.2)) ∧
        Adjacent (P.point p) (P.point (p.1, p.2 + 1)) := fun P ho p h₁ h₂ => by
    have e₁ := P.edgeSign_round (c := p) ⟨h₁, h₂⟩ .bottom 0
    have e₂ := P.edgeSign_round (c := p) ⟨h₁, h₂⟩ .bottom 3
    rw [ho] at e₁ e₂
    refine ⟨adjacent_of_boundary_ne_zero ((edgeSign_ne_zero_iff (sq := sq') b₀.τ
        (P.cell p) _ _).1 ?_),
      (adjacent_of_boundary_ne_zero ((edgeSign_ne_zero_iff (sq := sq') b₀.τ
          (P.cell p) _ _).1 ?_)).symm⟩
    · change edgeSign sq' b₀.τ (P.cell p) (P.point (cellRound p .bottom 0))
        (P.point (cellRound p .bottom (0 + 1))) ≠ 0
      rw [e₁]; decide
    · change edgeSign sq' b₀.τ (P.cell p) (P.point (cellRound p .bottom 3))
        (P.point (cellRound p .bottom (3 + 1))) ≠ 0
      rw [e₂]; decide
  have hu'v : Adjacent v u' := by
    have := ((hsteps P₀ ho₀ (m - 1, 0) (by dsimp only; omega) (by norm_num)).1).symm
    simpa [hbot₀, show m - 1 + 1 = m by omega, show m ≤ 13 by omega, show m - 1 ≤ 13 by omega]
      using this
  have hw'v : Adjacent v w' := by
    have := (hsteps P₀ ho₀ (m, 0) (by dsimp only; omega) (by norm_num)).1
    simpa [hbot₀, show m + 1 ≤ 13 by omega, show m ≤ 13 by omega] using this
  have hqv : Adjacent v qq := by
    have := (hsteps P₀ ho₀ (m, 0) (by dsimp only; omega) (by norm_num)).2
    simpa [hbot₀, show m ≤ 13 by omega] using this
  have hpu : Adjacent u' pp := by
    have := (hsteps P₀ ho₀ (m - 1, 0) (by dsimp only; omega) (by norm_num)).2
    simpa [hbot₀, show m - 1 ≤ 13 by omega] using this
  have hdw : Adjacent w' dd := by
    have := (hsteps P₀ ho₀ (m + 1, 0) (by dsimp only; omega) (by norm_num)).2
    simpa [hbot₀, show m + 1 ≤ 13 by omega] using this
  have hzq : Adjacent qq (P₀.point (m, 2)) :=
    (hsteps P₀ ho₀ (m, 1) (by dsimp only; omega) (by norm_num)).2
  have hyv : Adjacent v (P₁.point (m, 1)) := by
    have := (hsteps P₁ ho₁ (m, 0) (by dsimp only; omega) (by norm_num)).2
    simpa [hbot₁, show m ≤ 13 by omega] using this
  obtain ⟨P, hP⟩ := exists_axis_of_adjacent (h.curve.adjacent u hu)
  obtain ⟨ec, hends⟩ : ∃ ec, (u = ec ∧ w = P.normal.translate ec) ∨
      (w = ec ∧ u = P.normal.translate ec) := by
    rcases hP with e | e
    exacts [⟨u, .inl ⟨rfl, e⟩⟩, ⟨w, .inr ⟨rfl, e⟩⟩]
  have hmem : ∀ y, (y = v ∨ Adjacent v y ∨ ∃ z, Adjacent v z ∧ Adjacent z y) →
      y ∈ edgeWindow (ec, P) :=
    fun y hy => mem_edgeWindow_of_adjacent hends hm rfl hy
  -- points off the six
  have hpt₀ : ∀ p q : ℕ × ℕ, p.1 ≤ 13 → p.2 ≤ 13 → q.1 ≤ 13 → q.2 ≤ 13 → p ≠ q →
      P₀.point p ≠ P₀.point q := fun p q h₁ h₂ h₃ h₄ hne e =>
    hne (P₀.point_inj p q h₁ h₂ h₃ h₄ e)
  have hoff₀ : ∀ p : ℕ × ℕ, p.1 ≤ 13 → p.2 ≤ 13 →
      (2 ≤ p.2 ∨ p.1 + 2 ≤ m ∨ m + 2 ≤ p.1) → P₀.point p ∉ W := fun p h₁ h₂ hp => by
    have hne : ∀ n r, n ≤ 13 → r ≤ 1 → m ≤ n + 1 → n ≤ m + 1 →
        P₀.point p ≠ P₀.point (n, r) := fun n r h₃ h₄ h₅ h₆ =>
      hpt₀ p (n, r) h₁ h₂ h₃ (by dsimp only; omega) (fun e => by subst e; dsimp only at hp; omega)
    rw [hWmem, hu', hv, hw', ← hbot₀ _ (by omega), ← hbot₀ m (by omega), ← hbot₀ _ (by omega)]
    simp only [not_or, hpp, hqq, hdd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply hne <;> omega
  have hy₁ : P₁.point (m, 1) ∉ W := by
    intro hy
    obtain ⟨p', hp', e⟩ := (IsChartOf.exists_subdivisionPoint hP₁) hsq (by norm_num) (hinner m (by omega)
      (by omega))
    have hnot : ∀ n, n ≤ 13 → P₁.point (m, 1) ≠ edgePoint 13 u w n := fun n hn e' => by
      rw [← hbot₁ n hn] at e'
      simpa using P₁.point_inj _ _ (by dsimp only; omega) (by norm_num) hn (by norm_num) e'
    have hnot₀ : ∀ n, 0 < n → n < 13 → P₁.point (m, 1) ≠ P₀.point (n, 1) := fun n h₁ h₂ e' => by
      obtain ⟨p'', hp'', e''⟩ := (IsChartOf.exists_subdivisionPoint hP₀) hsq (by norm_num) (hinner n h₁ h₂)
      have hx : P₁.point (m, 1) ∈ squareVertices (sq' (P₁.cell (m, 1))) :=
        (FlatPatch.mem_squareVertices_cell (P := P₁)) ⟨by dsimp only; omega, by norm_num⟩ (by simp [IsCellCorner])
      rw [e', e''] at hx
      obtain ⟨o, ho, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hx) true
      obtain ⟨e₁, -⟩ := fst_eq_of_octantFace hsq hp'' ho.symm
      rw [hP₁.fst_cell] at e₁
      rw [e₁] at hl₁
      omega
    rcases (hWmem _).1 hy with e' | e' | e' | e' | e' | e'
    exacts [hnot _ (by omega) e', hnot _ (by omega) e', hnot _ (by omega) e',
      hnot₀ _ (by omega) (by omega) e', hnot₀ _ (by omega) (by omega) e',
      hnot₀ _ (by omega) (by omega) e']
  -- the sheet
  have hcut : ∀ x ∈ W,
      ∃ col, IsSmoothColouring col ∧ IsCutAt (univ.image sq') (sheetSign c₀.τ c₀.lev) x col := by
    let σ : ι → ℤˣ := fun t => if a.lev t = 0 then a.τ t else -a.τ t
    have hσ : ∀ y, sheetSign c₀.τ c₀.lev (sq' y) = σ y.1 := fun y => by
      simp only [sheetSign, (htag y).1, (htag y).2, σ]
    have hedge : ∀ n, 0 < n → n < 13 → ∃ col, IsSmoothColouring col ∧
        IsCutAt (univ.image sq') (sheetSign c₀.τ c₀.lev) (edgePoint 13 u w n) col := by
      have e₀ : edgeSign sq σ t₀ u w = 1 := by simpa [edgeSign, σ, hl₀] using he₀
      have e₁ : edgeSign sq σ t₁ u w = -1 := by
        simp only [edgeSign, σ, hl₁] at he₁ ⊢
        simp [he₁]
      exact fun n h₁ h₂ => exists_cut_edgePoint hsq σ hσ (by rw [e₀]; decide) (by rw [e₀, e₁])
        (fun r hr => hall r ((edgeSign_ne_zero_iff _ _ _ _).2
          ((edgeSign_ne_zero_iff _ _ _ _).1 hr))) h₁ h₂
    have hin : ∀ n, 0 < n → n < 13 → ∃ col, IsSmoothColouring col ∧
        IsCutAt (univ.image sq') (sheetSign c₀.τ c₀.lev) (P₀.point (n, 1)) col :=
      fun n h₁ h₂ => by
        obtain ⟨p', hp', e⟩ := (IsChartOf.exists_subdivisionPoint hP₀) hsq (by norm_num) (hinner n h₁ h₂)
        rw [e]
        exact exists_cut_subdivisionPoint hsq σ hσ hp'
    intro x hx
    rcases (hWmem x).1 hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hedge _ (by omega) (by omega), hedge _ (by omega) (by omega),
      hedge _ (by omega) (by omega), hin _ (by omega) (by omega), hin _ (by omega) (by omega),
      hin _ (by omega) (by omega)]
  -- the squares at the middle and at the new vertices
  have hatv : ∀ y, v ∈ squareVertices (sq' y) → y = P₀.cell (m - 1, 0) ∨ y = P₀.cell (m, 0) ∨
      y = P₁.cell (m - 1, 0) ∨ y = P₁.cell (m, 0) := fun y hy => by
    have hne : edgeSign sq a.τ y.1 u w ≠ 0 :=
      edgeSign_ne_zero_of_mem_edgePoint a.τ (h.curve.adjacent u hu) (by omega) (by omega) hy
    have key : ∀ (t : ι) (P : FlatPatch sq' b₀ 13) (U V : CellSide → Vertex), IsChartOf t P U V →
        P.point (m, 0) = v → y.1 = t → y = P.cell (m - 1, 0) ∨ y = P.cell (m, 0) := by
      intro t P U V hC he ht
      obtain ⟨c, h₁, h₂, rfl⟩ := hC.exists_cell y ht
      have hcor := P.isCellCorner_of_mem (p := (m, 0)) ⟨h₁, h₂⟩ ⟨by dsimp only; omega, by norm_num⟩
        (he.symm ▸ hy)
      simp only [IsCellCorner] at hcor
      obtain ⟨i, j⟩ := c
      dsimp only at hcor
      obtain rfl : j = 0 := by omega
      rcases (show i = m - 1 ∨ i = m by omega) with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    rcases hall _ hne with e | e
    · rcases key t₀ P₀ U₀ V₀ hP₀ (hbot₀ m (by omega)) e with e | e
      exacts [.inl e, .inr (.inl e)]
    · rcases key t₁ P₁ U₁ V₁ hP₁ (hbot₁ m (by omega)) e with e | e
      exacts [.inr (.inr (.inl e)), .inr (.inr (.inr e))]
  refine ⟨(ec, P), W, P₀.cell (m - 1, 1), P₁.cell (m - 1, 0), hends, fun x hx => ?_,
    ⟨P₀.point (m, 2), (FlatPatch.mem_squareVertices_cell (P := P₀)) ⟨by dsimp only; omega, by norm_num⟩
      (by simp [IsCellCorner]; omega), hmem _ (.inr (.inr ⟨qq, hqv, hzq⟩)),
      hoff₀ _ (by dsimp only; omega) (by norm_num) (.inl le_rfl)⟩,
    ⟨P₁.point (m, 1), (FlatPatch.mem_squareVertices_cell (P := P₁)) ⟨by dsimp only; omega, by norm_num⟩
      (by simp [IsCellCorner]; omega), hmem _ (.inr (.inl hyv)), hy₁⟩,
    ⟨u', v, ⟨h.curve.adjacent u hu, m - 1, by omega, rfl, by rw [hv]; congr 1; omega⟩,
      fun q hq => ?_⟩, fun X c hcurve hagree => ?_⟩
  · rcases (hWmem x).1 hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hmem _ (.inr (.inl hu'v)), hmem _ (.inl rfl), hmem _ (.inr (.inl hw'v)),
      hmem _ (.inr (.inr ⟨u', hu'v, hpu⟩)), hmem _ (.inr (.inl hqv)),
      hmem _ (.inr (.inr ⟨w', hw'v, hdw⟩))]
  · have hp : IsPiece 13 u w u' v :=
      ⟨h.curve.adjacent u hu, m - 1, by omega, rfl, by rw [hv]; congr 1; omega⟩
    obtain ⟨g, hg₁, hg⟩ := refined_filter_piece (sq := sq) (τ := a.τ) hp
    have hpair : (univ.filter fun t => edgeSign sq a.τ t u w ≠ 0) = {t₀, t₁} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      refine ⟨hall t, ?_⟩
      rintro (rfl | rfl)
      exacts [by rw [he₀]; decide, by rw [he₁]; decide]
    have hne : t₀ ≠ t₁ := fun e => by rw [e, hl₁] at hl₀; omega
    rw [hg, hpair, sum_image fun x _ y _ e => by rw [← hg₁ x, e, hg₁], sum_pair hne]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [refined_const hsq h.curve hq (show (P₀.cell (m - 1, 1)).1 = (g t₀).1 by
        rw [hP₀.fst_cell, hg₁]),
      refined_const hsq h.curve hq (show (P₁.cell (m - 1, 0)).1 = (g t₁).1 by
        rw [hP₁.fst_cell, hg₁])]
  · -- the same at a state that agrees there
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
    have hW' : W = bendVertices P₀.point n := by
      simp only [hW, bendVertices, hu', hv, hw', hpp, hqq, hdd,
        show n + 2 - 1 = n + 1 by omega, hbot₀ (n + 1) (by omega), hbot₀ (n + 2) (by omega),
        hbot₀ (n + 3) (by omega)]
    rw [hW'] at hagree hy₁ hcut ⊢
    simp only [show n + 2 - 1 = n + 1 by omega] at hatv ⊢
    have hbottom : ∀ j, j ≤ n + 3 → P₀.point (j, 0) ∈ b₀.S := fun j hj => by
      rw [hbot₀ j (by omega)]
      exact edgePoint_mem h.curve hu (by norm_num) (by omega)
    have hnext : ∀ j, j < n + 3 → b₀.next (P₀.point (j, 0)) = P₀.point (j + 1, 0) := fun j hj => by
      rw [hbot₀ j (by omega), hbot₀ (j + 1) (by omega)]
      exact refinedNext_edgePoint h.curve hu (by omega)
    exact (IsSampledChain.isBendReady_of_agree h) ho₀ ho₁ (by omega) hlev₀ hlev₁
      (by rw [hbot₀ (n + 2) (by omega)]; exact heven) hbottom hnext
      (by rw [hbot₀ (n + 2) (by omega), hbot₁ (n + 2) (by omega)]) hy₁
      (fun y hy => hatv y (by rwa [hbot₀ (n + 2) (by omega)] at hy))
      hcut hcurve hagree

end FurtherTheory.GrigsbyNi
