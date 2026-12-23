/-
The points of the drawing of a tetrahedral graph.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.CutIndependence
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentTheta

/-!
# The tetrahedral graph is trivalent and connected

Two points of a drawing are joined when one can be reached from the other along strands, through
turning points and through vertices (`FurtherTheory.IsNextPoint`).  A drawing without lowest points
is climbed row by row: each point of a row lies on a strand of the row below or on a vertex
(`FurtherProofs.rowJoined_of_layer`).  As a drawing is a path of layers, each of its points lies
in one of the rows between its layers (`FurtherProofs.PartJoined.layer`).

## Main results

* `FurtherProofs.isTrivalent_and_joined_tetraDrawingOf`: the drawing of a labelled tetrahedron is
  trivalent and connected, and its colours are those of the six edges.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB FurtherTheory StringDiagram ModifiedTrace
open FurtherTheory.GraphCut

universe w v u

namespace FurtherProofs

/-- An entry of a list made of three parts lies in one of them. -/
theorem exists_of_append_append_eq {α : Type u} {p c q b a : List α} {e : α}
    (h : p ++ (c ++ q) = b ++ e :: a) :
    (∃ p', p = b ++ e :: p' ∧ a = p' ++ (c ++ q)) ∨
    (∃ b' a', c = b' ++ e :: a' ∧ b = p ++ b' ∧ a = a' ++ q) ∨
    ∃ q', q = q' ++ e :: a ∧ b = p ++ (c ++ q') := by
  have key : ∀ {x y b : List α}, x ++ y = b ++ e :: a →
      (∃ x', x = b ++ e :: x' ∧ a = x' ++ y) ∨ ∃ y', y = y' ++ e :: a ∧ b = x ++ y' := by
    intro x y b h
    obtain ⟨z, hz, hy⟩ | ⟨z, hz, ha⟩ := List.append_eq_append_iff.1 h
    · exact .inr ⟨z, hy, hz⟩
    · cases z with
      | nil => exact .inr ⟨[], ha.symm, by simpa using hz.symm⟩
      | cons z₀ z =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj ha
        exact .inl ⟨z, hz, rfl⟩
  obtain ⟨p', hp, ha⟩ | ⟨y, hy, hb⟩ := key h
  · exact .inl ⟨p', hp, ha⟩
  · obtain ⟨c', hc, ha⟩ | ⟨q', hq, hy'⟩ := key hy
    · exact .inr (.inl ⟨y, c', hc, hb, ha⟩)
    · exact .inr (.inr ⟨q', hq, by rw [hb, hy']⟩)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Every point of the row between `f` and `g` is joined to `P`. -/
def RowJoined (P : MarkedDrawing C) {r : List (C × Bool)}
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r)
    (g : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) []) : Prop :=
  ∀ (b : List (C × Bool)) (e : C × Bool) (a : List (C × Bool)) (h : r = b ++ e :: a),
    Relation.EqvGen IsNextPoint P (markAt h f g)

/-- The points of the row above a layer are joined to `P` if those of the row below and the ends
above the piece are. -/
theorem rowJoined_of_layer {P : MarkedDrawing C} {r₀ r p q : List (C × Bool)}
    {x : DrawingPiece (id : C → C) Empty}
    (h₀ : p ++ (pieceDom (graphCoupons C) x ++ q) = r₀)
    (h₁ : p ++ (pieceCod (graphCoupons C) x ++ q) = r)
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r₀)
    (g : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) [])
    (h : RowJoined P f (drawingLayer (graphCoupons C) p x q r₀ r h₀ h₁ ≫ g))
    (hx : ∀ (b : List (C × Bool)) (e : C × Bool) (a : List (C × Bool))
      (hc : pieceCod (graphCoupons C) x = b ++ e :: a), Relation.EqvGen IsNextPoint P
        (markAt (h₁.symm.trans (GraphCut.among_eq hc))
          (f ≫ drawingLayer (graphCoupons C) p x q r₀ r h₀ h₁) g)) :
    RowJoined P (f ≫ drawingLayer (graphCoupons C) p x q r₀ r h₀ h₁) g := by
  intro b e a he
  obtain ⟨p', hp, ha⟩ | ⟨b', a', hc, hb, ha⟩ | ⟨q', hq, hb⟩ :=
    exists_of_append_append_eq (h₁.trans he)
  · subst hp ha he
    obtain rfl : r₀ = b ++ e :: (p' ++ (pieceDom (graphCoupons C) x ++ q)) := by simp [← h₀]
    refine (h b e _ rfl).trans _ _ _ ?_
    rw [markAt_rfl, markAt_rfl]
    exact .rel _ _ (IsNextPoint.right (drawingLayer (graphCoupons C) p' x q _ _ rfl rfl) f g)
  · subst hb ha
    exact hx b' e a' hc
  · subst hq hb he
    obtain rfl : r₀ = p ++ (pieceDom (graphCoupons C) x ++ q') ++ e :: a := by simp [← h₀]
    refine (h _ e a rfl).trans _ _ _ ?_
    rw [markAt_rfl, markAt_rfl]
    exact .rel _ _ (IsNextPoint.left (drawingLayer (graphCoupons C) p x q' _ _ rfl rfl) f g)

/-- A path of one arrow has two factorisations. -/
theorem Paths.of_map_eq_comp {V : Type u} [Quiver.{v} V] {a c : V} {b : Paths V} (l : a ⟶ c)
    (m : (Paths.of V).obj a ⟶ b) (m' : b ⟶ (Paths.of V).obj c) (h : (Paths.of V).map l = m ≫ m')
    {S : ∀ b : Paths V, ((Paths.of V).obj a ⟶ b) → (b ⟶ (Paths.of V).obj c) → Prop}
    (h₁ : S _ (𝟙 _) ((Paths.of V).map l)) (h₂ : S _ ((Paths.of V).map l) (𝟙 _)) : S b m m' := by
  cases m' with
  | nil =>
    obtain rfl : m = (Paths.of V).map l := h.symm
    exact h₂
  | cons m' l' =>
    change Quiver.Path.cons (V := V) Quiver.Path.nil l =
      Quiver.Path.cons (V := V) (Quiver.Path.comp (V := V) m m') l' at h
    obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons h
    have hp := eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h)
    obtain rfl := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h)
    cases m' with
    | nil =>
      obtain rfl : m = Quiver.Path.nil (V := V) := hp.symm
      exact h₁
    | cons m' l' => exact absurd hp (Quiver.Path.nil_ne_cons (V := V) _ _)

/-- An empty path has only empty parts. -/
theorem Paths.eq_of_id_eq_comp {V : Type u} [Quiver.{v} V] {a b : Paths V} (m : a ⟶ b)
    (n : b ⟶ a) (h : 𝟙 a = m ≫ n) : a = b := by
  cases n with
  | nil => rfl
  | cons n l => exact absurd h (Quiver.Path.nil_ne_cons (V := V) _ _)

/-- Every point on the part `g` of the drawing `f ≫ g` is joined to `P`. -/
def PartJoined (P : MarkedDrawing C) {r : List (C × Bool)}
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r)
    (g : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) []) : Prop :=
  ∀ (b : List (C × Bool)) (e : C × Bool) (a : List (C × Bool))
    (m : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) (b ++ e :: a))
    (n : drawingRow (graphCoupons C) (b ++ e :: a) ⟶ drawingRow (graphCoupons C) []),
    g = m ≫ n → Relation.EqvGen IsNextPoint P ⟨b, e, a, f ≫ m, n⟩

/-- An empty part has no points. -/
theorem partJoined_id (P : MarkedDrawing C)
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) []) :
    PartJoined P f (𝟙 _) := by
  intro b e a m n h
  have h' : ([] : List (C × Bool)) = b ++ e :: a := Paths.eq_of_id_eq_comp
    (V := Rows (pieceDom (graphCoupons C)) (pieceCod (graphCoupons C))) m n h
  simp at h'

/-- The points of a part lie in its lowest row or above its first layer. -/
theorem PartJoined.layer {P : MarkedDrawing C} {r₀ r p q : List (C × Bool)}
    {x : DrawingPiece (id : C → C) Empty}
    (h₀ : p ++ (pieceDom (graphCoupons C) x ++ q) = r₀)
    (h₁ : p ++ (pieceCod (graphCoupons C) x ++ q) = r)
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r₀)
    (g : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) [])
    (h : RowJoined P f (drawingLayer (graphCoupons C) p x q r₀ r h₀ h₁ ≫ g))
    (h' : PartJoined P (f ≫ drawingLayer (graphCoupons C) p x q r₀ r h₀ h₁) g) :
    PartJoined P f (drawingLayer (graphCoupons C) p x q r₀ r h₀ h₁ ≫ g) := by
  intro b e a m n hn
  obtain ⟨m', rfl, hg⟩ | ⟨m', hm, rfl⟩ := Paths.comp_eq_comp _ _ _ _ hn
  · rw [← Category.assoc]
    exact h' b e a m' n hg
  · rw [← markAt_rfl]
    refine Paths.of_map_eq_comp (V := Rows (pieceDom (graphCoupons C)) (pieceCod (graphCoupons C)))
      _ m m' hm (S := fun s m m' => ∀ hs : s = b ++ e :: a, Relation.EqvGen IsNextPoint P
        (markAt hs (f ≫ m) (m' ≫ g))) (fun hs => h b e a hs) (fun (hs : r = b ++ e :: a) => ?_) rfl
    subst hs
    exact (congrArg (Relation.EqvGen IsNextPoint P) (markAt_rfl _ _)).mpr
      (h' b e a (𝟙 _) (𝟙 _ ≫ g) ((Category.id_comp _).trans (Category.id_comp _)).symm)

/-- A vertex between vertical strands is one layer. -/
theorem map_vertexLayer_eq (p q c : List (C × Bool)) (φ : 𝟙_ C ⟶ rowOf c) :
    (leftStrands p).map ((rightStrands q).map (vertexLayer (graphCoupons C) c φ)) =
      drawingLayer (graphCoupons C) p (.inl ⟨c, φ⟩) q (p ++ q) (p ++ (c ++ q)) rfl rfl := by
  refine congrArg (Quiver.Hom.toPath (V := Rows (pieceDom (graphCoupons C))
    (pieceCod (graphCoupons C)))) (Subtype.ext ?_)
  exact congrArg (fun t => ((t, .inl ⟨c, φ⟩, q) :
    List (C × Bool) × DrawingPiece (id : C → C) Empty × List (C × Bool))) (List.append_nil p)

/-- A vertex with the vector `φ` between the strands `p` and `q`. -/
abbrev vert (p : List (C × Bool)) {c : List (C × Bool)} (φ : 𝟙_ C ⟶ rowOf c)
    (q : List (C × Bool)) :
    drawingRow (graphCoupons C) (p ++ q) ⟶ drawingRow (graphCoupons C) (p ++ (c ++ q)) :=
  drawingLayer (graphCoupons C) p (.inl ⟨c, φ⟩) q _ _ rfl rfl

/-- A highest point between the strands `p` and `q`, its end on the left being `e`. -/
abbrev top (p : List (C × Bool)) (e : C × Bool) (q : List (C × Bool)) :
    drawingRow (graphCoupons C) (p ++ ([e, (e.1, !e.2)] ++ q)) ⟶
      drawingRow (graphCoupons C) (p ++ q) :=
  drawingLayer (graphCoupons C) p (.inr (.inl (e.1, e.2, true))) q _ _ rfl rfl

/-- All ends of a vertex are joined to `P` if its first end is. -/
theorem joined_vert {P : MarkedDrawing C} {p q : List (C × Bool)} {x y z : C × Bool}
    (φ : 𝟙_ C ⟶ rowOf [x, y, z])
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (p ++ q))
    (g : drawingRow (graphCoupons C) (p ++ ([x, y, z] ++ q)) ⟶ drawingRow (graphCoupons C) [])
    (h : Relation.EqvGen IsNextPoint P (markAt (among_eq (b := []) rfl) (f ≫ vert p φ q) g))
    {b a : List (C × Bool)} {e : C × Bool} (hc : [x, y, z] = b ++ e :: a) :
    Relation.EqvGen IsNextPoint P (markAt (among_eq hc) (f ≫ vert p φ q) g) := by
  refine h.trans _ _ _ (.rel _ _ ?_)
  exact (congrArg (fun t => IsNextPoint (markAt (among_eq (b := []) rfl) (f ≫ t) g)
    (markAt (among_eq hc) (f ≫ t) g)) (map_vertexLayer_eq p q _ φ)).mp
      (IsNextPoint.vertex φ f g (b := []) rfl hc)

/-- A highest point between vertical strands is one layer. -/
theorem map_capRight_eq (p q : List (C × Bool)) (e : C × Bool) :
    (leftStrands p).map ((rightStrands q).map (capRight (graphCoupons C) e.1 e.2)) = top p e q := by
  refine congrArg (Quiver.Hom.toPath (V := Rows (pieceDom (graphCoupons C))
    (pieceCod (graphCoupons C)))) (Subtype.ext ?_)
  exact congrArg (fun t => ((t, .inr (.inl (e.1, e.2, true)), q) :
    List (C × Bool) × DrawingPiece (id : C → C) Empty × List (C × Bool))) (List.append_nil p)

/-- The two ends of a highest point are joined. -/
theorem isNextPoint_top (p : List (C × Bool)) (e : C × Bool) (q : List (C × Bool))
    (f : drawingRow (graphCoupons C) [] ⟶
      drawingRow (graphCoupons C) (p ++ ([e, (e.1, !e.2)] ++ q)))
    (g : drawingRow (graphCoupons C) (p ++ q) ⟶ drawingRow (graphCoupons C) []) :
    IsNextPoint (markAt (among_eq (b := []) rfl) f (top p e q ≫ g))
      (markAt (among_eq (b := [e]) rfl) f (top p e q ≫ g)) :=
  (congrArg (fun t => IsNextPoint (markAt (among_eq (b := []) rfl) f (t ≫ g))
    (markAt (among_eq (b := [e]) rfl) f (t ≫ g))) (map_capRight_eq p q e)).mp
      (IsNextPoint.highest (p := p) (q := q) e.1 e.2 f g)

/-- A strand passes a layer on its right. -/
theorem isNextPoint_right (b : List (C × Bool)) (e : C × Bool) (p : List (C × Bool))
    (x : DrawingPiece (id : C → C) Empty) (q : List (C × Bool))
    (f : drawingRow (graphCoupons C) [] ⟶
      drawingRow (graphCoupons C) (b ++ e :: (p ++ (pieceDom (graphCoupons C) x ++ q))))
    (g : drawingRow (graphCoupons C) (b ++ e :: (p ++ (pieceCod (graphCoupons C) x ++ q))) ⟶
      drawingRow (graphCoupons C) []) :
    IsNextPoint ⟨b, e, _, f, drawingLayer (graphCoupons C) (b ++ e :: p) x q _ _
        (List.append_assoc b (e :: p) _) (List.append_assoc b (e :: p) _) ≫ g⟩
      ⟨b, e, _, f ≫ drawingLayer (graphCoupons C) (b ++ e :: p) x q _ _
        (List.append_assoc b (e :: p) _) (List.append_assoc b (e :: p) _), g⟩ :=
  IsNextPoint.right (drawingLayer (graphCoupons C) p x q _ _ rfl rfl) f g

/-- A strand passes a layer on its left. -/
theorem isNextPoint_left (p : List (C × Bool)) (x : DrawingPiece (id : C → C) Empty)
    (q : List (C × Bool)) (e : C × Bool) (a : List (C × Bool))
    (f : drawingRow (graphCoupons C) [] ⟶
      drawingRow (graphCoupons C) ((p ++ (pieceDom (graphCoupons C) x ++ q)) ++ e :: a))
    (g : drawingRow (graphCoupons C) ((p ++ (pieceCod (graphCoupons C) x ++ q)) ++ e :: a) ⟶
      drawingRow (graphCoupons C) []) :
    IsNextPoint ⟨_, e, a, f, drawingLayer (graphCoupons C) p x (q ++ e :: a) _ _
        (by simp) (by simp) ≫ g⟩
      ⟨_, e, a, f ≫ drawingLayer (graphCoupons C) p x (q ++ e :: a) _ _
        (by simp) (by simp), g⟩ :=
  IsNextPoint.left (drawingLayer (graphCoupons C) p x q _ _ rfl rfl) f g

section Tetrahedron

/-- The other end of an edge. -/
abbrev opp (e : C × Bool) : C × Bool := (e.1, !e.2)

variable {a b c d e f : C × Bool} (φ₂ : 𝟙_ C ⟶ rowOf [a, b, c])
  (φ₁ : 𝟙_ C ⟶ rowOf [opp c, d, e]) (φ₀ : 𝟙_ C ⟶ rowOf [opp e, f, opp a])
  (φ₃ : 𝟙_ C ⟶ rowOf [opp f, opp d, opp b])

/-- The first end of the second vertex is joined to the last end of the first one. -/
theorem joined_one {P : MarkedDrawing C}
    (s : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [a, b, c])
    (t : drawingRow (graphCoupons C) [a, b, d, e, opp e, f, opp a] ⟶
      drawingRow (graphCoupons C) [])
    (h : Relation.EqvGen IsNextPoint P ⟨[a, b], c, [], s, vert [a, b, c] φ₁ [] ≫
      vert [a, b, c, opp c, d, e] φ₀ [] ≫ top [a, b] c [d, e, opp e, f, opp a] ≫ t⟩) :
    Relation.EqvGen IsNextPoint P ⟨[a, b, c], opp c, [d, e], s ≫ vert [a, b, c] φ₁ [],
      vert [a, b, c, opp c, d, e] φ₀ [] ≫ top [a, b] c [d, e, opp e, f, opp a] ≫ t⟩ := by
  have h₁ := h.trans _ _ _ (.rel _ _ (isNextPoint_right [a, b] c [] (.inl ⟨_, φ₁⟩) [] s _))
  have h₂ := h₁.trans _ _ _
    (.rel _ _ (isNextPoint_right [a, b] c [opp c, d, e] (.inl ⟨_, φ₀⟩) [] _ _))
  have h₃ := (congrArg₂ IsNextPoint (markAt_rfl _ _) (markAt_rfl _ _)).mp
    (isNextPoint_top [a, b] c [d, e, opp e, f, opp a]
      ((s ≫ vert [a, b, c] φ₁ []) ≫ vert [a, b, c, opp c, d, e] φ₀ []) t)
  exact (h₂.trans _ _ _ (.rel _ _ h₃)).trans _ _ _ (.symm _ _ (.rel _ _
    (isNextPoint_right [a, b, c] (opp c) [d, e] (.inl ⟨_, φ₀⟩) [] _ _)))

/-- The first end of the third vertex is joined to the last end of the second one. -/
theorem joined_zero {P : MarkedDrawing C}
    (s : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [a, b, c, opp c, d, e])
    (t : drawingRow (graphCoupons C) [a, b, d, f, opp a] ⟶ drawingRow (graphCoupons C) [])
    (h : Relation.EqvGen IsNextPoint P ⟨[a, b, c, opp c, d], e, [], s,
      vert [a, b, c, opp c, d, e] φ₀ [] ≫ top [a, b] c [d, e, opp e, f, opp a] ≫
        top [a, b, d] e [f, opp a] ≫ t⟩) :
    Relation.EqvGen IsNextPoint P ⟨[a, b, c, opp c, d, e], opp e, [f, opp a],
      s ≫ vert [a, b, c, opp c, d, e] φ₀ [], top [a, b] c [d, e, opp e, f, opp a] ≫
        top [a, b, d] e [f, opp a] ≫ t⟩ := by
  have h₁ := h.trans _ _ _
    (.rel _ _ (isNextPoint_right [a, b, c, opp c, d] e [] (.inl ⟨_, φ₀⟩) [] s _))
  have h₂ := h₁.trans _ _ _ (.rel _ _
    (isNextPoint_left [a, b] (.inr (.inl (c.1, c.2, true))) [d] e [opp e, f, opp a] _ _))
  have h₃ := (congrArg₂ IsNextPoint (markAt_rfl _ _) (markAt_rfl _ _)).mp
    (isNextPoint_top [a, b, d] e [f, opp a]
      ((s ≫ vert [a, b, c, opp c, d, e] φ₀ []) ≫ top [a, b] c [d, e, opp e, f, opp a]) t)
  exact (h₂.trans _ _ _ (.rel _ _ h₃)).trans _ _ _ (.symm _ _ (.rel _ _
    (isNextPoint_left [a, b] (.inr (.inl (c.1, c.2, true))) [d, e] (opp e) [f, opp a] _ _)))

/-- The first end of the inner vertex is joined to an end of the third one. -/
theorem joined_three {P : MarkedDrawing C}
    (s : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) [a, b, d, f, opp a])
    (t : drawingRow (graphCoupons C) [a, b, d, opp d, opp b, opp a] ⟶
      drawingRow (graphCoupons C) [])
    (h : Relation.EqvGen IsNextPoint P ⟨[a, b, d], f, [opp a], s,
      vert [a, b, d, f] φ₃ [opp a] ≫ top [a, b, d] f [opp d, opp b, opp a] ≫ t⟩) :
    Relation.EqvGen IsNextPoint P ⟨[a, b, d, f], opp f, [opp d, opp b, opp a],
      s ≫ vert [a, b, d, f] φ₃ [opp a], top [a, b, d] f [opp d, opp b, opp a] ≫ t⟩ := by
  have h₁ := h.trans _ _ _
    (.rel _ _ (isNextPoint_right [a, b, d] f [] (.inl ⟨_, φ₃⟩) [opp a] s _))
  exact h₁.trans _ _ _ (.rel _ _ ((congrArg₂ IsNextPoint (markAt_rfl _ _) (markAt_rfl _ _)).mp
    (isNextPoint_top [a, b, d] f [opp d, opp b, opp a] (s ≫ vert [a, b, d, f] φ₃ [opp a]) t)))

/-- The drawing of a tetrahedron with the vectors `φ₂`, `φ₁`, `φ₀` on its outer vertices, from left
to right, and `φ₃` on the inner one, marked on the outermost edge. -/
def tetraDrawing : MarkedDrawing C where
  before := []
  edge := a
  after := [opp a]
  lower :=
    vert [] φ₂ [] ≫ vert [a, b, c] φ₁ [] ≫ vert [a, b, c, opp c, d, e] φ₀ [] ≫
    top [a, b] c [d, e, opp e, f, opp a] ≫ top [a, b, d] e [f, opp a] ≫
    vert [a, b, d, f] φ₃ [opp a] ≫ top [a, b, d] f [opp d, opp b, opp a] ≫
    top [a, b] d [opp b, opp a] ≫ top [a] b [opp a]
  upper := top [] a []

/-- The marked point is joined to the first end of the first vertex. -/
theorem joined_two : Relation.EqvGen IsNextPoint (tetraDrawing φ₂ φ₁ φ₀ φ₃)
    ⟨[], a, [b, c], 𝟙 _ ≫ vert [] φ₂ [],
      vert [a, b, c] φ₁ [] ≫ vert [a, b, c, opp c, d, e] φ₀ [] ≫
      top [a, b] c [d, e, opp e, f, opp a] ≫ top [a, b, d] e [f, opp a] ≫
      vert [a, b, d, f] φ₃ [opp a] ≫ top [a, b, d] f [opp d, opp b, opp a] ≫
      top [a, b] d [opp b, opp a] ≫ top [a] b [opp a] ≫ top [] a [] ≫ 𝟙 _⟩ := by
  refine .symm _ _ ?_
  have h₁ := Relation.EqvGen.rel _ _ (isNextPoint_right [] a [b, c] (.inl ⟨_, φ₁⟩) []
    (𝟙 (drawingRow (graphCoupons C) []) ≫ vert [] φ₂ []) (vert [a, b, c, opp c, d, e] φ₀ [] ≫
      top [a, b] c [d, e, opp e, f, opp a] ≫ top [a, b, d] e [f, opp a] ≫
      vert [a, b, d, f] φ₃ [opp a] ≫ top [a, b, d] f [opp d, opp b, opp a] ≫
      top [a, b] d [opp b, opp a] ≫ top [a] b [opp a] ≫ top [] a [] ≫ 𝟙 _))
  have h₂ := h₁.trans _ _ _ (.rel _ _
    (isNextPoint_right [] a [b, c, opp c, d, e] (.inl ⟨_, φ₀⟩) [] _ _))
  have h₃ := h₂.trans _ _ _ (.rel _ _
    (isNextPoint_right [] a [b] (.inr (.inl (c.1, c.2, true))) [d, e, opp e, f, opp a] _ _))
  have h₄ := h₃.trans _ _ _ (.rel _ _
    (isNextPoint_right [] a [b, d] (.inr (.inl (e.1, e.2, true))) [f, opp a] _ _))
  have h₅ := h₄.trans _ _ _ (.rel _ _
    (isNextPoint_right [] a [b, d, f] (.inl ⟨_, φ₃⟩) [opp a] _ _))
  have h₆ := h₅.trans _ _ _ (.rel _ _
    (isNextPoint_right [] a [b, d] (.inr (.inl (f.1, f.2, true))) [opp d, opp b, opp a] _ _))
  have h₇ := h₆.trans _ _ _ (.rel _ _
    (isNextPoint_right [] a [b] (.inr (.inl (d.1, d.2, true))) [opp b, opp a] _ _))
  have h₈ := h₇.trans _ _ _
    (.rel _ _ (isNextPoint_right [] a [] (.inr (.inl (b.1, b.2, true))) [opp a] _ _))
  have h₉ : Relation.EqvGen IsNextPoint _ ⟨[], a, [opp a],
      ((((((((𝟙 _ ≫ vert [] φ₂ []) ≫ vert [a, b, c] φ₁ []) ≫ vert [a, b, c, opp c, d, e] φ₀ []) ≫
      top [a, b] c [d, e, opp e, f, opp a]) ≫ top [a, b, d] e [f, opp a]) ≫
      vert [a, b, d, f] φ₃ [opp a]) ≫ top [a, b, d] f [opp d, opp b, opp a]) ≫
      top [a, b] d [opp b, opp a]) ≫ top [a] b [opp a], top [] a [] ≫ 𝟙 _⟩ := h₈
  refine (congrArg (Relation.EqvGen IsNextPoint _) ?_).mp h₉
  simp only [tetraDrawing, Category.assoc, Category.id_comp, Category.comp_id]

/-- Every point of the drawing is joined to the marked one. -/
theorem joined_tetraDrawing (Q : MarkedDrawing C)
    (hQ : Q.lower ≫ Q.upper =
      (tetraDrawing φ₂ φ₁ φ₀ φ₃).lower ≫ (tetraDrawing φ₂ φ₁ φ₀ φ₃).upper) :
    Relation.EqvGen IsNextPoint (tetraDrawing φ₂ φ₁ φ₀ φ₃) Q := by
  have key : PartJoined (tetraDrawing φ₂ φ₁ φ₀ φ₃) (𝟙 (drawingRow (graphCoupons C) []))
      (vert [] φ₂ [] ≫ vert [a, b, c] φ₁ [] ≫ vert [a, b, c, opp c, d, e] φ₀ [] ≫
      top [a, b] c [d, e, opp e, f, opp a] ≫ top [a, b, d] e [f, opp a] ≫
      vert [a, b, d, f] φ₃ [opp a] ≫ top [a, b, d] f [opp d, opp b, opp a] ≫
      top [a, b] d [opp b, opp a] ≫ top [a] b [opp a] ≫ top [] a [] ≫ 𝟙 _) := by
    have r₀ : RowJoined (tetraDrawing φ₂ φ₁ φ₀ φ₃) (𝟙 (drawingRow (graphCoupons C) []))
      (vert [] φ₂ [] ≫ vert [a, b, c] φ₁ [] ≫ vert [a, b, c, opp c, d, e] φ₀ [] ≫
      top [a, b] c [d, e, opp e, f, opp a] ≫ top [a, b, d] e [f, opp a] ≫
      vert [a, b, d, f] φ₃ [opp a] ≫ top [a, b, d] f [opp d, opp b, opp a] ≫
      top [a, b] d [opp b, opp a] ≫ top [a] b [opp a] ≫ top [] a [] ≫ 𝟙 _) := by
      intro b e a h
      simp at h
    have r₁ := rowJoined_of_layer _ _ _ _ r₀ fun b' e' a' hc => joined_vert φ₂ _ _
      ((congrArg (Relation.EqvGen IsNextPoint _) (markAt_rfl _ _)).mpr (joined_two φ₂ φ₁ φ₀ φ₃)) hc
    have r₂ := rowJoined_of_layer _ _ _ _ r₁ fun b' e' a' hc => joined_vert φ₁ _ _
      ((congrArg (Relation.EqvGen IsNextPoint _) (markAt_rfl _ _)).mpr (joined_one φ₁ φ₀ _ _
        ((congrArg (Relation.EqvGen IsNextPoint _) (markAt_rfl _ _)).mp (r₁ [a, b] c [] rfl)))) hc
    have r₃ := rowJoined_of_layer _ _ _ _ r₂ fun b' e' a' hc => joined_vert φ₀ _ _
      ((congrArg (Relation.EqvGen IsNextPoint _) (markAt_rfl _ _)).mpr (joined_zero φ₀ _ _
        ((congrArg (Relation.EqvGen IsNextPoint _) (markAt_rfl _ _)).mp
          (r₂ [a, b, c, opp c, d] e [] rfl)))) hc
    have r₄ := rowJoined_of_layer _ _ _ _ r₃ fun b' e' a' hc => by
      exact absurd hc (by simp [pieceCod])
    have r₅ := rowJoined_of_layer _ _ _ _ r₄ fun b' e' a' hc => by
      exact absurd hc (by simp [pieceCod])
    have r₆ := rowJoined_of_layer _ _ _ _ r₅ fun b' e' a' hc => joined_vert φ₃ _ _
      ((congrArg (Relation.EqvGen IsNextPoint _) (markAt_rfl _ _)).mpr (joined_three φ₃ _ _
        ((congrArg (Relation.EqvGen IsNextPoint _) (markAt_rfl _ _)).mp
          (r₅ [a, b, d] f [opp a] rfl)))) hc
    have r₇ := rowJoined_of_layer _ _ _ _ r₆ fun b' e' a' hc => by
      exact absurd hc (by simp [pieceCod])
    have r₈ := rowJoined_of_layer _ _ _ _ r₇ fun b' e' a' hc => by
      exact absurd hc (by simp [pieceCod])
    have r₉ := rowJoined_of_layer _ _ _ _ r₈ fun b' e' a' hc => by
      exact absurd hc (by simp [pieceCod])
    exact .layer _ _ _ _ r₀ (.layer _ _ _ _ r₁ (.layer _ _ _ _ r₂ (.layer _ _ _ _ r₃
      (.layer _ _ _ _ r₄ (.layer _ _ _ _ r₅ (.layer _ _ _ _ r₆ (.layer _ _ _ _ r₇
        (.layer _ _ _ _ r₈ (.layer _ _ _ _ r₉ (partJoined_id _ _))))))))))
  have h := key Q.before Q.edge Q.after Q.lower Q.upper (Eq.trans ?_ hQ.symm)
  · rwa [Category.id_comp] at h
  · simp only [tetraDrawing, Category.assoc, Category.comp_id]

/-- The drawing has only vertices with three ends and turning points. -/
theorem isTrivalent_tetraDrawing :
    IsTrivalent ((tetraDrawing φ₂ φ₁ φ₀ φ₃).lower ≫ (tetraDrawing φ₂ φ₁ φ₀ φ₃).upper) := by
  have hv : ∀ (p q : List (C × Bool)) {x y z : C × Bool} (φ : 𝟙_ C ⟶ rowOf [x, y, z]),
      IsTrivalent (vert p φ q) := fun p q x y z φ =>
    (congrArg IsTrivalent (map_vertexLayer_eq p q _ φ)).mp
      (((IsTrivalent.vertex x y z φ).right q).left p)
  have ht : ∀ (p q : List (C × Bool)) (e : C × Bool), IsTrivalent (top p e q) := fun p q e =>
    (congrArg IsTrivalent (map_capRight_eq p q e)).mp
      (((IsTrivalent.highest e.1 e.2).right q).left p)
  refine .comp (.comp (hv [] [] φ₂) (.comp (hv _ [] φ₁) (.comp (hv _ [] φ₀) (.comp (ht [a, b] _ c)
    (.comp (ht [a, b, d] _ e) (.comp (hv _ [opp a] φ₃) (.comp (ht [a, b, d] _ f)
      (.comp (ht [a, b] _ d) (ht [a] _ b))))))))) (ht [] [] a)

/-- The colours of the drawing are those of the six edges. -/
theorem isColouredBy_tetraDrawing {A : ObjectProperty C} (ha : A a.1) (hb : A b.1) (hc : A c.1)
    (hd : A d.1) (he : A e.1) (hf : A f.1) : (tetraDrawing φ₂ φ₁ φ₀ φ₃).IsColouredBy A := by
  have hl : ∀ {r₀ r p q : List (C × Bool)} {x : DrawingPiece (id : C → C) Empty}
      (h₀ : p ++ (pieceDom (graphCoupons C) x ++ q) = r₀)
      (h₁ : p ++ (pieceCod (graphCoupons C) x ++ q) = r), (∀ i ∈ r₀, A i.1) → (∀ i ∈ r, A i.1) →
        ¬ HasColoredRow (fun X => ¬ A X) (drawingLayer (graphCoupons C) p x q r₀ r h₀ h₁) := by
    intro r₀ r p q x h₀ h₁ hr₀ hr h
    obtain ⟨i, hi, hA⟩ | ⟨i, hi, hA⟩ := (hasColoredRow_map_of _).1 h
    · exact hA (hr₀ i hi)
    · exact hA (hr i hi)
  have hc' : ∀ {r s t : List (C × Bool)} (m : drawingRow (graphCoupons C) r ⟶
      drawingRow (graphCoupons C) s) (n : drawingRow (graphCoupons C) s ⟶
      drawingRow (graphCoupons C) t), ¬ HasColoredRow (fun X => ¬ A X) m →
        ¬ HasColoredRow (fun X => ¬ A X) n → ¬ HasColoredRow (fun X => ¬ A X) (m ≫ n) :=
    fun m n hm hn h => ((hasColoredRow_comp m n).1 h).elim hm hn
  intro r s t h i hi
  by_contra hA
  refine absurd (⟨r, s, t, h.symm, i, hi, hA⟩ : HasColoredRow (fun X => ¬ A X)
    ((tetraDrawing φ₂ φ₁ φ₀ φ₃).lower ≫ (tetraDrawing φ₂ φ₁ φ₀ φ₃).upper)) ?_
  refine hc' _ _ (hc' _ _ (hl rfl rfl ?_ ?_) (hc' _ _ (hl rfl rfl ?_ ?_) (hc' _ _ (hl rfl rfl ?_ ?_)
    (hc' _ _ (hl rfl rfl ?_ ?_) (hc' _ _ (hl rfl rfl ?_ ?_) (hc' _ _ (hl rfl rfl ?_ ?_)
      (hc' _ _ (hl rfl rfl ?_ ?_) (hc' _ _ (hl rfl rfl ?_ ?_) (hl rfl rfl ?_ ?_)))))))))
    (hl (p := []) (q := []) (x := .inr (.inl (a.1, a.2, true))) rfl rfl ?_ ?_) <;>
    simp [pieceDom, pieceCod, ha, hb, hc, hd, he, hf]

end Tetrahedron

section Labelling

/-- A highest point between the strands `p` and `q` with the ends `e` and `e'`. -/
abbrev topOf (p : List (C × Bool)) {e e' : C × Bool} (h : e' = opp e) (q : List (C × Bool)) :
    drawingRow (graphCoupons C) (p ++ e :: e' :: q) ⟶ drawingRow (graphCoupons C) (p ++ q) :=
  drawingLayer (graphCoupons C) p (.inr (.inl (e.1, e.2, true))) q _ _ (by rw [h]; rfl) rfl

/-- The drawing of a tetrahedron with the other ends of its edges given separately. -/
def tetraDrawingOf {a b c d e f a' b' c' d' e' f' : C × Bool} (ha : a' = opp a) (hb : b' = opp b)
    (hc : c' = opp c) (hd : d' = opp d) (he : e' = opp e) (hf : f' = opp f)
    (φ₂ : 𝟙_ C ⟶ rowOf [a, b, c]) (φ₁ : 𝟙_ C ⟶ rowOf [c', d, e]) (φ₀ : 𝟙_ C ⟶ rowOf [e', f, a'])
    (φ₃ : 𝟙_ C ⟶ rowOf [f', d', b']) : MarkedDrawing C where
  before := []
  edge := a
  after := [a']
  lower :=
    vert [] φ₂ [] ≫ vert [a, b, c] φ₁ [] ≫ vert [a, b, c, c', d, e] φ₀ [] ≫
    topOf [a, b] hc [d, e, e', f, a'] ≫ topOf [a, b, d] he [f, a'] ≫
    vert [a, b, d, f] φ₃ [a'] ≫ topOf [a, b, d] hf [d', b', a'] ≫
    topOf [a, b] hd [b', a'] ≫ topOf [a] hb [a']
  upper := topOf [] ha []

/-- The drawing is trivalent and connected, and its colours are those of the six edges. -/
theorem isTrivalent_and_joined_tetraDrawingOf {a b c d e f a' b' c' d' e' f' : C × Bool}
    (ha : a' = opp a) (hb : b' = opp b) (hc : c' = opp c) (hd : d' = opp d) (he : e' = opp e)
    (hf : f' = opp f) (φ₂ : 𝟙_ C ⟶ rowOf [a, b, c]) (φ₁ : 𝟙_ C ⟶ rowOf [c', d, e])
    (φ₀ : 𝟙_ C ⟶ rowOf [e', f, a']) (φ₃ : 𝟙_ C ⟶ rowOf [f', d', b']) {T : MarkedDrawing C}
    (hT : T = tetraDrawingOf ha hb hc hd he hf φ₂ φ₁ φ₀ φ₃) :
    IsTrivalent (T.lower ≫ T.upper) ∧
    (∀ Q : MarkedDrawing C, Q.lower ≫ Q.upper = T.lower ≫ T.upper →
      Relation.EqvGen IsNextPoint T Q) ∧
    ∀ A : ObjectProperty C, A a.1 → A b.1 → A c.1 → A d.1 → A e.1 → A f.1 → T.IsColouredBy A := by
  subst ha hb hc hd he hf hT
  exact ⟨isTrivalent_tetraDrawing φ₂ φ₁ φ₀ φ₃, joined_tetraDrawing φ₂ φ₁ φ₀ φ₃,
    fun A => isColouredBy_tetraDrawing φ₂ φ₁ φ₀ φ₃⟩

open TetrahedralLabelling

variable (L : TetrahedralLabelling C) (x : ∀ τ, L.multiplicitySpace τ)

/-- The drawing of the graph of a labelled tetrahedron. -/
theorem tetrahedralGraph_eq : L.tetrahedralGraph x = tetraDrawingOf
    (L.edgeEnd_symm 2 0 (by decide)) (L.edgeEnd_symm 2 3 (by decide))
    (L.edgeEnd_symm 2 1 (by decide)) (L.edgeEnd_symm 1 3 (by decide))
    (L.edgeEnd_symm 1 0 (by decide)) (L.edgeEnd_symm 0 3 (by decide)) (x (frame 2)) (x (frame 1))
    (x (frame 0)) (x (frame 3)) := rfl

end Labelling

end FurtherProofs
