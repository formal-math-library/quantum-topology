/-
Trivalent-ambidextrous pairs and trivalent graphs on the sphere.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.TrivalentCut

/-!
# Cuts of trivalent graphs

A coloured graph on the sphere is cut open at points of its edges. For a trivalent-ambidextrous
pair `(A, d)` and a graph with colours in `A`, the cuts at two points that are joined along edges
and through vertices with three ends give the same number
(`IsTrivalentAmbidextrous.cutValue_eq`). So a connected trivalent graph with colours in `A` has one
number, though the law of the pair is stated for the graphs with two vertices only: two strands
that meet at a vertex are cut together, which leaves the vertex and the rest of the graph.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace FurtherTheory

open PivotalCategoryB TensorCat GraphCut

variable {C : Type u}

/-- The row `p ++ (c ++ q)`, split at a strand of its middle part `c`. -/
theorem GraphCut.among_eq {p c q b a : List (C × Bool)} {e : C × Bool} (h : c = b ++ e :: a) :
    p ++ (c ++ q) = (p ++ b) ++ e :: (a ++ q) := by
  simp [h]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The drawing `f ≫ g` with its marked point on the strand `e` of the row between its two parts. -/
def markAt {r b a : List (C × Bool)} {e : C × Bool} (h : r = b ++ e :: a)
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r)
    (g : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) []) : MarkedDrawing C where
  before := b
  edge := e
  after := a
  lower := f ≫ eqToHom (congrArg (drawingRow (graphCoupons C)) h)
  upper := eqToHom (congrArg (drawingRow (graphCoupons C)) h.symm) ≫ g

/-- The drawing of `markAt`. -/
theorem markAt_lower_comp_upper {r b a : List (C × Bool)} {e : C × Bool} (h : r = b ++ e :: a)
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r)
    (g : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) []) :
    (markAt h f g).lower ≫ (markAt h f g).upper = f ≫ g := by
  subst h
  simp [markAt]

/-- Two points of a drawing follow each other on its graph: along a strand, past a part of the
drawing on its left or on its right, or from one end of a vertex with three ends or of a turning
point to another end of it. -/
inductive IsNextPoint : MarkedDrawing C → MarkedDrawing C → Prop
  | left {b b' a : List (C × Bool)} {e : C × Bool}
      (m : drawingRow (graphCoupons C) b ⟶ drawingRow (graphCoupons C) b')
      (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (b ++ e :: a))
      (g : drawingRow (graphCoupons C) (b' ++ e :: a) ⟶ drawingRow (graphCoupons C) []) :
      IsNextPoint ⟨b, e, a, f, (rightStrands (e :: a)).map m ≫ g⟩
        ⟨b', e, a, f ≫ (rightStrands (e :: a)).map m, g⟩
  | right {b a a' : List (C × Bool)} {e : C × Bool}
      (m : drawingRow (graphCoupons C) a ⟶ drawingRow (graphCoupons C) a')
      (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (b ++ e :: a))
      (g : drawingRow (graphCoupons C) (b ++ e :: a') ⟶ drawingRow (graphCoupons C) []) :
      IsNextPoint ⟨b, e, a, f, (leftStrands b).map ((leftStrands [e]).map m) ≫ g⟩
        ⟨b, e, a', f ≫ (leftStrands b).map ((leftStrands [e]).map m), g⟩
  | vertex {p q : List (C × Bool)} {x y z : C × Bool} (φ : 𝟙_ C ⟶ rowOf [x, y, z])
      (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (p ++ q))
      (g : drawingRow (graphCoupons C) (p ++ ([x, y, z] ++ q)) ⟶ drawingRow (graphCoupons C) [])
      {b a b' a' : List (C × Bool)} {e e' : C × Bool} (h : [x, y, z] = b ++ e :: a)
      (h' : [x, y, z] = b' ++ e' :: a') :
      IsNextPoint
        (markAt (among_eq h) (f ≫ (leftStrands p).map ((rightStrands q).map
          (vertexLayer (graphCoupons C) [x, y, z] φ))) g)
        (markAt (among_eq h') (f ≫ (leftStrands p).map ((rightStrands q).map
          (vertexLayer (graphCoupons C) [x, y, z] φ))) g)
  | lowest {p q : List (C × Bool)} (x : C) (s : Bool)
      (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (p ++ q))
      (g : drawingRow (graphCoupons C) (p ++ ([(x, s), (x, !s)] ++ q)) ⟶
        drawingRow (graphCoupons C) []) :
      IsNextPoint
        (markAt (among_eq (b := []) rfl) (f ≫ (leftStrands p).map ((rightStrands q).map
          (cupRight (graphCoupons C) x s))) g)
        (markAt (among_eq (b := [(x, s)]) rfl) (f ≫ (leftStrands p).map ((rightStrands q).map
          (cupRight (graphCoupons C) x s))) g)
  | highest {p q : List (C × Bool)} (x : C) (s : Bool)
      (f : drawingRow (graphCoupons C) [] ⟶
        drawingRow (graphCoupons C) (p ++ ([(x, s), (x, !s)] ++ q)))
      (g : drawingRow (graphCoupons C) (p ++ q) ⟶ drawingRow (graphCoupons C) []) :
      IsNextPoint
        (markAt (among_eq (b := []) rfl) f ((leftStrands p).map ((rightStrands q).map
          (capRight (graphCoupons C) x s)) ≫ g))
        (markAt (among_eq (b := [(x, s)]) rfl) f ((leftStrands p).map ((rightStrands q).map
          (capRight (graphCoupons C) x s)) ≫ g))

/-- Points that follow each other are points of the same drawing. -/
theorem IsNextPoint.lower_comp_upper {P P' : MarkedDrawing C} (h : IsNextPoint P P') :
    P.lower ≫ P.upper = P'.lower ≫ P'.upper := by
  cases h with
  | left m f g => exact (Category.assoc _ _ _).symm
  | right m f g => exact (Category.assoc _ _ _).symm
  | vertex φ f g h h' => rw [markAt_lower_comp_upper, markAt_lower_comp_upper]
  | lowest x s f g => rw [markAt_lower_comp_upper, markAt_lower_comp_upper]
  | highest x s f g => rw [markAt_lower_comp_upper, markAt_lower_comp_upper]

variable {k : Type w} [Field k] [PivotalCategoryB C] [Preadditive C] [Linear k C]

/-- The number of a cut, from the endomorphism of the row. -/
theorem cutValue_markAt (d : C → k) {r b a : List (C × Bool)} {e : C × Bool} (h : r = b ++ e :: a)
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) r)
    (g : drawingRow (graphCoupons C) r ⟶ drawingRow (graphCoupons C) []) :
    (markAt h f g).cutValue k d = d e.1 * endScalar k (cutRow b e a
      (eqToHom (congrArg rowOf h.symm) ≫
        ((denote (graphCoupons C)).map g ≫ (denote (graphCoupons C)).map f) ≫
          eqToHom (congrArg rowOf h))) := by
  subst h
  refine congrArg (fun t => d e.1 * endScalar k t)
    ((cutEnd_eq_cutRow _).trans (congrArg (cutRow b e a) ?_))
  have h₁ : (markAt (e := e) (b := b) (a := a) rfl f g).upper = g := Category.id_comp g
  have h₂ : (markAt (e := e) (b := b) (a := a) rfl f g).lower = f := Category.comp_id f
  exact (congrArg₂ (fun s t => (denote (graphCoupons C)).map s ≫ (denote (graphCoupons C)).map t)
    h₁ h₂).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The ends above a part `m` that has no ends below give the same number. -/
theorem GraphCut.HasEqualCuts.exists_cutValue {d : C → k} {p c q : List (C × Bool)}
    (hc : HasEqualCuts k d c) (m : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) c)
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (p ++ q))
    (g : drawingRow (graphCoupons C) (p ++ (c ++ q)) ⟶ drawingRow (graphCoupons C) []) :
    ∃ N : k, ∀ (b : List (C × Bool)) (e : C × Bool) (a : List (C × Bool)) (h : c = b ++ e :: a),
      (markAt (among_eq h) (f ≫ (leftStrands p).map ((rightStrands q).map m)) g).cutValue k d =
        N := by
  let G : rowOf (p ++ (c ++ q)) ⟶ rowOf (p ++ ([] ++ q)) :=
    (denote (graphCoupons C)).map g ≫ (denote (graphCoupons C)).map f
  obtain ⟨N, hN⟩ := hc (closeRightRow (a' := []) q (closeLeftRow p G))
    ((denote (graphCoupons C)).map m)
  refine ⟨N, fun b e a h => ?_⟩
  rw [cutValue_markAt, ← hN b e a h]
  refine congrArg (fun t => d e.1 * endScalar k t) ?_
  refine (cutRow_among h (among_eq h).symm _).trans (congrArg (fun t => cutRow b e a
    (eqToHom (congrArg rowOf h.symm) ≫ t ≫ eqToHom (congrArg rowOf h))) ?_)
  refine Eq.trans ?_ (close_comp_right p q ((denote (graphCoupons C)).map m) G)
  refine congrArg (fun t => closeRightRow q (closeLeftRow p t)) ?_
  refine (congrArg (fun t => (denote (graphCoupons C)).map g ≫ t)
    ((denote (graphCoupons C)).map_comp f _)).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (G ≫ ·) (map_among p q m)

/-- The ends below a part `m` that has no ends above give the same number. -/
theorem GraphCut.HasEqualCuts.exists_cutValue_below {d : C → k} {p c q : List (C × Bool)}
    (hc : HasEqualCuts k d c) (m : drawingRow (graphCoupons C) c ⟶ drawingRow (graphCoupons C) [])
    (f : drawingRow (graphCoupons C) [] ⟶ drawingRow (graphCoupons C) (p ++ (c ++ q)))
    (g : drawingRow (graphCoupons C) (p ++ q) ⟶ drawingRow (graphCoupons C) []) :
    ∃ N : k, ∀ (b : List (C × Bool)) (e : C × Bool) (a : List (C × Bool)) (h : c = b ++ e :: a),
      (markAt (among_eq h) f ((leftStrands p).map ((rightStrands q).map m) ≫ g)).cutValue k d =
        N := by
  let G : rowOf (p ++ ([] ++ q)) ⟶ rowOf (p ++ (c ++ q)) :=
    (denote (graphCoupons C)).map g ≫ (denote (graphCoupons C)).map f
  obtain ⟨N, hN⟩ := hc ((denote (graphCoupons C)).map m)
    (closeRightRow (a := []) q (closeLeftRow p G))
  refine ⟨N, fun b e a h => ?_⟩
  rw [cutValue_markAt, ← hN b e a h]
  refine congrArg (fun t => d e.1 * endScalar k t) ?_
  refine (cutRow_among h (among_eq h).symm _).trans (congrArg (fun t => cutRow b e a
    (eqToHom (congrArg rowOf h.symm) ≫ t ≫ eqToHom (congrArg rowOf h))) ?_)
  refine Eq.trans ?_ (close_comp_left p q ((denote (graphCoupons C)).map m) G)
  refine congrArg (fun t => closeRightRow q (closeLeftRow p t)) ?_
  refine (congrArg (fun t => t ≫ (denote (graphCoupons C)).map f)
    ((denote (graphCoupons C)).map_comp _ g)).trans ((Category.assoc _ _ _).trans ?_)
  exact congrArg (· ≫ G) (map_among p q m)

variable [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C} {d : C → k}

/-- The cuts at points that follow each other on a graph with colours in `A` give the same
number. -/
theorem IsTrivalentAmbidextrous.cutValue_eq_of_isNextPoint (h : IsTrivalentAmbidextrous k A d)
    {P P' : MarkedDrawing C} (hP : P.IsColouredBy A) (hPP' : IsNextPoint P P') :
    P.cutValue k d = P'.cutValue k d := by
  cases hPP' with
  | @left b b' a e m f g =>
    refine congrArg (fun t => d e.1 * endScalar k t) ?_
    refine (cutEnd_eq_cutRow (.mk b e a f _)).trans
      (Eq.trans ?_ (cutEnd_eq_cutRow (.mk b' e a _ g)).symm)
    refine Eq.trans ?_ ((cutRow_left m ((denote (graphCoupons C)).map g ≫
      (denote (graphCoupons C)).map f)).trans ?_)
    · refine congrArg (cutRow b e a) ?_
      exact (congrArg (· ≫ (denote (graphCoupons C)).map f)
        ((denote (graphCoupons C)).map_comp _ g)).trans (Category.assoc _ _ _)
    · refine congrArg (cutRow b' e a) ?_
      exact (Category.assoc _ _ _).trans (congrArg ((denote (graphCoupons C)).map g ≫ ·)
        ((denote (graphCoupons C)).map_comp f _).symm)
  | @right b a a' e m f g =>
    refine congrArg (fun t => d e.1 * endScalar k t) ?_
    refine (cutEnd_eq_cutRow (.mk b e a f _)).trans
      (Eq.trans ?_ (cutEnd_eq_cutRow (.mk b e a' _ g)).symm)
    refine Eq.trans ?_ ((cutRow_right m ((denote (graphCoupons C)).map g ≫
      (denote (graphCoupons C)).map f)).trans ?_)
    · refine congrArg (cutRow b e a) ?_
      exact (congrArg (· ≫ (denote (graphCoupons C)).map f)
        ((denote (graphCoupons C)).map_comp _ g)).trans (Category.assoc _ _ _)
    · refine congrArg (cutRow b e a') ?_
      exact (Category.assoc _ _ _).trans (congrArg ((denote (graphCoupons C)).map g ≫ ·)
        ((denote (graphCoupons C)).map_comp f _).symm)
  | @vertex p q x y z φ f g b a b' a' e e' h₁ h₂ =>
    have hA := hP _ _ _ (markAt_lower_comp_upper (among_eq h₁) _ g).symm
    obtain ⟨N, hN⟩ := GraphCut.HasEqualCuts.exists_cutValue (p := p) (q := q)
      (h.hasEqualCuts (hA x (by simp)) (hA y (by simp)) (hA z (by simp))) _ f g
    exact (hN b e a h₁).trans (hN b' e' a' h₂).symm
  | @lowest p q x s f g =>
    have hA := hP _ _ _ (markAt_lower_comp_upper (among_eq (b := []) rfl) _ g).symm (x, s) (by simp)
    obtain ⟨N, hN⟩ := GraphCut.HasEqualCuts.exists_cutValue (p := p) (q := q)
      (hasEqualCuts_strand d s (h.isSimple x hA) (h.isSimple _ (h.rightDual_mem x hA))) _ f g
    exact (hN [] (x, s) [(x, !s)] rfl).trans (hN [(x, s)] (x, !s) [] rfl).symm
  | @highest p q x s f g =>
    have hA := hP _ _ _ (markAt_lower_comp_upper (among_eq (b := []) rfl) f _).symm (x, s) (by simp)
    obtain ⟨N, hN⟩ := GraphCut.HasEqualCuts.exists_cutValue_below (p := p) (q := q)
      (hasEqualCuts_strand d s (h.isSimple x hA) (h.isSimple _ (h.rightDual_mem x hA))) _ f g
    exact (hN [] (x, s) [(x, !s)] rfl).trans (hN [(x, s)] (x, !s) [] rfl).symm

/-- A trivalent-ambidextrous pair gives one number at all the points of a graph with colours in
`A` that are joined along edges and through vertices with three ends. -/
theorem IsTrivalentAmbidextrous.cutValue_eq (h : IsTrivalentAmbidextrous k A d)
    {P P' : MarkedDrawing C} (hP : P.IsColouredBy A) (hPP' : Relation.EqvGen IsNextPoint P P') :
    P.cutValue k d = P'.cutValue k d := by
  suffices P.lower ≫ P.upper = P'.lower ≫ P'.upper ∧
      (P.IsColouredBy A → P.cutValue k d = P'.cutValue k d) from this.2 hP
  clear hP
  induction hPP' with
  | rel P P' hPP' => exact ⟨hPP'.lower_comp_upper, fun hP => h.cutValue_eq_of_isNextPoint hP hPP'⟩
  | refl P => exact ⟨rfl, fun _ => rfl⟩
  | symm P P' _ ih =>
    refine ⟨ih.1.symm, fun hP' => (ih.2 fun r f g hfg => hP' r f g (hfg.trans ih.1)).symm⟩
  | trans P P' P'' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hP => (ih.2 hP).trans (ih'.2 fun r f g hfg => hP r f g ?_)⟩
    exact hfg.trans ih.1.symm

end FurtherTheory
