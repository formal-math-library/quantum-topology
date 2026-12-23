/-
Reduced Khovanov homology is an invariant of knots, over any commutative ring.
-/
import Canon.Diagram.NumberedDiagram
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.NumberedChain
import Canon.Lemmas.Khovanov.BatsonSeedSplitting
import Canon.Lemmas.Khovanov.Basepoint.Moves
import Canon.Lemmas.Khovanov.RankTwoMoves
import Canon.Lemmas.Khovanov.ReducedAnnular
import Canon.Lemmas.Lee.TrackedMove

/-!
# The reduced Khovanov homology of a knot

Every relabelling and every Reidemeister move has a pair of corresponding arcs outside the move,
and with weight one on them the weighted cubes are equivalent; so the reduced homologies at these
arcs are isomorphic.  On a code of a knot all arcs lie on one component, so their reduced
homologies are isomorphic.  Hence the reduced Khovanov homology of a knot does not depend on the
diagram or on the marked point, in every bidegree and over every commutative ring.

## Main results

* `KhovanovB.exists_reducedEquiv_of_isOrientedMove`: one move.
* `KhovanovB.nonempty_reducedHomology_equiv_of_isDiagramOfSphere`: the invariance.
* `KhovanovB.finrank_reducedHomology_eq_of_isDiagramOfSphere`,
  `KhovanovB.finrank_reducedDiagonal_eq_of_isDiagramOfSphere`: the dimensions in a bidegree and
  along a diagonal.
-/

open scoped Manifold DirectSum
open Metric

namespace KhovanovB

open Diagram Diagram.PD Function WeightedCube CircleWeight CubeFace KhovanovR3 RankTwo
open ReidemeisterII (Gen)

universe u

variable {R : Type u} [CommRing R] {X Y Z : Σ D : PD, D.Orientation}

/-- The reduced homologies of two oriented codes with marked arcs agree in every bidegree. -/
def ReducedEquiv (R : Type u) [CommRing R] (X Y : Σ D : PD, D.Orientation) (x : X.1.Edge)
    (y : Y.1.Edge) : Prop :=
  ∀ h q : ℤ, Nonempty (reducedHomology R X.1 X.2 x h q ≃ₗ[R] reducedHomology R Y.1 Y.2 y h q)

/-- The relation is symmetric. -/
theorem ReducedEquiv.symm {x : X.1.Edge} {y : Y.1.Edge} (e : ReducedEquiv R X Y x y) :
    ReducedEquiv R Y X y x := fun h q => (e h q).map LinearEquiv.symm

/-- The relation is transitive. -/
theorem ReducedEquiv.trans {x : X.1.Edge} {y : Y.1.Edge} {z : Z.1.Edge}
    (e : ReducedEquiv R X Y x y) (e' : ReducedEquiv R Y Z y z) : ReducedEquiv R X Z x z :=
  fun h q => Nonempty.map2 LinearEquiv.trans (e h q) (e' h q)

/-- An equivalence of weighted cubes with the shifts of the two orientations. -/
theorem reducedEquiv_of_planarEquiv {x : X.1.Edge} {y : Y.1.Edge}
    (e : PlanarEquiv R Y.1 (Pi.single y 1) (heightShift Y) (-degreeShift Y) X.1 (Pi.single x 1)
      (heightShift X) (-degreeShift X)) :
    ReducedEquiv R X Y x y := by
  intro h q
  refine (nonempty_reducedBracketHomology_equiv_of_planarEquiv e ?_ ?_).map LinearEquiv.symm
  · simp only [heightShift]
    ring
  · simp only [degreeShift]
    ring

/-- The weight of a marked arc on the circles of a relabelled code. -/
theorem circleWeight_single_relabel {D D' : PD} {ξ : D.Edge → D'.Edge} {s : D.State}
    {s' : D'.State} (hker : ∀ z₁ z₂, D.circleOf s z₁ = D.circleOf s z₂ ↔
      D'.circleOf s' (ξ z₁) = D'.circleOf s' (ξ z₂)) (x z : D.Edge) :
    circleWeight (D'.circleOf s') (Pi.single (ξ x) 1) (D'.circleOf s' (ξ z)) =
      circleWeight (D.circleOf s) (Pi.single x 1) (D.circleOf s z) := by
  show markWeight D' (ξ x) s' (D'.circleOf s' (ξ z)) = markWeight D x s (D.circleOf s z)
  rw [markWeight_eq, markWeight_eq]
  exact if_congr (hker x z).symm rfl rfl

/-- **A relabelling.** -/
theorem exists_reducedEquiv_of_isoCarrying (hiso : IsoCarrying X.1 Y.1 X.2.out Y.2.out)
    (x : X.1.Edge) : ∃ y : Y.1.Edge, ReducedEquiv R X Y x y := by
  have hp := hiso.card_filter_sign 1
  have hn := hiso.card_filter_sign (-1)
  obtain ⟨e, r, hvia, -⟩ := hiso.exists_isIsoVia
  refine ⟨hvia.edgeMap x, reducedEquiv_of_planarEquiv ?_⟩
  have e1 : heightShift Y = heightShift X := by simp only [heightShift, hn]
  have e2 : degreeShift Y = degreeShift X := by simp only [degreeShift, hn, hp]
  rw [e1, e2]
  exact planarEquiv_of_relabel (abs_circleWeight_single_le x)
    (abs_circleWeight_single_le (hvia.edgeMap x)) e hvia.edgeMap hvia.edgeMap_surjective
    hvia.circleOf_edgeMap_eq_iff (fun s c => hvia.circleOf_marked_cases s c)
    (fun s z => circleWeight_single_relabel (hvia.circleOf_edgeMap_eq_iff s) x z) _ _

/-- **A curl.**  Every arc of the code without the curl corresponds to an arc outside the loop. -/
theorem exists_reducedEquiv_of_addsOrientedCurl {ccw firstOver : Bool}
    (hmove : AddsOrientedCurl ccw firstOver X Y) (x : X.1.Edge) :
    ∃ y : Y.1.Edge, ReducedEquiv R X Y x y := by
  obtain ⟨d, hd, -, -, hE⟩ := hmove
  have hp := hE.card_filter_sign 1
  have hn := hE.card_filter_sign (-1)
  have hs := Y.1.sign_of_edge_eq_rot Y.2 d hd
  obtain ⟨f, r, hvia, -⟩ := hE
  obtain ⟨ext, φ, Z, hC, hφd, hφl, hφc, hne⟩ := exists_isCurl_of_erasesVia_relabelDart hd hvia
  obtain ⟨y, hyW, hy⟩ : ∃ y : Y.1.Edge, y ∉ ({Y.1.edgeOf d} : Set Y.1.Edge) ∧
      ∀ s, Y.1.circleOf (ext (!Y.1.isOver d) s) y =
        Y.1.circleOf (ext (!Y.1.isOver d) s) (φ x) := by
    rcases x with ⟨⟨a⟩⟩ | l
    · refine ⟨Y.1.edgeOf (relabelDart f r a), fun hW => ?_, fun s => (hφd s a).symm⟩
      have hκ : f a.1 ≠ d.1 := (hvia.2.2.1 d.1).1 (List.mem_singleton.2 rfl) a.1
      rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff (D := Y.1) (relabelDart f r a) d).1 hW
        with h1 | h1
      · exact hκ (congrArg Prod.fst h1).symm
      · have h2 : relabelDart f r a = Y.1.rot d := by rw [← hd, h1, Y.1.edge_edge]
        exact hκ (congrArg Prod.fst h2)
    · by_cases hl : l.val < Y.1.loops
      · exact ⟨Sum.inr ⟨l.val, hl⟩, fun hW => Sum.inr_ne_inl hW, fun s => by rw [hφl l hl]⟩
      · exact ⟨Y.1.edgeOf (Y.1.opp d), hne, fun s => (hφc l hl s).symm⟩
  refine ⟨y, reducedEquiv_of_planarEquiv ?_⟩
  have e1 : heightShift X - (if Y.1.isOver d then 1 else 0) = heightShift Y := by
    simp only [heightShift, hn, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_singleton, hs]
    cases Y.1.isOver d <;> simp
    ring
  have e2 : -degreeShift X + (if Y.1.isOver d then -2 else 1) = -degreeShift Y := by
    simp only [degreeShift, hn, hp, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_singleton, hs]
    cases Y.1.isOver d <;> simp <;> ring
  rw [← e1, ← e2]
  exact planarEquiv_of_curl (ψ := fun _ => x) hC (single_eq_zero_of_notMem hyW)
    (fun s z hz => by
      obtain rfl : z = y := by
        by_contra hzy
        exact hz (Pi.single_eq_of_ne hzy _)
      exact hy s)
    (fun s C => (congrFun (circleWeight_const_single x y s) C).symm)
    (abs_circleWeight_single_le y) _ _

/-- **A bigon.**  Every arc of the code without the bigon corresponds to an arc outside it. -/
theorem exists_reducedEquiv_of_addsOrientedBigon {parallel firstPositive : Bool}
    (hmove : AddsOrientedBigon parallel firstPositive X Y) (x : X.1.Edge) :
    ∃ y : Y.1.Edge, ReducedEquiv R X Y x y := by
  obtain ⟨a, b, hne, hab, hba, hoa, hob, -, -, hE⟩ := hmove
  have hover : Y.1.isOver a ≠ Y.1.isOver b := by
    rw [hoa, hob]
    exact Bool.noConfusion
  have hp := hE.card_filter_sign 1
  have hn := hE.card_filter_sign (-1)
  have hs := Y.1.sign_add_sign_of_bigon Y.2 a b hab hba hover
  obtain ⟨f, r, hvia, -⟩ := hE
  obtain ⟨u, hu, hcl, hinj⟩ := exists_bigon_representatives hne hvia
  have hcs : ([a.1, b.1] : List Y.1.Crossing).Nodup := by simp [hne]
  have hidx : ∀ l : Fin X.1.loops, ¬ l.val < Y.1.loops →
      l.val - Y.1.loops < Y.1.closedStrands [a.1, b.1] := fun l hl => by
    have h1 := hvia.1
    have h2 := l.isLt
    omega
  have hlt : ∀ i : Fin (Y.1.closedStrands [a.1, b.1]), Y.1.loops + i.val < X.1.loops := fun i => by
    have h1 := hvia.1
    have h2 := i.isLt
    omega
  have hrep := hvia.closed_representatives hcs (fun i => u ⟨Y.1.loops + i.val, hlt i⟩)
    (fun i w hw => by
      rcases hcl ⟨Y.1.loops + i.val, hlt i⟩ (Nat.le_add_right _ _) w
        ((componentOf_eq_iff_linked _ _ _).2 (Linked.symm hw)) with h1 | h1 <;> simp [h1])
    (fun i i' hl => Fin.ext (Nat.add_left_cancel (Fin.mk.inj
      (hinj ⟨Y.1.loops + i.val, hlt i⟩ ⟨Y.1.loops + i'.val, hlt i'⟩
        (Nat.le_add_right _ _) (Nat.le_add_right _ _) ((componentOf_eq_iff_linked _ _ _).2 hl)))))
  obtain ⟨a', b', W, A, B, ext, φ, hB, hF, hFa, hFb, hcases, hW, hφd, hφl, hφc, -⟩ :=
    exists_isBigon_face_of_erasesVia Y.1.isPlanar hne hab hba hover hvia _ hrep
  have hea : Y.1.edge a = Y.1.rot b := by rw [← hba, Y.1.edge_edge]
  have heb : Y.1.edge b = Y.1.rot a := by rw [← hab, Y.1.edge_edge]
  have hout : ∀ v : Y.1.Dart, v ≠ a → v ≠ Y.1.rot a → v ≠ b → v ≠ Y.1.rot b →
      Y.1.edgeOf v ∉ W := by
    intro v h1 h2 h3 h4 hv
    rcases hW _ hv with h5 | h5
    · rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff (D := Y.1) v a).1 h5 with h6 | h6
      · exact h1 h6.symm
      · exact h4 (by rw [← hea, h6, Y.1.edge_edge])
    · rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff (D := Y.1) v b).1 h5 with h6 | h6
      · exact h3 h6.symm
      · exact h2 (by rw [← heb, h6, Y.1.edge_edge])
  obtain ⟨y, hyW, hy⟩ : ∃ y : Y.1.Edge, y ∉ W ∧
      ∀ s, Y.1.circleOf (ext s) y = Y.1.circleOf (ext s) (φ x) := by
    rcases x with ⟨⟨c⟩⟩ | l
    · have hκa : f c.1 ≠ a.1 := (hvia.2.2.1 a.1).1 (by simp) c.1
      have hκb : f c.1 ≠ b.1 := (hvia.2.2.1 b.1).1 (by simp) c.1
      exact ⟨Y.1.edgeOf (relabelDart f r c), hout _ (fun e => hκa (congrArg Prod.fst e))
        (fun e => hκa (congrArg Prod.fst e :)) (fun e => hκb (congrArg Prod.fst e))
        (fun e => hκb (congrArg Prod.fst e :)), fun s => (hφd s c).symm⟩
    · by_cases hl : l.val < Y.1.loops
      · refine ⟨Sum.inr ⟨l.val, hl⟩, fun hx => ?_, fun s => by rw [hφl l hl]⟩
        rcases hW _ hx with h1 | h1 <;> exact Sum.inr_ne_inl h1
      · obtain ⟨h1, h2, h3, h4⟩ := hu l (Nat.le_of_not_lt hl)
        refine ⟨Y.1.edgeOf (u l), hout _ h1 h2 h3 h4, fun s => ?_⟩
        have hul : u ⟨Y.1.loops + (l.val - Y.1.loops), hlt ⟨_, hidx l hl⟩⟩ = u l :=
          congrArg u (Fin.ext (by show Y.1.loops + (l.val - Y.1.loops) = l.val; omega))
        have h5 := hφc l hl (hidx l hl) s
        rw [hul, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h3 h4,
          Equiv.swap_apply_of_ne_of_ne h1 h2] at h5
        exact h5.symm
  refine ⟨y, reducedEquiv_of_planarEquiv ?_⟩
  have hcard : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      (([a.1, b.1] : List Y.1.Crossing).toFinset.filter fun c' => Y.1.sign Y.2 c' = ε).card =
        1 := by
    intro ε hε
    rw [List.toFinset_cons, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.filter_insert, Finset.filter_singleton]
    rcases Y.1.sign_eq_one_or Y.2 a.1 with ha | ha <;>
      rcases Y.1.sign_eq_one_or Y.2 b.1 with hb | hb <;>
      rcases hε with rfl | rfl <;> rw [ha, hb] at hs <;> simp [ha, hb] at hs ⊢
  have e1 : heightShift X - 1 = heightShift Y := by
    rw [heightShift, heightShift, hn, hcard (-1) (Or.inr rfl)]
    push_cast
    ring
  have e2 : -degreeShift X - 1 = -degreeShift Y := by
    rw [degreeShift, degreeShift, hn, hp, hcard 1 (Or.inl rfl), hcard (-1) (Or.inr rfl)]
    push_cast
    ring
  rw [← e1, ← e2]
  exact planarEquiv_of_bigon (ψ := fun _ => x) hB hF hFa hFb hcases (single_eq_zero_of_notMem hyW)
    (fun s z hz => by
      obtain rfl : z = y := by
        by_contra hzy
        exact hz (Pi.single_eq_of_ne hzy _)
      exact hy s)
    (fun s C => (congrFun (circleWeight_const_single x y s) C).symm)
    (abs_circleWeight_single_le y) _ _

/-- **A triangle.**  Some arc outside the triangle has the same reduced homology as its image. -/
theorem exists_reducedEquiv_of_flipsOrientedTriangle {tm tb mb : Bool}
    (hmove : FlipsOrientedTriangle tm tb mb X Y) :
    ∃ (x : X.1.Edge) (y : Y.1.Edge), ReducedEquiv R X Y x y := by
  have hp := card_filter_sign_eq_of_isOrientedMove_triangle (τ := (tm, tb, mb)) (X := X) (Y := Y)
    hmove 1
  have hn := card_filter_sign_eq_of_isOrientedMove_triangle (τ := (tm, tb, mb)) (X := X) (Y := Y)
    hmove (-1)
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, hoa, hoc, -, -, -, hiso⟩ :=
    flipsOrientedTriangle_iff.1 hmove
  have hov : ¬ (X.1.isOver a = X.1.isOver b ∧ X.1.isOver b = X.1.isOver c) := by
    rintro ⟨e1, e2⟩
    rw [← e1, hoa, hoc] at e2
    exact Bool.noConfusion e2
  obtain ⟨hl, e, r, hedge, hover, -⟩ := hiso
  have hT : IsTriangle X.1 a b c := ⟨hab, hbc, hac, h₁, h₂, h₃⟩
  have hiso : (X.1.conjEdge (X.1.trianglePerm a b c)).IsIsoVia Y.1 e r := ⟨hl, hedge, hover⟩
  have hF := isFlipVia_of_conjEdge hT rfl hiso
  have hfib : ∀ y₁ y₂, outerEdge X.1 a b c y₁ = outerEdge X.1 a b c y₂ ↔
      flipOuterEdge (a := a) (b := b) (c := c) hiso.dartEquiv hl y₁ =
        flipOuterEdge (D := X.1) hiso.dartEquiv hl y₂ := by
    rintro (⟨d₁, -⟩ | i) (⟨d₂, -⟩ | j)
    · dsimp only [outerEdge, flipOuterEdge, Sum.elim]
      rw [ReidemeisterII.edgeOf_eq_edgeOf_iff, ReidemeisterII.edgeOf_eq_edgeOf_iff]
      refine or_congr (hiso.dartEquiv.injective.eq_iff.trans
        (X.1.trianglePerm a b c).injective.eq_iff).symm ?_
      rw [hF.edge, KhovanovR3.flipEdge, trianglePerm_trianglePerm hT]
      exact (hiso.dartEquiv.injective.eq_iff.trans
        (X.1.trianglePerm a b c).injective.eq_iff).symm
    · exact iff_of_false Sum.inl_ne_inr Sum.inl_ne_inr
    · exact iff_of_false Sum.inr_ne_inl Sum.inr_ne_inl
    · dsimp only [outerEdge, flipOuterEdge, Sum.elim]
      exact Sum.inr_injective.eq_iff.trans
        ((Fin.cast_injective hl).eq_iff.symm.trans Sum.inr_injective.eq_iff.symm)
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : X.1.Dart, ¬ IsInner a b c d₀ := by
    by_cases h : IsInner a b c a
    · exact ⟨X.1.opp a, not_isInner_opp hT h⟩
    · exact ⟨a, h⟩
  let y₀ : { d : X.1.Dart // ¬ IsInner a b c d } ⊕ Fin X.1.loops := Sum.inl ⟨d₀, hd₀⟩
  have hV : outerEdge X.1 a b c y₀ ∉ innerEdges X.1 a b c := by
    rintro ⟨d', hd', he⟩
    rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff d₀ d').1 he with rfl | rfl
    · exact hd₀ hd'
    · exact hd₀ ((isInner_edge_iff hT d₀).1 hd')
  have hW : flipOuterEdge (D := X.1) hiso.dartEquiv hl y₀ ∉ innerEdges Y.1
      (hiso.dartEquiv (X.1.opp a)) (hiso.dartEquiv (X.1.opp b))
        (hiso.dartEquiv (X.1.opp c)) := by
    rintro ⟨d', hd', he⟩
    rcases (ReidemeisterII.edgeOf_eq_edgeOf_iff _ d').1 he with rfl | rfl
    · exact hd₀ ((hF.isInner_iff hT d₀).1 hd')
    · have e' : Y.1.edge (hiso.dartEquiv (X.1.trianglePerm a b c d₀)) =
          hiso.dartEquiv (X.1.trianglePerm a b c (X.1.edge d₀)) := by
        rw [hF.edge, KhovanovR3.flipEdge, trianglePerm_trianglePerm hT]
      rw [e'] at hd'
      exact hd₀ ((isInner_edge_iff hT d₀).1 ((hF.isInner_iff hT _).1 hd'))
  refine ⟨outerEdge X.1 a b c y₀, flipOuterEdge (D := X.1) hiso.dartEquiv hl y₀,
    reducedEquiv_of_planarEquiv ?_⟩
  have e1 : heightShift Y = heightShift X := by simp only [heightShift, hn]
  have e2 : degreeShift Y = degreeShift X := by simp only [degreeShift, hn, hp]
  rw [e1, e2]
  refine planarEquiv_of_triangle hT hF hl hov hfib (single_eq_zero_of_notMem hV)
    (single_eq_zero_of_notMem hW) (fun z => ?_) (abs_circleWeight_single_le _)
    (abs_circleWeight_single_le _) _ _
  by_cases hz : outerEdge X.1 a b c z = outerEdge X.1 a b c y₀
  · rw [(hfib z y₀).1 hz, hz, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hz, Pi.single_eq_of_ne fun hc => hz ((hfib z y₀).2 hc)]

/-- **A Reidemeister move.**  Some pair of marked arcs has isomorphic reduced homologies. -/
theorem exists_reducedEquiv_of_isOrientedMove
    {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool} (h : IsOrientedMove τ X Y)
    (x : X.1.Edge) : ∃ (x' : X.1.Edge) (y : Y.1.Edge), ReducedEquiv R X Y x' y := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · exact ⟨x, exists_reducedEquiv_of_addsOrientedCurl h x⟩
  · exact ⟨x, exists_reducedEquiv_of_addsOrientedBigon h.addsOrientedBigon x⟩
  · exact exists_reducedEquiv_of_flipsOrientedTriangle h

/-- A labelled code with one label has one component. -/
theorem edgeComponent_eq (P : LabelledCode (Fin 1)) (a b : P.code.Edge) :
    P.code.edgeComponent a = P.code.edgeComponent b :=
  P.label_injective (Subsingleton.elim _ _)

/-- On codes of knots one pair of arcs is as good as all. -/
theorem reducedEquiv_of_exists {P Q : LabelledCode (Fin 1)} {x₀ : P.code.Edge}
    {y₀ : Q.code.Edge} (e : ReducedEquiv R P.toOriented Q.toOriented x₀ y₀) (x : P.code.Edge)
    (y : Q.code.Edge) : ReducedEquiv R P.toOriented Q.toOriented x y := fun h q => by
  show Nonempty (reducedHomology R P.code P.orient x h q ≃ₗ[R]
    reducedHomology R Q.code Q.orient y h q)
  obtain ⟨e₁⟩ := nonempty_reducedHomology_equiv_of_edgeComponent R P.orient
    (edgeComponent_eq P x x₀) h q
  obtain ⟨e₂⟩ : Nonempty (reducedHomology R P.code P.orient x₀ h q ≃ₗ[R]
    reducedHomology R Q.code Q.orient y₀ h q) := e h q
  obtain ⟨e₃⟩ := nonempty_reducedHomology_equiv_of_edgeComponent R Q.orient
    (edgeComponent_eq Q y₀ y) h q
  exact ⟨(e₁.trans e₂).trans e₃⟩

/-- A tracked step of codes of knots keeps the reduced homology. -/
theorem reducedEquiv_of_isTrackedStep {P Q : LabelledCode (Fin 1)} (h : IsTrackedStep P Q)
    (x : P.code.Edge) (y : Q.code.Edge) : ReducedEquiv R P.toOriented Q.toOriented x y := by
  obtain ⟨-, -, -, hiso | ⟨τ, hm | hm⟩⟩ := h
  · obtain ⟨y₀, e⟩ := exists_reducedEquiv_of_isoCarrying (X := P.toOriented) (Y := Q.toOriented)
      (R := R) hiso.isoCarrying x
    exact reducedEquiv_of_exists e x y
  · obtain ⟨x₀, y₀, e⟩ := exists_reducedEquiv_of_isOrientedMove (R := R) hm.isOrientedMove x
    exact reducedEquiv_of_exists e x y
  · obtain ⟨y₀, x₀, e⟩ := exists_reducedEquiv_of_isOrientedMove (R := R) hm.isOrientedMove y
    exact reducedEquiv_of_exists e.symm x y

/-- A tracked chain of codes of knots keeps the reduced homology. -/
theorem reducedEquiv_of_trackedChain {P Q : LabelledCode (Fin 1)} (h : TrackedChain P Q) :
    Set.range P.label = Set.range Q.label ∧
      ∀ (x : P.code.Edge) (y : Q.code.Edge), ReducedEquiv R P.toOriented Q.toOriented x y := by
  induction h with
  | refl =>
    exact ⟨rfl, fun x y h q =>
      nonempty_reducedHomology_equiv_of_edgeComponent R P.orient (edgeComponent_eq P x y) h q⟩
  | @tail B C _ hstep ih =>
    refine ⟨ih.1.trans hstep.2.2.1, fun x y => ?_⟩
    obtain ⟨c, -⟩ : P.label (P.code.edgeComponent x) ∈ Set.range B.label :=
      ih.1 ▸ Set.mem_range_self _
    obtain ⟨b, -⟩ := B.code.isNumbering_edgeComponent.surjective c
    exact (ih.2 x b).trans (reducedEquiv_of_isTrackedStep hstep b y)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- **Reduced Khovanov homology is an invariant of knots.**  For two diagrams of one knot and any
marked arcs on them, the reduced homologies are isomorphic in every bidegree, over every
commutative ring. -/
theorem nonempty_reducedHomology_equiv_of_isDiagramOfSphere (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K) (p : D.Edge) (p' : D'.Edge) (h q : ℤ) :
    Nonempty (reducedHomology R D o p h q ≃ₗ[R] reducedHomology R D' o' p' h q) := by
  obtain ⟨e, he⟩ := hD.exists_numbering
  obtain ⟨e', he'⟩ := hD'.exists_numbering
  exact (reducedEquiv_of_trackedChain (trackedChain_of_numbered_markings he he')).2 p p' h q

variable (k : Type) [Field k]

/-- The dimensions of the reduced homology of a knot in each bidegree do not depend on the
diagram or on the marked arc. -/
theorem finrank_reducedHomology_eq_of_isDiagramOfSphere (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K) (p : D.Edge) (p' : D'.Edge) (h q : ℤ) :
    Module.finrank k (reducedHomology k D o p h q) =
      Module.finrank k (reducedHomology k D' o' p' h q) :=
  (nonempty_reducedHomology_equiv_of_isDiagramOfSphere hD hD' p p' h q).some.finrank_eq

/-- The dimension of the reduced homology of a knot along a diagonal `q - 2 h = δ` does not depend
on the diagram or on the marked arc. -/
theorem finrank_reducedDiagonal_eq_of_isDiagramOfSphere (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K) (p : D.Edge) (p' : D'.Edge) (δ : ℤ) :
    Module.finrank k (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
        reducedHomology k D o p hq.1.1 hq.1.2) =
      Module.finrank k (⨁ hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ},
        reducedHomology k D' o' p' hq.1.1 hq.1.2) :=
  (DFinsupp.mapRange.linearEquiv fun hq : {hq : ℤ × ℤ // hq.2 - 2 * hq.1 = δ} =>
    (nonempty_reducedHomology_equiv_of_isDiagramOfSphere hD hD' p p' hq.1.1 hq.1.2).some).finrank_eq

end KhovanovB
