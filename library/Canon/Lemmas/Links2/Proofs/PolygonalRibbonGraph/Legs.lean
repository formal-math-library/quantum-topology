import Canon.Lemmas.Links2.Proofs.PolygonalRibbonGraph.Shape

/-!
# Polygonal ribbon graphs with legs

A pattern of a polygonal ribbon graph gets two more corners on each strand at each coupon, the outer
and the inner one. The strand now reaches the coupon through two new short segments: one between the
two corners, and the leg between the inner corner and the coupon.

## Main definitions

* `Published2.Links.PolygonalRibbonGraph.withLegs`: the pattern with legs.
* `Published2.Links.PolygonalRibbonGraph.legNode`: the ends of its segments.
-/

open CategoryTheory RibbonGraphB Published2.PolygonalRibbonGraph

universe v u

namespace Published2.Links.PolygonalRibbonGraph

/-- Two more corners on the segment at each place with the property `R`: the outer one `(p, true)`,
at which the old segment now finishes, and the inner one `(p, false)`. The new segments are
`(p, true)` between the two corners and `(p, false)` between the inner corner and the place. At the
places with the property `Q` segments begin. -/
def legEquiv {E V P : Type*} (Q R : P → Prop) [DecidablePred Q] [DecidablePred R]
    (e : E ≃ V ⊕ {p // Q p}) :
    E ⊕ {p // R p} × Bool ≃ (V ⊕ {p // R p} × Bool) ⊕ {p // Q p} where
  toFun
    | .inl s => (e s).elim (fun v => .inl (.inl v)) fun p =>
        if h : R p.1 then .inl (.inr (⟨p.1, h⟩, true)) else .inr p
    | .inr (p, i) => if h : Q p.1 then (if i then .inl (.inr (p, false)) else .inr ⟨p.1, h⟩) else
        .inl (.inr (p, i))
  invFun
    | .inl (.inl v) => .inl (e.symm (.inl v))
    | .inl (.inr (p, i)) => if h : Q p.1 then (if i then .inl (e.symm (.inr ⟨p.1, h⟩)) else
        .inr (p, true)) else .inr (p, i)
    | .inr p => if h : R p.1 then .inr (⟨p.1, h⟩, false) else .inl (e.symm (.inr p))
  left_inv := by
    rintro (s | ⟨⟨p, hp⟩, i⟩)
    · rcases h : e s with v | ⟨p, hp⟩ <;> have h' := (Equiv.symm_apply_eq e).2 h.symm
      · simp [h, h']
      · by_cases hR : R p <;> simp [h, h', hR, hp]
    · by_cases hQ : Q p <;> cases i <;> simp [hQ, hp]
  right_inv := by
    rintro ((v | ⟨⟨p, hp⟩, i⟩) | ⟨p, hp⟩)
    · simp
    · by_cases hQ : Q p <;> cases i <;> simp [hQ, hp]
    · by_cases hR : R p <;> simp [hR, hp]

variable {C : Type u}

/-- The places at the coupons. -/
abbrev Port {n : ℕ} (row : Side n → List (C × Bool)) : Type :=
  {p : Place row // p.1.isRight}

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (Γ : PolygonalRibbonGraph C)

/-- The corner or the place at the beginning or at the end of a segment. -/
def endNode (s : Fin Γ.segments) : Bool → Fin Γ.corners ⊕ Place Γ.row
  | false => (Γ.tail s).map id Subtype.val
  | true => (Γ.head s).map id Subtype.val

/-- The corners of the pattern with legs. -/
abbrev LegCorner : Type := Fin Γ.corners ⊕ Port Γ.row × Bool

/-- The segments of the pattern with legs. -/
abbrev LegSegment : Type := Fin Γ.segments ⊕ Port Γ.row × Bool

/-- The colours of the segments of the pattern with legs. -/
def legColour : LegSegment Γ → C :=
  Sum.elim Γ.colour fun p => ((Γ.row p.1.1.1).get p.1.1.2).1

open Classical in
/-- The corner or the place at the beginning or at the end of a segment of the pattern with legs. -/
noncomputable def legNode : LegSegment Γ → Bool → LegCorner Γ ⊕ Place Γ.row
  | .inl s, b => (endNode Γ s b).elim (fun v => .inl (.inl v)) fun p =>
      if h : p.1.isRight then .inl (.inr (⟨p, h⟩, true)) else .inr p
  | .inr (p, i), b => if p.1.IsStart ↔ b = false then
      (if i then .inl (.inr (p, false)) else .inr p.1) else .inl (.inr (p, i))

open Classical in
/-- Where the segments of the pattern with legs begin. -/
theorem legNode_false (s : LegSegment Γ) :
    legNode Γ s false = (legEquiv _ (fun p => p.1.isRight) Γ.tail s).map id Subtype.val := by
  obtain s | ⟨p, i⟩ := s
  · rcases h : Γ.tail s with v | p
    · simp [legNode, endNode, legEquiv, h]
    · by_cases hp : p.1.1.isRight <;> simp [legNode, endNode, legEquiv, h, hp]
  · by_cases hp : p.1.IsStart <;> cases i <;> simp [legNode, legEquiv, hp]

open Classical in
/-- Where the segments of the pattern with legs end. -/
theorem legNode_true (s : LegSegment Γ) :
    legNode Γ s true = (legEquiv _ (fun p => p.1.isRight) Γ.head s).map id Subtype.val := by
  obtain s | ⟨p, i⟩ := s
  · rcases h : Γ.head s with v | p
    · simp [legNode, endNode, legEquiv, h]
    · by_cases hp : p.1.1.isRight <;> simp [legNode, endNode, legEquiv, h, hp]
  · by_cases hp : p.1.IsStart <;> cases i <;> simp [legNode, legEquiv, hp]

variable {Γ} in
/-- The corner at which a segment begins. -/
theorem endNode_false_eq_inl {s : Fin Γ.segments} {v : Fin Γ.corners} :
    endNode Γ s false = .inl v ↔ Γ.tail s = .inl v := by
  rcases h : Γ.tail s with w | p <;> simp [endNode, h]

variable {Γ} in
/-- The corner at which a segment ends. -/
theorem endNode_true_eq_inl {s : Fin Γ.segments} {v : Fin Γ.corners} :
    endNode Γ s true = .inl v ↔ Γ.head s = .inl v := by
  rcases h : Γ.head s with w | p <;> simp [endNode, h]

/-- The colour of a segment at a place. -/
theorem colour_endNode {s : Fin Γ.segments} {b : Bool} {p : Place Γ.row}
    (h : endNode Γ s b = .inr p) : Γ.colour s = ((Γ.row p.1).get p.2).1 := by
  cases b
  · rcases h' : Γ.tail s with v | q <;> simp only [endNode, h', Sum.map_inl, Sum.map_inr] at h
    · exact absurd h (by simp)
    · obtain rfl := Sum.inr.inj h
      exact Γ.colour_tail s q h'
  · rcases h' : Γ.head s with v | q <;> simp only [endNode, h', Sum.map_inl, Sum.map_inr] at h
    · exact absurd h (by simp)
    · obtain rfl := Sum.inr.inj h
      exact Γ.colour_head s q h'

/-- The colour of a segment of the pattern with legs at a place. -/
theorem legColour_of_inr {s : LegSegment Γ} {b : Bool} {p : Place Γ.row}
    (h : legNode Γ s b = .inr p) : legColour Γ s = ((Γ.row p.1).get p.2).1 := by
  obtain s | ⟨q, i⟩ := s
  · rcases h' : endNode Γ s b with v | q
    · simp [legNode, h'] at h
    · by_cases hq : q.1.isRight
      · simp [legNode, h', hq] at h
      · obtain rfl : q = p := by simpa [legNode, h', hq] using h
        exact colour_endNode Γ h'
  · simp only [legNode] at h
    split_ifs at h
    obtain rfl := Sum.inr.inj h
    rfl

/-- The colour of a segment of the pattern with legs at a new corner. -/
theorem legColour_of_inl {s : LegSegment Γ} {b i : Bool} {p : Port Γ.row}
    (h : legNode Γ s b = .inl (.inr (p, i))) :
    legColour Γ s = ((Γ.row p.1.1).get p.1.2).1 := by
  obtain s | ⟨q, i⟩ := s
  · rcases h' : endNode Γ s b with v | q
    · simp [legNode, h'] at h
    · by_cases hq : q.1.isRight
      · obtain ⟨rfl, -⟩ : ⟨q, hq⟩ = p ∧ true = i := by simpa [legNode, h', hq] using h
        exact colour_endNode Γ h'
      · simp [legNode, h', hq] at h
  · simp only [legNode] at h
    split_ifs at h <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj h)) <;> rfl

/-- Only an old segment reaches an old corner. -/
theorem exists_of_legNode_eq {s : LegSegment Γ} {b : Bool} {v : Fin Γ.corners}
    (h : legNode Γ s b = .inl (.inl v)) : ∃ s', s = .inl s' ∧ endNode Γ s' b = .inl v := by
  obtain s | ⟨q, i⟩ := s
  · refine ⟨s, rfl, ?_⟩
    rcases h' : endNode Γ s b with w | q
    · simpa [legNode, h'] using h
    · by_cases hq : q.1.isRight <;> simp [legNode, h', hq] at h
  · simp only [legNode] at h
    split_ifs at h <;> simp at h

open Classical in
/-- The pattern with two more corners on each strand at each coupon. -/
noncomputable abbrev withLegs : PolygonalRibbonGraph C where
  coupons := Γ.coupons
  row := Γ.row
  label := Γ.label
  corners := Fintype.card (LegCorner Γ)
  segments := Fintype.card (LegSegment Γ)
  colour s := legColour Γ ((Fintype.equivFin _).symm s)
  tail := (Fintype.equivFin _).symm.trans ((legEquiv _ (fun p => p.1.isRight) Γ.tail).trans
    (Equiv.sumCongr (Fintype.equivFin _) (Equiv.refl _)))
  head := (Fintype.equivFin _).symm.trans ((legEquiv _ (fun p => p.1.isRight) Γ.head).trans
    (Equiv.sumCongr (Fintype.equivFin _) (Equiv.refl _)))
  colour_tail s p h := legColour_of_inr Γ (b := false) ((legNode_false Γ _).trans
    (congrArg _ ((Equiv.eq_symm_apply (Equiv.sumCongr _ _)).2 h)))
  colour_head s p h := legColour_of_inr Γ (b := true) ((legNode_true Γ _).trans
    (congrArg _ ((Equiv.eq_symm_apply (Equiv.sumCongr _ _)).2 h)))
  colour_corner s s' v h h' := by
    obtain ⟨v, rfl⟩ := (Fintype.equivFin (LegCorner Γ)).surjective v
    have h1 := (legNode_true Γ _).trans
      (congrArg _ ((Equiv.eq_symm_apply (Equiv.sumCongr _ _)).2 h))
    have h2 := (legNode_false Γ _).trans
      (congrArg _ ((Equiv.eq_symm_apply (Equiv.sumCongr _ _)).2 h'))
    simp only [Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, id,
      Equiv.symm_apply_apply] at h1 h2
    obtain v | ⟨p, i⟩ := v
    · obtain ⟨t, ht, h3⟩ := exists_of_legNode_eq Γ h1
      obtain ⟨t', ht', h4⟩ := exists_of_legNode_eq Γ h2
      rw [ht, ht']
      exact Γ.colour_corner t t' v (endNode_true_eq_inl.1 h3) (endNode_false_eq_inl.1 h4)
    · exact (legColour_of_inl Γ h1).trans (legColour_of_inl Γ h2).symm

variable {Γ} in
/-- The number of a corner of the pattern with legs. -/
noncomputable def cornerIndex : LegCorner Γ ≃ Fin (withLegs Γ).corners :=
  Fintype.equivFin _

variable {Γ} in
/-- The number of a segment of the pattern with legs. -/
noncomputable def segmentIndex : LegSegment Γ ≃ Fin (withLegs Γ).segments :=
  Fintype.equivFin _

open Classical in
/-- The ends of the segments of the pattern with legs. -/
theorem endNode_withLegs (s : LegSegment Γ) (b : Bool) :
    endNode (withLegs Γ) (segmentIndex s) b = (legNode Γ s b).map cornerIndex id := by
  have h := Equiv.symm_apply_apply (Fintype.equivFin (LegSegment Γ)) s
  cases b
  · rw [legNode_false]
    refine (congrArg (fun s => ((legEquiv _ (fun p => p.1.isRight) Γ.tail s).map cornerIndex
      id).map id Subtype.val) h).trans ?_
    cases legEquiv _ (fun p => p.1.isRight) Γ.tail s <;> rfl
  · rw [legNode_true]
    refine (congrArg (fun s => ((legEquiv _ (fun p => p.1.isRight) Γ.head s).map cornerIndex
      id).map id Subtype.val) h).trans ?_
    cases legEquiv _ (fun p => p.1.isRight) Γ.head s <;> rfl

/-- A segment of the pattern with legs has an end at a corner. -/
theorem endNode_withLegs_eq_inl {s : LegSegment Γ} {b : Bool} {v : LegCorner Γ} :
    endNode (withLegs Γ) (segmentIndex s) b = .inl (cornerIndex v) ↔ legNode Γ s b = .inl v := by
  rw [endNode_withLegs]
  rcases legNode Γ s b with w | q <;> simp

end Published2.Links.PolygonalRibbonGraph
