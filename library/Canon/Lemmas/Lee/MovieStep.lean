/-
The maps of Lee homology of the births, deaths and saddles of a movie of labelled codes.
-/
import Canon.Lemmas.Diagram.LabelledMovie
import Canon.Lemmas.Lee.Oriented
import Canon.Lemmas.Lee.Pattern

/-!
# Births, deaths and saddles of a movie of labelled codes

A step of a movie of labelled codes (`Diagram.PD.IsLabelledStep`) that is not a chain of
Reidemeister moves is the birth or the death of a circle or a saddle.  Each of them induces a
map of Lee homology:

* a birth adds a circle with a fixed label (`KhovanovB.addLoopIncl`), a death takes the part with
  a fixed label on the circle (`KhovanovB.addLoopProj`); both raise the filtration by one;
* a saddle between the two smoothings of a crossing of a planar code is the edge map of the
  cube at that crossing (`KhovanovB.leeSaddle`); it lowers the filtration by one.

In the canonical bases these maps have exact patterns (`KhovanovB.IsExactPattern`) for the
relation between the components given by the labels: a component of the first code and a
component of the second code are related when they carry the same label or when the saddle
merges the first into the second or splits the second off the first; and each of them has a
nonzero entry at some canonical classes on the oriented states of the two codes
(`KhovanovB.exists_linearMap_of_isLabelledStep_of_ne_chain`).
-/

namespace Diagram.PD

/-- Every component of a diagram contains an arc. -/
theorem edgeComponent_surjective (D : PD) : Function.Surjective D.edgeComponent :=
  D.isNumbering_edgeComponent.surjective

/-- A component of a smoothing touches the smoothed crossing exactly when it contains an arc
that passes through the smoothing. -/
theorem touchesSaddle_iff {Q : PD} {c : Q.Crossing} {e : Bool} {C : (Q.resolve c e).Component} :
    TouchesSaddle Q c e C ↔
      ∃ e', Q.MeetsSmoothing c e e' ∧ (Q.resolve c e).edgeComponent e' = C := by
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact ⟨_, Or.inl ⟨u, hu, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨l, hl, rfl⟩, rfl⟩
  · rintro ⟨e', ⟨u, hu, rfl⟩ | ⟨l, hl, rfl⟩, rfl⟩
    · exact Or.inl ⟨u, hu, rfl⟩
    · exact Or.inr ⟨l, hl, rfl⟩

end Diagram.PD

namespace KhovanovB

open Diagram Diagram.PD

variable {D D' : PD} {ι : Type*}

/-- **From corresponding arcs to related components.**  Let the entry of `Φ` at two canonical
classes be nonzero exactly when the two alternating enhanced states give equal colours to the
arcs that correspond under `Corr`, and let some pair of this kind exist.  Then `Φ` has an exact
pattern for every relation between the components that relates exactly the components of
corresponding arcs. -/
theorem isExactPattern_of_colourRel (h : D.IsPlanar) (h' : D'.IsPlanar)
    (Φ : LeeHomology D →ₗ[ℚ] LeeHomology D') (Corr : D.Edge → D'.Edge → Prop)
    (ρ : D.Component → D'.Component → Prop)
    (hΦ : ∀ x y, leeCoordEquiv h' (Φ (leeCanonical h x)) y ≠ 0 ↔ ColourRel Corr x y)
    (hne : ∃ x y, ColourRel Corr x y)
    (hρ : ∀ C C', ρ C C' ↔
      ∃ e e', Corr e e' ∧ D.edgeComponent e = C ∧ D'.edgeComponent e' = C') :
    IsExactPattern h h' Φ ρ := by
  refine ⟨?_, fun x y x' y' hxy => ?_⟩
  · obtain ⟨x, y, hxy⟩ := hne
    exact ⟨x, y, (hΦ x y).2 hxy⟩
  · rw [hΦ, colourRel_iff_altDiff D.isNumbering_edgeComponent D'.isNumbering_edgeComponent
      ((hΦ x y).1 hxy)]
    exact forall₂_congr fun C C' => by rw [hρ]

/-! ### Births and deaths -/

/-- The component of an arc of `D` in the diagram with an added circle carries the label of its
component in `D`, if the labels of the darts and of the components without crossings agree. -/
theorem label_edgeComponent_addLoopEdge (lab : D.Component → ι) (lab' : D.addLoop.Component → ι)
    (hdart : ∀ d : D.Dart, lab' (D.addLoop.componentOf d) = lab (D.componentOf d))
    (hloop : ∀ l : Fin D.loops,
      lab' (D.addLoop.loopComponent l.castSucc) = lab (D.loopComponent l))
    (e : D.Edge) : lab' (D.addLoop.edgeComponent (D.addLoopEdge e)) = lab (D.edgeComponent e) := by
  induction e using D.edge_cases with
  | dart d => exact hdart d
  | loop l => exact hloop l

/-! ### Saddles -/

/-- In a planar smoothing, the arcs on which one arc of the diagram lies belong to one
component. -/
theorem edgeComponent_eq_of_liesOn {c : D.Crossing} {e : Bool} (h : (D.resolve c e).IsPlanar)
    {z : D.Edge} {e' e'' : (D.resolve c e).Edge} (h' : D.LiesOn c e z e')
    (h'' : D.LiesOn c e z e'') :
    (D.resolve c e).edgeComponent e' = (D.resolve c e).edgeComponent e'' := by
  have key : ∀ x : EnhancedState (D.resolve c e), x.colour e' = x.colour e'' := fun x =>
    (x.lift_label_of_liesOn h').symm.trans (x.lift_label_of_liesOn h'')
  by_contra hne
  obtain ⟨x⟩ := nonempty_isAlternating h
  obtain ⟨x', hx'⟩ := exists_altDiff_eq (D.resolve c e).isNumbering_edgeComponent x
    (Pi.single ((D.resolve c e).edgeComponent e') 1)
  have h1 := congrFun hx' ((D.resolve c e).edgeComponent e')
  have h2 := congrFun hx' ((D.resolve c e).edgeComponent e'')
  rw [altDiff_comp, Pi.single_eq_same] at h1
  rw [altDiff_comp, Pi.single_eq_of_ne (Ne.symm hne)] at h2
  rw [key x.1, key x'.1, h2] at h1
  exact zero_ne_one h1

/-- An arc of the diagram that ends at `c` lies on arcs of components that touch the saddle. -/
theorem touchesSaddle_of_liesOn {c : D.Crossing} {e : Bool} (h : (D.resolve c e).IsPlanar)
    {d : D.Dart} (hd : d.1 = c) {e' : (D.resolve c e).Edge} (h' : D.LiesOn c e (D.edgeOf d) e') :
    TouchesSaddle D c e ((D.resolve c e).edgeComponent e') := by
  obtain ⟨e'', hm, hl⟩ := D.exists_meetsSmoothing_liesOn c e hd
  exact touchesSaddle_iff.2 ⟨e'', hm, edgeComponent_eq_of_liesOn h hl h'⟩

/-- **Corresponding arcs of the two smoothings carry related labels.**  Let the labels of the
two smoothings of `c` be related at every dart and at every component without crossings of the
diagram, and let the labels of the components that touch the saddle be related.  Then the
components of an arc of the `0`-smoothing and of an arc of the `1`-smoothing that carry a common
arc of the diagram have related labels. -/
theorem rel_label_of_saddleCorr {c : D.Crossing} (h₀ : (D.resolve c false).IsPlanar)
    (h₁ : (D.resolve c true).IsPlanar) (lab₀ : (D.resolve c false).Component → ι)
    (lab₁ : (D.resolve c true).Component → ι) (r : ι → ι → Prop)
    (hdart : ∀ u : (D.resolve c false).Dart,
      r (lab₀ ((D.resolve c false).componentOf u)) (lab₁ ((D.resolve c true).componentOf u)))
    (hloop : ∀ l : Fin D.loops, r (lab₀ ((D.resolve c false).loopComponent (Fin.castAdd _ l)))
      (lab₁ ((D.resolve c true).loopComponent (Fin.castAdd _ l))))
    (htouch : ∀ C C', TouchesSaddle D c false C → TouchesSaddle D c true C' →
      r (lab₀ C) (lab₁ C'))
    {e₀ : (D.resolve c false).Edge} {e₁ : (D.resolve c true).Edge} (h : D.saddleCorr c e₀ e₁) :
    r (lab₀ ((D.resolve c false).edgeComponent e₀))
      (lab₁ ((D.resolve c true).edgeComponent e₁)) := by
  obtain ⟨z, hz₀, hz₁⟩ := h
  induction z using D.edge_cases with
  | dart d =>
    by_cases hd : d.1 = c
    · exact htouch _ _ (touchesSaddle_of_liesOn h₀ hd hz₀) (touchesSaddle_of_liesOn h₁ hd hz₁)
    · obtain ⟨u, rfl⟩ := D.exists_resolveDart_eq c false hd
      rw [edgeComponent_eq_of_liesOn h₀ hz₀ (D.liesOn_edgeOf_resolveDart c false u),
        edgeComponent_eq_of_liesOn h₁ hz₁ (D.liesOn_edgeOf_resolveDart c true u)]
      exact hdart u
  | loop i =>
    rw [edgeComponent_eq_of_liesOn h₀ hz₀ (D.liesOn_inr c false i
        (lt_of_lt_of_le i.2 (Nat.le_add_right _ _))),
      edgeComponent_eq_of_liesOn h₁ hz₁ (D.liesOn_inr c true i
        (lt_of_lt_of_le i.2 (Nat.le_add_right _ _)))]
    exact hloop i

/-! ### The steps of a movie -/

/-- **The map of a birth, a death, a merge or a split.**  A step of a movie of labelled codes
that is not a chain of Reidemeister moves induces a map of Lee homology that shifts the
filtration by the Euler characteristic of the step and has, in the canonical bases, an exact
pattern for the relation between the components given by their labels; its entry at some
alternating enhanced states on the oriented states of the two codes is nonzero. -/
theorem exists_linearMap_of_isLabelledStep_of_ne_chain {κ : StepKind ι} {X Y : LabelledCode ι}
    (h : IsLabelledStep κ X Y) (hκ : κ ≠ .chain) (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar) :
    ∃ Φ : LeeHomology X.code →ₗ[ℚ] LeeHomology Y.code,
      (∀ n v, v ∈ leeFiltration X.code X.orient n →
        Φ v ∈ leeFiltration Y.code Y.orient (n + κ.degree)) ∧
      IsExactPattern hX hY Φ (fun C C' => κ.Rel (X.label C) (Y.label C')) ∧
      ∃ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}),
        x.1.state = X.code.orientedState X.orient ∧ y.1.state = Y.code.orientedState Y.orient ∧
          leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 := by
  cases h with
  | chain h => exact absurd rfl hκ
  | birth D o o' ho lab hlab lab' hlab' hdart hloop =>
    have key := label_edgeComponent_addLoopEdge lab lab' hdart hloop
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_oriented_colourRel_addLoopEdge hX o o' ho
    refine ⟨leeHomologyMap (addLoopIncl D false) (addLoopIncl_comp_leeDifferential false),
      fun n v hv => leeHomologyMap_addLoopIncl_mem_leeFiltration o o' ho hv,
      isExactPattern_of_colourRel hX hY _ (fun e e' => e' = D.addLoopEdge e) _
        (leeCoordEquiv_addLoopIncl_ne_zero_iff hX hY false) ⟨x, y, hxy⟩
        fun C C' => ⟨fun hCC' => ?_, ?_⟩,
      x, y, hx, hy, (leeCoordEquiv_addLoopIncl_ne_zero_iff hX hY false x y).2 hxy⟩
    · obtain ⟨e, rfl⟩ := D.edgeComponent_surjective C
      exact ⟨e, _, rfl, rfl, hlab' ((key e).trans hCC')⟩
    · rintro ⟨e, _, rfl, rfl, rfl⟩
      exact (key e).symm
  | death D o o' ho lab hlab lab' hlab' hdart hloop =>
    have key := label_edgeComponent_addLoopEdge lab lab' hdart hloop
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_oriented_colourRel_addLoopEdge hY o o' ho
    have hyx : ColourRel (fun e' e => e' = D.addLoopEdge e) y x :=
      (colourRel_addLoopEdge_iff' y x).2 ((colourRel_addLoopEdge_iff x y).1 hxy)
    refine ⟨leeHomologyMap (addLoopProj D true) (addLoopProj_comp_leeDifferential true),
      fun n v hv => leeHomologyMap_addLoopProj_mem_leeFiltration o o' ho hv,
      isExactPattern_of_colourRel hX hY _ (fun e' e => e' = D.addLoopEdge e) _
        (leeCoordEquiv_addLoopProj_ne_zero_iff hY hX true) ⟨y, x, hyx⟩
        fun C' C => ⟨fun hCC' => ?_, ?_⟩,
      y, x, hy, hx, (leeCoordEquiv_addLoopProj_ne_zero_iff hY hX true y x).2 hyx⟩
    · obtain ⟨e, rfl⟩ := D.edgeComponent_surjective C
      exact ⟨_, e, rfl, hlab' ((key e).trans hCC'.symm), rfl⟩
    · rintro ⟨_, e, rfl, rfl, rfl⟩
      exact key e
  | merge Q hQ c o₀ o₁ ho lab₀ hlab₀ lab₁ hlab₁ a b hab hdart hloop hgone htouch₀ ha hb htouch₁ =>
    have hD := hQ
    have hA : ∀ {e₀ e₁}, Q.saddleCorr c e₀ e₁ → (StepKind.merge a b).Rel
        (lab₀ ((Q.resolve c false).edgeComponent e₀))
        (lab₁ ((Q.resolve c true).edgeComponent e₁)) := fun {e₀ e₁} =>
      rel_label_of_saddleCorr hX hY lab₀ lab₁ _ hdart hloop fun C C' hC hC' => by
        rcases htouch₀ C hC with h0 | h0
        · exact Or.inl (h0.trans (htouch₁ C' hC').symm)
        · exact Or.inr ⟨h0, htouch₁ C' hC'⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_oriented_colourRel_saddleCorr hD hX hY o₀ o₁ ho
    refine ⟨leeHomologyMap (leeSaddle Q c) (leeSaddle_comp_leeDifferential hD),
      fun n v hv => leeHomologyMap_leeSaddle_mem_leeFiltration hD o₀ o₁ ho hv,
      isExactPattern_of_colourRel hX hY _ (Q.saddleCorr c) _
        (leeCoordEquiv_leeSaddle_ne_zero_iff hD hX hY) ⟨x, y, hxy⟩
        fun C C' => ⟨fun hCC' => ?_, ?_⟩,
      x, y, hx, hy, (leeCoordEquiv_leeSaddle_ne_zero_iff hD hX hY x y).2 hxy⟩
    · obtain ⟨e₀, rfl⟩ := (Q.resolve c false).edgeComponent_surjective C
      obtain ⟨e₁, he₁⟩ := Q.exists_liesOn_resolve c true (Q.resolveArc c false e₀)
      have hcorr : Q.saddleCorr c e₀ e₁ := ⟨_, Q.liesOn_resolveArc c false e₀, he₁⟩
      refine ⟨e₀, e₁, hcorr, rfl, hlab₁ ?_⟩
      rcases hA hcorr with h1 | ⟨h1, h2⟩ <;> rcases hCC' with h3 | ⟨h3, h4⟩
      · exact h1.symm.trans h3
      · exact absurd (h1.symm.trans h3) (hgone _)
      · exact absurd (h3.symm.trans h1) (hgone _)
      · exact h2.trans h4.symm
    · rintro ⟨e₀, e₁, hcorr, rfl, rfl⟩
      exact hA hcorr
  | split Q hQ c o₀ o₁ ho lab₀ hlab₀ lab₁ hlab₁ a b hab hdart hloop hnew htouch₁ ha hb htouch₀ =>
    have hD := hQ
    have hA : ∀ {e₀ e₁}, Q.saddleCorr c e₀ e₁ → (StepKind.split a b).Rel
        (lab₀ ((Q.resolve c false).edgeComponent e₀))
        (lab₁ ((Q.resolve c true).edgeComponent e₁)) := fun {e₀ e₁} =>
      rel_label_of_saddleCorr hX hY lab₀ lab₁ _ hdart hloop fun C C' hC hC' => by
        rcases htouch₁ C' hC' with h0 | h0
        · exact Or.inl ((htouch₀ C hC).trans h0.symm)
        · exact Or.inr ⟨htouch₀ C hC, h0⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_oriented_colourRel_saddleCorr hD hX hY o₀ o₁ ho
    refine ⟨leeHomologyMap (leeSaddle Q c) (leeSaddle_comp_leeDifferential hD),
      fun n v hv => leeHomologyMap_leeSaddle_mem_leeFiltration hD o₀ o₁ ho hv,
      isExactPattern_of_colourRel hX hY _ (Q.saddleCorr c) _
        (leeCoordEquiv_leeSaddle_ne_zero_iff hD hX hY) ⟨x, y, hxy⟩
        fun C C' => ⟨fun hCC' => ?_, ?_⟩,
      x, y, hx, hy, (leeCoordEquiv_leeSaddle_ne_zero_iff hD hX hY x y).2 hxy⟩
    · obtain ⟨e₁, rfl⟩ := (Q.resolve c true).edgeComponent_surjective C'
      obtain ⟨e₀, he₀⟩ := Q.exists_liesOn_resolve c false (Q.resolveArc c true e₁)
      have hcorr : Q.saddleCorr c e₀ e₁ := ⟨_, he₀, Q.liesOn_resolveArc c true e₁⟩
      refine ⟨e₀, e₁, hcorr, hlab₀ ?_, rfl⟩
      rcases hA hcorr with h1 | ⟨h1, h2⟩ <;> rcases hCC' with h3 | ⟨h3, h4⟩
      · exact h1.trans h3.symm
      · exact absurd (h1.trans h4) (hnew _)
      · exact absurd (h3.trans h2) (hnew _)
      · exact h1.trans h3.symm
    · rintro ⟨e₀, e₁, hcorr, rfl, rfl⟩
      exact hA hcorr

end KhovanovB
