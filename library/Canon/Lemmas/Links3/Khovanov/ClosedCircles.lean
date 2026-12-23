/-
The circles of a tangle diagram closed up by two matchings.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.LinkTangleStates
import Canon.Lemmas.Khovanov.ArcAlgebra.StackCircles
import Canon.Published3.Khovanov.TangleClosure

/-!
# The circles of a closed up tangle diagram

The matchings that close up a tangle diagram `D` are stacked above and below it.  The circles of a
resolution of the link diagram `W(c) D a` are those of the resolution of `D` closed up by the two
matchings.

## Main results

* `Published3.ClosedCircles.nonempty_circle_equiv`
-/

open TangleB KhovanovArc

namespace Published3.ClosedCircles

/-- Maps in both directions that respect two equivalence relations and are inverse to each other up
to them identify the classes. -/
theorem nonempty_quotient_equiv {P Q : Type*} {r : Setoid P} {s : Setoid Q} (i : P → Q) (ρ : Q → P)
    (hi : ∀ p p', r p p' → s (i p) (i p')) (hρ : ∀ q q', s q q' → r (ρ q) (ρ q'))
    (h : ∀ p, r (ρ (i p)) p) (h' : ∀ q, s (i (ρ q)) q) : Nonempty (Quotient r ≃ Quotient s) :=
  ⟨⟨Quotient.map i hi, Quotient.map ρ hρ, fun q => q.inductionOn fun p => Quotient.sound (h p),
    fun q => q.inductionOn fun p => Quotient.sound (h' p)⟩⟩

/-- A map respects a generated equivalence relation when it respects its steps. -/
theorem map_eqvGen {P Q : Type*} {R : P → P → Prop} {s : Setoid Q} (f : P → Q)
    (hf : ∀ p p', R p p' → s (f p) (f p')) (p p' : P) (h : Relation.EqvGen R p p') :
    s (f p) (f p') :=
  (Setoid.eqvGen_le (s := s.comap f) hf) h

variable {m n : ℕ}

/-- The matching `c` above, upside down. -/
abbrev cap (c : Matching m) : PD (2 * m) (2 * 0) :=
  flatTangle ⟨_, c.2.flipPartner⟩

/-- The matching `a` below. -/
abbrev cup (a : Matching n) : PD (2 * 0) (2 * n) :=
  flatTangle a

/-- The arcs of the matching above. -/
theorem cap_edge (c : Matching m) (j : Fin (2 * m)) :
    (cap c).edge (Sum.inr (Sum.inl j)) = Sum.inr (Sum.inl (c.partner j)) :=
  congrArg (fun x => Sum.inr (Sum.swap x)) (c.apply_inr j)

/-- The arcs of the matching below. -/
theorem cup_edge (a : Matching n) (i : Fin (2 * n)) :
    (cup a).edge (Sum.inr (Sum.inr i)) = Sum.inr (Sum.inr (a.partner i)) :=
  congrArg Sum.inr (a.apply_inr i)

variable (D : PD (2 * n) (2 * m)) (s : D.State) (a : Matching n) (c : Matching m) (e : Matching 0)

/-- A matching put above a diagram closes it up from above. -/
theorem nonempty_cap : Nonempty
    (Circle D s a c ≃ Quotient (openSetoid (cap c) D (fun k => k.elim0) s a e)) := by
  have mid : ∀ j, openSetoid (cap c) D (fun k => k.elim0) s a e
      (Sum.inl (Sum.inl (Sum.inr (Sum.inr j)))) (Sum.inr (Sum.inl (Sum.inr (Sum.inl j)))) :=
    fun j => Relation.EqvGen.rel _ _ ⟨j, rfl, rfl⟩
  let ρ : PairPoint (cap c) D → Point D := fun
    | Sum.inl p => p
    | Sum.inr (Sum.inl (Sum.inl x)) => x.1.elim0
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl j))) => Sum.inl (Sum.inr (Sum.inr j))
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr j))) => j.elim0
    | Sum.inr (Sum.inr l) => l.elim0
  refine nonempty_quotient_equiv Sum.inl ρ (map_eqvGen _ ?_) (map_eqvGen _ ?_)
    (fun p => Setoid.refl' _ _) ?_
  · rintro (x | l) (y | l') hxy
    · rcases hxy with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · rcases x with x | i | j
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · refine Setoid.trans' _ (mid j) (Setoid.trans' _ ?_ (Setoid.symm' _ (mid _)))
          exact Relation.EqvGen.rel _ _ (Or.inl (cap_edge c j).symm)
    all_goals exact hxy.elim
  · rintro (p | (x | i | j) | l) (q | (y | i' | j') | l') hpq <;>
      first
        | exact x.1.elim0 | exact y.1.elim0 | exact j.elim0 | exact j'.elim0 | exact l.elim0
        | exact l'.elim0 | skip
    · rcases p with x | l <;> rcases q with y | l' <;> try exact hpq.elim
      rcases hpq with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · rcases x with x | i | j
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact Relation.EqvGen.refl _
    · obtain ⟨j, rfl, hj⟩ := hpq
      obtain rfl : i' = j := by simpa using hj
      exact Relation.EqvGen.refl _
    · exact hpq.elim
    · rcases hpq with h | h
      · obtain rfl : i' = c.partner i := by
          rw [cap_edge] at h
          simpa using h
        exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · obtain rfl : i' = i := by simpa [endClosing] using h
        exact Relation.EqvGen.refl _
  · rintro (p | (x | i | j) | l)
    exacts [Setoid.refl' _ _, x.1.elim0, mid i, j.elim0, l.elim0]

/-- A matching put below a diagram closes it up from below. -/
theorem nonempty_cup : Nonempty
    (Circle D s a c ≃ Quotient (openSetoid D (cup a) s (fun k => k.elim0) e c)) := by
  have mid : ∀ j, openSetoid D (cup a) s (fun k => k.elim0) e c
      (Sum.inl (Sum.inl (Sum.inr (Sum.inr j)))) (Sum.inr (Sum.inl (Sum.inr (Sum.inl j)))) :=
    fun j => Relation.EqvGen.rel _ _ ⟨j, rfl, rfl⟩
  let ρ : PairPoint D (cup a) → Point D := fun
    | Sum.inr p => p
    | Sum.inl (Sum.inl (Sum.inl x)) => x.1.elim0
    | Sum.inl (Sum.inl (Sum.inr (Sum.inl i))) => i.elim0
    | Sum.inl (Sum.inl (Sum.inr (Sum.inr j))) => Sum.inl (Sum.inr (Sum.inl j))
    | Sum.inl (Sum.inr l) => l.elim0
  refine nonempty_quotient_equiv Sum.inr ρ (map_eqvGen _ ?_) (map_eqvGen _ ?_)
    (fun p => Setoid.refl' _ _) ?_
  · rintro (x | l) (y | l') hxy
    · rcases hxy with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · rcases x with x | i | j
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · refine Setoid.trans' _ (Setoid.symm' _ (mid i)) (Setoid.trans' _ ?_ (mid _))
          exact Relation.EqvGen.rel _ _ (Or.inl (cup_edge a i).symm)
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
    all_goals exact hxy.elim
  · rintro (((x | i | j) | l) | p) (((y | i' | j') | l') | q) hpq <;>
      first
        | exact x.1.elim0 | exact y.1.elim0 | exact i.elim0 | exact i'.elim0 | exact l.elim0
        | exact l'.elim0 | skip
    · rcases hpq with h | h
      · obtain rfl : j' = a.partner j := by
          rw [cup_edge] at h
          simpa using h
        exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · obtain rfl : j' = j := by simpa [endClosing] using h
        exact Relation.EqvGen.refl _
    · obtain ⟨i, hi, rfl⟩ := hpq
      obtain rfl : j = i := by simpa using hi
      exact Relation.EqvGen.refl _
    · exact hpq.elim
    · rcases p with x | l <;> rcases q with y | l' <;> try exact hpq.elim
      rcases hpq with rfl | rfl
      · exact Relation.EqvGen.rel _ _ (Or.inl rfl)
      · rcases x with x | i | j
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  · rintro (((x | i | j) | l) | p)
    exacts [x.1.elim0, i.elim0, Setoid.symm' _ (mid j), l.elim0, Setoid.refl' _ _]

/-- The resolution of the closed diagram that has the smoothing `s` at the crossings of `D`. -/
def closedState : (closeUp D a c).State :=
  Fin.append (fun k : Fin 0 => k.elim0) (Fin.append s fun k : Fin 0 => k.elim0)

/-- A tangle diagram code without end points has the circles of its link diagram code. -/
theorem nonempty_circle_toLinkCode (E : PD (2 * 0) (2 * 0)) (s : E.State) (a c : Matching 0) :
    Nonempty (Circle E s a c ≃ (PD.toLinkCode E).Circle s) := by
  obtain ⟨L, rfl⟩ : ∃ L, linkTangle L = E := ⟨_, PD.ofLinkCode_toLinkCode E⟩
  have key : ∀ (L' : Diagram.PD) (t : L'.State), L' = L → HEq t s →
      Nonempty (Circle (linkTangle L) s a c ≃ L'.Circle t) := by
    rintro _ t rfl h
    obtain rfl := eq_of_heq h
    exact ⟨linkCircleEquiv _ _ a c⟩
  exact key (PD.toLinkCode (PD.ofLinkCode L)) s (PD.toLinkCode_ofLinkCode L) HEq.rfl

/-- The circles of a resolution of `W(c) D a` are those of the resolution of `D` closed up by the
two matchings. -/
theorem nonempty_circle_equiv :
    Nonempty (Circle D s a c ≃ (closeUp D a c).Circle (closedState D s a c)) := by
  obtain ⟨e₁⟩ := nonempty_cup D s a c emptyMatching
  obtain ⟨e₂⟩ := nonempty_cap (D.stack (cup a)) (Fin.append s fun k : Fin 0 => k.elim0)
    emptyMatching c emptyMatching
  obtain ⟨e₃⟩ := nonempty_circle_toLinkCode ((cap c).stack (D.stack (cup a)))
    (closedState D s a c) emptyMatching emptyMatching
  exact ⟨e₁.trans ((stackCircleEquiv rfl).symm.trans (e₂.trans ((stackCircleEquiv rfl).symm.trans
    e₃)))⟩

end Published3.ClosedCircles
