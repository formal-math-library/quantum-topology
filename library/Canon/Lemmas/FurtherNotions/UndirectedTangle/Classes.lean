/-
Framed tangles without directions as classes of directed framed tangles.
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Transversal
import Canon.Lemmas.StatementNotions.RelativeCobordism.Orientation

/-!
# Directed and undirected framed tangles

A class of directed framed tangles, up to isotopy with free ends, gives a framed tangle without
directions.  Every framed tangle without directions arises in this way, and two classes give the
same one exactly when they have the same framing: some members of them lie in one box and have the
same points with the same framing vectors there.

The members of a framed tangle without directions meet the faces of their boxes transversally, those
of a class of directed framed tangles need not.  Every class has members that do.

## Main definitions

* `FurtherNotions.UndirectedTangle.ofClass`: the directions of a class are forgotten.

## Main results

* `Supplements.exists_meetsFaces`: every class has members that are transversal to the faces.
* `FurtherNotions.UndirectedTangle.exists_ofClass`: every framed tangle without directions is given by
  a class.
* `FurtherNotions.UndirectedTangle.ofClass_eq_iff`: two classes give the same one exactly when they have
  the same framing.
-/

open TangleB (FramedHom)

namespace Supplements

variable {a c k m n : ℕ} {v w : List Bool} {T : FramedTangleB a c}

/-- A member of a class, transversal to the faces, has as many ends as the class. -/
theorem meetsFaces_of_isClassOf {f : FramedHom v w} (hT : f.IsClassOf T) (hv : v.length = m)
    (hw : w.length = n) (h : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    MeetsFaces m n T :=
  ⟨hT.1.1 ▸ hv, hT.1.2 ▸ hw, h⟩

/-- Every class of framed tangles has members that are transversal to the faces of their boxes. -/
theorem exists_meetsFaces (f : FramedHom v w) (hv : v.length = m) (hw : w.length = n) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), f.IsClassOf T ∧ MeetsFaces m n T := by
  obtain ⟨a, c, S, hS⟩ := FramedHom.exists_isClassOf f
  obtain ⟨T, i, hT⟩ := S.exists_fixedEndIsotopic_transversal
  have hf := hS.of_freeEndIsotopic i.isotopic.freeEndIsotopic
  exact ⟨a, c, T, hf, meetsFaces_of_isClassOf hf hv hw hT⟩

/-- A class has a member in a box of height one that is transversal to the faces. -/
theorem exists_meetsFaces_height_eq_one (f : FramedHom v w) (hv : v.length = m)
    (hw : w.length = n) :
    ∃ (a c : ℕ) (T : FramedTangleB a c), f.IsClassOf T ∧ MeetsFaces m n T ∧ T.height = 1 := by
  obtain ⟨a, c, S, hS, h⟩ := exists_meetsFaces f hv hw
  obtain ⟨T, i, -, hT, harc, -⟩ := S.exists_isotopic_height_eq_one
  have hf := hS.of_freeEndIsotopic i.freeEndIsotopic
  have hd : ∀ i t, (deriv (T.arc i) t).2.2 = (deriv (S.arc i) t).2.2 / S.height := fun i t => by
    rw [← (TangleB.hasDerivAt_coords
        (((T.arc_contDiff i).differentiable (by simp)) t).hasDerivAt).2.2.deriv,
      ← (TangleB.hasDerivAt_coords
        (((S.arc_contDiff i).differentiable (by simp)) t).hasDerivAt).2.2.deriv]
    simp only [harc, deriv_div_const]
  refine ⟨a, c, T, hf, meetsFaces_of_isClassOf hf hv hw fun i => ?_, hT⟩
  rw [hd, hd]
  exact ⟨div_ne_zero (h.2.2 i).1 S.height_pos.ne', div_ne_zero (h.2.2 i).2 S.height_pos.ne'⟩

/-- Two classes that can be stacked have members that can be stacked and are transversal to the
faces. -/
theorem exists_isProduct_meetsFaces {u v w : List Bool} (f : FramedHom u v) (g : FramedHom v w)
    (hu : u.length = k) (hv : v.length = m) (hw : w.length = n) :
    ∃ (a₁ c₁ a₂ c₂ a c : ℕ) (S : FramedTangleB a₁ c₁) (T : FramedTangleB a₂ c₂)
      (U : FramedTangleB a c), f.IsClassOf S ∧ g.IsClassOf T ∧ MeetsFaces k m S ∧
        MeetsFaces m n T ∧ T.IsProduct S U := by
  obtain ⟨a₂, c₂, S₀, hS₀⟩ := FramedHom.exists_isClassOf f
  obtain ⟨a₁, c₁, T₀, hT₀⟩ := FramedHom.exists_isClassOf g
  obtain ⟨S, iS, hsS, hvS, hbS⟩ := S₀.exists_fixedEndIsotopic_straight
  have hS := hS₀.of_freeEndIsotopic iS.isotopic.freeEndIsotopic
  obtain ⟨T, a, c, U, iT, -, ⟨-, hvT, -⟩, hU, -, -⟩ :=
    FramedTangleB.exists_isotopic_isProduct_upper (T₁ := T₀) (T₂ := S)
      (hT₀.1.1.trans hS.1.2.symm) hsS hvS hbS
  have hT := hT₀.of_freeEndIsotopic iT.freeEndIsotopic
  exact ⟨_, _, _, _, a, c, S, T, U, hS, hT,
    meetsFaces_of_isClassOf hS hu hv (transversalEnds_of_hasVerticalEnds hvS),
    meetsFaces_of_isClassOf hT hv hw (transversalEnds_of_hasVerticalEnds hvT), hU⟩

end Supplements

open Supplements

namespace FurtherNotions.UndirectedTangle

variable {m n : ℕ} {v w v' w' : List Bool}

/-- The members of a class that are transversal to the faces of their boxes give one framed tangle
without directions. -/
theorem exists_forall_eq_mk (f : FramedHom v w) (hv : v.length = m) (hw : w.length = n) :
    ∃ x : UndirectedTangle m n, ∀ {a c : ℕ} {T : FramedTangleB a c}, f.IsClassOf T →
      ∀ h : MeetsFaces m n T, x = mk T h := by
  obtain ⟨a, c, S, hS, h⟩ := exists_meetsFaces f hv hw
  refine ⟨mk S h, fun {a' c' T} hT h' => ?_⟩
  obtain ⟨rfl, rfl⟩ := hS.components hT
  exact Quot.sound ⟨a, c, S, T, rfl, rfl, .inl (hS.freeEndIsotopic hT)⟩

/-- The framed tangle without directions given by a class of directed framed tangles. -/
noncomputable def ofClass (f : FramedHom v w) (hv : v.length = m) (hw : w.length = n) :
    UndirectedTangle m n :=
  (exists_forall_eq_mk f hv hw).choose

/-- A member of a class gives the same framed tangle without directions as the class. -/
theorem ofClass_eq_mk {f : FramedHom v w} {a c : ℕ} {T : FramedTangleB a c} (hT : f.IsClassOf T)
    (hv : v.length = m) (hw : w.length = n) (h : MeetsFaces m n T) : ofClass f hv hw = mk T h :=
  (exists_forall_eq_mk f hv hw).choose_spec hT h

/-- Every framed tangle without directions is given by a class. -/
theorem exists_ofClass (x : UndirectedTangle m n) :
    ∃ (v w : List Bool) (f : FramedHom v w) (hv : v.length = m) (hw : w.length = n),
      x = ofClass f hv hw := by
  induction x using Quot.ind with | _ S =>
  exact ⟨_, _, FramedHom.mk S.1.2.2 ⟨rfl, rfl⟩, S.2.1, S.2.2.1,
    (ofClass_eq_mk (FramedHom.isClassOf_mk _ _) _ _ S.2).symm⟩

/-- **Two classes give the same framed tangle without directions exactly when they have the same
framing.** -/
theorem ofClass_eq_iff {f : FramedHom v w} {f' : FramedHom v' w'} {hv : v.length = m}
    {hw : w.length = n} {hv' : v'.length = m} {hw' : w'.length = n} :
    ofClass f hv hw = ofClass f' hv' hw' ↔ f.HasSameFraming f' := by
  obtain ⟨a, c, T, hT, h⟩ := exists_meetsFaces f hv hw
  constructor
  · intro e
    have key : ∀ S S' : {S : Σ a c : ℕ, FramedTangleB a c // MeetsFaces m n S.2.2},
        (∃ (a c : ℕ) (T T' : FramedTangleB a c), S.1 = ⟨a, c, T⟩ ∧ S'.1 = ⟨a, c, T'⟩ ∧
          (T.FreeEndIsotopic T' ∨
            T.width = T'.width ∧ T.height = T'.height ∧ T.framing = T'.framing)) →
        (FramedHom.mk S.1.2.2 ⟨rfl, rfl⟩).HasSameFraming (FramedHom.mk S'.1.2.2 ⟨rfl, rfl⟩) := by
      rintro ⟨_, hS⟩ ⟨_, hS'⟩ ⟨a, c, T, T', rfl, rfl, h | ⟨h₁, h₂, h₃⟩⟩
      · exact ⟨a, c, T', T', (FramedHom.isClassOf_mk T _).of_freeEndIsotopic h,
          FramedHom.isClassOf_mk T' _, rfl, rfl, rfl⟩
      · exact ⟨a, c, T, T', FramedHom.isClassOf_mk T _, FramedHom.isClassOf_mk T' _, h₁, h₂, h₃⟩
    let P : UndirectedTangle m n → Prop := Quot.lift
      (fun S => f.HasSameFraming (FramedHom.mk S.1.2.2 ⟨rfl, rfl⟩)) fun S S' h =>
        propext ⟨fun H => H.trans (key S S' h), fun H => H.trans (key S S' h).symm⟩
    have hP : P (ofClass f hv hw) := by
      rw [ofClass_eq_mk hT hv hw h]
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hT
      exact .refl _
    obtain ⟨a', c', T', hT', h'⟩ := exists_meetsFaces f' hv' hw'
    rw [e, ofClass_eq_mk hT' hv' hw' h'] at hP
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hT'
    exact hP
  · intro e
    obtain ⟨s, r, hT'⟩ := e.exists_isClassOf_reverse hT
    rw [ofClass_eq_mk hT hv hw h, ofClass_eq_mk hT' hv' hw'
      (meetsFaces_of_isClassOf hT' hv' hw' (transversalEnds_reverse h.2.2 s r))]
    exact Quot.sound ⟨a, c, T, _, rfl, rfl, .inr ⟨rfl, rfl, (T.framing_reverse s r).symm⟩⟩

end FurtherNotions.UndirectedTangle
