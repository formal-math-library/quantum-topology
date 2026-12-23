/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.Inert
import Canon.Lemmas.InfinityCat.RegularBimodule.MirroredPair

/-!
# Doubling the operators of `AssocRL`

An associative algebra `T` is a right and a left module over `T ⊗ T^op`.  A product of elements of
these three is a product in `T`: an element `x ⊗ y` of `T ⊗ T^op` contributes two factors, `x` to
the part that is read forwards and `y` to the part that is read backwards.  So a family of colours
of `AssocRL` has a double, in which the colour of the algebra is replaced by two points and the
colours of the modules by one point each, and the multimorphisms of `AssocRL` become ordered
products of these points.

## Main definitions

* `InfinityCat.TraceDouble.functor`: the functor from the operators of `AssocRL` to those of the
  associative operad that doubles a family.
* `InfinityCat.TraceDouble.folding`: the map that puts the two points of a member together.
* `InfinityCat.TraceDouble.toDouble`: the transformation to a double that a numbering of its points
  gives.
-/

universe u

open CategoryTheory FurtherTheory ComparisonTheorems.IntervalAlgebra AssocRL AssocRL.Operators

noncomputable section

namespace InfinityCat.TraceDouble

section Lists

variable {P Q R : Type} {l m n : ℕ}

/-- A morphism of tuples whose members are numbered by `e` and `e'`, given by its ordered fibres. -/
def listHom (e : P ≃ Fin m) (e' : Q ≃ Fin n) (v : P → Option Q) (F : Q → List P)
    (hF : ∀ y, (F y).Nodup) (hv : ∀ x y, x ∈ F y ↔ v x = some y) : Ass.Hom m n where
  toFinPointed := FinPointed.ofPartial fun i => (v (e.symm i)).map e'
  fibre j := (F (e'.symm j)).map e
  nodup j := (hF _).map e.injective
  mem_fibre i j := by
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e'.surjective j
    change _ ↔ (v (e.symm (e x))).map e' = some (e' y)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, List.mem_map_of_injective e.injective, hv,
      Option.map_eq_some_iff]
    exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, h⟩ => hz.trans (congrArg some (e'.injective h))⟩

/-- The ordered fibres of the morphism. -/
theorem fibre_listHom {e : P ≃ Fin m} {e' : Q ≃ Fin n} {v : P → Option Q} {F : Q → List P}
    (hF : ∀ y, (F y).Nodup) (hv : ∀ x y, x ∈ F y ↔ v x = some y) (y : Q) :
    (listHom e e' v F hF hv).fibre (e' y) = (F y).map e :=
  congrArg (fun z => (F z).map e) (e'.symm_apply_apply y)

end Lists

variable {X Y Z : Operators.{u}}

/-- The points of the double of a family: the forward point of every member, and the backward point
of the members with the colour of the algebra. -/
@[ext]
structure Point (X : Operators.{u}) where
  /-- The member of the family. -/
  member : Fin X.card
  /-- Whether the point is read backwards. -/
  back : Bool
  /-- Only members with the colour of the algebra have a backward point. -/
  colour_eq : back = true → X.colour member = .M

instance : Fintype (Point X) :=
  Fintype.ofInjective (fun p : Point X => (p.member, p.back)) fun _ _ h =>
    Point.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The forward point of a member. -/
def forward (i : Fin X.card) : Point X :=
  ⟨i, false, nofun⟩

/-- The backward point of a member with the colour of the algebra. -/
def backward? (i : Fin X.card) : Option (Point X) :=
  if h : X.colour i = .M then some ⟨i, true, fun _ => h⟩ else none

/-- The forward points of a list of members. -/
def forwards (L : List (Fin X.card)) : List (Point X) :=
  L.map forward

/-- The backward points of a list of members, read backwards. -/
def backwards (L : List (Fin X.card)) : List (Point X) :=
  L.reverse.filterMap backward?

theorem mem_forwards {L : List (Fin X.card)} {p : Point X} :
    p ∈ forwards L ↔ p.member ∈ L ∧ p.back = false := by
  refine List.mem_map.trans ⟨?_, fun ⟨h, h'⟩ => ⟨_, h, Point.ext rfl h'.symm⟩⟩
  rintro ⟨i, hi, rfl⟩
  exact ⟨hi, rfl⟩

theorem backward?_eq_some_iff {i : Fin X.card} {p : Point X} :
    backward? i = some p ↔ p.member = i ∧ p.back = true := by
  rw [backward?]
  split_ifs with h
  · refine ⟨fun h => Option.some.inj h ▸ ⟨rfl, rfl⟩, fun h => ?_⟩
    exact congrArg some (Point.ext h.1.symm h.2.symm)
  · exact ⟨nofun, fun h' => absurd (h'.1 ▸ p.colour_eq h'.2) h⟩

theorem mem_backwards {L : List (Fin X.card)} {p : Point X} :
    p ∈ backwards L ↔ p.member ∈ L ∧ p.back = true := by
  rw [backwards, List.mem_filterMap]
  simp only [List.mem_reverse, backward?_eq_some_iff]
  exact ⟨fun ⟨i, hi, h, h'⟩ => ⟨h ▸ hi, h'⟩, fun ⟨h, h'⟩ => ⟨_, h, rfl, h'⟩⟩

theorem nodup_forwards {L : List (Fin X.card)} (h : L.Nodup) : (forwards L).Nodup :=
  h.map fun _ _ h => congrArg Point.member h

theorem nodup_backwards {L : List (Fin X.card)} (h : L.Nodup) : (backwards L).Nodup :=
  (List.nodup_reverse.2 h).filterMap fun i i' p hi hi' => by
    rw [Option.mem_def, backward?_eq_some_iff] at hi hi'
    exact hi.1.symm.trans hi'.1

theorem forwards_append (L L' : List (Fin X.card)) :
    forwards (L ++ L') = forwards L ++ forwards L' :=
  List.map_append

theorem backwards_append (L L' : List (Fin X.card)) :
    backwards (L ++ L') = backwards L' ++ backwards L := by
  rw [backwards, List.reverse_append, List.filterMap_append, backwards, backwards]

/-- A numbering that increases with the member numbers the forward points of an increasing list in
increasing order. -/
theorem pairwise_forwards {n : ℕ} {e : Point X → Fin n}
    (he : ∀ {p p'}, p.back = false → p'.back = false → p.member < p'.member → e p < e p')
    {L : List (Fin X.card)} (h : L.Pairwise (· < ·)) : ((forwards L).map e).Pairwise (· < ·) := by
  rw [forwards, List.map_map, List.pairwise_map]
  exact h.imp fun h => he rfl rfl h

/-- A numbering that decreases with the member numbers the backward points of an increasing list in
increasing order. -/
theorem pairwise_backwards {n : ℕ} {e : Point X → Fin n}
    (he : ∀ {p p'}, p.back = true → p'.back = true → p'.member < p.member → e p < e p')
    {L : List (Fin X.card)} (h : L.Pairwise (· < ·)) : ((backwards L).map e).Pairwise (· < ·) := by
  rw [backwards, List.pairwise_map, List.pairwise_filterMap]
  refine (List.pairwise_reverse.2 h).imp fun {i i'} h p hp p' hp' => ?_
  rw [backward?_eq_some_iff] at hp hp'
  obtain ⟨rfl, hp⟩ := hp
  obtain ⟨rfl, hp'⟩ := hp'
  exact he hp hp' h

/-- The factors of the point `p` of the double of `Y`, in their order, if the members of `Y` are the
products `f` of members of `X`. -/
def factors (f : X ⟶ Y) (p : Point Y) : List (Point X) :=
  if Y.colour p.member = .M then
    if p.back then backwards (Hom.fibre f p.member) else forwards (Hom.fibre f p.member)
  else if Y.colour p.member = .L then
    backwards (Hom.fibre f p.member) ++ forwards (Hom.fibre f p.member)
  else forwards (Hom.fibre f p.member) ++ backwards (Hom.fibre f p.member)

/-- The point of the double of `Y` that `p` is a factor of, if there is one. -/
def value (f : X ⟶ Y) (p : Point X) : Option (Point Y) :=
  (Hom.map f p.member).map fun j =>
    ⟨j, p.back && decide (Y.colour j = .M), fun h => of_decide_eq_true (Bool.and_elim_right h)⟩

theorem value_eq_some_iff {f : X ⟶ Y} {p : Point X} {r : Point Y} :
    value f p = some r ↔ Hom.map f p.member = some r.member ∧
      (p.back && decide (Y.colour r.member = .M)) = r.back := by
  rw [value, Option.map_eq_some_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨hj, rfl⟩
  · exact fun ⟨h, h'⟩ => ⟨_, h, Point.ext rfl h'⟩

theorem mem_factors (f : X ⟶ Y) (p : Point X) (r : Point Y) :
    p ∈ factors f r ↔ value f p = some r := by
  rw [value_eq_some_iff, ← Hom.mem_fibre, factors]
  have := mt r.colour_eq
  split_ifs with h h' h'
  · rw [mem_backwards, h']
    simp [h]
  · rw [mem_forwards]
    simp [h, h']
  all_goals
    have := this h
    simp only [List.mem_append, mem_forwards, mem_backwards]
    simp [h, this]
    cases p.back <;> simp

theorem nodup_factors (f : X ⟶ Y) (r : Point Y) : (factors f r).Nodup := by
  have h := Hom.nodup_fibre f r.member
  have hd : ∀ p ∈ forwards (Hom.fibre f r.member), ∀ p' ∈ backwards (Hom.fibre f r.member),
      p ≠ p' := fun p hp p' hp' e => by
    rw [mem_forwards] at hp
    rw [mem_backwards, ← e] at hp'
    exact absurd (hp.2.symm.trans hp'.2) (by decide)
  rw [factors]
  split_ifs
  · exact nodup_backwards h
  · exact nodup_forwards h
  · exact List.nodup_append.2 ⟨nodup_backwards h, nodup_forwards h, fun p hp p' hp' e =>
      hd p' hp' p hp e.symm⟩
  · exact List.nodup_append.2 ⟨nodup_forwards h, nodup_backwards h, hd⟩

/-- The double of a morphism. -/
def map (f : X ⟶ Y) : Ass.Hom (Fintype.card (Point X)) (Fintype.card (Point Y)) :=
  listHom (Fintype.equivFin _) (Fintype.equivFin _) (value f) (factors f) (nodup_factors f)
    (mem_factors f)

/-- The factors of the forward point of a member with the colour of the algebra. -/
theorem factors_forward {f : X ⟶ Y} {j : Fin Y.card} (h : Y.colour j = .M) :
    factors f (forward j) = forwards (Hom.fibre f j) := by
  rw [factors, if_pos (show Y.colour (forward j).member = .M from h)]
  rfl

theorem flatMap_backward? {f : X ⟶ Y} {j : Fin Y.card} (h : Y.colour j = .M) :
    (backward? j).toList.flatMap (factors f) = backwards (Hom.fibre f j) := by
  rw [backward?, dif_pos h, Option.toList_some, List.flatMap_singleton, factors, if_pos h]
  rfl

/-- The factors of the forward points of members with the colour of the algebra. -/
theorem flatMap_forwards {f : X ⟶ Y} {L : List (Fin Y.card)} (hL : ∀ j ∈ L, Y.colour j = .M) :
    (forwards L).flatMap (factors f) = forwards (L.flatMap (Hom.fibre f)) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.flatMap_cons, forwards_append, ← ih fun i hi => hL i (List.mem_cons_of_mem _ hi),
      ← factors_forward (hL j List.mem_cons_self)]
    rfl

/-- The factors of the backward points of members with the colour of the algebra. -/
theorem flatMap_backwards {f : X ⟶ Y} {L : List (Fin Y.card)} (hL : ∀ j ∈ L, Y.colour j = .M) :
    (backwards L).flatMap (factors f) = backwards (L.flatMap (Hom.fibre f)) := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.flatMap_cons, backwards_append, ← ih fun i hi => hL i (List.mem_cons_of_mem _ hi),
      ← flatMap_backward? (hL j List.mem_cons_self), ← List.flatMap_append]
    refine congrArg (List.flatMap (factors f)) ?_
    rw [← List.singleton_append, backwards_append]
    rfl

theorem backwards_singleton (j : Fin X.card) : backwards [j] = (backward? j).toList := by
  rw [backwards, List.reverse_singleton, List.filterMap_cons]
  cases backward? j <;> rfl

theorem forwards_singleton (j : Fin X.card) : forwards [j] = [forward j] :=
  rfl

/-- The factors of a member that stands first in a product. -/
theorem flatMap_first (f : X ⟶ Y) {j : Fin Y.card} (h : Y.colour j = .M ∨ Y.colour j = .L) :
    (backwards [j] ++ forwards [j]).flatMap (factors f) =
      backwards (Hom.fibre f j) ++ forwards (Hom.fibre f j) := by
  rw [List.flatMap_append, backwards_singleton, forwards_singleton, List.flatMap_singleton]
  by_cases hj : Y.colour j = .M
  · rw [flatMap_backward? hj, factors_forward hj]
  · rw [backward?, dif_neg hj, factors]
    exact (if_neg hj).trans (if_pos (h.resolve_left hj))

/-- The factors of a member that stands last in a product. -/
theorem flatMap_last (f : X ⟶ Y) {j : Fin Y.card} (h : Y.colour j = .M ∨ Y.colour j = .R) :
    (forwards [j] ++ backwards [j]).flatMap (factors f) =
      forwards (Hom.fibre f j) ++ backwards (Hom.fibre f j) := by
  rw [List.flatMap_append, backwards_singleton, forwards_singleton, List.flatMap_singleton]
  by_cases hj : Y.colour j = .M
  · rw [flatMap_backward? hj, factors_forward hj]
  · have hL : Y.colour j ≠ .L := by
      rw [h.resolve_left hj]
      decide
    rw [backward?, dif_neg hj, factors, Option.toList_none, List.flatMap_nil, List.append_nil]
    exact (if_neg hj).trans (if_neg hL)

/-- Products in the double compose. -/
theorem factors_comp (f : X ⟶ Y) (g : Y ⟶ Z) (r : Point Z) :
    factors (f ≫ g) r = (factors g r).flatMap (factors f) := by
  have hg := Hom.isMultimorphism g r.member
  have hn := Hom.nodup_fibre g r.member
  have hfg : Hom.fibre (f ≫ g) r.member = (Hom.fibre g r.member).flatMap (Hom.fibre f) := rfl
  rw [factors, factors, hfg]
  generalize Hom.fibre g r.member = m at hg hn
  split_ifs with h h' h'
  · exact (flatMap_backwards fun j hj => (hg j hj).1.elim id fun e => e.trans h).symm
  · exact (flatMap_forwards fun j hj => (hg j hj).1.elim id fun e => e.trans h).symm
  · cases m with
    | nil => rfl
    | cons j m =>
      have hm : ∀ i ∈ m, Y.colour i = .M := fun i hi => (hg i (List.mem_cons_of_mem _ hi)).1.elim id
        fun e => absurd ((hg i (List.mem_cons_of_mem _ hi)).2.1 (e.trans h')) fun e' =>
          (List.nodup_cons.1 hn).1 ((Option.some.inj e') ▸ hi)
      have hj := (hg j List.mem_cons_self).1
      rw [h'] at hj
      have := flatMap_first f hj
      rw [List.flatMap_append] at this
      rw [List.flatMap_cons, backwards_append, forwards_append, ← flatMap_backwards hm,
        ← flatMap_forwards hm, List.append_assoc, ← List.append_assoc (backwards _), ← this,
        ← List.singleton_append (l := m), backwards_append, forwards_append]
      simp only [List.flatMap_append, List.append_assoc]
  · rcases m.eq_nil_or_concat' with rfl | ⟨m, j, rfl⟩
    · rfl
    · have hR : Z.colour r.member = .R := by
        revert h h'
        generalize Z.colour r.member = c
        revert c
        decide
      have hm : ∀ i ∈ m, Y.colour i = .M := fun i hi =>
        (hg i (List.mem_append_left _ hi)).1.elim id fun e => by
          have e' := (hg i (List.mem_append_left _ hi)).2.2 (e.trans hR)
          rw [List.getLast?_concat] at e'
          exact absurd (Option.some.inj e').symm
            ((List.nodup_append.1 hn).2.2 i hi j (List.mem_singleton_self j))
      have hj := (hg j (by simp)).1
      rw [hR] at hj
      have := flatMap_last f hj
      rw [List.flatMap_append] at this
      rw [List.flatMap_append, List.flatMap_singleton, backwards_append, forwards_append,
        ← flatMap_backwards hm, ← flatMap_forwards hm, List.append_assoc,
        ← List.append_assoc (forwards (Hom.fibre f j)), ← this, backwards_append, forwards_append]
      simp only [List.flatMap_append, List.append_assoc]

/-- The numbering of the points of a double. -/
abbrev number (X : Operators.{u}) : Point X ≃ Fin (Fintype.card (Point X)) :=
  Fintype.equivFin _

theorem fibre_map (f : X ⟶ Y) (r : Point Y) :
    (map f).fibre (number Y r) = (factors f r).map (number X) :=
  fibre_listHom _ _ r

theorem factors_id (r : Point X) : factors (𝟙 X) r = [r] := by
  have h : Hom.fibre (𝟙 X) r.member = [r.member] := rfl
  have hr (hb : r.back = false) : forward r.member = r := Point.ext rfl hb.symm
  rw [factors, h, backwards_singleton, forwards_singleton]
  split_ifs with hM hb
  · rw [backward?_eq_some_iff.2 ⟨rfl, hb⟩, Option.toList_some]
  · rw [hr (Bool.eq_false_iff.2 hb)]
  all_goals
    rw [hr (Bool.eq_false_iff.2 (mt r.colour_eq hM)), backward?, dif_neg hM]
    rfl

/-- The functor that doubles the families of colours. -/
def functor : Operators.{u} ⥤ Assoc where
  obj X := (Fintype.card (Point X) : ℕ)
  map f := map f
  map_id X := MirroredPair.hom_ext fun j => by
    obtain ⟨r, rfl⟩ := (number X).surjective j
    refine (fibre_map (𝟙 X) r).trans ?_
    rw [factors_id]
    rfl
  map_comp {X Y Z} f g := MirroredPair.hom_ext fun j => by
    obtain ⟨r, rfl⟩ := (number Z).surjective j
    refine (fibre_map (f ≫ g) r).trans ?_
    change _ = ((map g).fibre (number Z r)).flatMap (map f).fibre
    rw [fibre_map, factors_comp, List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun x _ => (fibre_map f x).symm

/-- The two points of a member with the colour of the algebra are put together. -/
def folding : functor.{u} ⋙ AssociativeCut.forgetOrders ⟶ forget where
  app X := fun i => some ((number X).symm i).member
  naturality X Y f := funext fun i => by
    obtain ⟨p, rfl⟩ := (number X).surjective i
    change ((value f ((number X).symm (number X p))).map (number Y)).bind
        (fun i => some ((number Y).symm i).member) =
      Hom.map f ((number X).symm (number X p)).member
    rw [Equiv.symm_apply_apply, value]
    cases Hom.map f p.member with
    | none => rfl
    | some j => exact congrArg (fun r : Point Y => some r.member) (Equiv.symm_apply_apply _ _)

/-- The double of an inert morphism has single factors. -/
theorem exists_factors_eq {f : X ⟶ Y} (hf : IsInert f) (r : Point Y) :
    ∃ p, factors f r = [p] := by
  obtain ⟨i, hi, -⟩ := hf.1 r.member
  have hc := hf.2 i r.member hi
  rw [factors, fibre_eq_singleton hf.1 hi, backwards_singleton, forwards_singleton, ← hc]
  split_ifs with h
  · exact ⟨_, by rw [backward?, dif_pos h, Option.toList_some]⟩
  · exact ⟨_, rfl⟩
  all_goals exact ⟨forward i, by rw [backward?, dif_neg h]; rfl⟩

/-- The double of an inert morphism is inert. -/
theorem exists_fibre_eq {f : X ⟶ Y} (hf : IsInert f) (j : Fin (Fintype.card (Point Y))) :
    ∃ i, (map f).fibre j = [i] := by
  obtain ⟨r, rfl⟩ := (number Y).surjective j
  obtain ⟨p, hp⟩ := exists_factors_eq hf r
  exact ⟨number X p, by rw [fibre_map, hp, List.map_singleton]⟩

section Numbering

/-- A renumbering of the members. -/
def renumber {P : Type} {m n : ℕ} (e : P ≃ Fin m) (e' : P ≃ Fin n) : Ass.Hom m n :=
  listHom e e' some (fun r => [r]) List.nodup_singleton fun p r => by
    rw [List.mem_singleton, Option.some_inj]

theorem fibre_renumber {P : Type} {m n : ℕ} (e : P ≃ Fin m) (e' : P ≃ Fin n) (r : P) :
    (renumber e e').fibre (e' r) = [e r] :=
  fibre_listHom _ _ r

variable {J : Type*} [Category J] {F : J ⥤ Assoc} {G : J ⥤ Operators.{u}}

/-- A functor to the associative operad is the double of `G` if its members are numbered by the
points of the double, and the products agree. -/
def toDouble (e : ∀ x, Point (G.obj x) ≃ Fin (F.obj x))
    (he : ∀ {x y} (f : x ⟶ y) (r : Point (G.obj y)),
      Ass.Hom.fibre (F.map f) (e y r) = (factors (G.map f) r).map (e x)) : F ⟶ G ⋙ functor where
  app x := renumber (e x) (number (G.obj x))
  naturality x y f := MirroredPair.hom_ext fun j => by
    obtain ⟨r, rfl⟩ := (number (G.obj y)).surjective j
    refine (congrArg (List.flatMap (Ass.Hom.fibre (F.map f))) (fibre_renumber (e y) _ r)).trans
      (((List.flatMap_singleton _ _).trans (he f r)).trans ?_)
    refine Eq.trans ?_ (congrArg (List.flatMap (renumber (e x) (number _)).fibre)
      (fibre_map (G.map f) r)).symm
    rw [List.flatMap_map, List.map_eq_flatMap]
    exact List.flatMap_congr fun p _ => (fibre_renumber (e x) _ p).symm

/-- Every point of the double comes from one member. -/
theorem exists_fibre_toDouble {e : ∀ x, Point (G.obj x) ≃ Fin (F.obj x)}
    (he : ∀ {x y} (f : x ⟶ y) (r : Point (G.obj y)),
      Ass.Hom.fibre (F.map f) (e y r) = (factors (G.map f) r).map (e x)) (x : J)
    (j : Fin (Fintype.card (Point (G.obj x)))) :
    ∃ i, Ass.Hom.fibre ((toDouble e he).app x) j = [i] := by
  obtain ⟨r, rfl⟩ := (number (G.obj x)).surjective j
  exact ⟨e x r, fibre_renumber (e x) _ r⟩

/-- Putting the two points of each member together, the members of the double go to those of the
family. -/
theorem toDouble_folding {e : ∀ x, Point (G.obj x) ≃ Fin (F.obj x)}
    (he : ∀ {x y} (f : x ⟶ y) (r : Point (G.obj y)),
      Ass.Hom.fibre (F.map f) (e y r) = (factors (G.map f) r).map (e x)) (x : J)
    (p : Point (G.obj x)) :
    (Functor.whiskerRight (toDouble e he) AssociativeCut.forgetOrders.{u} ≫
      Functor.whiskerLeft G folding).app x (e x p) = some p.member := by
  change ((some ((e x).symm (e x p))).map (number (G.obj x))).bind
    (fun i => some ((number (G.obj x)).symm i).member) = some p.member
  rw [Equiv.symm_apply_apply]
  exact congrArg (fun p : Point (G.obj x) => some p.member) (Equiv.symm_apply_apply _ _)

end Numbering

end InfinityCat.TraceDouble
