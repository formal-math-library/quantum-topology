/-
Diagrams of directed strands up to isotopy, curls removed, and the tangles they draw when framings
are forgotten.
-/
import Canon.Lemmas.FurtherTheory.SphereLinkValue.TurnedCap
import Canon.Lemmas.Links2.Proofs.SlicedTangle.TangleRelations
import Canon.Lemmas.Tangle.Ribbon.Proofs.DrawnTangle
import Canon.Lemmas.MixedLemmas.HomflyTangle.FramingIndependence

/-!
# Diagrams up to isotopy and tangles without framing

A diagram of directed strands draws a class of framed tangles, and diagrams of one class are
related by regular isotopy and the moves of curls that keep the framing. If curls may be removed,
the diagrams of two classes are related exactly when the underlying tangles are isotopic.

The classes whose diagrams are related form a congruence on the category of framed tangles. The
functor to the quotient does not see curls, so it depends on the underlying tangle only. Conversely,
a curl between vertical strands changes the framing and not the underlying tangle.

## Main definitions

* `CautisKamnitzer.Joined`: diagrams related by the moves of isotopy.
* `CautisKamnitzer.SameTangle`: classes of framed tangles with isotopic underlying tangles.

## Main results

* `CautisKamnitzer.joined_of_freeEndIsotopic`: diagrams of isotopic tangles are isotopic.
* `CautisKamnitzer.Joined.sameTangle`: isotopic diagrams draw isotopic tangles.
-/

open CategoryTheory Diagram.Layered TangleB TangleB.LayeredDiagram Published2.Links.LayeredIsotopy

noncomputable section

namespace CautisKamnitzer

variable {u v w : List Bool} {D D' E E' M M' : List StrandLayer}

/-- Diagrams between two words that are related by the moves of isotopy. -/
abbrev Joined (u w : List Bool) : List StrandLayer → List StrandLayer → Prop :=
  Generated opposite PEmpty.elim PEmpty.elim IsotopyRelation u w

/-- A curl on the right may be removed. -/
theorem joined_curlRight (o s : Bool) : Joined [s] [s] (curlRight o s) [] :=
  .of_move (.inr ⟨⟨s, o, .inl rfl⟩, rfl⟩) (isDiagram_curlRight o s) rfl

/-- A curl on the left may be removed. -/
theorem joined_curlLeft (o s : Bool) : Joined [s] [s] (curlLeft o s) [] :=
  .of_move (.inr ⟨⟨s, o, .inr rfl⟩, rfl⟩) (isDiagram_curlLeft o s) rfl

/-- Isotopies one above the other. -/
theorem joined_append (h : Joined u v D D') (h' : Joined v w E E') :
    Joined u w (D ++ E) (D' ++ E') := by
  have e : (Layer.whisker [] [] : StrandLayer → StrandLayer) = id :=
    funext fun l => by simp [Layer.whisker]
  have h₁ := h.inside (B := []) (C := E) (w := u) (w' := w) (p := []) (q := []) (by simp [IsPath])
    (by simpa using h'.1)
  have h₂ := h'.inside (B := D') (C := []) (w := u) (w' := w) (p := []) (q := [])
    (by simpa using h.2.1) (by simp [IsPath])
  rw [e] at h₁ h₂
  simp only [List.map_id, List.nil_append, List.append_nil] at h₁ h₂
  exact h₁.trans h₂

/-- Framed isotopic diagrams are isotopic. -/
theorem Joined.of_framedIsotopic (h : FramedIsotopic u w D D') : Joined u w D D' := by
  refine h.of_forall fun M M' h => ?_
  rcases h with h | ⟨o, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · obtain ⟨hM, s, t, h', h'', -⟩ := IsotopyRelation.generated (.inl h)
    exact ⟨hM, s, t, .of_move (.inl h) h' h''⟩
  · exact ⟨List.cons_ne_nil _ _, [s], [s], (joined_curlLeft o s).trans (joined_curlRight o s).symm⟩
  · exact ⟨List.cons_ne_nil _ _, [s], [s],
      joined_append (joined_curlRight o s) (joined_curlRight (!o) s)⟩

/-- The relation between classes of framed tangles which are drawn by isotopic diagrams. -/
def curlRel : HomRel FT := fun X Y f g =>
  ∃ (D D' : List StrandLayer) (h : IsDiagram X D Y) (h' : IsDiagram X D' Y),
    drawn D h = f ∧ drawn D' h' = g ∧ Joined X Y D D'

/-- All diagrams of related classes are isotopic. -/
theorem joined_of_curlRel {h : IsDiagram u D w} {h' : IsDiagram u D' w}
    (e : curlRel (X := FT.of u) (Y := FT.of w) (drawn D h) (drawn D' h')) : Joined u w D D' := by
  obtain ⟨E, E', k, k', e, e', hE⟩ := e
  exact ((Joined.of_framedIsotopic (framedIsotopic_of_drawn_eq h k e.symm)).trans hE).trans
    (Joined.of_framedIsotopic (framedIsotopic_of_drawn_eq k' h' e'))

instance : Congruence curlRel where
  equivalence {X Y} := by
    refine ⟨fun f => ?_, fun {f g} => ?_, fun {f g k} => ?_⟩
    · obtain ⟨D, h, rfl⟩ := exists_drawn_eq (u := X) (w := Y) f
      exact ⟨D, D, h, h, rfl, rfl, .refl h⟩
    · rintro ⟨D, D', h, h', e, e', hD⟩
      exact ⟨D', D, h', h, e', e, hD.symm⟩
    · rintro ⟨D, D', h, h', rfl, rfl, hD⟩ ⟨E, E', k, k', e, rfl, hE⟩
      exact ⟨D, E', h, k', rfl, rfl, (hD.trans (Joined.of_framedIsotopic
        (framedIsotopic_of_drawn_eq h' k e.symm))).trans hE⟩
  comp_left {X Y Z} f g g' := by
    rintro ⟨D, D', h, h', rfl, rfl, hD⟩
    obtain ⟨E, k, rfl⟩ := exists_drawn_eq (u := X) (w := Y) f
    exact ⟨E ++ D, E ++ D', _, _, drawn_append k h, drawn_append k h',
      joined_append (.refl k) hD⟩
  comp_right {X Y Z} f f' g := by
    rintro ⟨D, D', h, h', rfl, rfl, hD⟩
    obtain ⟨E, k, rfl⟩ := exists_drawn_eq (u := Y) (w := Z) g
    exact ⟨D ++ E, D' ++ E, _, _, drawn_append h k, drawn_append h' k,
      joined_append hD (.refl k)⟩

/-- Any number of curls may be removed. -/
theorem joined_twistSlabs (n : ℤ) (s : Bool) (L R : List Bool) :
    Joined (L ++ s :: R) (L ++ s :: R) ((twistSlabs n s L R).map slabLayer) [] := by
  suffices ∀ (o : Bool) (k : ℕ), Joined (L ++ s :: R) (L ++ s :: R)
      ((List.replicate k (curlSlabs o s L R)).flatten.map slabLayer) [] from this _ _
  intro o k
  induction k with
  | zero => exact .refl rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append]
    refine joined_append (D' := []) (E' := []) ?_ ih
    have h := (joined_curlRight o s).inside (B := []) (C := []) (p := L) (q := R)
      (w := L ++ [s] ++ R) (w' := L ++ [s] ++ R) rfl rfl
    simpa [curlSlabs, slabLayer, genPiece, curlRight, Layer.whisker, Piece.cup, Piece.cap,
      Piece.cross] using h

/-- The functor to the classes of isotopic diagrams does not see curls. -/
theorem isCurlBlind_functor : MixedLemmas.IsCurlBlind (Quotient.functor curlRel) := by
  intro n s L R
  refine ((Quotient.functor_map_eq_iff curlRel _ (𝟙 _)).2 ?_).trans
    (CategoryTheory.Functor.map_id _ _)
  refine ⟨(twistSlabs n s L R).map slabLayer, [], (joined_twistSlabs n s L R).1, rfl, ?_, ?_,
    joined_twistSlabs n s L R⟩
  · exact congrArg FT.classFunctor.map (RibbonCat.ofWord_congr (map_layerSlab_map_slabLayer _) _ _)
  · exact FT.classFunctor.map_id _

/-- Diagrams of tangles that are isotopic, whatever their framings, are isotopic. -/
theorem joined_of_freeEndIsotopic {a c : ℕ} {h : IsDiagram u D w} {h' : IsDiagram u D' w}
    {T T' : FramedTangleB a c} (hT : FT.IsMember (drawn D h) T) (hT' : FT.IsMember (drawn D' h') T')
    (i : T.toTangleB.FreeEndIsotopic T'.toTangleB) : Joined u w D D' :=
  joined_of_curlRel
    ((Quotient.functor_map_eq_iff curlRel _ _).1 (isCurlBlind_functor.map_eq hT hT' i))

/-- The classes `f` and `g` of framed tangles have members which are isotopic when their framings
are forgotten. -/
def SameTangle (f g : FramedHom u w) : Prop :=
  ∃ (a c : ℕ) (T T' : FramedTangleB a c), f.IsClassOf T ∧ g.IsClassOf T' ∧
    T.toTangleB.FreeEndIsotopic T'.toTangleB

theorem SameTangle.refl (f : FramedHom u w) : SameTangle f f := by
  obtain ⟨a, c, T, hT⟩ := FramedHom.exists_isClassOf f
  exact ⟨a, c, T, T, hT, hT, .refl _⟩

theorem SameTangle.symm {f g : FramedHom u w} (h : SameTangle f g) : SameTangle g f := by
  obtain ⟨a, c, T, T', hT, hT', i⟩ := h
  exact ⟨a, c, T', T, hT', hT, i.symm⟩

theorem SameTangle.trans {f g k : FramedHom u w} (h : SameTangle f g) (h' : SameTangle g k) :
    SameTangle f k := by
  obtain ⟨a, c, S, S', hS, hS', i⟩ := h
  obtain ⟨_, _, T, T', hT, hT', j⟩ := h'
  obtain ⟨rfl, rfl⟩ := hS'.components hT
  exact ⟨_, _, S, T', hS, hT', (i.trans (hS'.freeEndIsotopic hT).toTangleB).trans j⟩

theorem SameTangle.comp {f f' : FramedHom u v} {g g' : FramedHom v w} (h : SameTangle f f')
    (h' : SameTangle g g') :
    SameTangle (FramedHom.stacking.comp f g) (FramedHom.stacking.comp f' g') := by
  obtain ⟨_, _, S, S', hS, hS', i⟩ := h
  obtain ⟨_, _, T, T', hT, hT', j⟩ := h'
  obtain ⟨a, c, U, hU⟩ := FramedHom.exists_isClassOf (FramedHom.stacking.comp f g)
  obtain ⟨V, hV, k⟩ := FurtherTheory.exists_isClassOf_comp_freeEndIsotopic hS hS' hT hT' i j hU
  exact ⟨a, c, U, V, hU, hV, k⟩

/-- Curls of a strand between vertical strands do not change the underlying tangle. -/
theorem sameTangle_twistSlabs (n : ℤ) (s : Bool) (L R : List Bool) :
    SameTangle (FramedHom.stacking.wordClass _ (isPath_twistSlabs n s L R))
      (FramedHom.strands (L ++ s :: R)) := by
  rw [FramedHom.stacking.wordClass_twistSlabs]
  exact ⟨_, _, _, _, FramedHom.stacking.isClassOf_tensor_twistArcs n s L R,
    FramedHom.isClassOf_mk _ _, .refl _⟩

/-- The side of a curl does not matter. -/
theorem drawn_curlLeft_eq (o s : Bool) :
    drawn _ (isDiagram_curlLeft o s) = drawn _ (isDiagram_curlRight o s) := by
  cases o
  · exact congrArg FT.classFunctor.map (RibbonCat.curlL_neg s)
  · exact congrArg FT.classFunctor.map (RibbonCat.curlL_pos s)

/-- A curl between vertical strands does not change the underlying tangle. -/
theorem sameTangle_curlRight (o s : Bool) (p q : List Bool)
    (h : IsDiagram (p ++ ([s] ++ q)) ((curlRight o s).map (Layer.whisker p q)) (p ++ ([s] ++ q))) :
    SameTangle (drawn _ h) (FramedHom.strands (p ++ ([s] ++ q))) := by
  have e : ((curlRight o s).map (Layer.whisker p q)).map layerSlab =
      twistSlabs (if o then 1 else -1) s p q := by
    cases o <;> simp [twistSlabs, curlSlabs, curlRight, layerSlab, pieceGen, Layer.whisker,
      Piece.cup, Piece.cap, Piece.cross]
  refine Eq.mp ?_ (sameTangle_twistSlabs (if o then 1 else -1) s p q)
  rw [← FramedHom.stacking.real_ofWord]
  exact congrArg (SameTangle · _) (congrArg FT.classFunctor.map
    (RibbonCat.ofWord_congr e (isPath_map_layerSlab h) _).symm)

/-- Isotopic diagrams draw tangles that are isotopic when their framings are forgotten. -/
theorem Joined.sameTangle (h : Joined u w D D') : SameTangle (drawn D h.1) (drawn D' h.2.1) := by
  obtain ⟨hD, hD', h⟩ := h
  suffices ∀ D D' : {D : List StrandLayer // IsDiagram u D w}, Relation.EqvGen _ D D' →
      SameTangle (drawn D.1 D.2) (drawn D'.1 D'.2) from this _ _ h
  intro D D' h
  induction h with
  | rel D D' h =>
    obtain ⟨⟨D, hD⟩, ⟨D', hD'⟩⟩ := D, D'
    obtain ⟨B, C, M, M', p, q, hR | ⟨hR, rfl⟩, e, e'⟩ := h
    · exact drawn_eq_of_isotopic ⟨hD, hD', .rel _ _ ⟨B, C, M, M', p, q, hR, e, e'⟩⟩ ▸ .refl _
    · obtain ⟨s, hM, hs⟩ : ∃ (s : Bool) (hM : IsDiagram [s] M [s]), ∃ o,
          drawn M hM = drawn _ (isDiagram_curlRight o s) := by
        obtain ⟨s, o, rfl | rfl⟩ := hR
        exacts [⟨s, isDiagram_curlRight o s, o, rfl⟩, ⟨s, isDiagram_curlLeft o s, o,
          drawn_curlLeft_eq o s⟩]
      obtain ⟨o, hs⟩ := hs
      have hne : M ≠ [] := by
        obtain ⟨s, o, rfl | rfl⟩ := hR <;> exact List.cons_ne_nil _ _
      simp only at e e'
      subst e
      obtain rfl : D' = B ++ C := by simpa using e'
      obtain ⟨hB, hC⟩ := isDiagram_parts hM hne hD
      have hW : IsDiagram (p ++ ([s] ++ q)) ((curlRight o s).map (Layer.whisker p q))
          (p ++ ([s] ++ q)) := by simpa using isPath_whisker p q (isDiagram_curlRight o s)
      rw [drawn_parts hB hM hC hD rfl, hs, ← drawn_whisker (isDiagram_curlRight o s) hW]
      refine Eq.mp (congrArg (SameTangle _) ?_) ((SameTangle.refl (drawn B hB)).comp
        ((sameTangle_curlRight o s p q hW).comp (SameTangle.refl (drawn C hC))))
      exact (congrArg (FramedHom.stacking.comp (drawn B hB))
        (FramedHom.stacking.strands_comp (drawn C hC))).trans (drawn_append hB hC).symm
  | refl D => exact .refl _
  | symm D D' _ ih => exact ih.symm
  | trans D D' D'' _ _ ih ih' => exact ih.trans ih'

end CautisKamnitzer

end
