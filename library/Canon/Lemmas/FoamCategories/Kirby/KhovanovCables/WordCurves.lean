/-
The components over the summands of the complex of a planar word.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedSlide
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.PortLabels
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Spots
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.WordStrands
import Canon.Lemmas.FoamCategories.Kirby.WordSummands

/-!
# Components over the summands of a word

A summand of the complex of a planar word is the word with its crossings smoothed.  Dots at two of
its places are equal exactly when strands of the smoothed word join the places, and every component
runs through a place.

## Main definitions

* `FoamCat.IsTraced`: places that run along the components of a smoothing.

## Main results

* `FoamCat.piece_summand`: the summands of the complex of a piece.
* `FoamCat.isTraced_word`: the places of a word run along the components of each of its summands.
-/

open CategoryTheory BarNatan
open TemperleyLiebB (Diagram)

noncomputable section

namespace FoamCat

/-- An end of a diagram as an end of a piece. -/
def outEnd {a b : ℕ} : Fin a ⊕ Fin b → Bool × ℕ :=
  Sum.elim (fun x => (false, x)) fun x => (true, x)

theorem outEnd_capAtPartner {n i : ℕ} (h : i ≤ n) (b : Bool) (e : Fin (n + 2) ⊕ Fin n) :
    outEnd (TemperleyLiebB.capAtPartner i h e) = (PlanarPiece.cap i).partner b (outEnd e) := by
  rcases e with x | x
  · simp only [TemperleyLiebB.capAtPartner, outEnd, PlanarPiece.partner, PlanarPiece.turnPartner]
    split_ifs <;> simp_all
  · refine Prod.ext rfl ?_
    exact TemperleyLiebB.skipTwo_val i x

theorem outEnd_cupAt {n i : ℕ} (h : i ≤ n) (b : Bool) (e : Fin n ⊕ Fin (n + 2)) :
    outEnd ((Diagram.cupAt i h).1 e) = (PlanarPiece.cup i).partner b (outEnd e) := by
  have hs : ∀ {a b : ℕ} (x : Fin a ⊕ Fin b), outEnd x.swap = (!(outEnd x).1, (outEnd x).2) := by
    rintro a b (x | x) <;> rfl
  have ht : ∀ e : Bool × ℕ, PlanarPiece.turnPartner true i (!e.1, e.2) =
      (!(PlanarPiece.turnPartner false i e).1, (PlanarPiece.turnPartner false i e).2) := by
    rintro ⟨_ | _, x⟩
    · simp only [PlanarPiece.turnPartner, Bool.not_false, if_true]
      split_ifs <;> rfl
    · rfl
  have key := outEnd_capAtPartner h b e.swap
  change outEnd (Sum.swap (TemperleyLiebB.capAtPartner i h e.swap)) = _
  rw [hs, key]
  refine (ht _).symm.trans ?_
  rw [hs, Bool.not_not]
  rfl

theorem outEnd_capDiagram {n i : ℕ} (h : i + 1 < n) (b : Bool) (e : Fin n ⊕ Fin (n - 2)) :
    outEnd ((capDiagram n i h).1 e) = (PlanarPiece.cap i).partner b (outEnd e) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact outEnd_capAtPartner (by omega) b e

theorem outEnd_crossingDiagram {n i : ℕ} (h : i + 1 < n) (o b : Bool) (e : Fin n ⊕ Fin n) :
    outEnd ((crossingDiagram i h (!o) b).1 e) = (PlanarPiece.cross i o).partner b (outEnd e) := by
  by_cases hb : b = o
  · subst hb
    have : crossingDiagram i h (!b) b = Diagram.cupCap i h := by cases b <;> rfl
    rw [this]
    change outEnd (TemperleyLiebB.cupCapPartner i h e) = _
    rcases e with x | x <;>
      simp only [TemperleyLiebB.cupCapPartner, outEnd, PlanarPiece.partner, true_and, Sum.elim_inl,
        Sum.elim_inr] <;> split_ifs <;> rfl
  · have : crossingDiagram i h (!o) b = Diagram.id n := by
      cases b <;> cases o <;> first | rfl | exact absurd rfl hb
    rw [this]
    simp only [PlanarPiece.partner, hb, false_and, if_false]
    rcases e with x | x <;> rfl

variable {k : Type} [CommRing k]

/-- The smoothing at a summand of the complex of a piece. -/
theorem piece_summand {n : ℕ} {q : PlanarPiece} (hq : q.place + q.ins ≤ n)
    (y : ComplexSummand (pieceComplex k n q).1) :
    ((y.1 : ℤ) = 0 ∨ (y.1 : ℤ) = 1 ∧ ∃ i o, q = .cross i o) ∧
      (((pieceComplex k n q).1.X y.1).X y.2).shift = y.1 ∧
      (((pieceComplex k n q).1.X y.1).X y.2).smoothing.loopCount = 0 ∧
      ∀ e, outEnd ((((pieceComplex k n q).1.X y.1).X y.2).smoothing.toDiagram.1 e) =
        q.partner (decide ((y.1 : ℤ) = 1)) (outEnd e) := by
  have single : ∀ {m : ℕ} (O : Diagram n m)
      (K : TangleKom k (n + m)), K = .single (Smoothing.ofDiagram O) 0 0 →
      ∀ y : ComplexSummand K.1, (y.1 : ℤ) = 0 ∧ ((K.1.X y.1).X y.2).shift = 0 ∧
        ((K.1.X y.1).X y.2).smoothing.loopCount = 0 ∧
        ((K.1.X y.1).X y.2).smoothing.toDiagram = O := by
    rintro m O _ rfl ⟨⟨p, hp⟩, x⟩
    obtain rfl : p = 0 := x.down
    exact ⟨rfl, rfl, rfl, Smoothing.toDiagram_ofDiagram O⟩
  rcases q with i | i | ⟨i, o⟩
  · obtain ⟨h0, h1, h2, h3⟩ := single _ _ (dif_pos (show i ≤ n from hq)) y
    refine ⟨Or.inl h0, h1.trans h0.symm, h2, fun e => ?_⟩
    rw [h3]
    exact outEnd_cupAt hq _ e
  · obtain ⟨h0, h1, h2, h3⟩ := single _ _ (dif_pos (show i + 1 < n from hq)) y
    refine ⟨Or.inl h0, h1.trans h0.symm, h2, fun e => ?_⟩
    rw [h3]
    exact outEnd_capDiagram hq _ e
  · have crossing : ∀ K : TangleKom k (n + n), K = pieceComplex k n (.cross i o) →
        ∀ y : ComplexSummand K.1, ∃ b, (y.1 : ℤ) = (if b = true then 1 else 0) ∧
          (K.1.X y.1).X y.2 = crossingObj k i hq (!o) b (if b = true then 1 else 0) := by
      rintro _ rfl
      rw [pieceComplex, dif_pos (show i + 1 < n from hq)]
      have hpq : (ComplexShape.up ℤ).Rel 0 1 := by simp
      have h0 : (signedCrossing k i hq (!o) 0 hpq).X 0 =
          (Mat_.embedding _).obj (crossingObj k i hq (!o) false 0) := dif_pos rfl
      have h1 : (signedCrossing k i hq (!o) 0 hpq).X 1 =
          (Mat_.embedding _).obj (crossingObj k i hq (!o) true (0 + 1)) :=
        (dif_neg one_ne_zero).trans (dif_pos rfl)
      rintro ⟨⟨p, hp⟩, x⟩
      by_cases e0 : p = 0
      · subst e0
        exact ⟨false, rfl, (embedding_summand _ _ h0).1 x⟩
      by_cases e1 : p = 1
      · subst e1
        exact ⟨true, rfl, (embedding_summand _ _ h1).1 x⟩
      · exact absurd (HomologicalComplex.isZero_double_X _ hpq _ e0 e1) hp
    obtain ⟨b, hb, hy⟩ := crossing _ rfl y
    refine ⟨?_, ?_, ?_, fun e => ?_⟩
    · cases b
      · exact Or.inl hb
      · exact Or.inr ⟨hb, i, o, rfl⟩
    · exact (congrArg ShiftedDotted.shift hy).trans
        ((shift_crossingObj i hq (!o) b _).trans hb.symm)
    · exact (congrArg (fun Z : ShiftedDotted k (n + n) => Z.smoothing.loopCount) hy).trans
        (loopCount_crossingObj i hq (!o) b _)
    · rw [show decide ((y.1 : ℤ) = 1) = b by rw [hb]; cases b <;> rfl]
      exact (congrArg (fun Z : ShiftedDotted k (n + n) => outEnd (Z.smoothing.toDiagram.1 e))
        hy).trans ((congrArg (fun Z : Diagram n n => outEnd (Z.1 e))
          (toDiagram_crossingObj i hq (!o) b _)).trans (outEnd_crossingDiagram hq o b e))

section Places

variable {n : ℕ} {q : PlanarPiece} {w : List PlanarPiece} {σ : ℕ → Bool}

theorem isPlace_zero {x : ℕ} : IsPlace n w (0, x) ↔ x < n := by
  simp [IsPlace, wordAfter]

theorem isPlace_succ {l x : ℕ} : IsPlace n (q :: w) (l + 1, x) ↔ IsPlace (q.after n) w (l, x) := by
  simp [IsPlace, wordAfter]

/-- The strands of the pieces above the lowest one. -/
theorem IsStrand.succ {s t : ℕ × ℕ} (h : IsStrand (q.after n) w (fun l => σ (l + 1)) s t) :
    IsStrand n (q :: w) σ (s.1 + 1, s.2) (t.1 + 1, t.2) := by
  obtain ⟨hs, l, p, e, hp, rfl, rfl⟩ := h
  exact ⟨isPlace_succ.2 hs, l + 1, p, e, hp, Prod.ext (Nat.add_right_comm _ _ _) rfl,
    Prod.ext (Nat.add_right_comm _ _ _) rfl⟩

/-- The places below and above the lowest piece. -/
theorem isPlace_outEnd (e : Fin n ⊕ Fin (q.after n)) :
    IsPlace n (q :: w) (wordEndPlace 0 (outEnd e)) := by
  rcases e with x | x
  · exact isPlace_zero.2 x.isLt
  · exact isPlace_succ.2 (isPlace_zero.2 x.isLt)

/-- A strand belongs to the lowest piece or to one of the others. -/
theorem IsStrand.cases {s t : ℕ × ℕ} (h : IsStrand n (q :: w) σ s t) :
    (∃ e : Fin n ⊕ Fin (q.after n), s = wordEndPlace 0 (outEnd e) ∧
      t = wordEndPlace 0 (q.partner (σ 0) (outEnd e))) ∨
    ∃ s' t' : ℕ × ℕ, IsStrand (q.after n) w (fun l => σ (l + 1)) s' t' ∧ s = (s'.1 + 1, s'.2) ∧
      t = (t'.1 + 1, t'.2) := by
  obtain ⟨hs, _ | l, p, e, hp, rfl, rfl⟩ := h
  · obtain rfl : q = p := Option.some_injective _ hp
    refine Or.inl ?_
    obtain ⟨_ | _, x⟩ := e
    · exact ⟨.inl ⟨x, isPlace_zero.1 hs⟩, rfl, rfl⟩
    · exact ⟨.inr ⟨x, isPlace_zero.1 (isPlace_succ.1 hs)⟩, rfl, rfl⟩
  · have hl : ∀ e, wordEndPlace (l + 1) e = ((wordEndPlace l e).1 + 1, (wordEndPlace l e).2) :=
      fun e => Prod.ext (Nat.add_right_comm _ _ _) rfl
    rw [hl] at hs ⊢
    rw [hl]
    exact Or.inr ⟨_, _, ⟨isPlace_succ.1 hs, l, p, e, hp, rfl, rfl⟩, rfl, rfl⟩

end Places

/-- **The places of a word run along the components** over the smoothing `O`, on which `dot` puts a
dot at every place: the two ends of a strand have one dot, every component runs through a place,
and a function that is constant along the strands is a function on the components. -/
structure IsTraced {N : ℕ} (O : Smoothing N) (n : ℕ) (w : List PlanarPiece) (σ : ℕ → Bool)
    (dot : ℕ × ℕ → DottedCobordism O O) : Prop where
  dot_eq : ∀ s t, IsStrand n w σ s t → dot s = dot t
  cover : ∀ x, ∃ s, IsPlace n w s ∧ dot s = dotAt O x
  label : ∀ {α : Type} (f : ℕ × ℕ → α), (∀ s t, IsStrand n w σ s t → f s = f t) →
    ∃ g : Port O O → α, (∀ x y, (Cobordism.id O).rel.r x y → g x = g y) ∧
      ∀ s, IsPlace n w s → ∃ x, dot s = dotAt O x ∧ g x = f s

/-- Two ports with one dot lie on one component. -/
theorem rel_of_dotAt_eq {N : ℕ} {O : Smoothing N} {x y : Port O O} (h : dotAt O x = dotAt O y) :
    (Cobordism.id O).rel.r x y := by
  have h1 := dots_dotAt O x y
  rw [h, dots_dotAt, if_pos ((Cobordism.id O).rel.refl y)] at h1
  exact not_not.1 fun h2 => one_ne_zero (h1.trans (if_neg h2))

section Stack

/-- The dot at a bottom point of a stack is the dot there in the lower hole. -/
theorem dotMap_lower_bottom {a b c : ℕ} (O : ∀ i, Smoothing (stackSizes a b c i)) (x : Fin a) :
    (stackArcs a b c).dotMap (dotInHole O 1 (.inl (boundaryEquiv a b (.inl x)))) =
      dotAt _ (.inl (boundaryEquiv a c (.inl x))) :=
  dotMap_dotInHole (stackArcs a b c) (isDrawable_stackArcs a b c) O (i := (1 : Fin 2))
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨_, rfl, (congrArg ((stackArcs a b c).endVertex O O)
      (stackArcs_pair_outer_bottom a b c x)).symm⟩)))

/-- The dots at the two ends of an arc between the holes of a stack agree. -/
theorem dotMap_lower_top {a b c : ℕ} (O : ∀ i, Smoothing (stackSizes a b c i)) (x : Fin b) :
    (stackArcs a b c).dotMap (dotInHole O 0 (.inl (boundaryEquiv b c (.inl x)))) =
      (stackArcs a b c).dotMap (dotInHole O 1 (.inl (boundaryEquiv a b (.inr x)))) :=
  dotMap_dotInHole_congr (stackArcs a b c) (isDrawable_stackArcs a b c) O (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨_, rfl,
      (congrArg ((stackArcs a b c).endVertex O O) (stackArcs_pair_upper_bottom a b c x)).symm⟩)))

variable {a c : ℕ} {q : PlanarPiece} {w : List PlanarPiece} {σ : ℕ → Bool}

/-- **Places of a word with one piece more below**, over a stack of smoothings. -/
theorem isTraced_cons (O : ∀ i, Smoothing (stackSizes a (q.after a) c i))
    {dot : ℕ × ℕ → DottedCobordism ((stackArcs a (q.after a) c).smoothing O)
      ((stackArcs a (q.after a) c).smoothing O)}
    {up : ℕ × ℕ → DottedCobordism (O 0) (O 0)}
    (hup : IsTraced (O 0) (q.after a) w (fun l => σ (l + 1)) up)
    (hup₀ : ∀ x : Fin (q.after a), up (0, x) = dotAt (O 0) (.inl (Fin.castAdd c x)))
    (hloop : IsEmpty (O 1).Loop)
    (hpair : ∀ e, outEnd ((Smoothing.toDiagram (m := a) (n := q.after a) (O 1)).1 e) =
      q.partner (σ 0) (outEnd e))
    (h₀ : ∀ x : Fin a, dot (0, x) = dotAt _ (.inl (Fin.castAdd c x)))
    (hs : ∀ l x p, up (l, x) = dotAt (O 0) p →
      dot (l + 1, x) = (stackArcs a (q.after a) c).dotMap (dotInHole O 0 p)) :
    IsTraced ((stackArcs a (q.after a) c).smoothing O) a (q :: w) σ dot := by
  let D := stackArcs a (q.after a) c
  have hD : D.IsDrawable := isDrawable_stackArcs a (q.after a) c
  have low : ∀ e : Fin a ⊕ Fin (q.after a), dot (wordEndPlace 0 (outEnd e)) =
      D.dotMap (dotInHole O 1 (.inl (boundaryEquiv a (q.after a) e))) := by
    rintro (x | y)
    · exact (h₀ x).trans (dotMap_lower_bottom O x).symm
    · exact (hs 0 y _ (hup₀ y)).trans (dotMap_lower_top O y)
  have pair : ∀ e : Fin a ⊕ Fin (q.after a), (O 1).pair (boundaryEquiv a (q.after a) e) =
      boundaryEquiv a (q.after a) ((Smoothing.toDiagram (m := a) (n := (q.after a)) (O 1)).1 e) :=
    fun e => ((boundaryEquiv a (q.after a)).apply_symm_apply _).symm
  have port : ∀ s, IsPlace (q.after a) w s → ∃ p, up s = dotAt (O 0) p := fun s h => by
    obtain ⟨g, -, hg⟩ := hup.label (α := Unit) (fun _ => ()) fun _ _ _ => rfl
    obtain ⟨p, hp, -⟩ := hg s h
    exact ⟨p, hp⟩
  refine ⟨fun s t h => ?_, fun x => ?_, fun {α} f hf => ?_⟩
  · rcases h.cases with ⟨e, rfl, rfl⟩ | ⟨s, t, h', rfl, rfl⟩
    · rw [← hpair, low, low, ← pair]
      refine congrArg (fun z => D.dotMap
        (Function.update (fun j => DottedCobordism.id (O j)) 1 z)) ?_
      exact addDots_congr _ ((Cobordism.id (O 1)).rel_pair _) 1
    · obtain ⟨p, hp⟩ := port s h'.1
      exact (hs _ _ p hp).trans (hs _ _ p ((hup.dot_eq s t h').symm.trans hp)).symm
  · obtain ⟨i, p, hp⟩ := exists_dotMap_eq_addDots D hD rfl (fun q => by
      obtain ⟨e | e, rfl⟩ := (boundaryEquiv a c).surjective q
      · exact ⟨_, stackArcs_pair_outer_bottom a (q.after a) c e⟩
      · exact ⟨_, stackArcs_pair_outer_top a (q.after a) c e⟩) O x
    match i, p, hp with
    | ⟨0, _⟩, p, hp =>
      obtain ⟨s, h, hs'⟩ := hup.cover p
      exact ⟨_, isPlace_succ.2 h, (hs _ _ p hs').trans hp⟩
    | ⟨1, _⟩, .inl p, hp =>
      obtain ⟨e, rfl⟩ := (boundaryEquiv a (q.after a)).surjective p
      exact ⟨_, isPlace_outEnd e, (low e).trans hp⟩
    | ⟨1, _⟩, .inr (.inl p), hp => exact hloop.elim p
    | ⟨1, _⟩, .inr (.inr p), hp => exact hloop.elim p
  · obtain ⟨g', hg, hg'⟩ := hup.label (fun s => f (s.1 + 1, s.2)) fun s t h => hf _ _ h.succ
    let T : Fin a ⊕ Fin (q.after a) → α := fun e => f (wordEndPlace 0 (outEnd e))
    have hT : ∀ e, T ((Smoothing.toDiagram (m := a) (n := q.after a) (O 1)).1 e) = T e :=
      fun e => (congrArg (fun z => f (wordEndPlace 0 z)) (hpair e)).trans
        (hf _ _ ⟨isPlace_outEnd e, 0, q, outEnd e, rfl, rfl, rfl⟩).symm
    have mid : ∀ x : Fin (q.after a), g' (.inl (Fin.castAdd c x)) = T (.inr x) := fun x => by
      obtain ⟨p, hp, hp'⟩ := hg' (0, x) (isPlace_zero.2 x.isLt)
      exact (hg _ _ (rel_of_dotAt_eq ((hup₀ x).symm.trans hp))).trans hp'
    let G : ∀ i, Port (O i) (O i) → α
      | ⟨0, _⟩ => g'
      | ⟨1, _⟩ => Sum.elim (fun p => T ((boundaryEquiv a (q.after a)).symm p))
          (Sum.elim hloop.elim hloop.elim)
    let F : ArcEnd (Fin 2) (stackSizes a (q.after a) c) (a + c) → α :=
      Sum.elim (fun p => Sum.elim (fun x => T (.inl x))
        (fun x => g' (.inl (boundaryEquiv (q.after a) c (.inr x)))) ((boundaryEquiv a c).symm p))
        fun p => G p.1 (.inl p.2)
    have Fout : ∀ e, F (.inl (boundaryEquiv a c e)) = Sum.elim (fun x => T (.inl x))
        (fun x => g' (.inl (boundaryEquiv (q.after a) c (.inr x)))) e := fun e =>
      congrArg _ ((boundaryEquiv a c).symm_apply_apply e)
    have Flow : ∀ e, F (.inr ⟨1, boundaryEquiv a (q.after a) e⟩) = T e := fun e =>
      congrArg T ((boundaryEquiv a (q.after a)).symm_apply_apply e)
    have hF : ∀ x, F (D.pair x) = F x := by
      rintro (p | ⟨⟨_ | _ | _, hi⟩, p⟩)
      · obtain ⟨x | x, rfl⟩ := (boundaryEquiv a c).surjective p
        · exact (congrArg F (stackArcs_pair_outer_bottom a _ c x)).trans
            ((Flow _).trans (Fout (.inl x)).symm)
        · exact (congrArg F (stackArcs_pair_outer_top a _ c x)).trans (Fout (.inr x)).symm
      · obtain ⟨x | x, rfl⟩ := (boundaryEquiv (q.after a) c).surjective p
        · exact (congrArg F (stackArcs_pair_upper_bottom a _ c x)).trans
            ((Flow _).trans (mid x).symm)
        · exact (congrArg F (stackArcs_pair_upper_top a _ c x)).trans (Fout (.inr x))
      · obtain ⟨x | x, rfl⟩ := (boundaryEquiv a (q.after a)).surjective p
        · exact (congrArg F (stackArcs_pair_lower_bottom a _ c x)).trans
            ((Fout (.inl x)).trans (Flow _).symm)
        · exact (congrArg F (stackArcs_pair_lower_top a _ c x)).trans ((mid x).trans (Flow _).symm)
      · omega
    obtain ⟨g, hgr, hgD⟩ := exists_portLabel D hD rfl O F hF G (fun i x y h => by
      match i, x, y, h with
      | ⟨0, _⟩, x, y, h => exact hg x y h
      | ⟨1, _⟩, .inl x, .inl y, h =>
        rcases (Cobordism.idLabel_inl_eq_iff (O 1) x y).1 h with rfl | rfl
        · rfl
        · obtain ⟨e, rfl⟩ := (boundaryEquiv a (q.after a)).surjective x
          exact (Flow e).trans ((hT e).symm.trans
            ((Flow _).symm.trans (congrArg (fun z => F (.inr ⟨1, z⟩)) (pair e).symm)))
      | ⟨1, _⟩, .inr (.inl x), _, _ => exact hloop.elim x
      | ⟨1, _⟩, .inr (.inr x), _, _ => exact hloop.elim x
      | ⟨1, _⟩, _, .inr (.inl x), _ => exact hloop.elim x
      | ⟨1, _⟩, _, .inr (.inr x), _ => exact hloop.elim x) fun _ _ => rfl
    refine ⟨g, hgr, ?_⟩
    rintro ⟨_ | l, x⟩ hx
    · obtain ⟨y, hy, hy'⟩ := hgD 1
        (.inl (boundaryEquiv a (q.after a) (.inl ⟨x, isPlace_zero.1 hx⟩)))
      exact ⟨y, (low (.inl ⟨x, isPlace_zero.1 hx⟩)).trans hy, hy'.trans (Flow _)⟩
    · obtain ⟨p, hp, hp'⟩ := hg' (l, x) (isPlace_succ.1 hx)
      obtain ⟨y, hy, hy'⟩ := hgD 0 p
      exact ⟨y, (hs l x p hp).trans hy, hy'.trans hp'⟩

end Stack

section Word

theorem wordDot_zero (n : ℕ) (w : List PlanarPiece) (x : Fin n) :
    wordDot k n w 0 x = rimDot _ (Fin.castAdd _ x) := by
  cases w <;> exact dif_pos x.isLt

theorem isTraced_nil (n : ℕ) (σ : ℕ → Bool)
    {dot : ℕ × ℕ → DottedCobordism (Smoothing.ofDiagram (Diagram.id n))
      (Smoothing.ofDiagram (Diagram.id n))}
    (h₀ : ∀ x : Fin n, dot (0, x) = dotAt _ (.inl (Fin.castAdd n x))) :
    IsTraced (Smoothing.ofDiagram (Diagram.id n)) n [] σ dot := by
  have hst : ∀ s t, ¬ IsStrand n [] σ s t := by
    rintro s t ⟨-, l, p, e, hp, -⟩
    simp at hp
  have hpair : ∀ e, (Smoothing.ofDiagram (Diagram.id n)).pair (boundaryEquiv n n e) =
      boundaryEquiv n n e.swap := fun e =>
    congrArg (fun z => boundaryEquiv n n ((Diagram.id n).1 z))
      ((boundaryEquiv n n).symm_apply_apply e)
  let v : Fin n ⊕ Fin n → Fin n := Sum.elim id id
  have hd : ∀ e, dot (0, v e) = dotAt _ (.inl (boundaryEquiv n n e)) := by
    rintro (x | x)
    · exact h₀ x
    · refine (h₀ x).trans (Eq.trans ?_ (congrArg (fun z => dotAt _ (.inl z)) (hpair (.inl x))))
      exact addDots_congr _ ((Cobordism.id (Smoothing.ofDiagram (Diagram.id n))).rel_pair _) 1
  refine ⟨fun s t h => (hst s t h).elim, fun x => ?_, fun f _ => ?_⟩
  · rcases x with p | l | l
    · obtain ⟨e, rfl⟩ := (boundaryEquiv n n).surjective p
      exact ⟨_, isPlace_zero.2 (v e).isLt, hd e⟩
    · exact Fin.elim0 l
    · exact Fin.elim0 l
  · refine ⟨Sum.elim (fun p => f (0, v ((boundaryEquiv n n).symm p)))
      (Sum.elim (fun l => Fin.elim0 l) fun l => Fin.elim0 l), fun x y h => ?_, ?_⟩
    · rcases x with p | l | l
      · rcases y with p' | l' | l'
        · rcases (Cobordism.idLabel_inl_eq_iff _ p p').1 h with rfl | rfl
          · rfl
          · obtain ⟨e, rfl⟩ := (boundaryEquiv n n).surjective p
            simp only [Sum.elim_inl, hpair, Equiv.symm_apply_apply]
            rcases e with x | x <;> rfl
        · exact Fin.elim0 l'
        · exact Fin.elim0 l'
      · exact Fin.elim0 l
      · exact Fin.elim0 l
    · rintro ⟨_ | l, x⟩ hx
      · exact ⟨_, h₀ ⟨x, isPlace_zero.1 hx⟩, congrArg (fun z => f (0, ((v z : Fin n) : ℕ)))
          ((boundaryEquiv n n).symm_apply_apply (.inl ⟨x, isPlace_zero.1 hx⟩))⟩
      · exact absurd hx.1 (by simp)

/-- The smoothings of which a summand of a stack is the stack. -/
abbrev summandHoles {a b c : ℕ} {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)} {i : ℤ}
    (z : ((X.stack Y).1.X i).ι) : ∀ j, Smoothing (stackSizes a b c j) := fun j =>
  (((stackFamily X.1 Y.1 j).X (z.1 j).1).X (z.1 j).2).smoothing

/-- A dot on the upper one of the summands whose stack is a summand of a stack. -/
theorem stack_noDot_apply {a b c : ℕ} {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)}
    {A : SpotDot X} {i : ℤ} {z : ((X.stack Y).1.X i).ι} {p}
    (h : A _ (upperSummand z.1).2 = dotAt _ p) :
    A.stack (noDot Y) i z = (stackArcs a b c).dotMap (dotInHole (summandHoles z) 0 p) := by
  refine congrArg (stackArcs _ _ _).dotMap (funext fun j => ?_)
  match j with
  | ⟨0, _⟩ => exact h.trans (dotInHole_self (summandHoles z) 0 p).symm
  | ⟨1, _⟩ => exact (dotInHole_of_ne (summandHoles z) (show (1 : Fin 2) ≠ 0 by decide) p).symm

/-- The dots at the ends of the lowest piece of a word. -/
theorem wordDot_outEnd {n : ℕ} {q : PlanarPiece} {w : List PlanarPiece} {i : ℤ}
    (z : ((wordComplex k n (q :: w)).1.X i).ι) (e : Fin n ⊕ Fin (q.after n)) :
    wordDot k n (q :: w) (wordEndPlace 0 (outEnd e)).1 (outEnd e).2 i z =
      (stackArcs n (q.after n) (wordAfter (q.after n) w)).dotMap
        (dotInHole (summandHoles z) 1 (.inl (boundaryEquiv n (q.after n) e))) := by
  rcases e with x | x
  · exact (congrFun (congrFun (wordDot_zero n (q :: w) x) i) z).trans (dotMap_lower_bottom _ x).symm
  · exact (stack_noDot_apply (congrFun (congrFun (wordDot_zero _ w x) _) _)).trans
      (dotMap_lower_top _ x)

/-- **The places of a word run along the components** over every summand of its complex. -/
theorem isTraced_word : ∀ {n : ℕ} {w : List PlanarPiece}, Fits n w →
    ∀ i (x : ((wordComplex k n w).1.X i).ι),
      IsTraced (((wordComplex k n w).1.X i).X x).smoothing n w (fun l => wordState k n w l i x)
        fun s => wordDot k n w s.1 s.2 i x
  | n, [], _, i, x =>
    isTraced_nil n (dot := fun s => wordDot k n [] s.1 s.2 i x) _ fun y =>
      congrFun (congrFun (wordDot_zero n [] y) i) x
  | n, q :: w, h, i, z => by
    obtain ⟨-, -, h2, h3⟩ := piece_summand (k := k) h.1 (lowerSummand z.1)
    exact isTraced_cons (summandHoles z) (isTraced_word h.2 _ (upperSummand z.1).2)
      (fun x => congrFun (congrFun (wordDot_zero _ w x) _) _) (Fintype.card_eq_zero_iff.1 h2) h3
      (fun x => congrFun (congrFun (wordDot_zero _ (q :: w) x) _) _) fun l x p hp =>
        stack_noDot_apply hp

end Word

end FoamCat

end
