import Canon.LanglandsStatement.HeckeActionOperad.Slots
import Canon.Lemmas.LanglandsTheory.HeckeActionOperad.ColouredOperad

/-!
# Hecke actions as operators of a coloured operad

The category of operators of Hecke actions is equivalent to the full subcategory of the category of
operators of the coloured operad of Hecke actions on the tuples with exactly one module colour.

A map is taken apart into its operations at the positions of the target, which are the colours of
the factorisation part, the scalars and the module (`slotOperation`), and is put together again from
any such family of operations (`ofSlots`).

## Main definitions

* `LanglandsTheory.HeckeActions.toTensor`: the functor to the category of operators; it is full and
  faithful, and `LanglandsTheory.HeckeActions.exists_iso_tuple` describes its image.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.HeckeActionOperad
open ColoredOperad.Tensor (fiber)

namespace LanglandsTheory.HeckeActions

/-! ### Positions of an object -/

variable {X Y Z : HeckeActionOperad.{w}}

/-- The colour at a position. -/
def slotColour : Slot X → Colour.{w}
  | .colour a => .point (X.points.colour a)
  | .scalar _ => .scalar
  | .module => .module X.size

lemma size_slotColour (s : Slot X) : (slotColour s).size = s.labels := by
  rcases s with a | i | _ <;> rfl

/-- Only colours of the same kind or the module are images of a colour. -/
lemma kind_of_slotMap (f : X ⟶ Y) {s : Slot X} {t : Slot Y} (h : slotMap f s = some t)
    (ht : (slotColour t).kind ≠ none) : (slotColour s).kind = (slotColour t).kind := by
  rcases s with a | i | _
  · simp only [slotMap] at h
    split at h
    · obtain rfl := Option.some_injective _ h
      exact absurd rfl ht
    · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h
      rfl
  · obtain ⟨x | k, -, rfl⟩ := Option.map_eq_some_iff.1 h
    · exact absurd rfl ht
    · rfl
  · obtain rfl := Option.some_injective _ h
    exact absurd rfl ht

/-- The labels of a position go to those of its image. -/
def slotLabels (f : X ⟶ Y) (s : Slot X) (t : Slot Y) (h : slotMap f s = some t)
    (l : (slotColour s).Label) : (slotColour t).Label :=
  Fin.cast (size_slotColour t).symm (slotLabel f s t h (Fin.cast (size_slotColour s) l))

/-- The labels of the shapes: a scalar and a module have only one. -/
def shapeLabels (f : X ⟶ Y) : (s : Slot X) → (t : Slot Y) → slotMap f s = some t →
    (slotColour s).shape.Label → (slotColour t).shape.Label
  | .colour a, .colour b, h => f.points.label a b (index_of_slotMap f h)
  | _, _, _ => fun _ => ⟨0, Nat.succ_pos _⟩

/-- The orders of a map at the positions of its target: the colours that act on the module come
after it, in the order of the map. -/
def slotBefore (f : X ⟶ Y) : (t : Slot Y) → (slotColour t).shape.Label → Slot X → Slot X → Prop
  | .colour b, k, .colour a, .colour a' => f.points.before b k a a'
  | .module, _, .colour a, .colour a' => f.before a a'
  | .module, _, .module, .colour a' => IsActingHecke f.act a'
  | _, _, _, _ => False

lemma exists_colour (f : X ⟶ Y) {s : Slot X} {b : Fin Y.points.index.card}
    (h : slotMap f s = some (.colour b)) : ∃ a, s = .colour a := by
  rcases s with a | i | _
  · exact ⟨a, rfl⟩
  · exact nomatch kind_of_slotMap f h nofun
  · exact nomatch h

lemma slotBefore_irrefl (f : X ⟶ Y) {t : Slot Y} {k : (slotColour t).shape.Label} (s : Slot X) :
    ¬ slotBefore f t k s s := by
  rcases t with b | i | _ <;> rcases s with a | i | _ <;> try exact fun h => h
  · exact f.points.before_irrefl b k a
  · exact f.before_irrefl a

lemma slotBefore_trans (f : X ⟶ Y) {t : Slot Y} {k : (slotColour t).shape.Label}
    {s s' s'' : Slot X} (h : slotBefore f t k s s') (h' : slotBefore f t k s' s'') :
    slotBefore f t k s s'' := by
  rcases t with b | i | _ <;> rcases s with a | i | _ <;> rcases s' with a' | i' | _ <;>
    rcases s'' with a'' | i'' | _ <;> first | exact h.elim | exact h'.elim | skip
  · exact f.points.before_trans b k a a' a'' h h'
  · exact f.before_trans a a' a'' h h'
  · exact (f.acting_of_before _ _ h').2

/-- The operation of a map to a position of its target. -/
def slotOperation (f : X ⟶ Y) (t : Slot Y) :
    Operation (fun s : {s : Slot X // slotMap f s = some t} => slotColour s.1) (slotColour t) where
  shape :=
    { label := fun s => shapeLabels f s.1 t s.2
      before := fun k s s' => slotBefore f t k s.1 s'.1
      reflects := by
        rintro ⟨s, h⟩ l l' hl
        rcases t with b | k | _ <;> rcases s with a | i | _ <;> try trivial
        · exact f.points.reflects a b (index_of_slotMap f h) l l' hl
        · exact nomatch kind_of_slotMap f h nofun
        · exact f.cluster_of_act a (isSome_act_of_slotMap f h) l l'
      isHecke_eq_false := by
        rintro ⟨s, h⟩ hk
        rcases t with b | k | _
        · obtain ⟨a, rfl⟩ := exists_colour f h
          exact f.points.isHecke_eq_false a b (index_of_slotMap f h) hk
        · rcases s with a | i | _
          · exact nomatch kind_of_slotMap f h nofun
          · rfl
          · exact nomatch h
        · exact nomatch hk
      exists_eq_label := by
        intro hk j
        rcases t with b | k | _
        · obtain ⟨a, h, i, ha, hi⟩ := f.points.exists_eq_label b hk j
          exact ⟨⟨.colour a, (if_neg (not_isSome_act f h)).trans (congrArg _ h)⟩, i, ha, hi⟩
        · exact nomatch hk
        · exact ⟨⟨.module, rfl⟩, (0 : Fin 1), rfl, Subsingleton.elim (α := Fin 1) _ _⟩
      before_congr := by
        intro k k' h
        funext ⟨s, hs⟩ ⟨s', hs'⟩
        rcases t with b | i | _ <;> rcases s with a | i | _ <;> rcases s' with a' | i' | _ <;>
          try rfl
        exact congrFun (congrFun (f.points.before_congr b k k' h) a) a'
      meets_of_before := by
        rintro k ⟨s, hs⟩ ⟨s', hs'⟩ h
        rcases t with b | i | _ <;> rcases s with a | i | _ <;> rcases s' with a' | i' | _ <;>
          try exact h.elim
        · obtain ⟨⟨ha, _, l, hl⟩, ha', _, l', hl'⟩ := f.points.meets_of_before b k a a' h
          exact ⟨⟨ha, l, hl⟩, ha', l', hl'⟩
        · obtain ⟨ha, ha'⟩ := f.acting_of_before a a' h
          exact ⟨⟨ha.2, 0, trivial⟩, ha'.2, 0, trivial⟩
        · exact ⟨⟨rfl, 0, trivial⟩, h.2, 0, trivial⟩
      acyclic := by
        intro s h
        by_cases ht : ∃ b, t = .colour b
        · obtain ⟨b, rfl⟩ := ht
          choose g hg using fun s : {s : Slot X // slotMap f s = some (.colour b)} =>
            exists_colour f s.2
          refine f.points.acyclic (g s) (h.lift g fun s s' ⟨k, h⟩ => ⟨b, k, ?_⟩)
          rwa [hg s, hg s'] at h
        · let r (s s' : {s : Slot X // slotMap f s = some t}) : Prop := slotBefore f t 0 s.1 s'.1
          have : IsTrans _ r := ⟨fun _ _ _ => slotBefore_trans f⟩
          refine slotBefore_irrefl f s.1 (Relation.transGen_minimal (r' := r) ?_ s s h)
          rintro s s' ⟨k, h⟩
          have : Subsingleton (slotColour t).shape.Label := subsingleton_shape fun hk => ht (by
            rcases t with b | i | _
            exacts [⟨b, rfl⟩, (nomatch hk), (nomatch hk)])
          obtain rfl : k = 0 := Subsingleton.elim _ _
          exact h
      before_trans := fun _ _ _ _ => slotBefore_trans f
      before_total := by
        rintro k ⟨s, hs⟩ ⟨s', hs'⟩ ⟨ha, l, hl⟩ ⟨ha', l', hl'⟩ hne
        have hne' : s ≠ s' := fun e => hne (Subtype.ext e)
        rcases t with b | i | _
        · obtain ⟨a, rfl⟩ := exists_colour f hs
          obtain ⟨a', rfl⟩ := exists_colour f hs'
          exact f.points.before_total b k a a' ⟨ha, index_of_slotMap f hs, l, hl⟩
            ⟨ha', index_of_slotMap f hs', l', hl'⟩ fun e => hne' (congrArg _ e)
        · rcases s with a | i | _
          · exact nomatch kind_of_slotMap f hs nofun
          · exact nomatch ha
          · exact nomatch hs
        · rcases s with a | i | _ <;> rcases s' with a' | i' | _ <;>
            first | exact absurd ha Bool.false_ne_true | exact absurd ha' Bool.false_ne_true | skip
          · exact f.before_total a a' ⟨isSome_act_of_slotMap f hs, ha⟩
              ⟨isSome_act_of_slotMap f hs', ha'⟩ fun e => hne' (congrArg _ e)
          · exact Or.inr ⟨isSome_act_of_slotMap f hs, ha⟩
          · exact Or.inl ⟨isSome_act_of_slotMap f hs', ha'⟩
          · exact absurd rfl hne }
  label s := slotLabels f s.1 t s.2
  toShape_label := by
    rintro ⟨s, h⟩ l
    rcases t with b | k | _ <;> rcases s with a | i | _ <;>
      first | rfl | exact Fin.elim0 l | exact nomatch kind_of_slotMap f h nofun
  kind_eq h s := kind_of_slotMap f s.2 h
  existsUnique_module h := by
    rcases t with b | k | _
    · exact nomatch h
    · exact nomatch h
    · refine ⟨⟨.module, rfl⟩, rfl, ?_⟩
      rintro ⟨a | i | _, h⟩ hs
      · exact nomatch hs
      · exact nomatch hs
      · rfl
  module_before := by
    rintro k ⟨s, h⟩ ⟨s', h'⟩ hs hs' hne
    rcases s with a | i | _
    · exact nomatch hs
    · exact nomatch hs
    · obtain rfl : .module = t := Option.some_injective _ h
      rcases s' with a' | i' | _
      · exact ⟨isSome_act_of_slotMap f h', hs'⟩
      · exact nomatch hs'
      · exact absurd rfl hne

lemma slotMap_of_act (f : X ⟶ Y) {a : Fin X.points.index.card} (h : (f.act a).isSome) :
    slotMap f (.colour a) = some .module :=
  if_pos h

lemma slotMap_of_index (f : X ⟶ Y) {a : Fin X.points.index.card} {b : Fin Y.points.index.card}
    (h : f.points.index a = some b) : slotMap f (.colour a) = some (.colour b) :=
  (if_neg (not_isSome_act f h)).trans (congrArg _ h)

/-- Positions in the order of a composite lie over positions in the order of the second map, or over
one position and are in the order of the first. -/
lemma slotBefore_comp (f : X ⟶ Y) (g : Y ⟶ Z) {s s' : Slot X} {t t' : Slot Y} {r : Slot Z}
    (hf : slotMap f s = some t) (hf' : slotMap f s' = some t') (hg : slotMap g t = some r)
    (hg' : slotMap g t' = some r) {k : (slotColour r).shape.Label}
    (h : slotBefore (f ≫ g) r k s s') :
    slotBefore g r k t t' ∨ t = t' ∧
      ∃ n, (slotColour r).shape.cluster (shapeLabels g t r hg n) k ∧ slotBefore f t n s s' := by
  have act : ∀ {a t}, slotMap f (.colour a) = some t → (f.act a).isSome → t = .module :=
    fun h h' => Option.some_injective _ (h.symm.trans (slotMap_of_act f h'))
  have ind : ∀ {a t b}, slotMap f (.colour a) = some t → f.points.index a = some b →
      t = .colour b := fun h h' => Option.some_injective _ (h.symm.trans (slotMap_of_index f h'))
  rcases r with c | i | _ <;> rcases s with a | i | _ <;> rcases s' with a' | i' | _ <;>
    try exact h.elim
  · obtain ⟨-, -, ⟨b, _, n, hb, hb', hn, h⟩ | ⟨b, b', hb, hb', h⟩⟩ := h
    · obtain rfl := ind hf hb
      obtain rfl := ind hf' hb'
      exact Or.inr ⟨rfl, n, hn, h⟩
    · obtain rfl := ind hf hb
      obtain rfl := ind hf' hb'
      exact Or.inl h
  · obtain ⟨-, ⟨h₀, hk⟩, ⟨ha, ha', h⟩ | ⟨ha, hn⟩ | ⟨b, b', hb, hb', h⟩⟩ := h
    · obtain rfl := act hf ha
      obtain rfl := act hf' ha'
      exact Or.inr ⟨rfl, 0, trivial, h⟩
    · obtain rfl := act hf ha
      obtain ⟨b', hb', h'⟩ := ((isSome_compAct f g a').1 h₀).resolve_left hn
      obtain rfl := ind hf' hb'
      exact Or.inl ⟨h', f.points.hecke_of_meets hb' hk⟩
    · obtain rfl := ind hf hb
      obtain rfl := ind hf' hb'
      exact h.imp (fun h => h) fun ⟨e, j, h⟩ => ⟨congrArg _ e, j, trivial, h⟩
  · obtain rfl : .module = t := Option.some_injective _ hf
    rcases acting_comp f g h with ha' | ⟨b', hb', h⟩
    · obtain rfl := act hf' ha'.1
      exact Or.inr ⟨rfl, 0, trivial, ha'⟩
    · obtain rfl := ind hf' hb'
      exact Or.inl h

lemma slotLabels_comp (f : X ⟶ Y) (g : Y ⟶ Z) {s : Slot X} {t : Slot Y} {r : Slot Z}
    (hf : slotMap f s = some t) (hg : slotMap g t = some r) (h : slotMap (f ≫ g) s = some r)
    (l : (slotColour s).Label) :
    slotLabels (f ≫ g) s r h l = slotLabels g t r hg (slotLabels f s t hf l) :=
  congrArg (Fin.cast _) (slotLabel_comp f g hf hg h _)

/-! ### The functor to the category of operators -/

/-- The positions of an object, numbered. -/
def slotEquiv (X : HeckeActionOperad.{w}) : Fin X.positions ≃ Slot X where
  toFun := X.slot
  invFun
    | .colour a => Fin.castAdd _ a
    | .scalar i => Fin.natAdd _ i.castSucc
    | .module => Fin.natAdd _ (Fin.last _)
  left_inv p := by
    induction p using Fin.addCases with
    | left a => rw [slot_castAdd]
    | right i =>
      rw [slot_natAdd]
      induction i using Fin.lastCases with
      | last => rw [Fin.lastCases_last]
      | cast i => rw [Fin.lastCases_castSucc]
  right_inv s := by
    rcases s with a | i | _
    · exact slot_castAdd a
    · exact (slot_natAdd _).trans (Fin.lastCases_castSucc _)
    · exact (slot_natAdd _).trans Fin.lastCases_last

lemma positionsMap_eq_some_iff (f : X ⟶ Y) (p : Fin X.positions) (q : Fin Y.positions) :
    positionsMap f p = some q ↔ slotMap f (X.slot p) = some (Y.slot q) := by
  rw [← slot_positionsMap]
  exact ((Option.map_injective (slotEquiv Y).injective).eq_iff (b := some q)).symm

/-- The positions over a position of the target. -/
noncomputable def fibreEquiv (f : X ⟶ Y) (q : Fin Y.positions) :
    fiber (FinPointed.ofPartial (positionsMap f)) q ≃
      {s : Slot X // slotMap f s = some (Y.slot q)} :=
  (slotEquiv X).subtypeEquiv fun p => positionsMap_eq_some_iff f p q

/-- An object as a tuple of colours. -/
abbrev tuple (X : HeckeActionOperad.{w}) : ColoredOperad.Tensor colouredOperad.{w} :=
  ⟨X.positions, fun p => slotColour (X.slot p)⟩

/-- A map as a map of tuples of colours. -/
noncomputable def operator (f : X ⟶ Y) : tuple X ⟶ tuple Y :=
  ColoredOperad.Tensor.Hom.mk (FinPointed.ofPartial (positionsMap f)) fun q =>
    (slotOperation f (Y.slot q)).relabel (fibreEquiv f q)

lemma operator_comp (f : X ⟶ Y) (g : Y ⟶ Z) : operator (f ≫ g) = operator f ≫ operator g := by
  refine eq_comp (fun i => (positionsMap_comp f g i).trans ?_) (fun q p i h l => ?_)
    fun q k p p' i i' h h' hb => ?_
  · change _ = (FinPointed.ofPartial (positionsMap g)).hom.toFun (positionsMap f i)
    rcases positionsMap f i with _ | j <;> rfl
  · exact slotLabels_comp f g (fibreEquiv f p.1 i).2 (fibreEquiv g q p).2 _ l
  · refine (slotBefore_comp f g (fibreEquiv f p.1 i).2 (fibreEquiv f p'.1 i').2
      (fibreEquiv g q p).2 (fibreEquiv g q p').2 hb).imp (fun h => h) ?_
    rintro ⟨e, n, hn, h⟩
    obtain e := (slotEquiv Y).injective e
    exact ⟨e, n, i'.2.trans (congrArg some e.symm), hn, h⟩

/-! ### Maps with given operations -/

section OfSlots

variable (m : Slot X → Option (Slot Y))
  (φ : ∀ t, Operation (fun s : {s : Slot X // m s = some t} => slotColour s.1) (slotColour t))

/-- The colour of the factorisation part at a position. -/
def colourOf : Option (Slot Y) → Option (Fin Y.points.index.card)
  | some (.colour b) => some b
  | _ => none

lemma colourOf_eq_some {s : Option (Slot Y)} {b : Fin Y.points.index.card} :
    colourOf s = some b ↔ s = some (.colour b) := by
  rcases s with _ | b' | i | _ <;> simp [colourOf]

/-- The scalar, or the module, at a position. -/
def scalarOf : Option (Slot Y) → MarkedPos Unit Y.scalars.card
  | some (.scalar i) => MarkedPos.elem i
  | some .module => MarkedPos.marked ()
  | _ => MarkedPos.base

include φ in
lemma module_of_slots : m .module = some .module := by
  obtain ⟨⟨a | i | _, h⟩, hs, -⟩ := (φ .module).existsUnique_module rfl
  exacts [(nomatch hs), (nomatch hs), h]

include φ in
lemma kind_of_slots {s : Slot X} {t : Slot Y} (h : m s = some t) (ht : (slotColour t).kind ≠ none) :
    (slotColour s).kind = (slotColour t).kind :=
  (φ t).kind_eq ht ⟨s, h⟩

include φ in
lemma exists_colour_of_slots {s : Slot X} {b : Fin Y.points.index.card}
    (h : m s = some (.colour b)) : ∃ a, s = .colour a := by
  rcases s with a | i | _
  exacts [⟨a, rfl⟩, (nomatch kind_of_slots m φ h nofun), (nomatch kind_of_slots m φ h nofun)]

/-- The colours over a colour of the factorisation part. -/
noncomputable def colourEquiv (b : Fin Y.points.index.card) :
    fiber (FinPointed.ofPartial fun a : Fin X.points.index.card => colourOf (m (.colour a))) b ≃
      {s : Slot X // m s = some (.colour b)} :=
  Equiv.ofBijective (fun a => ⟨.colour a.1, colourOf_eq_some.1 a.2⟩) (by
    refine ⟨fun a a' h => Subtype.ext (Slot.colour.inj (congrArg Subtype.val h)), fun ⟨s, h⟩ => ?_⟩
    obtain ⟨a, rfl⟩ := exists_colour_of_slots m φ h
    exact ⟨⟨a, colourOf_eq_some.2 h⟩, rfl⟩)

open Classical in
/-- The labels of a colour that acts. -/
noncomputable def actOf (a : Fin X.points.index.card) :
    Option ((X.points.colour a).Label → Fin Y.size) :=
  if h : m (.colour a) = some .module then some ((φ .module).label ⟨.colour a, h⟩) else none

lemma isSome_actOf (a : Fin X.points.index.card) :
    (actOf m φ a).isSome ↔ m (.colour a) = some .module := by
  rw [actOf]
  split_ifs with h
  exacts [iff_of_true rfl h, iff_of_false Bool.false_ne_true h]

/-- The map with given operations at the positions. -/
noncomputable def ofSlots : X ⟶ Y where
  points := FactorisationOperad.ofOperations (ColoredOperad.Tensor.Hom.mk
    (FinPointed.ofPartial fun a => colourOf (m (.colour a)))
    fun b => (φ (.colour b)).shape.relabel (colourEquiv m φ b))
  scalars i := scalarOf (m (.scalar i))
  act := actOf m φ
  index_of_act a h := by
    change colourOf (m (.colour a)) = none
    rw [(isSome_actOf m φ a).1 h]
    rfl
  cluster_of_act a h l l' :=
    (φ .module).shape.reflects ⟨.colour a, (isSome_actOf m φ a).1 h⟩ l l' trivial
  label := (φ .module).label ⟨.module, module_of_slots m φ⟩
  before a a' := ∃ h h', (φ .module).shape.before (0 : Fin 1) ⟨.colour a, h⟩ ⟨.colour a', h'⟩
  acting_of_before a a' := by
    rintro ⟨h, h', hb⟩
    obtain ⟨⟨ha, -⟩, ha', -⟩ := (φ .module).shape.meets_of_before _ _ _ hb
    exact ⟨⟨(isSome_actOf m φ a).2 h, ha⟩, (isSome_actOf m φ a').2 h', ha'⟩
  before_irrefl a := fun ⟨h, h', hb⟩ => (φ .module).shape.acyclic _ (.single ⟨_, hb⟩)
  before_trans a a' a'' := fun ⟨h, _, hb⟩ ⟨_, h', hb'⟩ =>
    ⟨h, h', (φ .module).shape.before_trans _ _ _ _ hb hb'⟩
  before_total a a' ha ha' hne := by
    refine ((φ .module).shape.before_total (0 : Fin 1) ⟨.colour a, (isSome_actOf m φ a).1 ha.1⟩
      ⟨.colour a', (isSome_actOf m φ a').1 ha'.1⟩ ⟨ha.2, 0, trivial⟩ ⟨ha'.2, 0, trivial⟩
      fun e => hne (Slot.colour.inj (congrArg Subtype.val e))).imp ?_ ?_
    exacts [fun h => ⟨_, _, h⟩, fun h => ⟨_, _, h⟩]

lemma slotMap_ofSlots (s : Slot X) : slotMap (ofSlots m φ) s = m s := by
  rcases s with a | i | _
  · by_cases h : m (.colour a) = some .module
    · exact (slotMap_of_act _ ((isSome_actOf m φ a).2 h)).trans h.symm
    · refine (if_neg ((isSome_actOf m φ a).not.2 h)).trans ?_
      change (colourOf (m (.colour a))).map _ = _
      rcases hm : m (.colour a) with _ | b | i | _
      exacts [rfl, rfl, (nomatch kind_of_slots m φ hm nofun), absurd hm h]
  · change (scalarOf (m (.scalar i))).map _ = _
    rcases hm : m (.scalar i) with _ | b | k | _
    exacts [rfl, (nomatch kind_of_slots m φ hm nofun), rfl, rfl]
  · exact (module_of_slots m φ).symm

lemma slotLabels_ofSlots (s : Slot X) (t : Slot Y) (h) (h' : m s = some t) (l) :
    slotLabels (ofSlots m φ) s t h l = (φ t).label ⟨s, h'⟩ l := by
  rcases s with a | i | _
  · rcases t with b | k | _
    · exact ((φ (.colour b)).toShape_label ⟨.colour a, h'⟩ l).symm
    · exact nomatch kind_of_slots m φ h' nofun
    · have hg : actOf m φ a = some ((φ .module).label ⟨.colour a, h'⟩) := dif_pos h'
      exact congrFun (Option.some_injective _ ((Option.some_get _).trans hg)) l
  · exact Fin.elim0 l
  · rcases t with b | k | _
    exacts [(nomatch h), (nomatch h), rfl]

lemma slotBefore_ofSlots {t : Slot Y} {k} {s s' : Slot X} (h : m s = some t) (h' : m s' = some t)
    (hb : slotBefore (ofSlots m φ) t k s s') : (φ t).shape.before k ⟨s, h⟩ ⟨s', h'⟩ := by
  rcases t with b | i | _ <;> rcases s with a | i | _ <;> rcases s' with a' | i' | _ <;>
    try exact hb.elim
  · obtain ⟨_, _, hb⟩ := hb
    exact hb
  · obtain ⟨_, _, hb⟩ := hb
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hb
  · exact (φ .module).module_before k ⟨.module, h⟩ ⟨.colour a', h'⟩ rfl hb.2
      fun e => nomatch congrArg Subtype.val e

end OfSlots

/-! ### The comparison -/

/-- Every operation on inputs numbered in another way is obtained by numbering them so. -/
lemma relabel_surjective {O : ColoredOperad.{w, 0}} {I I' : Type} [Finite I] [Finite I']
    (e : I ≃ I') (x : I' → O.Color) (y : O.Color) :
    Function.Surjective (O.str.relabel e : O.Mul I' x y → O.Mul I (x ∘ e) y) := fun φ => by
  have hx : (x ∘ e) ∘ e.symm = x := funext fun i => congrArg x (e.apply_symm_apply i)
  refine ⟨cast (congrArg (fun x => O.Mul I' x y) hx) (O.str.relabel e.symm φ), eq_of_heq ?_⟩
  exact (ColoredOperad.relabel_heq_congr e hx.symm (cast_heq _ _)).trans
    ((heq_of_eq (O.str.relabel_trans _ _ _)).trans
      (ColoredOperad.relabel_heq_self _ (fun i => e.symm_apply_apply i) φ))

lemma operator_surjective :
    Function.Surjective (operator : (X ⟶ Y) → (tuple X ⟶ tuple Y)) := by
  intro G
  let m : Slot X → Option (Slot Y) := fun s =>
    (G.base.hom.toFun (some ((slotEquiv X).symm s))).map Y.slot
  have hm : ∀ p, m (X.slot p) = (G.base.hom.toFun (some p)).map Y.slot := fun p =>
    congrArg (fun p => (G.base.hom.toFun (some p)).map Y.slot) ((slotEquiv X).symm_apply_apply p)
  let e : ∀ q, fiber G.base q ≃ {s : Slot X // m s = some (Y.slot q)} := fun q =>
    (slotEquiv X).subtypeEquiv fun p => by
      change G.base.hom.toFun (some p) = some q ↔ m (X.slot p) = some (Y.slot q)
      rw [hm]
      exact ((Option.map_injective (slotEquiv Y).injective).eq_iff (b := some q)).symm
  have : Finite (Slot X) := .of_equiv _ (slotEquiv X)
  choose ψ hψ using fun q => relabel_surjective (O := colouredOperad) (e q)
    (fun s => slotColour s.1) (slotColour (Y.slot q)) (G.mul q)
  let φ := Equiv.piCongrLeft (fun t => Operation (fun s : {s : Slot X // m s = some t} =>
    slotColour s.1) (slotColour t)) (slotEquiv Y) ψ
  have hφ : ∀ q, (φ (Y.slot q)).relabel (e q) = G.mul q := fun q =>
    (congrArg (Operation.relabel (e q)) (Equiv.piCongrLeft_apply_apply (fun t =>
      Operation (fun s : {s : Slot X // m s = some t} => slotColour s.1) (slotColour t))
      (slotEquiv Y) ψ q)).trans (hψ q)
  refine ⟨ofSlots m φ, tensor_hom_ext (fun p => ?_) (fun q i h h' l => ?_)
    fun q k i i' h₁ h₁' h₂ h₂' h => ?_⟩
  · refine Option.map_injective (slotEquiv Y).injective ?_
    exact (slot_positionsMap (ofSlots m φ) p).trans ((slotMap_ofSlots m φ _).trans (hm p))
  · rw [← hφ]
    exact slotLabels_ofSlots m φ _ _ _ (e q ⟨i, h'⟩).2 l
  · rw [← hφ]
    exact slotBefore_ofSlots m φ (e q ⟨i, h₂⟩).2 (e q ⟨i', h₂'⟩).2 h

/-- A map is given by its operations at the positions. -/
lemma ofSlots_slotOperation (f : X ⟶ Y) : ofSlots (slotMap f) (slotOperation f) = f := by
  refine HeckeActionOperad.Hom.ext_of (LanglandsStatement.FactorisationOperad.Hom.ext_of
    (funext fun a => ?_) (fun _ _ _ _ _ => rfl) fun b k a a' => ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩)
    (funext fun i => ?_) (fun a => ?_) rfl fun a a' => ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
  · change colourOf (slotMap f (.colour a)) = f.points.index a
    by_cases ha : (f.act a).isSome
    · rw [slotMap_of_act f ha, f.index_of_act a ha]
      rfl
    · rw [show slotMap f (.colour a) = _ from if_neg ha]
      rcases f.points.index a with _ | b <;> rfl
  · obtain ⟨⟨-, ha, -⟩, -, ha', -⟩ := f.points.meets_of_before b k a a' h
    exact ⟨colourOf_eq_some.2 (slotMap_of_index f ha),
      colourOf_eq_some.2 (slotMap_of_index f ha'), h⟩
  · change scalarOf ((f.scalars i).map _) = f.scalars i
    rcases f.scalars i with _ | _ | k <;> rfl
  · by_cases ha : (f.act a).isSome
    · exact (dif_pos (slotMap_of_act f ha)).trans (Option.some_get ha)
    · exact (dif_neg fun h => ha (isSome_act_of_slotMap f h)).trans
        (Option.not_isSome_iff_eq_none.1 ha).symm
  · obtain ⟨⟨ha, -⟩, ha', -⟩ := f.acting_of_before a a' h
    exact ⟨slotMap_of_act f ha, slotMap_of_act f ha', h⟩

/-- Maps are equal when they have the same labels at the positions and the order of one is that of
the other. -/
lemma ofSlots_congr {m m' : Slot X → Option (Slot Y)}
    {φ : ∀ t, Operation (fun s : {s : Slot X // m s = some t} => slotColour s.1) (slotColour t)}
    {φ' : ∀ t, Operation (fun s : {s : Slot X // m' s = some t} => slotColour s.1) (slotColour t)}
    (hm : ∀ s, m s = m' s) (hl : ∀ t s h h' l, (φ t).label ⟨s, h⟩ l = (φ' t).label ⟨s, h'⟩ l)
    (ho : ∀ t k s s' h₁ h₁' h₂ h₂', (φ t).shape.before k ⟨s, h₁⟩ ⟨s', h₁'⟩ →
      (φ' t).shape.before k ⟨s, h₂⟩ ⟨s', h₂'⟩) : ofSlots m φ = ofSlots m' φ' := by
  obtain rfl : m = m' := funext hm
  exact congrArg _ (funext fun t => Operation.ext_of (fun s => hl t s.1 s.2 s.2)
    fun k s s' => ho t k s.1 s'.1 s.2 s'.2 s.2 s'.2)

lemma operator_injective :
    Function.Injective (operator : (X ⟶ Y) → (tuple X ⟶ tuple Y)) := by
  intro f g h
  have hb : ∀ p, positionsMap f p = positionsMap g p := fun p =>
    congrArg (fun F : tuple X ⟶ tuple Y => F.base.hom.toFun (some p)) h
  have key : ∀ {F G : tuple X ⟶ tuple Y}, F = G → ∀ q, (∀ i h h' l,
      Operation.label (F.mul q) ⟨i, h⟩ l = Operation.label (G.mul q) ⟨i, h'⟩ l) ∧
      ∀ k i i' h₁ h₁' h₂ h₂', (Operation.shape (F.mul q)).before k ⟨i, h₁⟩ ⟨i', h₁'⟩ →
        (Operation.shape (G.mul q)).before k ⟨i, h₂⟩ ⟨i', h₂'⟩ := by
    rintro F _ rfl q
    exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ h => h⟩
  rw [← ofSlots_slotOperation f, ← ofSlots_slotOperation g]
  refine ofSlots_congr (fun s => ?_) (fun t s h₁ h₂ l => ?_) fun t k s s' h₁ h₁' h₂ h₂' hb => ?_
  · obtain ⟨p, rfl⟩ := (slotEquiv X).surjective s
    exact (slot_positionsMap f p).symm.trans
      ((congrArg (Option.map Y.slot) (hb p)).trans (slot_positionsMap g p))
  · obtain ⟨p, rfl⟩ := (slotEquiv X).surjective s
    obtain ⟨q, rfl⟩ := (slotEquiv Y).surjective t
    exact (key h q).1 p ((positionsMap_eq_some_iff f p q).2 h₁)
      ((positionsMap_eq_some_iff g p q).2 h₂) l
  · obtain ⟨p, rfl⟩ := (slotEquiv X).surjective s
    obtain ⟨p', rfl⟩ := (slotEquiv X).surjective s'
    obtain ⟨q, rfl⟩ := (slotEquiv Y).surjective t
    exact (key h q).2 k p p' ((positionsMap_eq_some_iff f p q).2 h₁)
      ((positionsMap_eq_some_iff f p' q).2 h₁') ((positionsMap_eq_some_iff g p q).2 h₂)
      ((positionsMap_eq_some_iff g p' q).2 h₂') hb

/-- An object as a tuple of colours of the coloured operad of Hecke actions, and a map as a family
of operations. -/
noncomputable def toTensor : HeckeActionOperad.{w} ⥤ ColoredOperad.Tensor colouredOperad.{w} where
  obj := tuple
  map := operator
  map_id X := by
    obtain ⟨u, hu⟩ := operator_surjective (𝟙 (tuple X))
    rw [← Category.comp_id (operator (𝟙 X)), ← hu, ← operator_comp, Category.id_comp]
  map_comp := operator_comp

instance : toTensor.{w}.Full := ⟨fun G => operator_surjective G⟩

instance : toTensor.{w}.Faithful := ⟨fun h => operator_injective h⟩

/-! ### Tuples with one module -/

lemma kind_slotColour {s : Slot X} (h : (slotColour s).kind = none) : s = .module := by
  rcases s with a | i | _
  exacts [(nomatch h), (nomatch h), rfl]

/-- The tuples of colours with exactly one module colour. -/
abbrev oneModule : ObjectProperty (ColoredOperad.Tensor colouredOperad.{w}) :=
  fun T => ∃! i, Colour.kind (T.color i) = none

lemma oneModule_toTensor (X : HeckeActionOperad.{w}) : oneModule (toTensor.obj X) := by
  refine ⟨(slotEquiv X).symm .module, ?_, fun i hi => ?_⟩
  · change (slotColour (slotEquiv X ((slotEquiv X).symm .module))).kind = none
    rw [Equiv.apply_symm_apply]
    rfl
  · exact (slotEquiv X).eq_symm_apply.2 (kind_slotColour hi)

/-- Every tuple of colours with exactly one module colour is isomorphic to that of an object. -/
lemma exists_iso_tuple (T : ColoredOperad.Tensor colouredOperad.{w}) (h : oneModule T) :
    ∃ X : HeckeActionOperad.{w}, Nonempty (toTensor.obj X ≅ T) := by
  classical
  obtain ⟨i₀, h₀, hu⟩ := h
  obtain ⟨m, hm⟩ : ∃ m, T.color i₀ = Colour.module m := by
    rcases hc : T.color i₀ with c | _ | m
    exacts [(nomatch hc ▸ h₀), (nomatch hc ▸ h₀), ⟨m, rfl⟩]
  let P := {i : Fin T.len // ∃ c, T.color i = Colour.point c}
  let Q := {i : Fin T.len // T.color i = Colour.scalar}
  let X : HeckeActionOperad.{w} := ⟨⟨FinPtd.of (Fintype.card P),
    fun a => ((Fintype.equivFin P).symm a).2.choose⟩, MarkedFin.of (Fintype.card Q), m⟩
  let σ : Slot X → Fin T.len
    | .colour a => ((Fintype.equivFin P).symm a).1
    | .scalar i => ((Fintype.equivFin Q).symm i).1
    | .module => i₀
  have hσ : ∀ s, slotColour s = T.color (σ s) := by
    rintro (a | i | _)
    exacts [((Fintype.equivFin P).symm a).2.choose_spec.symm, ((Fintype.equivFin Q).symm i).2.symm,
      hm.symm]
  have hi : Function.Injective σ := by
    intro s s' h
    have hc : slotColour s = slotColour s' := (hσ s).trans ((congrArg T.color h).trans (hσ s').symm)
    rcases s with a | i | _ <;> rcases s' with a' | i' | _ <;>
      simp only [slotColour, reduceCtorEq] at hc
    · exact congrArg _ ((Fintype.equivFin P).symm.injective (Subtype.ext h))
    · exact congrArg _ ((Fintype.equivFin Q).symm.injective (Subtype.ext h))
    · rfl
  have hs : Function.Surjective σ := by
    intro i
    rcases hc : T.color i with c | _ | m'
    · exact ⟨.colour (Fintype.equivFin P ⟨i, c, hc⟩),
        congrArg Subtype.val ((Fintype.equivFin P).symm_apply_apply _)⟩
    · exact ⟨.scalar (Fintype.equivFin Q ⟨i, hc⟩),
        congrArg Subtype.val ((Fintype.equivFin Q).symm_apply_apply _)⟩
    · exact ⟨.module, (hu i (congrArg Colour.kind hc)).symm⟩
  exact ⟨X, ⟨renumberIso ((slotEquiv X).trans (.ofBijective σ ⟨hi, hs⟩)) fun p => hσ (X.slot p)⟩⟩

/-- Hecke actions are the operators of the coloured operad between tuples with exactly one module
colour. -/
instance : (oneModule.{w}.lift toTensor oneModule_toTensor).IsEquivalence where
  essSurj := ⟨fun T => by
    obtain ⟨X, ⟨e⟩⟩ := exists_iso_tuple T.obj T.property
    exact ⟨X, ⟨oneModule.isoMk e⟩⟩⟩

end LanglandsTheory.HeckeActions
