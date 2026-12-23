import Canon.LanglandsStatement.HeckeActionOperad
import Mathlib.Data.Fintype.EquivFin

/-!
# Operations of Hecke actions, one colour first

An operation of Hecke actions factors through the tuple in which the inputs of one colour of the
output are replaced by that colour: first only these inputs are composed, then everything else.

## Main results

* `LanglandsTheory.HeckeSteps.first_comp_second`: the composite is the operation.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperad

noncomputable section

namespace LanglandsTheory.HeckeSteps

variable {X Y : HeckeActionOperad.{w}} (f : X ⟶ Y) (b : Fin Y.points.index.card)

/-- The positions of the tuple in the middle: the composed colour and the other inputs. -/
abbrev MiddleSet : Type :=
  {o : Option (Fin X.points.index.card) // ∀ a, o = some a → f.points.index a ≠ some b}

/-- The position of the composed colour. -/
def composed : MiddleSet f b := ⟨none, fun _ h => nomatch h⟩

/-- An enumeration of the positions in the middle. -/
def middleEquiv : Fin (Fintype.card (MiddleSet f b)) ≃ MiddleSet f b :=
  (Fintype.equivFin _).symm

/-- The colour of a position in the middle. -/
def colourOf : Option (Fin X.points.index.card) → FactorisationColour.{w}
  | none => Y.points.colour b
  | some a => X.points.colour a

/-- The tuple in the middle. -/
def middle : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of (Fintype.card (MiddleSet f b)), fun j => colourOf b (middleEquiv f b j).1⟩
  scalars := X.scalars
  size := X.size

/-- The position in the middle under an input. -/
def toMiddle (a : Fin X.points.index.card) : MiddleSet f b :=
  if h : f.points.index a = some b then composed f b
  else ⟨some a, fun _ e => Option.some_injective _ e ▸ h⟩

theorem eq_composed_iff {o : MiddleSet f b} : o = composed f b ↔ o.1 = none :=
  ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩

theorem toMiddle_eq_none {a : Fin X.points.index.card} (h : (toMiddle f b a).1 = none) :
    f.points.index a = some b := by
  by_contra h'
  rw [toMiddle, dif_neg h'] at h
  exact nomatch h

theorem toMiddle_eq_some {a a' : Fin X.points.index.card} (h : (toMiddle f b a).1 = some a') :
    a = a' ∧ f.points.index a ≠ some b := by
  by_cases h' : f.points.index a = some b
  · rw [toMiddle, dif_pos h'] at h
    exact nomatch h
  · rw [toMiddle, dif_neg h'] at h
    exact ⟨Option.some_injective _ h, h'⟩

/-- The labels of an input in the middle. -/
def firstLabel (a : Fin X.points.index.card) :
    ∀ o : Option (Fin X.points.index.card), (toMiddle f b a).1 = o →
      (X.points.colour a).Label → (colourOf b o).Label
  | none, h, i => f.points.label a b (toMiddle_eq_none f b h) i
  | some _, h, i => (toMiddle_eq_some f b h).1 ▸ i

/-- The order of the inputs at a position in the middle. -/
def firstBefore : ∀ o : Option (Fin X.points.index.card), (colourOf b o).Label →
    Fin X.points.index.card → Fin X.points.index.card → Prop
  | none, i, a, a' => f.points.before b i a a'
  | some _, _, _, _ => False

/-- The map of positions of the first step. -/
def firstIndex : X.points.index ⟶ (middle f b).points.index :=
  fun a => some ((middleEquiv f b).symm (toMiddle f b a))

theorem toMiddle_of_firstIndex {a : Fin X.points.index.card}
    {j : Fin (middle f b).points.index.card} (h : firstIndex f b a = some j) :
    toMiddle f b a = middleEquiv f b j :=
  (middleEquiv f b).symm_apply_eq.1 (Option.some_injective _ h)

/-- An input that meets a position in the middle, read at that position. -/
theorem meets_first_iff {j : Fin (middle f b).points.index.card}
    {i : ((middle f b).points.colour j).Label} {a : Fin X.points.index.card} :
    Meets (firstIndex f b)
        (fun a _ h => firstLabel f b a _ (congrArg Subtype.val (toMiddle_of_firstIndex f b h)))
        j i a ↔
      (X.points.colour a).isHecke = true ∧ ∃ (h : (toMiddle f b a).1 = (middleEquiv f b j).1),
        ∃ l, (colourOf b (middleEquiv f b j).1).cluster (firstLabel f b a _ h l) i :=
  and_congr_right fun _ => ⟨fun ⟨_, l, hl⟩ => ⟨_, l, hl⟩, fun ⟨h, l, hl⟩ =>
    ⟨congrArg some ((middleEquiv f b).symm_apply_eq.2 (Subtype.ext h)), l, hl⟩⟩

/-- The first step on the colours. -/
def firstPoints : X.points ⟶ (middle f b).points where
  index := firstIndex f b
  label a j h := firstLabel f b a _ (congrArg Subtype.val (toMiddle_of_firstIndex f b h))
  reflects a j h := by
    have key : ∀ o (h : (toMiddle f b a).1 = o) i i',
        (colourOf b o).cluster (firstLabel f b a o h i) (firstLabel f b a o h i') →
          (X.points.colour a).cluster i i' := by
      intro o h i i' hi
      match o, h with
      | none, h => exact f.points.reflects a b _ i i' hi
      | some a', h =>
        obtain ⟨rfl, -⟩ := toMiddle_eq_some f b h
        exact hi
    exact key _ _
  isHecke_eq_false a j h := by
    have key : ∀ o, (toMiddle f b a).1 = o → (colourOf b o).isHecke = false →
        (X.points.colour a).isHecke = false := by
      intro o h hk
      match o, h with
      | none, h => exact f.points.isHecke_eq_false a b (toMiddle_eq_none f b h) hk
      | some a', h =>
        obtain ⟨rfl, -⟩ := toMiddle_eq_some f b h
        exact hk
    exact key _ (congrArg Subtype.val (toMiddle_of_firstIndex f b h))
  exists_eq_label j := by
    have key : ∀ o : MiddleSet f b, (colourOf b o.1).isHecke = true → ∀ i, ∃ a h l,
        (X.points.colour a).isHecke = true ∧ firstLabel f b a o.1 h l = i := by
      rintro ⟨o, ho⟩ hk i
      match o, ho with
      | none, _ =>
        obtain ⟨a, h, l, hak, rfl⟩ := f.points.exists_eq_label b hk i
        exact ⟨a, by rw [toMiddle, dif_pos h]; rfl, l, hak, rfl⟩
      | some a, ho =>
        exact ⟨a, by rw [toMiddle, dif_neg (ho a rfl)], i, hk, rfl⟩
    intro hk i
    obtain ⟨a, h, l, hak, hl⟩ := key (middleEquiv f b j) hk i
    exact ⟨a, congrArg some ((middleEquiv f b).symm_apply_eq.2 (Subtype.ext h)), l, hak, hl⟩
  before j := firstBefore f b (middleEquiv f b j).1
  before_congr j := by
    have key : ∀ o i i', (colourOf b o).cluster i i' →
        firstBefore f b o i = firstBefore f b o i' := by
      intro o i i' h
      match o with
      | none => exact f.points.before_congr b i i' h
      | some a => rfl
    exact key _
  meets_of_before j i a a' := by
    have key : ∀ o i, firstBefore f b o i a a' →
        ((X.points.colour a).isHecke = true ∧ ∃ h : (toMiddle f b a).1 = o,
          ∃ l, (colourOf b o).cluster (firstLabel f b a o h l) i) ∧
        ((X.points.colour a').isHecke = true ∧ ∃ h : (toMiddle f b a').1 = o,
          ∃ l, (colourOf b o).cluster (firstLabel f b a' o h l) i) := by
      intro o i hi
      match o with
      | none =>
        obtain ⟨⟨hk, h, hl⟩, hk', h', hl'⟩ := f.points.meets_of_before b i a a' hi
        exact ⟨⟨hk, by rw [toMiddle, dif_pos h]; rfl, hl⟩,
          hk', by rw [toMiddle, dif_pos h']; rfl, hl'⟩
      | some _ => exact hi.elim
    exact fun hi => (key _ i hi).imp (meets_first_iff f b).2 (meets_first_iff f b).2
  acyclic a h := by
    refine f.points.acyclic a (Relation.TransGen.mono ?_ a a h)
    rintro x y ⟨j, i, hi⟩
    have key : ∀ o i, firstBefore f b o i x y → ∃ b' i', f.points.before b' i' x y := by
      intro o i hi
      match o with
      | none => exact ⟨b, i, hi⟩
      | some _ => exact hi.elim
    exact key _ i hi
  before_trans j := by
    have key : ∀ o i a a' a'', firstBefore f b o i a a' → firstBefore f b o i a' a'' →
        firstBefore f b o i a a'' := by
      intro o i a a' a'' h h'
      match o with
      | none => exact f.points.before_trans b i a a' a'' h h'
      | some _ => exact h.elim
    exact key _
  before_total j i a a' ha ha' hne := by
    have key : ∀ o i, (∃ h : (toMiddle f b a).1 = o,
          ∃ l, (colourOf b o).cluster (firstLabel f b a o h l) i) →
        (∃ h : (toMiddle f b a').1 = o,
          ∃ l, (colourOf b o).cluster (firstLabel f b a' o h l) i) →
        firstBefore f b o i a a' ∨ firstBefore f b o i a' a := by
      intro o i h h'
      match o with
      | none =>
        exact f.points.before_total b i a a' ⟨ha.1, toMiddle_eq_none f b h.1, h.2⟩
          ⟨ha'.1, toMiddle_eq_none f b h'.1, h'.2⟩ hne
      | some a₀ =>
        exact absurd ((toMiddle_eq_some f b h.1).1.trans (toMiddle_eq_some f b h'.1).1.symm) hne
    exact key _ i ((meets_first_iff f b).1 ha).2 ((meets_first_iff f b).1 ha').2

/-- The first step: only the inputs of the colour are composed. -/
def first : X ⟶ middle f b where
  points := firstPoints f b
  scalars := 𝟙 X.scalars
  act _ := none
  index_of_act _ h := nomatch h
  cluster_of_act _ h := nomatch h
  label := fun i => i
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.1

/-- The map of positions of the second step. -/
def secondIndexOf : Option (Fin X.points.index.card) → Option (Fin Y.points.index.card)
  | none => some b
  | some a => f.points.index a

/-- The labels of the second step. -/
def secondLabelOf : ∀ (o : Option (Fin X.points.index.card)) (c : Fin Y.points.index.card),
    secondIndexOf f b o = some c → (colourOf b o).Label → (Y.points.colour c).Label
  | none, _, h, i => Option.some_injective _ h ▸ i
  | some a, c, h, i => f.points.label a c h i

/-- The colours that act in the second step. -/
def secondActOf : ∀ o : Option (Fin X.points.index.card),
    Option ((colourOf b o).Label → Fin Y.size)
  | none => none
  | some a => f.act a

/-- Two positions in the middle that stand for inputs in a given relation. -/
def LiesOver (R : Fin X.points.index.card → Fin X.points.index.card → Prop)
    (j j' : Fin (middle f b).points.index.card) : Prop :=
  ∃ a a', (middleEquiv f b j).1 = some a ∧ (middleEquiv f b j').1 = some a' ∧ R a a'

/-- The second step on the colours. -/
def secondPoints : (middle f b).points ⟶ Y.points where
  index j := secondIndexOf f b (middleEquiv f b j).1
  label j := secondLabelOf f b (middleEquiv f b j).1
  reflects j c := by
    have key : ∀ o (h : secondIndexOf f b o = some c) i i',
        (Y.points.colour c).cluster (secondLabelOf f b o c h i) (secondLabelOf f b o c h i') →
          (colourOf b o).cluster i i' := by
      intro o h i i' hi
      match o, h with
      | none, h =>
        obtain rfl := Option.some_injective _ h
        exact hi
      | some a, h => exact f.points.reflects a c h i i' hi
    exact key _
  isHecke_eq_false j c := by
    have key : ∀ o, secondIndexOf f b o = some c → (Y.points.colour c).isHecke = false →
        (colourOf b o).isHecke = false := by
      intro o h hk
      match o, h with
      | none, h =>
        obtain rfl := Option.some_injective _ h
        exact hk
      | some a, h => exact f.points.isHecke_eq_false a c h hk
    exact key _
  exists_eq_label c hk i := by
    have key : ∃ (o : MiddleSet f b) (h : secondIndexOf f b o.1 = some c) (l : _),
        (colourOf b o.1).isHecke = true ∧ secondLabelOf f b o.1 c h l = i := by
      by_cases hc : b = c
      · subst hc
        exact ⟨composed f b, rfl, i, hk, rfl⟩
      · obtain ⟨a, h, l, hak, hl⟩ := f.points.exists_eq_label c hk i
        exact ⟨⟨some a, fun a' e hb => hc (Option.some_injective _
          (hb.symm.trans ((Option.some_injective _ e) ▸ h)))⟩, h, l, hak, hl⟩
    obtain ⟨o, h, l, hlk, hl⟩ := key
    obtain ⟨j, rfl⟩ := (middleEquiv f b).surjective o
    exact ⟨j, h, l, hlk, hl⟩
  before c i := LiesOver f b (f.points.before c i)
  before_congr c i i' h := by rw [f.points.before_congr c i i' h]
  meets_of_before c i j j' := by
    rintro ⟨a, a', hj, hj', hb⟩
    obtain ⟨⟨hk, h, hl⟩, hk', h', hl'⟩ := f.points.meets_of_before c i a a' hb
    have key : ∀ o a (h : f.points.index a = some c), o = some a →
        (X.points.colour a).isHecke = true →
        (∃ l, (Y.points.colour c).cluster (f.points.label a c h l) i) →
        (colourOf b o).isHecke = true ∧ ∃ h' l,
          (Y.points.colour c).cluster (secondLabelOf f b o c h' l) i := by
      rintro o a h rfl hk hl
      exact ⟨hk, h, hl⟩
    exact ⟨key _ a h hj hk hl, key _ a' h' hj' hk' hl'⟩
  acyclic j h := by
    have key : ∀ {x y}, Relation.TransGen
        (fun x y => ∃ c i, LiesOver f b (f.points.before c i) x y) x y →
          LiesOver f b (Relation.TransGen f.points.Precedes) x y := by
      intro x y h
      induction h with
      | single h =>
        obtain ⟨c, i, a, a', hx, hy, h⟩ := h
        exact ⟨a, a', hx, hy, .single ⟨c, i, h⟩⟩
      | tail _ h ih =>
        obtain ⟨c, i, a₁, a', hy, hz, h⟩ := h
        obtain ⟨a, a₂, hx, hy', h'⟩ := ih
        obtain rfl := Option.some_injective _ (hy'.symm.trans hy)
        exact ⟨a, a', hx, hz, h'.tail ⟨c, i, h⟩⟩
    obtain ⟨a, a', hj, hj', h⟩ := key h
    obtain rfl := Option.some_injective _ (hj.symm.trans hj')
    exact f.points.acyclic a h
  before_trans c i j₁ j₂ j₃ := by
    rintro ⟨a₁, a₂, h₁, h₂, h⟩ ⟨a₂', a₃, h₂', h₃, h'⟩
    obtain rfl := Option.some_injective _ (h₂.symm.trans h₂')
    exact ⟨a₁, a₃, h₁, h₃, f.points.before_trans c i a₁ a₂ a₃ h h'⟩
  before_total c i j j' hj hj' hne := by
    have key : ∀ o o' : MiddleSet f b, o ≠ o' →
        ((colourOf b o.1).isHecke = true ∧ ∃ h l,
          (Y.points.colour c).cluster (secondLabelOf f b o.1 c h l) i) →
        ((colourOf b o'.1).isHecke = true ∧ ∃ h l,
          (Y.points.colour c).cluster (secondLabelOf f b o'.1 c h l) i) →
        (∃ a a', o.1 = some a ∧ o'.1 = some a' ∧
          (f.points.before c i a a' ∨ f.points.before c i a' a)) := by
      rintro ⟨o, ho⟩ ⟨o', ho'⟩ hne h h'
      match o, ho, o', ho' with
      | none, _, none, _ => exact absurd rfl hne
      | none, _, some a', ho' =>
        obtain ⟨-, h, -⟩ := h
        obtain ⟨-, h', -⟩ := h'
        exact absurd (h'.trans h.symm) (ho' a' rfl)
      | some a, ho, none, _ =>
        obtain ⟨-, h, -⟩ := h
        obtain ⟨-, h', -⟩ := h'
        exact absurd (h.trans h'.symm) (ho a rfl)
      | some a, ho, some a', ho' =>
        exact ⟨a, a', rfl, rfl, f.points.before_total c i a a' h h'
          fun e => hne (Subtype.ext (congrArg some e))⟩
    obtain ⟨a, a', ha, ha', h⟩ := key _ _ ((middleEquiv f b).injective.ne hne) hj hj'
    exact h.imp (fun h => ⟨a, a', ha, ha', h⟩) fun h => ⟨a', a, ha', ha, h⟩

/-- The second step: all other compositions and the action. -/
def second : middle f b ⟶ Y where
  points := secondPoints f b
  scalars := f.scalars
  act j := secondActOf f b (middleEquiv f b j).1
  index_of_act j := by
    have key : ∀ o, (secondActOf f b o).isSome → secondIndexOf f b o = none := by
      intro o h
      match o with
      | none => exact nomatch h
      | some a => exact f.index_of_act a h
    exact key _
  cluster_of_act j := by
    have key : ∀ o, (secondActOf f b o).isSome → ∀ i i', (colourOf b o).cluster i i' := by
      intro o h
      match o with
      | none => exact nomatch h
      | some a => exact f.cluster_of_act a h
    exact key _
  label := f.label
  before := LiesOver f b f.before
  acting_of_before j j' := by
    rintro ⟨a, a', hj, hj', h⟩
    have key : ∀ o a, o = some a → (f.act a).isSome → (X.points.colour a).isHecke = true →
        (secondActOf f b o).isSome ∧ (colourOf b o).isHecke = true := by
      rintro o a rfl h hk
      exact ⟨h, hk⟩
    obtain ⟨⟨ha, hk⟩, ha', hk'⟩ := f.acting_of_before a a' h
    exact ⟨key _ a hj ha hk, key _ a' hj' ha' hk'⟩
  before_irrefl j := by
    rintro ⟨a, a', h, h', hb⟩
    obtain rfl := Option.some_injective _ (h.symm.trans h')
    exact f.before_irrefl a hb
  before_trans j₁ j₂ j₃ := by
    rintro ⟨a₁, a₂, h₁, h₂, h⟩ ⟨a₂', a₃, h₂', h₃, h'⟩
    obtain rfl := Option.some_injective _ (h₂.symm.trans h₂')
    exact ⟨a₁, a₃, h₁, h₃, f.before_trans a₁ a₂ a₃ h h'⟩
  before_total j j' hj hj' hne := by
    have key : ∀ o, (secondActOf f b o).isSome ∧ (colourOf b o).isHecke = true →
        ∃ a, o = some a ∧ HeckeActionOperad.IsActingHecke f.act a := by
      intro o h
      match o with
      | none => exact nomatch h.1
      | some a => exact ⟨a, rfl, h⟩
    obtain ⟨a, ha, hta⟩ := key _ hj
    obtain ⟨a', ha', hta'⟩ := key _ hj'
    have hne' : a ≠ a' := fun e =>
      (middleEquiv f b).injective.ne hne (Subtype.ext (ha.trans (e ▸ ha'.symm)))
    exact (f.before_total a a' hta hta' hne').imp (fun h => ⟨a, a', ha, ha', h⟩)
      fun h => ⟨a', a, ha', ha, h⟩

theorem secondIndexOf_toMiddle (a : Fin X.points.index.card) :
    secondIndexOf f b (toMiddle f b a).1 = f.points.index a := by
  by_cases h : f.points.index a = some b
  · rw [toMiddle, dif_pos h]
    exact h.symm
  · rw [toMiddle, dif_neg h]
    rfl

theorem firstPoints_comp_secondPoints :
    firstPoints f b ≫ secondPoints f b = f.points := by
  refine FactorisationOperad.Hom.ext_of (funext fun a => ?_) (fun a c h h' i => ?_)
    fun c i a a' => ⟨?_, fun hlt => ?_⟩
  · change secondIndexOf f b (middleEquiv f b ((middleEquiv f b).symm (toMiddle f b a))).1 = _
    rw [Equiv.apply_symm_apply, secondIndexOf_toMiddle]
  · have hmid : (firstPoints f b).index a = some ((middleEquiv f b).symm (toMiddle f b a)) := rfl
    have hlast : (secondPoints f b).index ((middleEquiv f b).symm (toMiddle f b a)) = some c := by
      change secondIndexOf f b _ = _
      rw [Equiv.apply_symm_apply, secondIndexOf_toMiddle]
      exact h'
    refine (FactorisationOperad.Hom.comp_label (firstPoints f b) (secondPoints f b)
      hmid hlast i).trans ?_
    have key : ∀ o (ho : (toMiddle f b a).1 = o) (hc : secondIndexOf f b o = some c),
        secondLabelOf f b o c hc (firstLabel f b a o ho i) = f.points.label a c h' i := by
      intro o ho hc
      match o, ho, hc with
      | none, ho, hc =>
        obtain rfl := Option.some_injective _ hc
        rfl
      | some a', ho, hc =>
        obtain ⟨rfl, -⟩ := toMiddle_eq_some f b ho
        rfl
    exact key _ _ _
  · rintro ⟨-, -, ⟨j, hj, l, hab, -, hl, hlt⟩ | ⟨j, j', hj, hj', a₀, a₀', h₀, h₀', hlt⟩⟩
    · have key : ∀ o (hc : secondIndexOf f b o = some c) l,
          (Y.points.colour c).cluster (secondLabelOf f b o c hc l) i →
          firstBefore f b o l a a' → f.points.before c i a a' := by
        intro o hc l hl hlt
        match o, hc with
        | none, hc =>
          obtain rfl := Option.some_injective _ hc
          exact f.points.before_congr b l i hl ▸ hlt
        | some _, _ => exact hlt.elim
      exact key _ hj l hl hlt
    · have key : ∀ x j y, (firstPoints f b).index x = some j →
          (middleEquiv f b j).1 = some y → x = y := fun x j y hx hy =>
        (toMiddle_eq_some f b
          ((congrArg Subtype.val (toMiddle_of_firstIndex f b hx)).trans hy)).1
      obtain rfl := key _ _ _ hj h₀
      obtain rfl := key _ _ _ hj' h₀'
      exact hlt
  · obtain ⟨⟨hk, h, l, hl⟩, hk', h', l', hl'⟩ := f.points.meets_of_before c i a a' hlt
    have hmeet : ∀ x (hx : f.points.index x = some c) l,
        (X.points.colour x).isHecke = true →
        (Y.points.colour c).cluster (f.points.label x c hx l) i →
        Meets ((firstPoints f b).index ≫ (secondPoints f b).index)
          (compLabel (firstPoints f b) (secondPoints f b)) c i x := by
      intro x hx l hxk hxl
      have hlast : secondIndexOf f b
          (middleEquiv f b ((middleEquiv f b).symm (toMiddle f b x))).1 = some c := by
        rw [Equiv.apply_symm_apply, secondIndexOf_toMiddle]
        exact hx
      refine (meets_comp_iff (firstPoints f b) (secondPoints f b)).2
        ⟨hxk, _, rfl, hlast, l, ?_⟩
      have key : ∀ o (ho : (toMiddle f b x).1 = o) (hc : secondIndexOf f b o = some c),
          secondLabelOf f b o c hc (firstLabel f b x o ho l) = f.points.label x c hx l := by
        intro o ho hc
        match o, ho, hc with
        | none, ho, hc =>
          obtain rfl := Option.some_injective _ hc
          rfl
        | some x', ho, hc =>
          obtain ⟨rfl, -⟩ := toMiddle_eq_some f b ho
          rfl
      exact (congrArg (fun z => (Y.points.colour c).cluster z i)
        (key (middleEquiv f b ((middleEquiv f b).symm (toMiddle f b x))).1 _ hlast)).mpr hxl
    refine ⟨hmeet a h l hk hl, hmeet a' h' l' hk' hl', ?_⟩
    by_cases hc : b = c
    · subst hc
      let j := (middleEquiv f b).symm (composed f b)
      have hj : middleEquiv f b j = composed f b := Equiv.apply_symm_apply _ _
      have hix : ∀ x, f.points.index x = some b → (firstPoints f b).index x = some j := by
        intro x hx
        change some ((middleEquiv f b).symm (toMiddle f b x)) = _
        rw [toMiddle, dif_pos hx]
      have key : ∀ o : MiddleSet f b, o = composed f b → ∃ (hc : secondIndexOf f b o.1 = some b)
          (l : _), (Y.points.colour b).cluster (secondLabelOf f b o.1 b hc l) i ∧
            firstBefore f b o.1 l a a' := by
        rintro o rfl
        exact ⟨rfl, i, (Y.points.colour b).cluster.refl' i, hlt⟩
      obtain ⟨hjb, l₀, hl₀, hlt₀⟩ := key _ hj
      exact Or.inl ⟨j, hjb, l₀, hix a h, hix a' h', hl₀, hlt₀⟩
    · have hix : ∀ x, f.points.index x = some c →
          (middleEquiv f b ((middleEquiv f b).symm (toMiddle f b x))).1 = some x := by
        intro x hx
        rw [Equiv.apply_symm_apply, toMiddle,
          dif_neg fun e => hc (Option.some_injective _ (e.symm.trans hx))]
      exact Or.inr ⟨_, _, rfl, rfl, a, a', hix a h, hix a' h', hlt⟩

/-- **The operation is the composite of the two steps.** -/
theorem first_comp_second : first f b ≫ second f b = f := by
  have hact : ∀ a, HeckeActionOperad.compAct (first f b) (second f b) a = f.act a := by
    intro a
    rw [HeckeActionOperad.compAct_of_index (first f b) (second f b) (a := a)
      (b := (middleEquiv f b).symm (toMiddle f b a)) rfl]
    have key : ∀ o (ho : (toMiddle f b a).1 = o),
        (secondActOf f b o).map (fun l i => l (firstLabel f b a o ho i)) = f.act a := by
      intro o ho
      match o, ho with
      | none, ho =>
        rcases h : f.act a with _ | l
        · rfl
        · cases (f.index_of_act a (h ▸ rfl)).symm.trans (toMiddle_eq_none f b ho)
      | some a', ho =>
        obtain ⟨rfl, -⟩ := toMiddle_eq_some f b ho
        change (f.act a).map (fun l i => l i) = f.act a
        exact Option.map_id'
    exact key _ _
  refine HeckeActionOperad.Hom.ext_of (firstPoints_comp_secondPoints f b) (Category.id_comp _)
    hact rfl fun a a' => ⟨?_, fun hlt => ?_⟩
  · rintro ⟨⟨hact_a, -⟩, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨j, j', hj, hj', hlt | ⟨-, l, hlt⟩⟩⟩
    · exact nomatch h
    · exact nomatch h
    · obtain ⟨a₀, a₀', h₀, h₀', hlt⟩ := hlt
      have key : ∀ x j y, (first f b).points.index x = some j →
          (middleEquiv f b j).1 = some y → x = y := fun x j y hx hy =>
        (toMiddle_eq_some f b
          ((congrArg Subtype.val (toMiddle_of_firstIndex f b hx)).trans hy)).1
      obtain rfl := key _ _ _ hj h₀
      obtain rfl := key _ _ _ hj' h₀'
      exact hlt
    · have hn : f.points.index a = none := f.index_of_act a (hact a ▸ hact_a)
      have key : ∀ o l, (toMiddle f b a).1 = o → firstBefore f b o l a a' →
          f.before a a' := by
        intro o l ho hlt
        match o with
        | none => cases hn.symm.trans (toMiddle_eq_none f b ho)
        | some _ => exact hlt.elim
      exact key _ l (congrArg Subtype.val (toMiddle_of_firstIndex f b hj)) hlt
  · obtain ⟨⟨ha, hk⟩, ha', hk'⟩ := f.acting_of_before a a' hlt
    have hix : ∀ x, (f.act x).isSome →
        (middleEquiv f b ((middleEquiv f b).symm (toMiddle f b x))).1 = some x := by
      intro x hx
      rw [Equiv.apply_symm_apply, toMiddle,
        dif_neg fun e => nomatch e.symm.trans (f.index_of_act x hx)]
    exact ⟨⟨(hact a).symm ▸ ha, hk⟩, ⟨(hact a').symm ▸ ha', hk'⟩,
      Or.inr (Or.inr ⟨_, _, rfl, rfl, Or.inl ⟨a, a', hix a ha, hix a' ha', hlt⟩⟩)⟩

end LanglandsTheory.HeckeSteps
