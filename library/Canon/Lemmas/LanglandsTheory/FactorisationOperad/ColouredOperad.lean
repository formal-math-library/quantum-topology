import Canon.AlgebraicTopology.Operad.Colored.Tensor
import Canon.LanglandsStatement.SatakeFunctor.FactorisationOperad
import Mathlib.Data.Sigma.Lex

/-!
# The factorisation operad as a coloured operad

The operations of the factorisation operad from a finite family of colours to a colour, with their
substitution, form a coloured operad.  The maps of tuples of colours are those of its category of
operators.

## Main definitions

* `LanglandsTheory.FactorisationOperad.colouredOperad`: the coloured operad.
* `LanglandsTheory.FactorisationOperad.homEquiv`: the maps of tuples of colours are the maps of the
  category of operators; by `LanglandsTheory.FactorisationOperad.homEquiv_comp` so are composites.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement
open LanglandsStatement.FactorisationOperad
  (Hom Meets compLabel compLabel_eq meets_comp_iff)

namespace LanglandsTheory.FactorisationOperad

/-! ### Operations -/

/-- For maps `l` of labels, the input `i` is of Hecke kind and has a label in the cluster of the
label `k` of the output. -/
def InputMeets {I : Type} {x : I → FactorisationColour.{w}} {y : FactorisationColour.{w}}
    (l : ∀ i, (x i).Label → y.Label) (k : y.Label) (i : I) : Prop :=
  (x i).isHecke = true ∧ ∃ n, y.cluster (l i n) k

/-- An operation of the factorisation operad from a family of colours to a colour. -/
@[ext]
structure Operation {I : Type} (x : I → FactorisationColour.{w}) (y : FactorisationColour.{w}) where
  /-- The maps of labels. -/
  label : ∀ i, (x i).Label → y.Label
  /-- Labels that go to one cluster come from one cluster. -/
  reflects : ∀ i n n', y.cluster (label i n) (label i n') → (x i).cluster n n'
  /-- Every input of a base output is base. -/
  isHecke_eq_false : ∀ i, y.isHecke = false → (x i).isHecke = false
  /-- The Hecke inputs reach every label of a Hecke output. -/
  exists_eq_label : y.isHecke = true → ∀ k, ∃ i n, (x i).isHecke = true ∧ label i n = k
  /-- For each cluster of the output, the order of the Hecke inputs that meet it. -/
  before : y.Label → I → I → Prop
  /-- The order depends on the cluster alone. -/
  before_congr : ∀ k k', y.cluster k k' → before k = before k'
  /-- Only inputs that meet the cluster are compared. -/
  meets_of_before : ∀ k i i', before k i i' → InputMeets label k i ∧ InputMeets label k i'
  /-- The orders at all the clusters together have no cycle. -/
  acyclic : ∀ i, ¬ Relation.TransGen (fun i i' => ∃ k, before k i i') i i
  /-- The order is transitive. -/
  before_trans : ∀ k i i' i'', before k i i' → before k i' i'' → before k i i''
  /-- The order is total on the inputs that meet the cluster. -/
  before_total : ∀ k i i', InputMeets label k i → InputMeets label k i' → i ≠ i' →
    before k i i' ∨ before k i' i

namespace Operation

/-- The input `i` comes before `i'` at some cluster of the output. -/
def Precedes {I : Type} {x : I → FactorisationColour.{w}} {y : FactorisationColour.{w}}
    (φ : Operation x y) (i i' : I) : Prop :=
  ∃ k, φ.before k i i'

/-- The output of an operation with an input of Hecke kind is of Hecke kind. -/
lemma isHecke_of_input {I : Type} {x : I → FactorisationColour.{w}} {y : FactorisationColour.{w}}
    (φ : Operation x y) {i : I} (h : (x i).isHecke = true) : y.isHecke = true := by
  rcases hk : y.isHecke
  · cases h.symm.trans (φ.isHecke_eq_false i hk)
  · rfl

/-- The operation with its inputs numbered in another way. -/
def relabel {I I' : Type} {x : I' → FactorisationColour.{w}} {y : FactorisationColour.{w}}
    (e : I ≃ I') (φ : Operation x y) : Operation (x ∘ e) y where
  label i := φ.label (e i)
  reflects i := φ.reflects (e i)
  isHecke_eq_false i := φ.isHecke_eq_false (e i)
  exists_eq_label h k := by
    obtain ⟨i, n, h⟩ := φ.exists_eq_label h k
    obtain ⟨i, rfl⟩ := e.surjective i
    exact ⟨i, n, h⟩
  before k i i' := φ.before k (e i) (e i')
  before_congr k k' h := by rw [φ.before_congr k k' h]
  meets_of_before k i i' := φ.meets_of_before k (e i) (e i')
  acyclic i h := φ.acyclic (e i) (h.lift e fun _ _ h => h)
  before_trans k i i' i'' := φ.before_trans k (e i) (e i') (e i'')
  before_total k i i' h h' hne := φ.before_total k (e i) (e i') h h' (e.injective.ne hne)

/-- The identity operation of a colour. -/
def id (y : FactorisationColour.{w}) : Operation (fun _ : PUnit => y) y where
  label _ n := n
  reflects _ _ _ h := h
  isHecke_eq_false _ h := h
  exists_eq_label h k := ⟨⟨⟩, k, h, rfl⟩
  before _ _ _ := False
  before_congr _ _ _ := rfl
  meets_of_before _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ h => h.1.elim fun _ h => h
  before_trans _ _ _ _ h := h.elim
  before_total _ _ _ _ _ h := absurd rfl h

variable {J : Type} {I : J → Type} {x : ∀ j, I j → FactorisationColour.{w}}
  {y : J → FactorisationColour.{w}} {z : FactorisationColour.{w}}

/-- The maps of labels of a composite. -/
def compLabel (φ : ∀ j, Operation (x j) (y j)) (ω : Operation y z) (p : Σ j, I j)
    (n : (x p.1 p.2).Label) : z.Label :=
  ω.label p.1 ((φ p.1).label p.2 n)

/-- The order of the inputs of a composite at a cluster: lexicographic. -/
def compLex (φ : ∀ j, Operation (x j) (y j)) (ω : Operation y z) (k : z.Label) :
    (Σ j, I j) → (Σ j, I j) → Prop :=
  Sigma.Lex (ω.before k) fun j i i' => ∃ n, z.cluster (ω.label j n) k ∧ (φ j).before n i i'

/-- The composite of operations: labels compose, and the inputs are ordered lexicographically. -/
def comp (φ : ∀ j, Operation (x j) (y j)) (ω : Operation y z) :
    Operation (fun p : Σ j, I j => x p.1 p.2) z where
  label := compLabel φ ω
  reflects p n n' h := (φ p.1).reflects p.2 n n' (ω.reflects p.1 _ _ h)
  isHecke_eq_false p h := (φ p.1).isHecke_eq_false p.2 (ω.isHecke_eq_false p.1 h)
  exists_eq_label h k := by
    obtain ⟨j, n, hj, rfl⟩ := ω.exists_eq_label h k
    obtain ⟨i, n', hi, rfl⟩ := (φ j).exists_eq_label hj n
    exact ⟨⟨j, i⟩, n', hi, rfl⟩
  before k p q := InputMeets (compLabel φ ω) k p ∧ InputMeets (compLabel φ ω) k q ∧
    compLex φ ω k p q
  before_congr k k' h := by
    have hk : ∀ m, z.cluster m k = z.cluster m k' := fun m =>
      propext ⟨fun e => z.cluster.trans e h, fun e => z.cluster.trans e (z.cluster.symm h)⟩
    simp only [InputMeets, compLex, hk, ω.before_congr k k' h]
  meets_of_before k p q h := ⟨h.1, h.2.1⟩
  acyclic p h := by
    have step : ∀ {p q}, (∃ k, InputMeets (compLabel φ ω) k p ∧
        InputMeets (compLabel φ ω) k q ∧ compLex φ ω k p q) →
        Sigma.Lex (Relation.TransGen ω.Precedes) (fun j => Relation.TransGen (φ j).Precedes) p q :=
      fun ⟨k, _, _, h⟩ =>
        h.mono (fun _ _ h => .single ⟨k, h⟩) fun _ _ _ ⟨n, _, h⟩ => .single ⟨n, h⟩
    have key : ∀ q, Relation.TransGen (fun p q => ∃ k, InputMeets (compLabel φ ω) k p ∧
        InputMeets (compLabel φ ω) k q ∧ compLex φ ω k p q) p q → Sigma.Lex
        (Relation.TransGen ω.Precedes) (fun j => Relation.TransGen (φ j).Precedes) p q := by
      intro q h
      induction h with
      | single h => exact step h
      | tail _ h ih => exact _root_.trans ih (step h)
    rcases Sigma.lex_iff.1 (key p h) with h | ⟨_, h⟩
    · exact ω.acyclic _ h
    · exact (φ p.1).acyclic _ h
  before_trans k p q r := by
    rintro ⟨hp, -, h⟩ ⟨-, hr, h'⟩
    refine ⟨hp, hr, ?_⟩
    rcases h with ⟨i, i', h⟩ | ⟨i, i', n, hn, h⟩ <;>
      rcases h' with ⟨_, i'', h'⟩ | ⟨_, i'', n', hn', h'⟩
    · exact .left _ _ (ω.before_trans k _ _ _ h h')
    · exact .left _ _ h
    · exact .left _ _ h'
    · refine .right _ _ ⟨n, hn, (φ _).before_trans n _ _ _ h ?_⟩
      rw [(φ _).before_congr n n' (ω.reflects _ n n' (z.cluster.trans hn (z.cluster.symm hn')))]
      exact h'
  before_total k p q := by
    rintro ⟨hp, n, hn⟩ ⟨hq, n', hn'⟩ hne
    obtain ⟨j, i⟩ := p
    obtain ⟨j', i'⟩ := q
    by_cases hj : j = j'
    · subst hj
      have hc := ω.reflects j _ _ (z.cluster.trans hn' (z.cluster.symm hn))
      refine ((φ j).before_total ((φ j).label i n) i i' ⟨hp, n, (y j).cluster.refl _⟩
        ⟨hq, n', hc⟩ fun h => hne (h ▸ rfl)).imp (fun h => ?_) fun h => ?_
      · exact ⟨⟨hp, n, hn⟩, ⟨hq, n', hn'⟩, .right _ _ ⟨_, hn, h⟩⟩
      · exact ⟨⟨hq, n', hn'⟩, ⟨hp, n, hn⟩, .right _ _ ⟨_, hn, h⟩⟩
    · refine (ω.before_total k j j' ⟨(φ j).isHecke_of_input hp, _, hn⟩
        ⟨(φ j').isHecke_of_input hq, _, hn'⟩ hj).imp (fun h => ?_) fun h => ?_
      · exact ⟨⟨hp, n, hn⟩, ⟨hq, n', hn'⟩, .left _ _ h⟩
      · exact ⟨⟨hq, n', hn'⟩, ⟨hp, n, hn⟩, .left _ _ h⟩

/-- Composition of operations is associative: the orders of the inputs. -/
lemma comp_assoc_before {K : Type} {J : K → Type} {I : ∀ k, J k → Type}
    {v : ∀ k j, I k j → FactorisationColour.{w}} {x : ∀ k, J k → FactorisationColour.{w}}
    {y : K → FactorisationColour.{w}} {z : FactorisationColour.{w}}
    (φ : ∀ k j, Operation (v k j) (x k j)) (χ : ∀ k, Operation (x k) (y k)) (ω : Operation y z)
    (m : z.Label) (p q : Σ k, Σ j, I k j) :
    (comp (fun k => comp (φ k) (χ k)) ω).before m p q ↔
      (comp (fun r : Σ k, J k => φ r.1 r.2) (comp χ ω)).before m ⟨⟨p.1, p.2.1⟩, p.2.2⟩
        ⟨⟨q.1, q.2.1⟩, q.2.2⟩ := by
  obtain ⟨k, j, i⟩ := p
  obtain ⟨k', j', i'⟩ := q
  refine and_congr_right fun hp => and_congr_right fun hq => ?_
  obtain ⟨hp, n, hn⟩ := hp
  obtain ⟨hq, n', hn'⟩ := hq
  have hx : (x k j).isHecke = true := (φ k j).isHecke_of_input hp
  have hx' : (x k' j').isHecke = true := (φ k' j').isHecke_of_input hq
  constructor
  · intro h
    rcases Sigma.lex_iff.1 h with h | ⟨h, l, hl, -, -, h'⟩
    · exact .left _ _ ⟨⟨hx, _, hn⟩, ⟨hx', _, hn'⟩, .left _ _ h⟩
    · obtain rfl : k = k' := h
      rcases Sigma.lex_iff.1 h' with h | ⟨h, l', hl', h''⟩
      · exact .left _ _ ⟨⟨hx, _, hn⟩, ⟨hx', _, hn'⟩, .right _ _ ⟨l, hl, h⟩⟩
      · obtain rfl : j = j' := h
        refine .right _ _ ⟨(φ k j).label i n, hn, ?_⟩
        rw [(φ k j).before_congr _ l' ((χ k).reflects j _ _ ((y k).cluster.trans
          (ω.reflects k _ l (z.cluster.trans hn (z.cluster.symm hl))) ((y k).cluster.symm hl')))]
        exact h''
  · intro h
    rcases Sigma.lex_iff.1 h with ⟨-, -, h⟩ | ⟨h, l, hl, h'⟩
    · rcases Sigma.lex_iff.1 h with h | ⟨h, l, hl, h'⟩
      · exact .left _ _ h
      · obtain rfl : k = k' := h
        exact .right _ _ ⟨l, hl, ⟨hp, n, ω.reflects k _ _ (z.cluster.trans hn (z.cluster.symm hl))⟩,
          ⟨hq, n', ω.reflects k _ _ (z.cluster.trans hn' (z.cluster.symm hl))⟩, .left _ _ h'⟩
    · obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq h
      exact .right _ _ ⟨(χ k).label j l, hl,
        ⟨hp, n, ω.reflects k _ _ (z.cluster.trans hn (z.cluster.symm hl))⟩,
        ⟨hq, n', ω.reflects k _ _ (z.cluster.trans hn' (z.cluster.symm hl))⟩,
        .right _ _ ⟨l, (y k).cluster.refl _, h'⟩⟩

end Operation

/-! ### The coloured operad -/

/-- The lexicographic order of pairs whose first entries are numbered in another way. -/
lemma sigma_lex_map_iff {J J' : Type} {I : J → Type} {e : J' → J} (he : Function.Injective e)
    {r : J → J → Prop} {s : ∀ j, I j → I j → Prop} {p q : Σ j', I (e j')} :
    Sigma.Lex (fun a b => r (e a) (e b)) (fun j' => s (e j')) p q ↔
      Sigma.Lex r s ⟨e p.1, p.2⟩ ⟨e q.1, q.2⟩ := by
  refine ⟨?_, ?_⟩
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
    exacts [.left _ _ h, .right _ _ h]
  · obtain ⟨a, i⟩ := p
    obtain ⟨b, i'⟩ := q
    rw [Sigma.lex_iff]
    rintro (h | ⟨h, h'⟩)
    · exact .left _ _ h
    · obtain rfl := he h
      exact .right _ _ h'

/-- The lexicographic order of pairs whose second entries are numbered in another way. -/
lemma sigma_lex_map_right_iff {J : Type} {I I' : J → Type} {e : ∀ j, I' j → I j}
    {r : J → J → Prop} {s : ∀ j, I j → I j → Prop} {p q : Σ j, I' j} :
    Sigma.Lex r (fun j i i' => s j (e j i) (e j i')) p q ↔
      Sigma.Lex r s ⟨p.1, e p.1 p.2⟩ ⟨q.1, e q.1 q.2⟩ := by
  refine ⟨?_, ?_⟩
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩)
    exacts [.left _ _ h, .right _ _ h]
  · obtain ⟨a, i⟩ := p
    obtain ⟨b, i'⟩ := q
    rw [Sigma.lex_iff]
    rintro (h | ⟨h, h'⟩)
    · exact .left _ _ h
    · obtain rfl : a = b := h
      exact .right _ _ h'

/-- The factorisation operad as a coloured operad. -/
def colouredOperad : ColoredOperad.{w, 0} where
  Color := FactorisationColour.{w}
  Mul _ _ x y := Operation x y
  str :=
    { relabel := fun e φ => φ.relabel e
      id := Operation.id
      comp := fun φ ω => Operation.comp φ ω
      relabel_refl := fun _ => rfl
      relabel_trans := fun _ _ _ => rfl
      id_comp := fun ω => Operation.ext rfl (by
        funext k p q
        refine propext ⟨?_, fun h => ?_⟩
        · rintro ⟨-, -, ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩⟩
          exacts [h, h.elim]
        · exact ⟨(ω.meets_of_before k _ _ h).1, (ω.meets_of_before k _ _ h).2, .left _ _ h⟩)
      comp_id := fun φ => Operation.ext rfl (by
        funext k p q
        refine propext ⟨?_, fun h => ?_⟩
        · rintro ⟨-, -, ⟨_, _, h⟩ | ⟨_, _, n, hn, h⟩⟩
          · exact h.elim
          · exact show φ.before k _ _ from φ.before_congr n k hn ▸ h
        · exact ⟨(φ.meets_of_before k _ _ h).1, (φ.meets_of_before k _ _ h).2,
            .right _ _ ⟨k, Setoid.refl' _ k, h⟩⟩)
      comp_assoc := fun φ χ ω => Operation.ext rfl (by
        funext k p q
        exact propext (Operation.comp_assoc_before φ χ ω k p q))
      comp_relabel_outer := fun {_ _} _ _ {_} _ {_ _ z} e φ ω => Operation.ext rfl (by
        funext k p q
        exact propext (and_congr_right fun _ => and_congr_right fun _ =>
          sigma_lex_map_iff (r := ω.before k)
            (s := fun j i i' => ∃ n, z.cluster (ω.label j n) k ∧ (φ j).before n i i') e.injective))
      comp_relabel_inner := fun {_} _ {_ _} _ _ {_ _ z} e φ ω => Operation.ext rfl (by
        funext k p q
        exact propext (and_congr_right fun _ => and_congr_right fun _ =>
          sigma_lex_map_right_iff (r := ω.before k)
            (s := fun j i i' => ∃ n, z.cluster (ω.label j n) k ∧ (φ j).before n i i')
            (e := fun j => e j))) }

/-! ### Its category of operators -/

/-- Maps of the category of operators of the factorisation operad are equal when their maps of
positions, their maps of labels and their orders are. -/
lemma tensor_hom_ext {X Y : ColoredOperad.Tensor colouredOperad.{w}} {f g : X ⟶ Y}
    (hb : f.base = g.base)
    (hl : ∀ b a h h' n, Operation.label (f.mul b) ⟨a, h⟩ n = Operation.label (g.mul b) ⟨a, h'⟩ n)
    (ho : ∀ b k a a' h h' q q', Operation.before (f.mul b) k ⟨a, h⟩ ⟨a', h'⟩ ↔
      Operation.before (g.mul b) k ⟨a, q⟩ ⟨a', q'⟩) : f = g := by
  obtain ⟨β, φ⟩ := f
  obtain ⟨β', ψ⟩ := g
  obtain rfl : β = β' := hb
  congr
  funext b
  exact Operation.ext (funext fun a => funext fun n => hl b a.1 a.2 a.2 n)
    (funext fun k => funext fun a => funext fun a' => propext (ho b k a.1 a'.1 a.2 a'.2 a.2 a'.2))

variable {X Y Z : LanglandsStatement.FactorisationOperad.{w}}

/-- The operation of a map of tuples over a position of the target. -/
def component (f : Hom X Y) (b : Fin Y.index.card) :
    Operation (fun a : {a // f.index a = some b} => X.colour a.1) (Y.colour b) where
  label a := f.label a.1 b a.2
  reflects a := f.reflects a.1 b a.2
  isHecke_eq_false a := f.isHecke_eq_false a.1 b a.2
  exists_eq_label h j := by
    obtain ⟨a, ha, i, hk, e⟩ := f.exists_eq_label b h j
    exact ⟨⟨a, ha⟩, i, hk, e⟩
  before j a a' := f.before b j a.1 a'.1
  before_congr j j' h := by rw [f.before_congr b j j' h]
  meets_of_before j a a' h :=
    ⟨⟨(f.meets_of_before b j _ _ h).1.1, (f.meets_of_before b j _ _ h).1.2.2⟩,
      (f.meets_of_before b j _ _ h).2.1, (f.meets_of_before b j _ _ h).2.2.2⟩
  acyclic a h := f.acyclic a.1 (h.lift Subtype.val fun _ _ ⟨j, h⟩ => ⟨b, j, h⟩)
  before_trans j _ _ _ := f.before_trans b j _ _ _
  before_total j a a' h h' hne := f.before_total b j _ _ ⟨h.1, a.2, h.2⟩ ⟨h'.1, a'.2, h'.2⟩
    fun e => hne (Subtype.ext e)

/-- An input over the intermediate position `b` meets a cluster in a composite of maps of tuples
when it does so in the composite of operations. -/
lemma inputMeets_comp_iff (f : Hom X Y) (g : Hom Y Z) {a : Fin X.index.card} {b : Fin Y.index.card}
    {c : Fin Z.index.card} (hb : f.index a = some b) (hc : g.index b = some c)
    (k : (Z.colour c).Label) :
    InputMeets (Operation.compLabel (fun j : {j // g.index j = some c} => component f j.1)
        (component g c)) k ⟨⟨b, hc⟩, ⟨a, hb⟩⟩ ↔
      Meets (f.index ≫ g.index) (compLabel f g) c k a := by
  refine Iff.trans ?_ (meets_comp_iff f g).symm
  refine and_congr_right fun _ => ⟨fun ⟨n, h⟩ => ⟨b, hb, hc, n, h⟩, ?_⟩
  rintro ⟨b', hb', hc', n, h⟩
  obtain rfl : b' = b := Option.some_injective _ (hb'.symm.trans hb)
  exact ⟨n, h⟩

/-- The order of a composite of maps of tuples is that of the composite operations. -/
lemma comp_component_before (f : Hom X Y) (g : Hom Y Z) {a a' : Fin X.index.card}
    {b b' : Fin Y.index.card} {c : Fin Z.index.card} (hb : f.index a = some b)
    (hb' : f.index a' = some b') (hc : g.index b = some c) (hc' : g.index b' = some c)
    (k : (Z.colour c).Label) :
    Operation.before (Operation.comp (fun j : {j // g.index j = some c} => component f j.1)
        (component g c)) k ⟨⟨b, hc⟩, ⟨a, hb⟩⟩ ⟨⟨b', hc'⟩, ⟨a', hb'⟩⟩ ↔
      (f.comp g).before c k a a' := by
  refine and_congr (inputMeets_comp_iff f g hb hc k)
    (and_congr (inputMeets_comp_iff f g hb' hc' k) ?_)
  refine Sigma.lex_iff.trans ⟨?_, ?_⟩
  · rintro (h | ⟨h, n, hn, h'⟩)
    · exact Or.inr ⟨b, b', hb, hb', h⟩
    · obtain rfl : b = b' := congrArg Subtype.val h
      exact Or.inl ⟨b, hc, n, hb, hb', hn, h'⟩
  · rintro (⟨b₁, h₁, n, ha, ha', hn, h⟩ | ⟨b₁, b₂, ha, ha', h⟩)
    · obtain rfl : b₁ = b := Option.some_injective _ (ha.symm.trans hb)
      obtain rfl : b₁ = b' := Option.some_injective _ (ha'.symm.trans hb')
      exact Or.inr ⟨rfl, n, hn, h⟩
    · obtain rfl : b₁ = b := Option.some_injective _ (ha.symm.trans hb)
      obtain rfl : b₂ = b' := Option.some_injective _ (ha'.symm.trans hb')
      exact Or.inl h

/-- A tuple of colours as an object of the category of operators. -/
abbrev tensor (X : LanglandsStatement.FactorisationOperad.{w}) :
    ColoredOperad.Tensor colouredOperad.{w} :=
  ⟨X.index.card, X.colour⟩

/-- The map of tuples with given operations over the positions of the target. -/
def ofOperations (F : tensor X ⟶ tensor Y) : Hom X Y where
  index a := F.base.hom.toFun (some a)
  label a b h := Operation.label (F.mul b) ⟨a, h⟩
  reflects a b h := Operation.reflects (F.mul b) ⟨a, h⟩
  isHecke_eq_false a b h := Operation.isHecke_eq_false (F.mul b) ⟨a, h⟩
  exists_eq_label b h j := by
    obtain ⟨a, i, hk, e⟩ := Operation.exists_eq_label (F.mul b) h j
    exact ⟨a.1, a.2, i, hk, e⟩
  before b j a a' := ∃ h h', Operation.before (F.mul b) j ⟨a, h⟩ ⟨a', h'⟩
  before_congr b j j' h := by rw [Operation.before_congr (F.mul b) j j' h]
  meets_of_before b j a a' := by
    rintro ⟨h, h', e⟩
    have := Operation.meets_of_before (F.mul b) j _ _ e
    exact ⟨⟨this.1.1, h, this.1.2⟩, this.2.1, h', this.2.2⟩
  acyclic a h := by
    have key : ∀ y, Relation.TransGen (fun a a' => ∃ b, ∃ j : (Y.colour b).Label, ∃ h h',
        Operation.before (F.mul b) j ⟨a, h⟩ ⟨a', h'⟩) a y →
        ∃ b h h', Relation.TransGen (Operation.Precedes (F.mul b)) ⟨a, h⟩ ⟨y, h'⟩ := by
      intro y h
      induction h with
      | single h =>
        obtain ⟨b, j, h, h', e⟩ := h
        exact ⟨b, h, h', .single ⟨j, e⟩⟩
      | tail _ h ih =>
        obtain ⟨b, hx, hy, hp⟩ := ih
        obtain ⟨b', j, h, h', e⟩ := h
        obtain rfl : b = b' := Option.some_injective _ (hy.symm.trans h)
        exact ⟨b, hx, h', hp.tail ⟨j, e⟩⟩
    obtain ⟨b, h, _, hp⟩ := key a h
    exact Operation.acyclic (F.mul b) ⟨a, h⟩ hp
  before_trans b j _ _ _ := by
    rintro ⟨h, _, e⟩ ⟨_, h', e'⟩
    exact ⟨h, h', Operation.before_trans (F.mul b) j _ _ _ e e'⟩
  before_total b j a a' h h' hne := by
    refine (Operation.before_total (F.mul b) j ⟨a, h.2.1⟩ ⟨a', h'.2.1⟩ ⟨h.1, h.2.2⟩
      ⟨h'.1, h'.2.2⟩ fun e => hne (congrArg Subtype.val e)).imp ?_ ?_
    exacts [fun e => ⟨_, _, e⟩, fun e => ⟨_, _, e⟩]

/-- The maps of tuples of colours are the maps of the category of operators. -/
def homEquiv : Hom X Y ≃ (tensor X ⟶ tensor Y) where
  toFun f := ⟨FinPointed.ofPartial f.index, component f⟩
  invFun := ofOperations
  left_inv f := Hom.ext_of rfl (fun _ _ _ _ _ => rfl) fun b j a a' => ⟨fun ⟨_, _, h⟩ => h, fun h =>
    ⟨(f.meets_of_before b j a a' h).1.2.1, (f.meets_of_before b j a a' h).2.2.1, h⟩⟩
  right_inv F := tensor_hom_ext
    (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
      cases x with
      | none => exact F.base.hom.map_point.symm
      | some a => rfl)))
    (fun _ _ _ _ _ => rfl) fun _ _ _ _ h h' _ _ => ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨h, h', e⟩⟩

/-- Composites of maps of tuples are composites in the category of operators. -/
lemma homEquiv_comp (f : Hom X Y) (g : Hom Y Z) :
    homEquiv (f.comp g) = homEquiv f ≫ homEquiv g :=
  tensor_hom_ext
    (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by cases x <;> rfl)))
    (fun _ _ _ _ n => compLabel_eq f g _ _ n)
    fun _ k _ _ _ _ _ _ => (comp_component_before f g _ _ _ _ k).symm

end LanglandsTheory.FactorisationOperad
