import Canon.LanglandsStatement.HeckeActionOperad

/-!
# Small maps of tuples of colours of Hecke actions

The Hecke functor, its iteration, the action of base colours, the two steps of an iteration and
restriction to the diagonal.
-/

namespace LanglandsStatement.HeckeExamples

universe w

open CategoryTheory InfinityCat HeckeActionOperad

/-- Hecke or base colours with one label each, one for each entry of a list. -/
def tuple (n : ℕ) (hecke : Bool) : FactorisationOperad.{w} where
  index := FinPtd.of n
  colour _ := .whole 0 hecke

/-- An object with `n` colours of one label, `s` scalars and a module with `m` labels. -/
def obj (n : ℕ) (hecke : Bool) (s m : ℕ) : HeckeActionOperad.{w} where
  points := tuple n hecke
  scalars := MarkedFin.of s
  size := m

/-- The map of factorisation parts that forgets every position. -/
def forget (n : ℕ) (hecke : Bool) (k : Bool) : tuple.{w} n hecke ⟶ tuple.{w} 0 k where
  index _ := none
  label _ _ h := nomatch h
  reflects _ _ h := nomatch h
  isHecke_eq_false _ _ h := nomatch h
  exists_eq_label b := Fin.elim0 b
  before b := Fin.elim0 b
  before_congr b := Fin.elim0 b
  meets_of_before b := Fin.elim0 b
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
  before_trans b := Fin.elim0 b
  before_total b := Fin.elim0 b

/-- Forget every scalar by letting it act. -/
def allAct (s : ℕ) : MarkedFin.of.{w} (ι := Unit) s ⟶ MarkedFin.of 0 :=
  fun _ => MarkedPos.marked ()

/-- The Hecke functor of one label: the colour acts on the module without labels. -/
def hecke : obj.{w} 1 true 0 0 ⟶ obj 0 true 0 1 where
  points := forget 1 true true
  scalars := allAct.{w} 0
  act _ := some fun _ => (0 : Fin 1)
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- Two colours act in their order: the iterated Hecke functor. -/
def iterated : obj.{w} 2 true 0 0 ⟶ obj 0 true 0 2 where
  points := forget 2 true true
  scalars := allAct.{w} 0
  act a := some fun _ => a
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before a a' := a.val < a'.val
  acting_of_before _ _ _ := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  before_irrefl _ h := lt_irrefl _ h
  before_trans _ _ _ h h' := lt_trans h h'
  before_total _ _ _ _ h := lt_or_gt_of_ne fun e => h (Fin.ext e)

/-- A base colour of one label acts without being ordered. -/
def baseAction : obj.{w} 2 false 0 1 ⟶ obj 0 false 0 1 where
  points := forget 2 false false
  scalars := allAct.{w} 0
  act _ := some fun _ => (0 : Fin 1)
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total _ _ h := nomatch h.2

/-- The first colour acts and the second is kept. -/
def firstActs : obj.{w} 2 true 0 0 ⟶ obj 1 true 0 2 where
  points :=
    { index := fun a : Fin 2 => if a = 0 then none else some (0 : Fin 1)
      label := fun _ _ _ _ => (0 : Fin 1)
      reflects := fun _ _ _ _ _ _ => trivial
      isHecke_eq_false := fun _ _ _ h => nomatch h
      exists_eq_label := fun b _ j => ⟨(1 : Fin 2),
        congrArg some (Subsingleton.elim (α := Fin 1) 0 b), (0 : Fin 1), rfl,
        Subsingleton.elim (α := Fin 1) _ j⟩
      before := fun _ _ _ _ => False
      before_congr := fun _ _ _ _ => rfl
      meets_of_before := fun _ _ _ _ h => h.elim
      acyclic := fun a h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.choose_spec.choose_spec
      before_trans := fun _ _ _ _ _ h => h.elim
      before_total := fun b j a a' ha ha' hne => by
        obtain ⟨-, h, -⟩ := ha
        obtain ⟨-, h', -⟩ := ha'
        refine absurd ?_ hne
        have key : ∀ x : Fin 2, (if x = 0 then none else some (0 : Fin 1)) = some b → x = 1 :=
          Fin.forall_fin_two.2 ⟨fun e => (nomatch (if_pos rfl).symm.trans e), fun _ => rfl⟩
        exact (key a h).trans (key a' h').symm }
  scalars := fun i => Fin.elim0 i
  act (a : Fin 2) := if a = 0 then some fun _ => (0 : Fin 2) else none
  index_of_act (a : Fin 2) h := if_pos (by_contra fun hn => by simp [if_neg hn] at h)
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' h h' hne := by
    refine absurd ?_ hne
    have key : ∀ x : Fin 2, (if x = 0 then some fun _ => (0 : Fin 2) else none :
        Option (Fin 1 → Fin 2)).isSome → x = 0 :=
      Fin.forall_fin_two.2 ⟨fun _ => rfl, fun e => by simp at e⟩
    exact (key a h.1).trans (key a' h'.1).symm

/-- The kept colour acts at the second label. -/
def thenActs : obj.{w} 1 true 0 2 ⟶ obj 0 true 0 2 where
  points := forget 1 true true
  scalars := allAct.{w} 0
  act _ := some fun _ => (1 : Fin 2)
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := id
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

/-- The bundles with two points, restricted to the diagonal. -/
def collapse : obj.{w} 0 true 0 2 ⟶ obj 0 true 0 1 where
  points := forget 0 true true
  scalars := allAct.{w} 0
  act a := Fin.elim0 a
  index_of_act a := Fin.elim0 a
  cluster_of_act a := Fin.elim0 a
  label := fun _ => (0 : Fin 1)
  before a := Fin.elim0 a
  acting_of_before a := Fin.elim0 a
  before_irrefl a := Fin.elim0 a
  before_trans a := Fin.elim0 a
  before_total a := Fin.elim0 a

/-- One Hecke colour with two labels and a module without labels. -/
def twoLabels : HeckeActionOperad.{w} where
  points := ⟨FinPtd.of 1, fun _ => .whole 1 true⟩
  scalars := MarkedFin.of 0
  size := 0

/-- The Hecke functor of two labels. -/
def heckePair : twoLabels.{w} ⟶ obj 0 true 0 2 where
  points :=
    { index := fun _ => none
      label := fun _ _ h => nomatch h
      reflects := fun _ _ h => nomatch h
      isHecke_eq_false := fun _ _ h => nomatch h
      exists_eq_label := fun b => Fin.elim0 b
      before := fun b => Fin.elim0 b
      before_congr := fun b => Fin.elim0 b
      meets_of_before := fun b => Fin.elim0 b
      acyclic := fun _ h =>
        (Relation.TransGen.head'_iff.1 h).elim fun _ hs => Fin.elim0 hs.1.choose
      before_trans := fun b => Fin.elim0 b
      before_total := fun b => Fin.elim0 b }
  scalars := allAct.{w} 0
  act _ := some id
  index_of_act _ _ := rfl
  cluster_of_act _ _ _ _ := trivial
  label := Fin.elim0
  before _ _ := False
  acting_of_before _ _ h := h.elim
  before_irrefl _ h := h
  before_trans _ _ _ h := h.elim
  before_total a a' _ _ h := absurd (Subsingleton.elim (α := Fin 1) a a') h

end LanglandsStatement.HeckeExamples
