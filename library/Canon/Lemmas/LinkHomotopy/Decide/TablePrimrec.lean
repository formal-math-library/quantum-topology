/-
Separation by tables is primitive recursive.
-/
import Canon.Lemmas.LinkHomotopy.Decide.GroupTable
import Canon.Lemmas.LinkHomotopy.Decide.Primrec

/-!
# Computability of separating tables

All conditions on a separating table are bounded, so they are primitive recursive in the table,
the number of strands and the words.

## Main results

* `LinkHomotopy.primrecPred_separates`, `LinkHomotopy.primrecPred_validWord`.
-/

noncomputable section

namespace LinkHomotopy

open Primrec
open Table (IsGroupTable)

variable {α : Type*} [Primcodable α]

/-- **Being a valid word is primitive recursive.** -/
theorem primrecPred_validWord : PrimrecPred fun q : ℕ × List Letter => ValidWord q.1 q.2 :=
  (primrecPred_forall_mem (snd : Primrec fun q : ℕ × List Letter => q.2)
    ((nat_lt.comp (fst.comp (snd.comp snd)) (fst.comp snd)).and
      (nat_lt.comp (fst.comp snd) (fst.comp fst)))).of_eq fun _ => Iff.rfl

/-- Membership in a list is primitive recursive. -/
theorem primrecPred_mem {x : α → ℕ} {l : α → List ℕ} (hx : Primrec x) (hl : Primrec l) :
    PrimrecPred fun a => x a ∈ l a :=
  ((PrimrecRel.exists_mem_list (R := fun y z => y = z) Primrec.eq).comp hl hx).of_eq fun a => by
    simp

/-- The product of a table is primitive recursive. -/
theorem primrec_tableMul {T : α → Table} {a b : α → ℕ} (hT : Primrec T) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun x => (T x).mul (a x) (b x) :=
  (list_getD 0).comp (fst.comp (snd.comp (fst.comp hT)))
    (nat_add.comp (nat_mul.comp ha (fst.comp (fst.comp hT))) hb)

/-- The inverse of a table is primitive recursive. -/
theorem primrec_tableInv {T : α → Table} {a : α → ℕ} (hT : Primrec T) (ha : Primrec a) :
    Primrec fun x => (T x).inv (a x) :=
  (list_getD 0).comp (snd.comp (snd.comp (fst.comp hT))) ha

/-- The image of a generator in a table is primitive recursive. -/
theorem primrec_tableImage {T : α → Table} {n j k : α → ℕ} (hT : Primrec T) (hn : Primrec n)
    (hj : Primrec j) (hk : Primrec k) : Primrec fun x => (T x).image (n x) (j x) (k x) :=
  (list_getD 0).comp (fst.comp (snd.comp hT)) (nat_add.comp (nat_mul.comp hj hn) hk)

/-- The retraction of a table is primitive recursive. -/
theorem primrec_tableRetr {T : α → Table} {i a : α → ℕ} (hT : Primrec T) (hi : Primrec i)
    (ha : Primrec a) : Primrec fun x => (T x).retr (i x) (a x) :=
  (list_getD 0).comp ((list_getD []).comp (fst.comp (snd.comp (snd.comp (snd.comp hT)))) hi) ha

/-- The value of a word in a table is primitive recursive. -/
theorem primrec_tableValue {T : α → Table} {n : α → ℕ} {w : α → List Letter} (hT : Primrec T)
    (hn : Primrec n) (hw : Primrec w) : Primrec fun x => (T x).value (n x) (w x) := by
  have t : Primrec fun x : α × Letter × ℕ => T x.1 := hT.comp fst
  have im : Primrec fun x : α × Letter × ℕ => (T x.1).image (n x.1) x.2.1.1 x.2.1.2.1 :=
    primrec_tableImage t (hn.comp fst) (fst.comp (fst.comp snd))
      (fst.comp (snd.comp (fst.comp snd)))
  have sgn : Primrec fun x : α × Letter × ℕ => x.2.1.2.2 := snd.comp (snd.comp (fst.comp snd))
  exact (list_foldr hw (const 0) (primrec_tableMul t
    (Primrec.ite (Primrec.eq.comp sgn (const true)) (primrec_tableInv t im) im)
    (snd.comp snd)).to₂).of_eq fun x => rfl

/-- The relation words are primitive recursive. -/
theorem primrec_conjWord :
    Primrec fun q : (ℕ × ℕ) × ℕ × ℕ => conjWord q.1.1 q.1.2 q.2.1 q.2.2 := by
  let Q := (ℕ × ℕ) × ℕ × ℕ
  have j : Primrec fun q : Q => q.1.1 := fst.comp fst
  have k : Primrec fun q : Q => q.1.2 := snd.comp fst
  have m : Primrec fun q : Q => q.2.1 := fst.comp snd
  have l : Primrec fun q : Q => q.2.2 := snd.comp snd
  have ren : ∀ {g : Q → List ℕ} (w : List Letter), Primrec g →
      Primrec fun q => renameWord (g q) w := fun w hg =>
    list_map (const w) ((((list_getD 0).comp (hg.comp fst) (fst.comp snd)).pair
      (((list_getD 0).comp (hg.comp fst) (fst.comp (snd.comp snd))).pair
        (snd.comp (snd.comp snd))))).to₂
  have three : ∀ {a b c : Q → ℕ}, Primrec a → Primrec b → Primrec c →
      Primrec fun q => [a q, b q, c q] := fun ha hb hc =>
    list_cons.comp ha (list_cons.comp hb (list_cons.comp hc (const [])))
  have four : ∀ {a b c d : Q → ℕ}, Primrec a → Primrec b → Primrec c → Primrec d →
      Primrec fun q => [a q, b q, c q, d q] := fun ha hb hc hd =>
    list_cons.comp ha (three hb hc hd)
  exact (Primrec.ite (nat_lt.comp l k) (ren (baseConjWord 4 2 1 3 0) (four l k j m))
    (Primrec.ite (Primrec.eq.comp l k) (ren (baseConjWord 3 1 0 2 0) (three k j m))
      (Primrec.ite (nat_lt.comp l j) (ren (baseConjWord 4 2 0 3 1) (four k l j m))
        (Primrec.ite (Primrec.eq.comp l j) (ren (baseConjWord 3 1 0 2 1) (three k j m))
          (ren (baseConjWord 4 1 0 3 2) (four k j l m)))))).of_eq fun q => rfl

/-- Being a group table is primitive recursive. -/
theorem primrecPred_isGroupTable : PrimrecPred IsGroupTable := by
  have order : Primrec fun T : Table => T.order := fst.comp fst
  have two := nat_lt.comp
    (primrec_tableMul (fst.comp fst) (snd.comp fst) (snd : Primrec fun x : (Table × ℕ) × ℕ => x.2))
    (order.comp (fst.comp fst))
  have one := nat_lt.comp
    (primrec_tableInv fst (snd : Primrec fun x : Table × ℕ => x.2)) (order.comp fst)
  have T3 : Primrec fun x : ((Table × ℕ) × ℕ) × ℕ => x.1.1.1 := fst.comp (fst.comp fst)
  have three := Primrec.eq.comp
    (primrec_tableMul T3 (primrec_tableMul T3 (snd.comp (fst.comp fst)) (snd.comp fst)) snd)
    (primrec_tableMul T3 (snd.comp (fst.comp fst)) (primrec_tableMul T3 (snd.comp fst) snd))
  have unit := (Primrec.eq.comp (primrec_tableMul fst (const 0)
      (snd : Primrec fun x : Table × ℕ => x.2)) snd).and
    (Primrec.eq.comp (primrec_tableMul fst
      (primrec_tableInv fst (snd : Primrec fun x : Table × ℕ => x.2)) snd) (const 0))
  exact ((nat_lt.comp (const 0) order).and
    ((primrecPred_forall_lt order (primrecPred_forall_lt (order.comp fst) two)).and
      ((primrecPred_forall_lt order one).and
        ((primrecPred_forall_lt order (primrecPred_forall_lt (order.comp fst)
          (primrecPred_forall_lt (order.comp (fst.comp fst)) three))).and
        (primrecPred_forall_lt order unit))))).of_eq fun _ => Iff.rfl

/-- The conditions on the generators are primitive recursive. -/
theorem primrecPred_isGenTable : PrimrecPred fun q : Table × ℕ => q.1.IsGenTable q.2 := by
  let Q := Table × ℕ
  have order : Primrec fun q : Q => q.1.order := fst.comp (fst.comp fst)
  have n : Primrec fun q : Q => q.2 := snd
  have bound := nat_lt.comp (primrec_tableImage (fst.comp (fst.comp fst)) (n.comp (fst.comp fst))
    (snd.comp fst) (snd : Primrec fun x : (Q × ℕ) × ℕ => x.2)) (order.comp (fst.comp fst))
  have row : Primrec fun x : Q × ℕ => x.1.1.row x.2 :=
    (list_getD []).comp (fst.comp (snd.comp (snd.comp (fst.comp fst)))) snd
  let R := ((Q × ℕ) × ℕ) × ℕ
  have T : Primrec fun x : R => x.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have r : Primrec fun x : R => x.1.2 := snd.comp fst
  have im := primrec_tableImage T (n.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))
    (snd : Primrec fun x : R => x.2)
  have conj := primrec_tableMul T (primrec_tableMul T r im) (primrec_tableInv T r)
  have inrow := row.comp (fst.comp fst : Primrec fun x : R => x.1.1)
  have rows := (primrecPred_mem (const 0) row).and (primrecPred_forall_mem row
    ((nat_lt.comp snd (order.comp (fst.comp fst))).and (primrecPred_forall_lt (snd.comp fst)
      ((primrecPred_mem (primrec_tableMul T r im) inrow).and
        ((primrecPred_mem (primrec_tableMul T r (primrec_tableInv T im)) inrow).and
          (Primrec.eq.comp (primrec_tableMul T im conj) (primrec_tableMul T conj im)))))))
  let W := (((Q × ℕ) × ℕ) × ℕ) × ℕ
  have T' : Primrec fun x : W => x.1.1.1.1.1 := fst.comp (fst.comp (fst.comp (fst.comp fst)))
  have n' := n.comp (fst.comp (fst.comp (fst.comp fst)) : Primrec fun x : W => x.1.1.1.1)
  have m : Primrec fun x : W => x.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have j : Primrec fun x : W => x.1.1.2 := snd.comp (fst.comp fst)
  have k : Primrec fun x : W => x.1.2 := snd.comp fst
  have jk := primrec_tableImage T' n' j k
  have rel := Primrec.eq.comp
    (primrec_tableMul T' (primrec_tableMul T' jk (primrec_tableImage T' n' m snd))
      (primrec_tableInv T' jk))
    (primrec_tableValue T' n' (primrec_conjWord.comp ((j.pair k).pair (m.pair snd))))
  exact ((primrecPred_forall_lt n (primrecPred_forall_lt (n.comp fst) bound)).and
    ((primrecPred_forall_lt n rows).and
      (primrecPred_forall_lt n (primrecPred_forall_lt snd (primrecPred_forall_lt snd
        (primrecPred_forall_lt (snd.comp (fst.comp fst)) rel)))))).of_eq fun _ => Iff.rfl

/-- The conditions on the retractions are primitive recursive. -/
theorem primrecPred_isRetractTable : PrimrecPred fun q : Table × ℕ => q.1.IsRetractTable q.2 := by
  let Q := Table × ℕ
  have order : Primrec fun q : Q => q.1.order := fst.comp (fst.comp fst)
  have n : Primrec fun q : Q => q.2 := snd
  let R := ((Q × ℕ) × ℕ) × ℕ
  have T : Primrec fun x : R => x.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have i : Primrec fun x : R => x.1.1.2 := snd.comp (fst.comp fst)
  have a : Primrec fun x : R => x.1.2 := snd.comp fst
  have endo := Primrec.eq.comp (primrec_tableRetr T i (primrec_tableMul T a snd))
    (primrec_tableMul T (primrec_tableRetr T i a) (primrec_tableRetr T i snd))
  have small := nat_lt.comp (primrec_tableRetr (fst.comp (fst.comp fst)) (snd.comp fst)
    (snd : Primrec fun x : (Q × ℕ) × ℕ => x.2)) (order.comp (fst.comp fst))
  have im := primrec_tableImage T (n.comp (fst.comp (fst.comp fst))) a snd
  have gens := Primrec.eq.comp (primrec_tableRetr T i im) (Primrec.ite
    ((Primrec.eq.comp i a).or (Primrec.eq.comp i snd)) (const 0) im)
  exact (primrecPred_forall_lt n ((primrecPred_forall_lt (order.comp fst) (small.and
      (primrecPred_forall_lt (order.comp (fst.comp fst)) endo))).and
    (primrecPred_forall_lt (n.comp fst) (primrecPred_forall_lt snd gens)))).of_eq fun _ => Iff.rfl

/-- The conditions on the orbit are primitive recursive. -/
theorem primrecPred_isOrbit : PrimrecPred fun q : Table × ℕ => q.1.IsOrbit q.2 := by
  let Q := Table × ℕ
  have order : Primrec fun q : Q => q.1.order := fst.comp (fst.comp fst)
  have orbit : Primrec fun q : Q => q.1.orbit := snd.comp (snd.comp (snd.comp (snd.comp fst)))
  let R := ((Q × ℕ) × ℕ) × ℕ
  have T : Primrec fun x : R => x.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have a : Primrec fun x : R => x.1.1.2 := snd.comp (fst.comp fst)
  have g : Primrec fun x : R => x.1.2 := snd.comp fst
  have T2 : Primrec fun x : (Q × ℕ) × ℕ => x.1.1.1 := fst.comp (fst.comp fst)
  have conj := primrecPred_mem (primrec_tableMul T2
    (primrec_tableMul T2 snd (snd.comp fst)) (primrec_tableInv T2 snd))
    (orbit.comp (fst.comp fst))
  have ra := primrec_tableRetr T snd a
  have part := primrecPred_mem (primrec_tableMul T (primrec_tableMul T
      (primrec_tableMul T g (primrec_tableMul T a (primrec_tableInv T ra)))
      (primrec_tableInv T g)) ra) (orbit.comp (fst.comp (fst.comp fst)))
  have moves := (Primrec.eq.comp (primrec_tableRetr T snd g) (const 0)).not.or part
  exact (primrecPred_forall_mem orbit ((nat_lt.comp snd (order.comp fst)).and
    (primrecPred_forall_lt (order.comp fst) (conj.and
      (primrecPred_forall_lt (snd.comp (fst.comp fst)) moves))))).of_eq fun _ =>
    forall₂_congr fun _ _ => and_congr Iff.rfl (forall₂_congr fun _ _ => and_congr Iff.rfl
      (forall₂_congr fun _ _ => imp_iff_not_or.symm))

/-- **Separation by tables is primitive recursive.** -/
theorem primrecPred_separates :
    PrimrecPred fun q : Table × ℕ × List Letter × List Letter =>
      q.1.Separates q.2.1 q.2.2.1 q.2.2.2 := by
  let Q := Table × ℕ × List Letter × List Letter
  have n : Primrec fun q : Q => q.2.1 := fst.comp snd
  have orbit : Primrec fun q : Q => q.1.orbit := snd.comp (snd.comp (snd.comp (snd.comp fst)))
  exact ((primrecPred_isGroupTable.comp (fst : Primrec fun q : Q => q.1)).and
    ((primrecPred_isGenTable.comp (fst.pair n)).and
      ((primrecPred_isRetractTable.comp (fst.pair n)).and
        ((primrecPred_isOrbit.comp (fst.pair n)).and
          ((primrecPred_mem (primrec_tableValue fst n (fst.comp (snd.comp snd))) orbit).and
            (primrecPred_mem (primrec_tableValue fst n (snd.comp (snd.comp snd)))
              orbit).not))))).of_eq fun _ => Iff.rfl

end LinkHomotopy

end
