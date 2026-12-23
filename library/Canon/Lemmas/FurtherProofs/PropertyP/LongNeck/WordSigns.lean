/-
The signs of nets which contain words of halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LocalSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetSign

/-!
# The signs of words

A half has two ends in each neck `i`.  In this neck there is a word of halves with two ends each,
its letters, and all these ends are joined by tubes.  The sign of such a net is the product of signs
of the letters, up to a sign of the first half.

## Main definitions

* `FurtherProofs.PropertyP.LabelledHalf.wordLeft`: the first half and the letters.
* `FurtherProofs.PropertyP.LabelledHalf.wordRight`: the tubes.

## Main results

* `FurtherProofs.PropertyP.exists_wordSigns`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N Q C Λ Λ' E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- The letters of the word `w` lead from `p` to `q`.  The letter `c` has the point `point c 1` at
its start and the point `point c (-1)` at its end. -/
abbrev Leads (point : C → ℤˣ → Q) (p : Q) (w : List C) (q : Q) : Prop :=
  IsWalk (fun c => point c 1) (fun c => point c (-1)) p w q

namespace LabelledHalf

section Words

/-- The letters of a word.  The letter `k` leads from the tube `k` to the tube `k + 1`. -/
def letters (letter : C → LabelledHalf ϑ N ℤˣ J) (point : C → ℤˣ → Q) (ν : ℕ → Q → ℤˣ → Λ)
    (w : List C) : Multiset (LabelledHalf ϑ N Λ J) :=
  (w.mapIdx fun k c => (letter c).map fun s =>
    ν (if s = 1 then k else k + 1) (point c s) (-s) : List _)

/-- The tubes at one end of all letters of a word. -/
def tubes (tube : Q → LabelledHalf ϑ N ℤˣ J) (point : C → Q) (ν : ℕ → Q → ℤˣ → Λ) (w : List C) :
    Multiset (LabelledHalf ϑ N Λ J) :=
  (w.mapIdx fun k c => (tube (point c)).map (ν k (point c)) : List _)

/-- All tubes of a word which starts at the point `p`. -/
def allTubes (tube : Q → LabelledHalf ϑ N ℤˣ J) (point : C → ℤˣ → Q) (ν : ℕ → Q → ℤˣ → Λ) (p : Q)
    (w : List C) : Multiset (LabelledHalf ϑ N Λ J) :=
  {(tube p).map (ν 0 p)} + tubes tube (fun c => point c (-1)) (fun k => ν (k + 1)) w

variable {letter : C → LabelledHalf ϑ N ℤˣ J} {tube : Q → LabelledHalf ϑ N ℤˣ J}
  {point : C → ℤˣ → Q} {start : C → Q} {ν ν' : ℕ → Q → ℤˣ → Λ} {w x y : List C} {p p' : Q}

theorem letters_append : letters letter point ν (x ++ y) =
    letters letter point ν x + letters letter point (fun k => ν (k + x.length)) y := by
  rw [letters, List.mapIdx_append, ← Multiset.coe_add]
  congr 2
  refine List.mapIdx_eq_mapIdx_iff.2 fun k hk => ?_
  simp only [ite_add, add_right_comm k x.length 1]

theorem tubes_append : tubes tube start ν (x ++ y) =
    tubes tube start ν x + tubes tube start (fun k => ν (k + x.length)) y := by
  simp only [tubes, List.mapIdx_append, ← Multiset.coe_add]

theorem letters_map (u : Λ → Λ') : (letters letter point ν w).map (map u) =
    letters letter point (fun k q s => u (ν k q s)) w := by
  simp only [letters, Multiset.map_coe, List.mapIdx_eq_zipIdx_map, List.map_map]
  rfl

theorem tubes_map (u : Λ → Λ') : (tubes tube start ν w).map (map u) =
    tubes tube start (fun k q s => u (ν k q s)) w := by
  simp only [tubes, Multiset.map_coe, List.mapIdx_eq_zipIdx_map, List.map_map]
  rfl

private theorem allTubes_map (u : Λ → Λ') : (allTubes tube point ν p w).map (map u) =
    allTubes tube point (fun k q s => u (ν k q s)) p w := by
  rw [allTubes, allTubes, Multiset.map_add, tubes_map, Multiset.map_singleton]
  rfl

theorem letters_congr (h : ∀ k < w.length, ∀ q, ν k q (-1) = ν' k q (-1))
    (h' : ∀ k < w.length, ∀ q, ν (k + 1) q 1 = ν' (k + 1) q 1) :
    letters letter point ν w = letters letter point ν' w := by
  rw [letters, letters, List.mapIdx_eq_mapIdx_iff.2 fun k hk => ?_]
  congr 1
  ext s
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact h k hk _
  · exact h' k hk _

theorem tubes_congr (h : ∀ k < w.length, ν k = ν' k) :
    tubes tube start ν w = tubes tube start ν' w := by
  rw [tubes, tubes, List.mapIdx_eq_mapIdx_iff.2 fun k hk => ?_]
  rw [h k hk]

private theorem mem_letters {p : LabelledHalf ϑ N Λ J} : p ∈ letters letter point ν w ↔
    ∃ (k : ℕ) (h : k < w.length), ((letter w[k]).map fun s =>
      ν (if s = 1 then k else k + 1) (point w[k] s) (-s)) = p := by
  simp [letters]

private theorem mem_tubes {p : LabelledHalf ϑ N Λ J} : p ∈ tubes tube start ν w ↔
    ∃ (k : ℕ) (h : k < w.length), (tube (start w[k])).map (ν k (start w[k])) = p := by
  simp [tubes]

/-- The tubes before all letters, and the last one. -/
private theorem allTubes_eq (h : Leads point p w p') : allTubes tube point ν p w =
    tubes tube (fun c => point c 1) ν w + {(tube p').map (ν w.length p')} := by
  induction w generalizing p ν with
  | nil =>
    obtain rfl : p = p' := h
    rfl
  | cons c w ih =>
    obtain ⟨rfl, h⟩ := h
    have h1 := ih (ν := fun k => ν (k + 1)) h
    have h2 := tubes_append (tube := tube) (start := fun c => point c 1) (ν := ν) (x := [c])
      (y := w)
    have h3 := tubes_append (tube := tube) (start := fun c => point c (-1))
      (ν := fun k => ν (k + 1)) (x := [c]) (y := w)
    rw [List.singleton_append] at h2 h3
    rw [allTubes] at h1 ⊢
    rw [h2, h3, add_assoc]
    exact congrArg _ h1

private theorem allTubes_append : allTubes tube point ν p (x ++ y) = allTubes tube point ν p x +
    tubes tube (fun c => point c (-1)) (fun k => ν (k + x.length + 1)) y := by
  rw [allTubes, tubes_append, ← add_assoc]
  rfl

private theorem allTubes_append_of_leads (h : Leads point p x p') :
    allTubes tube point ν p (x ++ y) = tubes tube (fun c => point c 1) ν x +
      allTubes tube point (fun k => ν (k + x.length)) p' y := by
  rw [allTubes_append, allTubes_eq h, allTubes, add_assoc, zero_add]
  simp only [add_right_comm _ x.length 1]

/-- The labels of a half with two ends. -/
private theorem labels_map_singleton {p : LabelledHalf ϑ N ℤˣ J}
    (h : Finset.univ.val.map p.label = Finset.univ.val) (u : ℤˣ → Λ) :
    labels {p.map u} = {u 1} + {u (-1)} := by
  rw [labels, Multiset.singleton_bind]
  exact (Multiset.map_map u p.label _).symm.trans (h ▸ rfl)

variable (hC : ∀ c, Finset.univ.val.map (letter c).label = Finset.univ.val)
  (hQ : ∀ q, Finset.univ.val.map (tube q).label = Finset.univ.val)

include hC hQ

/-- The labels of the letters, and of the tubes before them. -/
private theorem labels_letters_add (h : Leads point p w p') :
    labels (letters letter point ν w) + {ν 0 p 1} =
      labels (tubes tube (fun c => point c 1) ν w) + {ν w.length p' 1} := by
  induction w generalizing p ν with
  | nil =>
    obtain rfl : p = p' := h
    rfl
  | cons c w ih =>
    obtain ⟨rfl, h⟩ := h
    have h1 := letters_append (letter := letter) (point := point) (ν := ν) (x := [c]) (y := w)
    have h2 := tubes_append (tube := tube) (start := fun c => point c 1) (ν := ν) (x := [c])
      (y := w)
    have h3 : labels (letters letter point ν [c]) =
      {ν 0 (point c 1) (-1)} + {ν 1 (point c (-1)) 1} := labels_map_singleton (hC c) _
    have h4 : labels (tubes tube (fun c => point c 1) ν [c]) =
      {ν 0 (point c 1) 1} + {ν 0 (point c 1) (-1)} := labels_map_singleton (hQ _) _
    have h5 := congrArg (· + ({ν 0 (point c 1) (-1)} + {ν 0 (point c 1) 1}))
      (ih (ν := fun k => ν (k + 1)) h)
    rw [List.singleton_append] at h1 h2
    rw [h1, h2, labels_add, labels_add, h3, h4]
    simp only [List.length_nil, List.length_cons, zero_add] at h5 ⊢
    convert h5 using 1 <;> abel

/-- The labels of the letters, and of all tubes. -/
private theorem labels_letters_add_pair (h : Leads point p w p') :
    labels (letters letter point ν w) + ({ν 0 p 1} + {ν w.length p' (-1)}) =
      labels (allTubes tube point ν p w) := by
  rw [allTubes_eq h, labels_add, labels_map_singleton (hQ p'), ← add_assoc, ← add_assoc,
    labels_letters_add hC hQ h]

/-- The labels of the letters, and of the tubes after them. -/
private theorem labels_letters_add' (h : Leads point p w p') :
    labels (letters letter point ν w) + {ν w.length p' (-1)} =
      labels (tubes tube (fun c => point c (-1)) (fun k => ν (k + 1)) w) + {ν 0 p (-1)} := by
  have h1 := labels_letters_add_pair (ν := ν) hC hQ h
  rw [allTubes, labels_add, labels_map_singleton (hQ p)] at h1
  refine add_right_cancel (b := {ν 0 p 1}) (Eq.trans ?_ (h1.trans ?_)) <;> abel

end Words

section Family

variable {ι : Type} [Fintype ι]

/-- The left halves of a net: the half `r`, and the letters of the words `w i`. -/
def wordLeft (letter : C → LabelledHalf ϑ N ℤˣ J) (point : C → ℤˣ → Q)
    (r : LabelledHalf ϑ N (ι × ℤˣ) J) (q : ι × ℤˣ → Q) (ν : ι → ℕ → Q → ℤˣ → Λ)
    (w : ι → List C) : Multiset (LabelledHalf ϑ N Λ J) :=
  {r.map fun e => ν e.1 (if e.2 = 1 then 0 else (w e.1).length) (q e) e.2} +
    ∑ i, letters letter point (ν i) (w i)

/-- The right halves of a net: the tubes at the ends of all letters. -/
def wordRight (tube : Q → LabelledHalf ϑ N ℤˣ J) (point : C → ℤˣ → Q) (q : ι × ℤˣ → Q)
    (ν : ι → ℕ → Q → ℤˣ → Λ) (w : ι → List C) : Multiset (LabelledHalf ϑ N Λ J) :=
  ∑ i, allTubes tube point (ν i) (q (i, 1)) (w i)

/-- The label of the end `s` of the tube `k` in the neck `i`, at the point `q`. -/
def wordLabel (i : ι) (k : ℕ) (q : Q) (s : ℤˣ) : (Q × ℤˣ) × ι × ℕ := ((q, s), i, k)

variable {r : LabelledHalf ϑ N (ι × ℤˣ) J} {q : ι × ℤˣ → Q} {i₀ : ι} {w : ι → List C}
  {x y z : List C} {letter : C → LabelledHalf ϑ N ℤˣ J} {tube : Q → LabelledHalf ϑ N ℤˣ J}
  {point : C → ℤˣ → Q} {e : ι → ℕ} {e' : ℕ → ι} {p p' : Q}

private theorem wordLeft_map (ν : ι → ℕ → Q → ℤˣ → Λ) (u : Λ → Λ') :
    (wordLeft letter point r q ν w).map (map u) =
      wordLeft letter point r q (fun i k q s => u (ν i k q s)) w := by
  rw [wordLeft, wordLeft, Multiset.map_add, ← Multiset.coe_mapAddMonoidHom, map_sum]
  simp only [Multiset.coe_mapAddMonoidHom, letters_map]
  rfl

omit [Fintype ι] in
private theorem labels_sum (s : Finset ι) (m : ι → Multiset (LabelledHalf ϑ N Λ J)) :
    labels (∑ i ∈ s, m i) = ∑ i ∈ s, labels (m i) :=
  map_sum (⟨⟨labels, rfl⟩, labels_add⟩ : Multiset (LabelledHalf ϑ N Λ J) →+ Multiset Λ) m s

section Fin

variable {m : ι → ℕ}

/-- A family of lists as one family. -/
private theorem sum_ofFn {X : Type*} (F : ∀ i, Fin (m i) → X) :
    ∑ i, (List.ofFn (F i) : Multiset X) =
      Finset.univ.val.map fun a : Σ i, Fin (m i) => F a.1 a.2 := by
  have h1 : ∀ {α : Type} [Fintype α] (f : α → X),
      Finset.univ.val.map f = ∑ a, ({f a} : Multiset X) := fun f => by
    rw [← Multiset.sum_map_singleton (Finset.univ.val.map f), Multiset.map_map]
    rfl
  simp only [← Fin.univ_val_map, h1, Fintype.sum_sigma]

private theorem mapIdx_ofFn {X Y : Type*} {n : ℕ} (f : Fin n → X) (F : ℕ → X → Y) :
    (List.ofFn f).mapIdx F = List.ofFn fun i => F i (f i) :=
  List.ext_getElem (by simp) fun i h h' => by simp

/-- The left halves, if the letters are numbered. -/
theorem wordLeft_ofFn (ν : ι → ℕ → Q → ℤˣ → Λ) (c : (Σ i, Fin (m i)) → C) :
    wordLeft letter point r q ν (fun i => List.ofFn fun j => c ⟨i, j⟩) =
      {r.map fun e => ν e.1 (if e.2 = 1 then 0 else m e.1) (q e) e.2} +
        Finset.univ.val.map fun a : Σ i, Fin (m i) => (letter (c a)).map fun s =>
          ν a.1 (if s = 1 then a.2 else a.2 + 1) (point (c a) s) (-s) := by
  simp only [wordLeft, letters, mapIdx_ofFn, List.length_ofFn]
  rw [sum_ofFn fun i (j : Fin (m i)) => (letter (c ⟨i, j⟩)).map fun s =>
    ν i (if s = 1 then j else j + 1) (point (c ⟨i, j⟩) s) (-s)]

/-- The right halves, if the tubes are numbered. -/
theorem wordRight_ofFn (ν : ι → ℕ → Q → ℤˣ → Λ) {c : (Σ i, Fin (m i)) → C}
    {P : (Σ i, Fin (m i + 1)) → Q} (h : ∀ i, P ⟨i, 0⟩ = q (i, 1))
    (h' : ∀ i j, P ⟨i, Fin.succ j⟩ = point (c ⟨i, j⟩) (-1)) :
    wordRight tube point q ν (fun i => List.ofFn fun j => c ⟨i, j⟩) =
      Finset.univ.val.map fun b => (tube (P b)).map (ν b.1 b.2 (P b)) := by
  rw [← sum_ofFn fun i (j : Fin (m i + 1)) => (tube (P ⟨i, j⟩)).map (ν i j (P ⟨i, j⟩)), wordRight]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.ofFn_succ, allTubes, tubes, mapIdx_ofFn]
  simp only [h, h']
  rfl

end Fin

section Labels

variable (hr : Finset.univ.val.map r.label = Finset.univ.val)

include hr

/-- The labels of the first half. -/
private theorem labels_rest (u : ι × ℤˣ → Λ) :
    labels {r.map u} = ∑ i, ({u (i, 1)} + {u (i, -1)}) := by
  have h1 : labels {r.map u} = Finset.univ.val.map u := by
    rw [labels, Multiset.singleton_bind]
    exact (Multiset.map_map u r.label _).symm.trans (hr ▸ rfl)
  rw [h1, ← Multiset.sum_map_singleton (Finset.univ.val.map u), Multiset.map_map]
  exact (Fintype.sum_prod_type fun e => ({u e} : Multiset _)).trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1))

variable (hC : ∀ c, Finset.univ.val.map (letter c).label = Finset.univ.val)
  (hQ : ∀ q, Finset.univ.val.map (tube q).label = Finset.univ.val)

include hC hQ

/-- The labels of the left halves and of the right halves. -/
private theorem labels_word (hw : ∀ i, Leads point (q (i, 1)) (w i) (q (i, -1)))
    (ν : ι → ℕ → Q → ℤˣ → Λ) :
    labels (wordLeft letter point r q ν w) = labels (wordRight tube point q ν w) := by
  rw [wordLeft, wordRight, labels_add, labels_rest hr, labels_sum, labels_sum, add_comm,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => labels_letters_add_pair (ν := ν i) hC hQ (hw i)

end Labels

section Cut

variable [DecidableEq ι]

/-- The labels of the outer part of a net, from which a part of a word is cut. -/
private def outerLabel (e : ι → ℕ) (i₀ : ι) (n : ℕ) (i : ι) (k : ℕ) (q : Q) (s : ℤˣ) :
    (Q × ℤˣ) × Option (ℕ × ℕ ⊕ ℕ) :=
  ((q, s), if i = i₀ ∧ k = n then none else some (.inl (e i, k)))

/-- The labels of a part of a word. -/
private def innerLabel (m : ℕ) (k : ℕ) (q : Q) (s : ℤˣ) : (Q × ℤˣ) × Option (ℕ × ℕ ⊕ ℕ) :=
  ((q, s), if k = (if s = 1 then 0 else m) then none else some (.inr k))

/-- The label in the whole net. -/
private def place (e : ℕ → ι) (i₀ : ι) (n m : ℕ) (l : (Q × ℤˣ) × Option (ℕ × ℕ ⊕ ℕ)) :
    (Q × ℤˣ) × ι × ℕ :=
  (l.1, match l.2 with
    | none => (i₀, (if l.1.2 = 1 then 0 else m) + n)
    | some (.inl (i, k)) => (e i, if e i = i₀ ∧ n < k then k + m else k)
    | some (.inr k) => (i₀, k + n))

omit [Fintype ι] [DecidableEq ι] in
private theorem place_inner [DecidableEq ι] (n m k : ℕ) (q : Q) (s : ℤˣ) :
    place e' i₀ n m (innerLabel m k q s) = wordLabel i₀ (k + n) q s := by
  by_cases h : k = (if s = 1 then 0 else m)
  · simp only [innerLabel, if_pos h, place, wordLabel]
    rw [← h]
  · simp only [innerLabel, if_neg h, place, wordLabel]

omit [Fintype ι] in
private theorem place_outer (he : ∀ i, e' (e i) = i) (n m : ℕ) (i : ι) (k : ℕ) (q : Q) (s : ℤˣ) :
    place e' i₀ n m (outerLabel e i₀ n i k q s) =
      wordLabel i (if i = i₀ ∧ (if s = 1 then n < k else n ≤ k) then k + m else k) q s := by
  by_cases h : i = i₀ ∧ k = n
  · obtain ⟨rfl, rfl⟩ := h
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [outerLabel, place, wordLabel]
    · simp [outerLabel, place, wordLabel, show (-1 : ℤˣ) ≠ 1 by decide, add_comm]
  · simp only [outerLabel, if_neg h, place, he, wordLabel]
    have h1 : i = i₀ ∧ n < k ↔ i = i₀ ∧ if s = 1 then n < k else n ≤ k :=
      and_congr_right fun hi => by
        split_ifs
        · rfl
        · exact ⟨le_of_lt, fun h1 => h1.lt_of_ne fun h2 => h ⟨hi, h2.symm⟩⟩
    simp only [h1]

private theorem sum_update {M : Type*} [AddCommMonoid M] (F : ι → List C → M) (v : List C) :
    ∑ i, F i (update w i₀ v i) = F i₀ v + ∑ i ∈ Finset.univ.erase i₀, F i (w i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), update_self]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by
    rw [update_of_ne (Finset.ne_of_mem_erase hi)])

/-- The left halves of a net which is cut. -/
private theorem left_eq (he : ∀ i, e' (e i) = i) :
    (wordLeft letter point r q (outerLabel e i₀ x.length) (update w i₀ (x ++ z)) +
      letters letter point (innerLabel y.length) y).map (map (place e' i₀ x.length y.length)) =
    wordLeft letter point r q wordLabel (update w i₀ (x ++ (y ++ z))) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  rw [Multiset.map_add, wordLeft_map, letters_map]
  simp only [place_inner, place_outer he]
  rw [wordLeft, wordLeft, sum_update, sum_update, letters_append, letters_append, letters_append,
    letters_congr (w := x) (ν' := wordLabel i₀) (fun k hk q => ?_) fun k hk q => ?_,
    letters_congr (w := z) (ν' := fun k => wordLabel i₀ (k + y.length + x.length))
      (fun k hk q => ?_) fun k hk q => ?_, Finset.sum_congr (g := fun i => letters letter point
        (wordLabel i) (w i)) rfl fun i hi => ?_, show r.map _ = r.map _ from
          congrArg (r.map ·) (funext fun e => ?_)]
  · abel
  · obtain ⟨i, s⟩ := e
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · rcases eq_or_ne i i₀ with rfl | hi
      · simp [h1, wordLabel]
        omega
      · simp [h1, hi]
  · simp [Finset.ne_of_mem_erase hi]
  · simp [h1, wordLabel]
    omega
  · simp [wordLabel]
    omega
  · simp [h1, wordLabel]
    omega
  · simp [wordLabel]
    omega

/-- The tubes outside of a part of a word. -/
private def outerTubes (tube : Q → LabelledHalf ϑ N ℤˣ J) (point : C → ℤˣ → Q) (q : ι × ℤˣ → Q)
    (ν : ι → ℕ → Q → ℤˣ → Λ) (i₀ : ι) (w : ι → List C) (x z : List C) :
    Multiset (LabelledHalf ϑ N Λ J) :=
  tubes tube (fun c => point c 1) (ν i₀) x +
    tubes tube (fun c => point c (-1)) (fun k => ν i₀ (k + x.length + 1)) z +
    ∑ i ∈ Finset.univ.erase i₀, allTubes tube point (ν i) (q (i, 1)) (w i)

private theorem outerTubes_map (ν : ι → ℕ → Q → ℤˣ → Λ) (u : Λ → Λ') :
    (outerTubes tube point q ν i₀ w x z).map (map u) =
      outerTubes tube point q (fun i k q s => u (ν i k q s)) i₀ w x z := by
  rw [outerTubes, outerTubes, Multiset.map_add, Multiset.map_add, ← Multiset.coe_mapAddMonoidHom,
    map_sum]
  simp only [Multiset.coe_mapAddMonoidHom, allTubes_map, tubes_map]

/-- The right halves of a net which is cut. -/
private theorem right_eq (he : ∀ i, e' (e i) = i) (h : Leads point (q (i₀, 1)) x p) :
    (outerTubes tube point q (outerLabel e i₀ x.length) i₀ w x z +
      allTubes tube point (innerLabel y.length) p y).map (map (place e' i₀ x.length y.length)) =
    wordRight tube point q wordLabel (update w i₀ (x ++ (y ++ z))) := by
  rw [wordRight, sum_update fun i => allTubes tube point (wordLabel i) (q (i, 1)),
    allTubes_append_of_leads h, allTubes_append, Multiset.map_add, outerTubes_map, allTubes_map]
  simp only [place_inner, place_outer he]
  rw [outerTubes, tubes_congr (w := x) (ν' := wordLabel i₀) fun k hk => ?_,
    tubes_congr (w := z) (ν' := fun k => wordLabel i₀ (k + y.length + 1 + x.length)) fun k hk => ?_,
    Finset.sum_congr (g := fun i => allTubes tube point (wordLabel i) (q (i, 1)) (w i)) rfl
      fun i hi => ?_]
  · abel
  · simp [Finset.ne_of_mem_erase hi]
  · funext q s
    have h3 : if s = 1 then x.length < k + x.length + 1 else x.length ≤ k + x.length + 1 := by
      split_ifs <;> omega
    rw [if_pos ⟨rfl, h3⟩]
    congr 1
    omega
  · funext q s
    have h3 : ¬if s = 1 then x.length < k else x.length ≤ k := by
      split_ifs <;> omega
    rw [if_neg fun h => h3 h.2]

/-- The labels in a net which is cut. -/
private theorem labels_cut (hr : Finset.univ.val.map r.label = Finset.univ.val)
    (hC : ∀ c, Finset.univ.val.map (letter c).label = Finset.univ.val)
    (hQ : ∀ q, Finset.univ.val.map (tube q).label = Finset.univ.val)
    (hw : ∀ i ≠ i₀, Leads point (q (i, 1)) (w i) (q (i, -1))) (hx : Leads point (q (i₀, 1)) x p)
    (hy : Leads point p y p') (hz : Leads point p' z (q (i₀, -1))) :
    labels (wordLeft letter point r q (outerLabel e i₀ x.length) (update w i₀ (x ++ z)) +
        letters letter point (innerLabel y.length) y) =
      labels (outerTubes tube point q (outerLabel e i₀ x.length) i₀ w x z +
        allTubes tube point (innerLabel y.length) p y) := by
  let ν := outerLabel (Q := Q) e i₀ x.length
  have h1 : ν i₀ x.length p 1 = innerLabel y.length 0 p 1 := by simp [ν, outerLabel, innerLabel]
  have h2 : ν i₀ (0 + x.length) p' (-1) = innerLabel y.length y.length p' (-1) := by
    simp [ν, outerLabel, innerLabel]
  have h3 := labels_letters_add (ν := ν i₀) hC hQ hx
  have h4 := labels_letters_add' (ν := fun k => ν i₀ (k + x.length)) hC hQ hz
  have h5 := labels_letters_add_pair (ν := innerLabel y.length) hC hQ hy
  have h6 := sum_update (i₀ := i₀) (w := w) (fun i w =>
    ({ν i 0 (q (i, 1)) 1} + {ν i w.length (q (i, -1)) (-1)} : Multiset _)) (x ++ z)
  have h7 : ∑ i ∈ Finset.univ.erase i₀, labels (letters letter point (ν i) (w i)) +
      ∑ i ∈ Finset.univ.erase i₀, ({ν i 0 (q (i, 1)) 1} + {ν i (w i).length (q (i, -1)) (-1)}) =
      ∑ i ∈ Finset.univ.erase i₀, labels (allTubes tube point (ν i) (q (i, 1)) (w i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi =>
      labels_letters_add_pair hC hQ (hw i (Finset.ne_of_mem_erase hi))
  rw [h1] at h3
  rw [h2] at h4
  rw [wordLeft, labels_add, labels_add, labels_rest hr, sum_update, letters_append, labels_add,
    labels_add, labels_sum, outerTubes, labels_add, labels_add, labels_add, labels_sum, ← h7, ← h5]
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) h6 rfl) rfl).trans ?_
  have h8 := congrArg (· + (∑ i ∈ Finset.univ.erase i₀, labels (letters letter point (ν i) (w i)) +
    ∑ i ∈ Finset.univ.erase i₀, ({ν i 0 (q (i, 1)) 1} + {ν i (w i).length (q (i, -1)) (-1)}) +
      labels (letters letter point (innerLabel y.length) y))) (congrArg₂ (· + ·) h3 h4)
  simp only [add_right_comm _ 1 x.length] at h8
  rw [List.length_append, add_comm x.length]
  refine Eq.trans ?_ (h8.trans ?_) <;> abel

end Cut

end Family

end LabelledHalf

open LabelledHalf

variable [Fintype ϑ] [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [J.Boundaryless] [T2Space N] [CompactSpace N] [Nonempty N]
  {f : Fin 3 → (y : N) → TangentSpace J y} (hf : IsLocalFrameOn J E' ∞ f univ)
  (ht : IsTwist f pairTwist) {σ : Q × ℤˣ → ℤˣ}
  {he : ∀ l, IsLocalFrameOn J E' ∞ (fun k y => ((σ l : ℤ) : ℝ) • f k y) univ}
  {he' : ∀ l, IsLocalFrameOn J E' ∞ (fun k y => -(((σ l : ℤ) : ℝ) • f k y)) univ}
  {B : Q × ℤˣ → N → Matrix (Fin 4) (Fin 4) ℝ} {b : Q × ℤˣ → N → ℍ[ℝ]}
  {T : ∀ l, SliceTerm (he l) pairTwist} {V : Set N} {U : Ultrafilter ℝ}
  {ht' : ∀ l, IsTwist (fun k y => ((σ l : ℤ) : ℝ) • f k y) pairTwist}
  (hT : ∀ l, (T l).IsLoopSum (ht' l) V) {letter : C → LabelledHalf ϑ N ℤˣ J}
  {tube : Q → LabelledHalf ϑ N ℤˣ J} {point : C → ℤˣ → Q}
  (hC : ∀ c, Finset.univ.val.map (letter c).label = Finset.univ.val)
  (hQ : ∀ q, Finset.univ.val.map (tube q).label = Finset.univ.val)
  (hC' : ∀ c, ((letter c).map fun s => (point c s, -s)).IsAt B b T V)
  (hQ' : ∀ q, ((tube q).map fun s => (q, s)).IsAt (fun l y => -B l y) b
    (fun l => (T l).reverse (he' l)) V) {A : Type} {ι : A → Type} [∀ a, Fintype (ι a)]
  [∀ a, DecidableEq (ι a)] {r : ∀ a, LabelledHalf ϑ N (ι a × ℤˣ) J} {q : ∀ a, ι a × ℤˣ → Q}
  (hr : ∀ a, Finset.univ.val.map (r a).label = Finset.univ.val)
  (hr' : ∀ a, ((r a).map fun e => (q a e, e.2)).IsAt B b T V)

/-- The position of a label with respect to the cuts. -/
private def side : (Q × ℤˣ) × Option (ℕ × ℕ ⊕ ℕ) → SignType
  | (_, none) => 0
  | (_, some (.inl _)) => -1
  | (_, some (.inr _)) => 1

omit [∀ a, Fintype (ι a)] in
private theorem side_outer {a : A} (e : ι a → ℕ) (i₀ : ι a) (n : ℕ) (i : ι a) (k : ℕ) (q : Q)
    (s : ℤˣ) : side (outerLabel e i₀ n i k q s) = if i = i₀ ∧ k = n then 0 else -1 := by
  rw [outerLabel]
  split_ifs <;> rfl

private theorem side_inner (m k : ℕ) (q : Q) (s : ℤˣ) :
    side (innerLabel m k q s) = if k = (if s = 1 then 0 else m) then 0 else 1 := by
  rw [innerLabel]
  split_ifs <;> rfl

include hf ht hT hC hQ hC' hQ' hr hr'

/-- Parts of words are exchanged. -/
theorem exchange_words (hU : (U : Filter ℝ) ≤ atTop) {a : Bool → A} {i₀ : ∀ i, ι (a i)}
    {w : ∀ i, ι (a i) → List C} {x y z : Bool → List C} {p p' : Q}
    (hw : ∀ i, ∀ j ≠ i₀ i, Leads point (q (a i) (j, 1)) (w i j) (q (a i) (j, -1)))
    (hx : ∀ i, Leads point (q (a i) (i₀ i, 1)) (x i) p) (hy : ∀ i, Leads point p (y i) p')
    (hz : ∀ i, Leads point p' (z i) (q (a i) (i₀ i, -1))) {s : Bool → Bool → ℤ}
    (hs : ∀ i j, HasNetSign U (wordLeft letter point (r (a i)) (q (a i)) wordLabel
        (update (w i) (i₀ i) (x i ++ (y j ++ z i))))
      (wordRight tube point (q (a i)) wordLabel (update (w i) (i₀ i) (x i ++ (y j ++ z i))))
      (s i j)) :
    s false false * s true true = s false true * s true false := by
  choose e h1 using fun i => exists_injective_nat (ι (a i))
  have : ∀ i, Nonempty (ι (a i)) := fun i => ⟨i₀ i⟩
  have h2 := fun i => leftInverse_invFun (h1 i)
  refine HasNetSign.exchange (Λ := (Q × ℤˣ) × Option (ℕ × ℕ ⊕ ℕ)) hf ht (fun l => hT l.1) side
    (V := V) (B := fun l => B l.1) (b := fun l => b l.1) (he' := fun l => he' l.1)
    (m := fun i => wordLeft letter point (r (a i)) (q (a i)) (outerLabel (e i) (i₀ i) (x i).length)
      (update (w i) (i₀ i) (x i ++ z i)))
    (n := fun i => outerTubes tube point (q (a i)) (outerLabel (e i) (i₀ i) (x i).length) (i₀ i)
      (w i) (x i) (z i)) (m' := fun j => letters letter point (innerLabel (y j).length) (y j))
    (n' := fun j => allTubes tube point (innerLabel (y j).length) p (y j)) ?_ ?_ ?_ ?_ (fun i j =>
      labels_cut (hr _) hC hQ (hw i) (hx i) (hy j) (hz i)) hU (fun i j => ?_) false true false true
  · intro i p' hp
    have h3 : ∀ j k (q : Q) s, side (outerLabel (e i) (i₀ i) (x i).length j k q s) ≤ 0 :=
      fun j k q s => by
        rw [side_outer]
        split_ifs <;> decide
    rcases Multiset.mem_add.1 hp with hp | hp
    · obtain rfl := Multiset.mem_singleton.1 hp
      exact ⟨⟨(hr' _).bijective, (hr' _).exists_isRegular⟩, fun e => h3 _ _ _ _⟩
    · obtain ⟨j, -, hp⟩ := Multiset.mem_sum.1 hp
      obtain ⟨k, hk, rfl⟩ := mem_letters.1 hp
      exact ⟨⟨(hC' _).bijective, (hC' _).exists_isRegular⟩, fun e => h3 _ _ _ _⟩
  · intro j p' hp
    obtain ⟨k, hk, rfl⟩ := mem_letters.1 hp
    refine ⟨⟨(hC' _).bijective, (hC' _).exists_isRegular⟩, fun e => ?_⟩
    have h3 : ∀ s : ℤˣ, 0 < side (innerLabel (y j).length (if s = 1 then k else k + 1)
        (point (y j)[k] s) (-s)) := fun s => by
      rw [side_inner, if_neg]
      · decide
      · rcases Int.units_eq_one_or s with rfl | rfl
        · simpa using hk.ne
        · simp
    exact h3 _
  · intro i p' hp
    have h3 : ∀ j k (q : Q) s, ¬(j = i₀ i ∧ k = (x i).length) →
        side (outerLabel (e i) (i₀ i) (x i).length j k q s) < 0 := fun j k q s h => by
      rw [side_outer, if_neg h]
      decide
    rcases Multiset.mem_add.1 hp with hp | hp
    · rcases Multiset.mem_add.1 hp with hp | hp
      · obtain ⟨k, hk, rfl⟩ := mem_tubes.1 hp
        exact ⟨⟨(hQ' _).bijective, (hQ' _).exists_isRegular⟩, fun e => h3 _ _ _ _ (by omega)⟩
      · obtain ⟨k, hk, rfl⟩ := mem_tubes.1 hp
        exact ⟨⟨(hQ' _).bijective, (hQ' _).exists_isRegular⟩, fun e => h3 _ _ _ _ (by omega)⟩
    · obtain ⟨j, hj, hp⟩ := Multiset.mem_sum.1 hp
      replace hj := Finset.ne_of_mem_erase hj
      rcases Multiset.mem_add.1 hp with hp | hp
      · obtain rfl := Multiset.mem_singleton.1 hp
        exact ⟨⟨(hQ' _).bijective, (hQ' _).exists_isRegular⟩, fun e => h3 _ _ _ _ fun h => hj h.1⟩
      · obtain ⟨k, hk, rfl⟩ := mem_tubes.1 hp
        exact ⟨⟨(hQ' _).bijective, (hQ' _).exists_isRegular⟩, fun e => h3 _ _ _ _ fun h => hj h.1⟩
  · intro j p' hp
    have h3 : ∀ k (q : Q) s, 0 ≤ side (innerLabel (y j).length k q s) := fun k q s => by
      rw [side_inner]
      split_ifs <;> decide
    rcases Multiset.mem_add.1 hp with hp | hp
    · obtain rfl := Multiset.mem_singleton.1 hp
      exact ⟨⟨(hQ' _).bijective, (hQ' _).exists_isRegular⟩, fun e => h3 _ _ _⟩
    · obtain ⟨k, hk, rfl⟩ := mem_tubes.1 hp
      exact ⟨⟨(hQ' _).bijective, (hQ' _).exists_isRegular⟩, fun e => h3 _ _ _⟩
  · refine HasNetSign.of_map (u := place (invFun (e i)) (i₀ i) (x i).length (y j).length) ?_
    rw [left_eq (h2 i), right_eq (h2 i) (hx i)]
    exact hs i j

/-- **The signs of nets of words** are products of signs `ε` of the letters, up to a sign `η` of the
first half.  From the end of every letter there has to be a way back to its start. -/
theorem exists_wordSigns (hU : (U : Filter ℝ) ≤ atTop)
    (hs : ∀ a (w : ι a → List C), (∀ i, Leads point (q a (i, 1)) (w i) (q a (i, -1))) →
      ∃ s : ℤˣ, HasNetSign U (wordLeft letter point (r a) (q a) wordLabel w)
        (wordRight tube point (q a) wordLabel w) s) :
    ∃ (ε : C → ℤˣ) (η : A → ℤˣ), ∀ a (w : ι a → List C),
      (∀ i, Leads point (q a (i, 1)) (w i) (q a (i, -1))) →
      (∀ i, ∀ c ∈ w i, ∃ w', Leads point (point c (-1)) w' (point c 1)) →
      ∀ s : ℤ, HasNetSign U (wordLeft letter point (r a) (q a) wordLabel w)
        (wordRight tube point (q a) wordLabel w) s →
          s = (η a * ∏ i, ((w i).map ε).prod : ℤˣ) := by
  have h1 : ∀ a (w : ι a → List C), ∃ s : ℤˣ,
      (∀ i, Leads point (q a (i, 1)) (w i) (q a (i, -1))) →
        HasNetSign U (wordLeft letter point (r a) (q a) wordLabel w)
          (wordRight tube point (q a) wordLabel w) s := fun a w => by
    by_cases h : ∀ i, Leads point (q a (i, 1)) (w i) (q a (i, -1))
    · obtain ⟨s, hs⟩ := hs a w h
      exact ⟨s, fun _ => hs⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose S hS using h1
  have h2 : IsExchangeable (fun c => point c 1) (fun c => point c (-1))
      (fun b : Σ a, Σ i, {w : ι a → List C // ∀ j ≠ i, Leads point (q a (j, 1)) (w j)
        (q a (j, -1))} => q b.1 (b.2.1, 1))
      (fun b => q b.1 (b.2.1, -1)) fun b w => S b.1 (update b.2.2.1 b.2.1 w) := by
    intro β β' x x' y y' z z' p p' hx hx' hy hy' hz hz'
    let β₀ : Bool → Σ a, Σ i, {w : ι a → List C // ∀ j ≠ i, Leads point (q a (j, 1)) (w j)
        (q a (j, -1))} := fun i => cond i β' β
    have h3 : ∀ i j k, Leads point (q (β₀ i).1 (k, 1))
        (update (β₀ i).2.2.1 (β₀ i).2.1 (cond i x' x ++ (cond j y' y ++ cond i z' z)) k)
        (q (β₀ i).1 (k, -1)) := fun i j k => by
      rcases eq_or_ne k (β₀ i).2.1 with rfl | hk
      · rw [update_self]
        cases i <;> cases j
        exacts [hx.append (hy.append hz), hx.append (hy'.append hz), hx'.append (hy.append hz'),
          hx'.append (hy'.append hz')]
      · rw [update_of_ne hk]
        exact (β₀ i).2.2.2 k hk
    exact_mod_cast exchange_words hf ht hT hC hQ hC' hQ' hr hr' hU (a := fun i => (β₀ i).1)
      (i₀ := fun i => (β₀ i).2.1) (w := fun i => (β₀ i).2.2.1) (x := fun i => cond i x' x)
      (y := fun i => cond i y' y) (z := fun i => cond i z' z) (p := p) (p' := p')
      (s := fun i j => S (β₀ i).1 (update (β₀ i).2.2.1 (β₀ i).2.1
        (cond i x' x ++ (cond j y' y ++ cond i z' z)))) (fun i => (β₀ i).2.2.2)
      (Bool.rec hx hx') (Bool.rec hy hy') (Bool.rec hz hz') fun i j => hS _ _ (h3 i j)
  obtain ⟨ε, η, h⟩ := exists_localSigns h2
  refine ⟨ε, η, fun a w hw hc s hs => ?_⟩
  rw [← h a w hw hc]
  refine HasNetSign.eq hf ht (fun l : (Q × ℤˣ) × ι a × ℕ => hT l.1) (B := fun l => B l.1)
    (b := fun l => b l.1) (he' := fun l => he' l.1) ?_ ?_ (labels_word (hr a) hC hQ hw _) hU hs
    (hS a w hw)
  · intro p hp
    rcases Multiset.mem_add.1 hp with hp | hp
    · obtain rfl := Multiset.mem_singleton.1 hp
      exact ⟨(hr' _).bijective, (hr' _).exists_isRegular⟩
    · obtain ⟨j, -, hp⟩ := Multiset.mem_sum.1 hp
      obtain ⟨k, hk, rfl⟩ := mem_letters.1 hp
      exact ⟨(hC' _).bijective, (hC' _).exists_isRegular⟩
  · intro p hp
    obtain ⟨j, -, hp⟩ := Multiset.mem_sum.1 hp
    rcases Multiset.mem_add.1 hp with hp | hp
    · obtain rfl := Multiset.mem_singleton.1 hp
      exact ⟨(hQ' _).bijective, (hQ' _).exists_isRegular⟩
    · obtain ⟨k, hk, rfl⟩ := mem_tubes.1 hp
      exact ⟨(hQ' _).bijective, (hQ' _).exists_isRegular⟩

end FurtherProofs.PropertyP
