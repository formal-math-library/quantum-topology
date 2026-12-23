import Canon.Lemmas.Graph.Transfer.Formula
import Canon.Lemmas.Graph.Transfer.Operator

/-!
# Evaluating the operator of a word on partitions given by lists of labels

The operator of a word of letters (`Graph.Transfer.wordOp`) acts on the formal combinations of
the partitions of the sites. For the sites `Fin n` a partition can be written as a list of `n`
labels, two sites lying in one block when their labels agree (`Graph.Transfer.labelSetoid`), and
a combination of partitions as a list of such lists with coefficients
(`Graph.Transfer.termsVec`). On these lists the letters act by list operations that a kernel
can run: a join renames a label, a detachment gives a site a new label, the labels are put in a
normal form and equal partitions are collected after every letter
(`Graph.Transfer.wordTerms`).

* `Graph.Transfer.wordOp_termsVec`: the operator of a word on the combination of a list is the
  combination of the list computed by `Graph.Transfer.wordTerms`.
* `Graph.Transfer.wordOp_termsVec_eq_of_wordCheck`: an identity between the image of a
  combination under a word and another combination follows from the Boolean test
  `Graph.Transfer.wordCheck`, which `decide +kernel` evaluates. The coefficients are computed in
  a ring `R` with decidable equality (the rational numbers, say) and the identity holds in every
  commutative semiring `K` that receives `R`. The lists of labels of the two combinations need
  not be in normal form: the test puts them in normal form itself.
-/

namespace Graph

namespace Transfer

open Finsupp

/-! ### Partitions of `Fin n` as lists of labels -/

/-- The partition of `Fin n` given by a list of labels: two sites lie in one block when the
list has the same entry at both. -/
def labelSetoid (n : ℕ) (s : List ℕ) : Setoid (Fin n) :=
  Setoid.ker fun i : Fin n => s.getD i 0

/-- Two sites lie in one block of the partition of a list of labels when their labels agree. -/
theorem labelSetoid_apply (n : ℕ) (s : List ℕ) (i j : Fin n) :
    labelSetoid n s i j ↔ s.getD i 0 = s.getD j 0 :=
  Iff.rfl

/-- The labels after the blocks of the sites `i` and `j` are merged: the label of `j` is
replaced by the label of `i`. -/
def joinLabels (s : List ℕ) (i j : ℕ) : List ℕ :=
  s.map fun a => if a = s.getD j 0 then s.getD i 0 else a

/-- The labels after the site `i` is taken out of its block: it gets a label that does not
occur. -/
def detachLabels (s : List ℕ) (i : ℕ) : List ℕ :=
  s.set i (s.sum + 1)

/-- The normal form of a list of labels: every label is replaced by the first place at which
it occurs. -/
def canonLabels (s : List ℕ) : List ℕ :=
  s.map fun a => s.idxOf a

/-- The test that no other site carries the label of the site `i`. -/
def aloneLabels (s : List ℕ) (i : ℕ) : Bool :=
  (List.range s.length).all fun a => decide (s.getD a 0 = s.getD i 0 → a = i)

variable {n : ℕ} {s : List ℕ}

/-- Merging two blocks, on lists of labels. -/
theorem labelSetoid_joinLabels (hs : s.length = n) (i j : Fin n) :
    labelSetoid n (joinLabels s i j) = merge (labelSetoid n s) i j := by
  have key : (fun x : Fin n => (joinLabels s i j).getD x 0) =
      fun x : Fin n => if s.getD x 0 = s.getD j 0 then s.getD i 0 else s.getD x 0 := by
    funext x
    have hx : (x : ℕ) < s.length := hs ▸ x.isLt
    rw [joinLabels, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hx),
      List.getElem_map, List.getD_eq_getElem _ _ hx]
  rw [labelSetoid, key]
  exact ker_ite_eq_merge (fun x : Fin n => s.getD x 0) i j

/-- Taking a site out of its block, on lists of labels. -/
theorem labelSetoid_detachLabels (hs : s.length = n) (i : Fin n) :
    labelSetoid n (detachLabels s i) = detach (labelSetoid n s) i := by
  have key : (fun x : Fin n => (detachLabels s i).getD x 0) =
      Function.update (fun x : Fin n => s.getD x 0) i (s.sum + 1) := by
    funext x
    have hx : (x : ℕ) < s.length := hs ▸ x.isLt
    rw [detachLabels, List.getD_eq_getElem _ _ (by rw [List.length_set]; exact hx),
      List.getElem_set]
    by_cases h : x = i
    · subst h
      rw [if_pos rfl, Function.update_self]
    · rw [if_neg fun h' => h (Fin.ext h'.symm), Function.update_of_ne h,
        List.getD_eq_getElem _ _ hx]
  rw [labelSetoid, key]
  refine ker_update_eq_detach (fun x : Fin n => s.getD x 0) i fun x => ?_
  have hx : (x : ℕ) < s.length := hs ▸ x.isLt
  have hle : s[(x : ℕ)] ≤ s.sum := List.le_sum_of_mem (List.getElem_mem hx)
  change s.getD x 0 ≠ s.sum + 1
  rw [List.getD_eq_getElem _ _ hx]
  omega

/-- The normal form of a list of labels gives the same partition. -/
theorem labelSetoid_canonLabels (hs : s.length = n) :
    labelSetoid n (canonLabels s) = labelSetoid n s := by
  ext x y
  have hx : (x : ℕ) < s.length := hs ▸ x.isLt
  have hy : (y : ℕ) < s.length := hs ▸ y.isLt
  rw [labelSetoid_apply, labelSetoid_apply, canonLabels,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hx),
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hy), List.getElem_map,
    List.getElem_map, List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy]
  exact List.idxOf_inj (List.getElem_mem hx)

/-- The test for a site that is a block by itself, on lists of labels. -/
theorem aloneLabels_iff (hs : s.length = n) (i : Fin n) :
    aloneLabels s i = true ↔ IsAlone (labelSetoid n s) i := by
  rw [aloneLabels, List.all_eq_true]
  constructor
  · intro h a ha
    exact Fin.ext (of_decide_eq_true (h a (List.mem_range.2 (hs ▸ a.isLt))) ha)
  · intro h a ha
    rw [List.mem_range] at ha
    exact decide_eq_true fun hai => congrArg Fin.val (h ⟨a, hs ▸ ha⟩ hai)

/-! ### Combinations of partitions as lists of terms -/

variable {R K : Type*} [CommRing R] [CommSemiring K]

/-- The combination of partitions of `Fin n` given by a list of terms, each a list of labels
with a coefficient in `R`, read in `K` along `φ`. -/
noncomputable def termsVec (n : ℕ) (φ : R →+* K) (l : List (List ℕ × R)) : Setoid (Fin n) →₀ K :=
  (l.map fun p => single (labelSetoid n p.1) (φ p.2)).sum

/-- The combination of a list with one more term. -/
theorem termsVec_cons (φ : R →+* K) (p : List ℕ × R) (l : List (List ℕ × R)) :
    termsVec n φ (p :: l) = single (labelSetoid n p.1) (φ p.2) + termsVec n φ l := by
  rw [termsVec, List.map_cons, List.sum_cons]
  rfl

/-- The combination of two lists put together. -/
theorem termsVec_append (φ : R →+* K) (l l' : List (List ℕ × R)) :
    termsVec n φ (l ++ l') = termsVec n φ l + termsVec n φ l' := by
  rw [termsVec, List.map_append, List.sum_append]
  rfl

/-- A list of terms with every coefficient multiplied by `a`. -/
def scaleTerms (a : R) (l : List (List ℕ × R)) : List (List ℕ × R) :=
  l.map fun p => (p.1, a * p.2)

/-- Multiplying the coefficients of a list multiplies its combination. -/
theorem termsVec_scaleTerms (φ : R →+* K) (a : R) (l : List (List ℕ × R)) :
    termsVec n φ (scaleTerms a l) = φ a • termsVec n φ l := by
  induction l with
  | nil => exact (smul_zero _).symm
  | cons p l ih =>
    rw [scaleTerms, List.map_cons, termsVec_cons, termsVec_cons, smul_add, smul_single,
      smul_eq_mul, map_mul]
    exact congrArg _ ih

/-- A term put into a list of terms: its coefficient is added to that of the first term with
the same labels, if there is one. -/
def addTerm (p : List ℕ × R) : List (List ℕ × R) → List (List ℕ × R)
  | [] => [p]
  | q :: l => if q.1 = p.1 then (q.1, q.2 + p.2) :: l else q :: addTerm p l

/-- A list of terms with the terms of equal labels collected. -/
def collectTerms (l : List (List ℕ × R)) : List (List ℕ × R) :=
  l.foldr addTerm []

/-- Putting a term into a list adds it to the combination. -/
theorem termsVec_addTerm (φ : R →+* K) (p : List ℕ × R) (l : List (List ℕ × R)) :
    termsVec n φ (addTerm p l) = termsVec n φ (p :: l) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [addTerm]
    split_ifs with h
    · rw [termsVec_cons, termsVec_cons, termsVec_cons, map_add, single_add, h]
      abel
    · rw [termsVec_cons, ih, termsVec_cons, termsVec_cons, termsVec_cons]
      abel

/-- Collecting the terms of equal labels does not change the combination. -/
theorem termsVec_collectTerms (φ : R →+* K) (l : List (List ℕ × R)) :
    termsVec n φ (collectTerms l) = termsVec n φ l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [collectTerms, List.foldr_cons, termsVec_addTerm, termsVec_cons, termsVec_cons]
    exact congrArg _ ih

/-- A list of terms with every list of labels put in normal form. -/
def canonTerms (l : List (List ℕ × R)) : List (List ℕ × R) :=
  l.map fun p => (canonLabels p.1, p.2)

/-- Putting the lists of labels in normal form does not change the combination. -/
theorem termsVec_canonTerms (φ : R →+* K) {l : List (List ℕ × R)}
    (hl : ∀ p ∈ l, p.1.length = n) : termsVec n φ (canonTerms l) = termsVec n φ l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [canonTerms, List.map_cons, termsVec_cons, termsVec_cons,
      labelSetoid_canonLabels (hl p List.mem_cons_self)]
    exact congrArg _ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- A property of the labels of all terms of a list holds after a term with the property is
put in. -/
theorem forall_mem_addTerm {P : List ℕ → Prop} {p : List ℕ × R} {l : List (List ℕ × R)}
    (hp : P p.1) (hl : ∀ q ∈ l, P q.1) : ∀ q ∈ addTerm p l, P q.1 := by
  induction l with
  | nil =>
    intro q hq
    rw [addTerm, List.mem_singleton] at hq
    exact hq ▸ hp
  | cons q' l ih =>
    intro q hq
    rw [addTerm] at hq
    split_ifs at hq with h
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact hl q' List.mem_cons_self
      · exact hl q (List.mem_cons_of_mem _ hq)
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact hl q List.mem_cons_self
      · exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) q hq

/-- A property of the labels of all terms of a list holds after the terms are collected. -/
theorem forall_mem_collectTerms {P : List ℕ → Prop} {l : List (List ℕ × R)}
    (hl : ∀ q ∈ l, P q.1) : ∀ q ∈ collectTerms l, P q.1 := by
  induction l with
  | nil => exact fun q hq => absurd hq List.not_mem_nil
  | cons p l ih =>
    rw [collectTerms, List.foldr_cons]
    exact forall_mem_addTerm (hl p List.mem_cons_self)
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-! ### The letters on lists of terms -/

/-- The join of the sites `i` and `j` on a list of terms. -/
def joinTerms (d : R) (i j : ℕ) (l : List (List ℕ × R)) : List (List ℕ × R) :=
  l.map fun p => (canonLabels (joinLabels p.1 i j),
    (if p.1.getD i 0 = p.1.getD j 0 then d else 1) * p.2)

/-- The detachment of the site `i` on a list of terms. -/
def detachTerms (c : R) (i : ℕ) (l : List (List ℕ × R)) : List (List ℕ × R) :=
  l.map fun p => (canonLabels (detachLabels p.1 i), (if aloneLabels p.1 i then c else 1) * p.2)

/-- The join on the combination of a list of terms whose lists of labels have length `n`. -/
theorem joinOp_termsVec (φ : R →+* K) (d : R) (i j : Fin n) {l : List (List ℕ × R)}
    (hl : ∀ p ∈ l, p.1.length = n) :
    joinOp (φ d) i j (termsVec n φ l) = termsVec n φ (joinTerms d i j l) := by
  classical
  induction l with
  | nil => exact map_zero _
  | cons p l ih =>
    have hp : p.1.length = n := hl p List.mem_cons_self
    have e : joinTerms d i j (p :: l) = (canonLabels (joinLabels p.1 i j),
        (if p.1.getD i 0 = p.1.getD j 0 then d else 1) * p.2) :: joinTerms d i j l := rfl
    rw [termsVec_cons, map_add, ih fun q hq => hl q (List.mem_cons_of_mem _ hq), e,
      termsVec_cons, joinOp_single, smul_single, smul_eq_mul,
      labelSetoid_canonLabels (by rw [joinLabels, List.length_map]; exact hp),
      labelSetoid_joinLabels hp, map_mul]
    refine congrArg₂ _ (congrArg _ (congrArg₂ _ ?_ rfl)) rfl
    rw [apply_ite φ, map_one]
    exact if_congr (labelSetoid_apply n p.1 i j) rfl rfl

/-- The detachment on the combination of a list of terms whose lists of labels have
length `n`. -/
theorem detachOp_termsVec (φ : R →+* K) (c : R) (i : Fin n) {l : List (List ℕ × R)}
    (hl : ∀ p ∈ l, p.1.length = n) :
    detachOp (φ c) i (termsVec n φ l) = termsVec n φ (detachTerms c i l) := by
  classical
  induction l with
  | nil => exact map_zero _
  | cons p l ih =>
    have hp : p.1.length = n := hl p List.mem_cons_self
    have e : detachTerms c i (p :: l) = (canonLabels (detachLabels p.1 i),
        (if aloneLabels p.1 i then c else 1) * p.2) :: detachTerms c i l := rfl
    rw [termsVec_cons, map_add, ih fun q hq => hl q (List.mem_cons_of_mem _ hq), e,
      termsVec_cons, detachOp_single, smul_single, smul_eq_mul,
      labelSetoid_canonLabels (by rw [detachLabels, List.length_set]; exact hp),
      labelSetoid_detachLabels hp, map_mul]
    refine congrArg₂ _ (congrArg _ (congrArg₂ _ ?_ rfl)) rfl
    rw [apply_ite φ, map_one]
    exact if_congr (aloneLabels_iff hp i).symm rfl rfl

/-- The lists of labels keep their length under a join. -/
theorem length_of_mem_joinTerms (d : R) (i j : ℕ) {l : List (List ℕ × R)}
    (hl : ∀ p ∈ l, p.1.length = n) : ∀ p ∈ joinTerms d i j l, p.1.length = n := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  rw [canonLabels, List.length_map, joinLabels, List.length_map]
  exact hl q hq

/-- The lists of labels keep their length under a detachment. -/
theorem length_of_mem_detachTerms (c : R) (i : ℕ) {l : List (List ℕ × R)}
    (hl : ∀ p ∈ l, p.1.length = n) : ∀ p ∈ detachTerms c i l, p.1.length = n := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  rw [canonLabels, List.length_map, detachLabels, List.length_set]
  exact hl q hq

/-- The lists of labels keep their length when the coefficients are multiplied. -/
theorem length_of_mem_scaleTerms (a : R) {l : List (List ℕ × R)}
    (hl : ∀ p ∈ l, p.1.length = n) : ∀ p ∈ scaleTerms a l, p.1.length = n := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact hl q hq

variable {ι : Type*}

/-- A letter on a list of terms, with the parameters `c`, `d` and the weights in `R`. -/
def letterTerms (c d : R) (wt : ι → R × R) :
    Letter (Fin n) ι → List (List ℕ × R) → List (List ℕ × R)
  | .edge i j x, l =>
    collectTerms (scaleTerms (wt x).2 l ++ scaleTerms (wt x).1 (joinTerms d i j l))
  | .lift i x, l =>
    collectTerms (scaleTerms (wt x).2 (detachTerms c i l) ++ scaleTerms (wt x).1 l)
  | .cut i, l => collectTerms (detachTerms c i l)

/-- A word on a list of terms: the first letter acts first. -/
def wordTerms (c d : R) (wt : ι → R × R) :
    List (Letter (Fin n) ι) → List (List ℕ × R) → List (List ℕ × R)
  | [], l => l
  | a :: w, l => wordTerms c d wt w (letterTerms c d wt a l)

/-- The lists of labels keep their length under a letter. -/
theorem length_of_mem_letterTerms (c d : R) (wt : ι → R × R) (a : Letter (Fin n) ι)
    {l : List (List ℕ × R)} (hl : ∀ p ∈ l, p.1.length = n) :
    ∀ p ∈ letterTerms c d wt a l, p.1.length = n := by
  cases a with
  | edge i j x =>
    rw [letterTerms]
    refine forall_mem_collectTerms (P := fun s => s.length = n) fun p hp => ?_
    rcases List.mem_append.1 hp with hp | hp
    · exact length_of_mem_scaleTerms _ hl p hp
    · exact length_of_mem_scaleTerms _ (length_of_mem_joinTerms d i j hl) p hp
  | lift i x =>
    rw [letterTerms]
    refine forall_mem_collectTerms (P := fun s => s.length = n) fun p hp => ?_
    rcases List.mem_append.1 hp with hp | hp
    · exact length_of_mem_scaleTerms _ (length_of_mem_detachTerms c i hl) p hp
    · exact length_of_mem_scaleTerms _ hl p hp
  | cut i =>
    rw [letterTerms]
    exact forall_mem_collectTerms (P := fun s => s.length = n)
      (length_of_mem_detachTerms c i hl)

/-- The operator of a letter on the combination of a list of terms. -/
theorem letterOp_termsVec (φ : R →+* K) (c d : R) (wt : ι → R × R) (a : Letter (Fin n) ι)
    {l : List (List ℕ × R)} (hl : ∀ p ∈ l, p.1.length = n) :
    letterOp (φ c) (φ d) (fun x => (φ (wt x).1, φ (wt x).2)) a (termsVec n φ l) =
      termsVec n φ (letterTerms c d wt a l) := by
  classical
  cases a with
  | edge i j x =>
    rw [letterTerms, termsVec_collectTerms, termsVec_append, termsVec_scaleTerms,
      termsVec_scaleTerms, ← joinOp_termsVec φ d i j hl]
    rfl
  | lift i x =>
    rw [letterTerms, termsVec_collectTerms, termsVec_append, termsVec_scaleTerms,
      termsVec_scaleTerms, ← detachOp_termsVec φ c i hl]
    rfl
  | cut i =>
    rw [letterTerms, termsVec_collectTerms, ← detachOp_termsVec φ c i hl]
    rfl

/-- **The operator of a word on a list of terms.** On the combination of a list of terms whose
lists of labels have length `n`, the operator of a word is computed by `wordTerms`. -/
theorem wordOp_termsVec (φ : R →+* K) (c d : R) (wt : ι → R × R) (w : List (Letter (Fin n) ι))
    {l : List (List ℕ × R)} (hl : ∀ p ∈ l, p.1.length = n) :
    wordOp (φ c) (φ d) (fun x => (φ (wt x).1, φ (wt x).2)) w (termsVec n φ l) =
      termsVec n φ (wordTerms c d wt w l) := by
  induction w generalizing l with
  | nil => rfl
  | cons a w ih =>
    rw [wordOp, LinearMap.comp_apply, letterOp_termsVec φ c d wt a hl,
      ih (length_of_mem_letterTerms c d wt a hl)]
    rfl

/-- The lists of labels keep their length under a word. -/
theorem length_of_mem_wordTerms (c d : R) (wt : ι → R × R) (w : List (Letter (Fin n) ι))
    {l : List (List ℕ × R)} (hl : ∀ p ∈ l, p.1.length = n) :
    ∀ p ∈ wordTerms c d wt w l, p.1.length = n := by
  induction w generalizing l with
  | nil => exact hl
  | cons a w ih => exact ih (length_of_mem_letterTerms c d wt a hl)

/-- The Boolean test that a word sends the combination of the list `l` to the combination of
the list `l'`: the lists of labels of `l` and of `l'` have length `n`, and after all lists of
labels are put in normal form and the terms of equal labels are collected, the image of `l`
minus `l'` has only zero coefficients. -/
def wordCheck [DecidableEq R] (n : ℕ) (c d : R) (wt : ι → R × R) (w : List (Letter (Fin n) ι))
    (l l' : List (List ℕ × R)) : Bool :=
  (l.all fun p => decide (p.1.length = n)) && (l'.all fun p => decide (p.1.length = n)) &&
    (collectTerms (canonTerms (wordTerms c d wt w l) ++ scaleTerms (-1) (canonTerms l'))).all
      fun p => decide (p.2 = 0)

/-- A list of terms with zero coefficients has the combination zero. -/
theorem termsVec_eq_zero (φ : R →+* K) {l : List (List ℕ × R)} (hl : ∀ p ∈ l, p.2 = 0) :
    termsVec n φ l = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [termsVec_cons, hl p List.mem_cons_self, map_zero, single_zero, zero_add]
    exact ih fun q hq => hl q (List.mem_cons_of_mem _ hq)

/-- **An identity of combinations of partitions from a Boolean test.** If `wordCheck` holds
for the lists `l` and `l'`, then the operator of the word sends the combination of `l` to the
combination of `l'`, in every commutative semiring `K` that receives the ring `R` of the
coefficients. -/
theorem wordOp_termsVec_eq_of_wordCheck [DecidableEq R] (φ : R →+* K) {c d : R}
    {wt : ι → R × R} {w : List (Letter (Fin n) ι)} {l l' : List (List ℕ × R)}
    (h : wordCheck n c d wt w l l' = true) :
    wordOp (φ c) (φ d) (fun x => (φ (wt x).1, φ (wt x).2)) w (termsVec n φ l) =
      termsVec n φ l' := by
  rw [wordCheck, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, List.all_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨h1, h1'⟩, h2⟩ := h
  have hl : ∀ p ∈ l, p.1.length = n := fun p hp => of_decide_eq_true (h1 p hp)
  have hl' : ∀ p ∈ l', p.1.length = n := fun p hp => of_decide_eq_true (h1' p hp)
  have h0 := termsVec_eq_zero (n := n) φ fun p hp => of_decide_eq_true (h2 p hp)
  rw [termsVec_collectTerms, termsVec_append, termsVec_scaleTerms,
    termsVec_canonTerms φ (length_of_mem_wordTerms c d wt w hl), termsVec_canonTerms φ hl'] at h0
  rw [wordOp_termsVec φ c d wt w hl]
  have hneg : φ (-1) • termsVec n φ l' + termsVec n φ l' = 0 := by
    rw [← one_smul K (termsVec n φ l'), smul_smul, mul_one, ← add_smul, ← map_one φ, ← map_add,
      neg_add_cancel, map_zero, zero_smul]
  calc termsVec n φ (wordTerms c d wt w l)
      = termsVec n φ (wordTerms c d wt w l) + (φ (-1) • termsVec n φ l' + termsVec n φ l') := by
        rw [hneg, add_zero]
    _ = termsVec n φ l' := by rw [← add_assoc, h0, zero_add]

end Transfer

end Graph
