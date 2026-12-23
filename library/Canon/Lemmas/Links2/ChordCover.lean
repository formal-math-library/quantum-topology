/-
Words read on a connected cover of a circle.
-/
import Canon.Lemmas.ChordDiagram.Splice
import Mathlib.Data.List.NodupEquivFin

/-!
# Words on connected covers of a circle

Points are marked on a circle, named by the letters of a word.  A lift of the points to the
`p`-sheeted connected cover of the circle gives each point a sheet; the word read on one trip
around the cover is `Published2.ChordCabling.coverWord`.  This file proves that the sum over all
lifts of one word of a Gauss code is well defined on chord diagrams modulo the four-term relations.
-/

namespace Published2.ChordCabling

open ChordDiagram

variable {α β M : Type*} [AddCommMonoid M] {p : ℕ}

/-- The word read on one trip around the `p`-sheeted connected cover of a circle with the word `l`,
when the `t`-th letter of `l` is lifted to the sheet `s t`: first the letters on the sheet `0` in
their order, then those on the sheet `1`, and so on. -/
def coverWord (l : List α) (s : Fin l.length → Fin p) : List α :=
  (List.range p).flatMap fun j => ((List.finRange l.length).filter fun t => (s t : ℕ) = j).map l.get

/-- The word read on the cover, for letters that carry their sheets. -/
def sheetWord (L : List (α × Fin p)) : List α :=
  (List.range p).flatMap fun j => (L.filter fun x => (x.2 : ℕ) = j).map Prod.fst

/-- The sum of a function over all ways of giving a sheet to each letter of a word. -/
def liftSum (l : List α) (G : List (α × Fin p) → M) : M :=
  ∑ s : Fin l.length → Fin p, G (List.ofFn fun t => (l.get t, s t))

theorem coverWord_eq (l : List α) (s : Fin l.length → Fin p) :
    coverWord l s = sheetWord (List.ofFn fun t => (l.get t, s t)) := by
  unfold coverWord sheetWord
  refine congrArg (fun f => (List.range p).flatMap f) (funext fun j => ?_)
  rw [List.ofFn_eq_map, List.filter_map, List.map_map]
  rfl

theorem sum_coverWord (F : List α → M) (l : List α) :
    ∑ s : Fin l.length → Fin p, F (coverWord l s) = liftSum l fun L => F (sheetWord (p := p) L) := by
  simp only [coverWord_eq, liftSum]

@[simp] theorem liftSum_nil (G : List (α × Fin p) → M) : liftSum [] G = G [] := by
  simp [liftSum]

theorem liftSum_cons (a : α) (l : List α) (G : List (α × Fin p) → M) :
    liftSum (a :: l) G = ∑ j, liftSum l fun L => G ((a, j) :: L) := by
  unfold liftSum
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.consEquiv fun _ => Fin p).symm _ _ fun s => ?_
  simp [List.ofFn_succ, Fin.consEquiv, Fin.tail]

theorem liftSum_congr {l : List α} {G G' : List (α × Fin p) → M}
    (h : ∀ L, L.map Prod.fst = l → G L = G' L) : liftSum l G = liftSum l G' := by
  refine Finset.sum_congr rfl fun s _ => h _ ?_
  rw [List.map_ofFn]
  exact List.ofFn_get l

theorem liftSum_sum {ι : Type*} (S : Finset ι) (l : List α) (G : ι → List (α × Fin p) → M) :
    ∑ j ∈ S, liftSum l (G j) = liftSum l fun L => ∑ j ∈ S, G j L :=
  Finset.sum_comm

theorem liftSum_map (f : α → β) (l : List α) (G : List (β × Fin p) → M) :
    liftSum (l.map f) G = liftSum l fun L => G (L.map (Prod.map f id)) := by
  induction l generalizing G with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, liftSum_cons, liftSum_cons]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih]
    rfl

theorem liftSum_append (l m : List α) (G : List (α × Fin p) → M) :
    liftSum (l ++ m) G = liftSum l fun L => liftSum m fun L' => G (L ++ L') := by
  induction l generalizing G with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, liftSum_cons, liftSum_cons]
    exact Finset.sum_congr rfl fun j _ => ih _

theorem liftSum_insertIdx (l : List α) {t : ℕ} (ht : t ≤ l.length) (b : α)
    (G : List (α × Fin p) → M) :
    liftSum (l.insertIdx t b) G = liftSum l fun L => ∑ j, G (L.insertIdx t (b, j)) := by
  induction l generalizing t G with
  | nil =>
    obtain rfl : t = 0 := by simpa using ht
    simp [liftSum_cons]
  | cons a l ih =>
    cases t with
    | zero => rw [List.insertIdx_zero, liftSum_cons, liftSum_sum]; rfl
    | succ t =>
      rw [List.insertIdx_succ_cons, liftSum_cons, liftSum_cons]
      exact Finset.sum_congr rfl fun j _ => ih (Nat.le_of_succ_le_succ ht) _

theorem sheetWord_map (f : α → β) (L : List (α × Fin p)) :
    sheetWord (L.map (Prod.map f id)) = (sheetWord L).map f := by
  unfold sheetWord
  rw [List.map_flatMap]
  refine congrArg (fun g => (List.range p).flatMap g) (funext fun j => ?_)
  rw [List.filter_map, List.map_map, List.map_map]
  rfl

/-- The letters of a word that lie on the sheet `j`. -/
def onSheet (L : List (α × Fin p)) (j : ℕ) : List α := (L.filter fun x => (x.2 : ℕ) = j).map Prod.fst

theorem onSheet_append (L L' : List (α × Fin p)) (j : ℕ) :
    onSheet (L ++ L') j = onSheet L j ++ onSheet L' j := by
  simp [onSheet]

theorem onSheet_map_self (l : List α) (j : Fin p) :
    onSheet (l.map fun x => (x, j)) j = l := by
  simp [onSheet, List.filter_map, Function.comp_def]

theorem onSheet_map_of_ne (l : List α) {j : Fin p} {i : ℕ} (h : (j : ℕ) ≠ i) :
    onSheet (l.map fun x => (x, j)) i = [] := by
  simp [onSheet, List.filter_map, Function.comp_def, h]

/-- The part of the word on the cover before a point on the sheet `j` between `U` and `V`. -/
def before (U : List (α × Fin p)) (j : Fin p) (V : List (α × Fin p)) : List α :=
  (List.range j).flatMap (onSheet (U ++ V)) ++ onSheet U j

/-- The part of the word on the cover behind a point on the sheet `j` between `U` and `V`. -/
def behind (U : List (α × Fin p)) (j : Fin p) (V : List (α × Fin p)) : List α :=
  onSheet V j ++ (List.range (p - j - 1)).flatMap fun r => onSheet (U ++ V) (j + 1 + r)

theorem range_eq (j : Fin p) : List.range p
    = List.range j ++ (j : ℕ) :: (List.range (p - j - 1)).map fun r => (j : ℕ) + 1 + r := by
  have h : p = j + 1 + (p - j - 1) := by omega
  conv_lhs => rw [h, List.range_add, List.range_succ]
  simp

theorem sheetWord_insert (U : List (α × Fin p)) (j : Fin p) (V : List (α × Fin p)) (l : List α) :
    sheetWord (U ++ l.map (fun x => (x, j)) ++ V) = before U j V ++ l ++ behind U j V := by
  have h : ∀ i ≠ (j : ℕ), onSheet (U ++ l.map (fun x => (x, j)) ++ V) i = onSheet (U ++ V) i :=
    fun i hi => by
      rw [onSheet_append, onSheet_append, onSheet_map_of_ne l hi.symm, List.append_nil,
        onSheet_append]
  show (List.range p).flatMap (onSheet (U ++ l.map (fun x => (x, j)) ++ V)) = _
  rw [range_eq j, List.flatMap_append, List.flatMap_cons, List.flatMap_map, before, behind,
    List.flatMap_congr fun i hi => h i (List.mem_range.1 hi).ne,
    List.flatMap_congr fun i _ => h (j + 1 + i) (by omega), onSheet_append, onSheet_append,
    onSheet_map_self]
  simp only [List.append_assoc]

/-- Moving the starting point past a point on the sheet `j` lifts the point to the next sheet. -/
theorem isRotated_sheetWord (L : List (α × Fin p)) (a : α) (j : Fin p) :
    sheetWord ((a, finRotate p j) :: L) ~r sheetWord (L ++ [(a, j)]) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := j.pos; omega⟩
  have h1 := sheetWord_insert L j [] [a]
  have h2 := sheetWord_insert [] (finRotate (q + 1) j) L [a]
  have e : ∀ i, onSheet ([] : List (α × Fin (q + 1))) i = [] := fun _ => rfl
  have hs : ∀ n, (List.range n).flatMap (onSheet L) ++ onSheet L n
      = (List.range (n + 1)).flatMap (onSheet L) := fun n => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
  simp only [List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append,
    before, behind, e, hs] at h1 h2
  rw [h1, h2]
  have ht : ∀ n m, (List.range (m + 1)).flatMap (fun r => onSheet L (n + r))
      = onSheet L n ++ (List.range m).flatMap fun r => onSheet L (n + 1 + r) := fun n m => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [add_zero, Nat.succ_eq_add_one, add_assoc, add_comm 1]
  rcases Nat.lt_or_ge j q with h | h
  · have hj : finRotate (q + 1) j = ⟨j + 1, by omega⟩ := finRotate_of_lt h
    have hr : q + 1 - j - 1 = (q + 1 - (j + 1) - 1) + 1 := by omega
    rw [hj, hr, ht]
  · obtain rfl : j = Fin.last q := Fin.ext (by have := j.2; simp; omega)
    have h0 : finRotate (q + 1) (Fin.last q) = 0 := finRotate_last
    have hq := ht 0 q
    simp only [zero_add] at hq
    rw [h0]
    simp only [Fin.val_zero, Fin.val_last, List.range_zero, List.flatMap_nil, List.nil_append,
      Nat.sub_self, zero_add, Nat.add_sub_cancel_left, Nat.sub_zero, Nat.add_sub_cancel,
      List.append_nil, ← hq]
    exact List.isRotated_append

/-- The sum over all lifts does not depend on the starting point. -/
theorem liftSum_rotate_one (F : List α → M) (hF : ∀ l l' : List α, l ~r l' → F l = F l')
    (a : α) (l : List α) :
    liftSum (l ++ [a]) (fun L => F (sheetWord (p := p) L))
      = liftSum (a :: l) fun L => F (sheetWord (p := p) L) := by
  rw [liftSum_append, liftSum_cons, liftSum_sum]
  refine liftSum_congr fun L _ => ?_
  simp only [liftSum_cons, liftSum_nil]
  exact Fintype.sum_equiv (finRotate p) _ _ fun j => (hF _ _ (isRotated_sheetWord L a j)).symm

theorem liftSum_rotate (F : List α → M) (hF : ∀ l l' : List α, l ~r l' → F l = F l')
    (l : List α) (n : ℕ) :
    liftSum (l.rotate n) (fun L => F (sheetWord (p := p) L))
      = liftSum l fun L => F (sheetWord (p := p) L) := by
  induction n generalizing l with
  | zero => rw [List.rotate_zero]
  | succ n ih =>
    cases l with
    | nil => rw [List.rotate_nil]
    | cons a l => rw [List.rotate_cons_succ, ih, liftSum_rotate_one F hF]

/-- The place, in the word read on the cover, of the `t`-th letter. -/
def place (L : List (α × Fin p)) (t : ℕ) : ℕ :=
  L[t]?.elim 0 fun x => (before (L.take t) x.2 (L.drop (t + 1))).length

theorem eq_take_cons_drop {L : List α} {t : ℕ} {x : α} (h : L[t]? = some x) :
    L = L.take t ++ x :: L.drop (t + 1) := by
  obtain ⟨ht, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.getElem_cons_drop, List.take_append_drop]

theorem getElem?_place {L : List (α × Fin p)} {t : ℕ} {x : α × Fin p} (hx : L[t]? = some x) :
    (sheetWord L)[place L t]? = some x.1 := by
  have h := sheetWord_insert (L.take t) x.2 (L.drop (t + 1)) [x.1]
  rw [List.map_singleton, List.append_assoc, List.singleton_append, Prod.mk.eta,
    ← eq_take_cons_drop hx] at h
  rw [h, place, hx, List.append_assoc, Option.elim_some, List.getElem?_append_right le_rfl,
    Nat.sub_self]
  rfl

/-- The place of a letter on the cover depends on the sheets only. -/
theorem place_map (f : α → β) (L : List (α × Fin p)) (t : ℕ) :
    place (L.map (Prod.map f id)) t = place L t := by
  have h : ∀ (N : List (α × Fin p)) (j : ℕ),
      (onSheet (N.map (Prod.map f id)) j).length = (onSheet N j).length := fun N j => by
    simp [onSheet, List.filter_map, Function.comp_def]
  unfold place before
  rw [List.getElem?_map]
  cases L[t]? with
  | none => rfl
  | some x =>
    simp [← List.map_take, ← List.map_drop, ← List.map_append, List.length_flatMap, h]

/-- Different letters are read at different places of the cover. -/
theorem place_inj (L : List (α × Fin p)) {t t' : ℕ} (ht : t < L.length) (ht' : t' < L.length)
    (h : place L t = place L t') : t = t' := by
  set T : List ((α × ℕ) × Fin p) := L.zipIdx.map fun x => ((x.1.1, x.2), x.1.2) with hT
  have h1 : L = T.map (Prod.map Prod.fst id) := by
    rw [hT, List.map_map]
    exact List.zipIdx_map_fst 0 L |>.symm
  have key : ∀ s < L.length, (sheetWord (T.map (Prod.map Prod.snd id)))[place L s]? = some s := by
    intro s hs
    have e : (T.map (Prod.map Prod.snd id))[s]? = some (s, L[s].2) := by
      simp [hT, hs]
    have := getElem?_place e
    rwa [place_map, ← place_map Prod.fst, ← h1] at this
  have := key t ht
  rw [h, key t' ht'] at this
  exact (Option.some.inj this).symm

/-- Two neighbouring letters on different sheets can be exchanged. -/
theorem sheetWord_swap (U V : List (α × Fin p)) (x y : α × Fin p) (h : x.2 ≠ y.2) :
    sheetWord (U ++ x :: y :: V) = sheetWord (U ++ y :: x :: V) := by
  refine congrArg (fun f => (List.range p).flatMap f) (funext fun j => ?_)
  have h' : (x.2 : ℕ) ≠ y.2 := fun e => h (Fin.ext e)
  by_cases hx : (x.2 : ℕ) = j
  · have hy : (y.2 : ℕ) ≠ j := fun e => h' (hx.trans e.symm)
    simp [hx, hy]
  · simp [hx, List.filter_cons]

/-- A new point next to a given one: summed over its sheets, the difference between its positions
before and behind the given point is the same difference on the cover. -/
theorem sum_insertIdx_sub {N : Type*} [AddCommGroup N] (F : List α → N) {L : List (α × Fin p)}
    {t : ℕ} {x : α × Fin p} (hx : L[t]? = some x) (b : α) :
    ∑ j, F (sheetWord (L.insertIdx t (b, j))) - ∑ j, F (sheetWord (L.insertIdx (t + 1) (b, j)))
      = F ((sheetWord L).insertIdx (place L t) b)
        - F ((sheetWord L).insertIdx (place L t + 1) b) := by
  obtain ⟨ht, -⟩ := List.getElem?_eq_some_iff.1 hx
  set U := L.take t with hU
  set V := L.drop (t + 1) with hV
  have hL : L = U ++ x :: V := eq_take_cons_drop hx
  have hUt : t = U.length := by rw [hU, List.length_take_of_le ht.le]
  have h1 : ∀ y, L.insertIdx t y = U ++ y :: x :: V := fun y => by
    have := insertIdx_append_right U (x :: V) 0 y
    rwa [← hL, add_zero, ← hUt] at this
  have h2 : ∀ y, L.insertIdx (t + 1) y = U ++ x :: y :: V := fun y => by
    have := insertIdx_append_right U (x :: V) 1 y
    rwa [← hL, ← hUt] at this
  have hp : place L t = (before U x.2 V).length := by
    unfold place
    rw [hx]
    rfl
  have hW : sheetWord L = before U x.2 V ++ x.1 :: behind U x.2 V := by
    have := sheetWord_insert U x.2 V [x.1]
    rw [List.map_singleton, List.append_assoc, List.singleton_append, Prod.mk.eta, ← hL] at this
    rw [this, List.append_assoc, List.singleton_append]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x.2]
  · have e1 := sheetWord_insert U x.2 V [b, x.1]
    have e2 := sheetWord_insert U x.2 V [x.1, b]
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, Prod.mk.eta] at e1 e2
    have e3 := insertIdx_append_right (before U x.2 V) (x.1 :: behind U x.2 V) 0 b
    have e4 := insertIdx_append_right (before U x.2 V) (x.1 :: behind U x.2 V) 1 b
    rw [h1, h2, e1, e2, hp, hW, e4, ← add_zero (before U x.2 V).length, e3]
    rfl
  · intro j _ hj
    rw [h1, h2, sheetWord_swap U V (b, j) x hj, sub_self]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The word read on the cover has the letters of the word of the circle. -/
theorem perm_sheetWord (L : List (α × Fin p)) : (sheetWord L).Perm (L.map Prod.fst) := by
  induction L with
  | nil => simp [sheetWord]
  | cons x L ih =>
    have h1 := sheetWord_insert [] x.2 L [x.1]
    have h0 := sheetWord_insert [] x.2 L []
    simp only [List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append, Prod.mk.eta] at h0 h1
    rw [h1, List.map_cons]
    exact List.perm_middle.trans ((h0 ▸ ih).cons _)

theorem perm_coverWord (l : List α) (s : Fin l.length → Fin p) : (coverWord l s).Perm l := by
  rw [coverWord_eq]
  refine (perm_sheetWord _).trans (List.Perm.of_eq ?_)
  rw [List.map_ofFn]
  exact List.ofFn_get l

/-- Sheets may be given to the points of a circle in any order. -/
theorem liftSum_of_nodup {τ : Type*} [Fintype τ] [DecidableEq τ] {T : List τ} (hT : T.Nodup)
    (h : ∀ x, x ∈ T) (G : List (τ × Fin p) → M) :
    liftSum T G = ∑ r : τ → Fin p, G (T.map fun x => (x, r x)) := by
  set e := hT.getEquivOfForallMemList T h
  have hmap : ∀ f : τ → τ × Fin p, T.map f = List.ofFn fun t => f (T.get t) := fun f => by
    conv_lhs => rw [← List.ofFn_get T, List.map_ofFn]
    rfl
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl _)) _ _ fun s => congrArg G ?_
  rw [hmap]
  refine congrArg List.ofFn (funext fun t => ?_)
  show (T.get t, s t) = (T.get t, s (e.symm (T.get t)))
  rw [show e.symm (T.get t) = t from e.symm_apply_apply t]

/-- The word read on the cover, for points with given sheets. -/
theorem sheetWord_map_mk (T : List α) (s : α → Fin p) : sheetWord (T.map fun x => (x, s x))
    = (List.range p).flatMap fun j => T.filter fun x => (s x : ℕ) = j := by
  unfold sheetWord
  refine congrArg (fun f => (List.range p).flatMap f) (funext fun j => ?_)
  rw [List.filter_map, List.map_map]
  exact List.map_id _

section Sum

variable {k : ℕ} (R : Type*) [CommRing R] (i : Fin k)

/-- The sum, over all lifts of the points of the `i`-th circle to its `p`-sheeted connected cover,
of the classes of the families of words read after the circle is replaced by the cover. -/
noncomputable def coverSum (p : ℕ) (w : Fin k → List ℕ) : Space R k :=
  ∑ s : Fin (w i).length → Fin p, Space.ofWords R (Function.update w i (coverWord (w i) s))

theorem coverSum_eq (p : ℕ) (w : Fin k → List ℕ) : coverSum R i p w
    = liftSum (w i) fun L => Space.ofWords R (Function.update w i (sheetWord (p := p) L)) :=
  sum_coverWord (fun l => Space.ofWords R (Function.update w i l)) (w i)

theorem coverSum_rotate (p : ℕ) (w : Fin k → List ℕ) (r : Fin k → ℕ) :
    coverSum R i p (fun c => (w c).rotate (r c)) = coverSum R i p w := by
  have h : ∀ l l' : List ℕ, l ~r l' → Space.ofWords R (Function.update w i l)
      = Space.ofWords R (Function.update w i l') := fun l l' hl =>
    (Space.ofWords_of_isRotated R fun c => by
      rcases eq_or_ne c i with rfl | hc
      · simpa using hl
      · simp [hc, List.IsRotated.refl]).symm
  rw [coverSum_eq, coverSum_eq, ← liftSum_rotate _ h (w i) (r i)]
  refine liftSum_congr fun L _ => Space.ofWords_of_isRotated R fun c => ?_
  rcases eq_or_ne c i with rfl | hc
  · simp [List.IsRotated.refl]
  · simpa [hc] using ⟨r c, rfl⟩

theorem coverSum_map (p : ℕ) (w : Fin k → List ℕ) (g : ℕ → ℕ)
    (hg : ∀ a ∈ flat w, ∀ b ∈ flat w, g a = g b → a = b) :
    coverSum R i p (fun c => (w c).map g) = coverSum R i p w := by
  rw [coverSum_eq, coverSum_eq, liftSum_map]
  refine liftSum_congr fun L hL => ?_
  have hmem : ∀ a ∈ flat (Function.update w i (sheetWord L)), a ∈ flat w := fun a ha => by
    obtain ⟨c, hc⟩ := mem_flat.1 ha
    rcases eq_or_ne c i with rfl | hci
    · rw [Function.update_self, (perm_sheetWord L).mem_iff, hL] at hc
      exact mem_flat.2 ⟨c, hc⟩
    · rw [Function.update_of_ne hci] at hc
      exact mem_flat.2 ⟨c, hc⟩
  rw [← Space.ofWords_map R (Function.update w i (sheetWord L)) g fun a ha b hb =>
    hg a (hmem a ha) b (hmem b hb), sheetWord_map]
  refine congrArg (Space.ofWords R) (funext fun c => ?_)
  rcases eq_or_ne c i with rfl | hc
  · simp
  · simp [hc]

/-- Every chord keeps its ends when a circle is replaced by a cover. -/
theorem count_flat_update {w : Fin k → List ℕ} {l : List ℕ} (hl : l.Perm (w i)) (a : ℕ) :
    (flat (Function.update w i l)).count a = (flat w).count a := by
  rw [count_flat, count_flat]
  refine Finset.sum_congr rfl fun c _ => ?_
  rcases eq_or_ne c i with rfl | hc
  · rw [Function.update_self, hl.count_eq]
  · rw [Function.update_of_ne hc]

/-- A Gauss code stays one when a circle is replaced by a cover. -/
theorem isCode_update {w : Fin k → List ℕ} (hw : IsCode w) {l : List ℕ} (hl : l.Perm (w i)) :
    IsCode (Function.update w i l) := by
  rw [isCode_iff_count] at hw ⊢
  simpa only [count_flat_update i hl] using hw

/-- A family of words with one foot of `b` missing stays one when a circle is replaced by a
cover. -/
theorem isCodeMissing_update {w : Fin k → List ℕ} {b : ℕ} (hw : IsCodeMissing w b) {l : List ℕ}
    (hl : l.Perm (w i)) : IsCodeMissing (Function.update w i l) b := by
  rw [isCodeMissing_iff_count] at hw ⊢
  simpa only [count_flat_update i hl] using hw

/-- A point next to a given one: the difference between its positions before and behind the given
point, summed over all lifts. -/
theorem coverSum_insertAt_sub (p : ℕ) {w : Fin k → List ℕ} {c : Fin k} {t a : ℕ}
    (ha : (w c)[t]? = some a) (b : ℕ) :
    coverSum R i p (insertAt w c t b) - coverSum R i p (insertAt w c (t + 1) b)
      = liftSum (w i) fun L =>
        Space.ofWords R (insertAt (Function.update w i (sheetWord (p := p) L)) c
            (if c = i then place L t else t) b)
          - Space.ofWords R (insertAt (Function.update w i (sheetWord L)) c
            ((if c = i then place L t else t) + 1) b) := by
  obtain ⟨ht, hta⟩ := List.getElem?_eq_some_iff.1 ha
  rw [coverSum_eq, coverSum_eq]
  rcases eq_or_ne c i with rfl | hc
  · simp only [insertAt, Function.update_self, Function.update_idem, if_true]
    rw [liftSum_insertIdx _ ht.le, liftSum_insertIdx _ (Nat.succ_le_of_lt ht)]
    unfold liftSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine sum_insertIdx_sub (fun l => Space.ofWords R (Function.update w c l)) (x := (a, s ⟨t, ht⟩))
      ?_ b
    simp [ht, hta]
  · simp only [insertAt, if_neg hc, Function.update_of_ne hc.symm, Function.update_of_ne hc]
    unfold liftSum
    rw [← Finset.sum_sub_distrib]
    simp only [Function.update_comm hc]

/-- The sum over all lifts respects the four-term relations. -/
theorem coverSum_fourTerm (p : ℕ) {w : Fin k → List ℕ} {a b : ℕ} {c₁ c₂ : Fin k} {i₁ i₂ : ℕ}
    (hw : IsCodeMissing w b) (h₁ : (w c₁)[i₁]? = some a) (h₂ : (w c₂)[i₂]? = some a)
    (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    coverSum R i p (insertAt w c₁ i₁ b) - coverSum R i p (insertAt w c₁ (i₁ + 1) b)
      + coverSum R i p (insertAt w c₂ i₂ b) - coverSum R i p (insertAt w c₂ (i₂ + 1) b) = 0 := by
  rw [add_sub_assoc, coverSum_insertAt_sub R i p h₁, coverSum_insertAt_sub R i p h₂]
  unfold liftSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ => ?_
  set L := List.ofFn fun t => ((w i).get t, s t) with hL
  have hLw : L.map Prod.fst = w i := by
    rw [hL, List.map_ofFn]
    exact List.ofFn_get _
  have hlen : L.length = (w i).length := by rw [← hLw, List.length_map]
  have hget : ∀ {c : Fin k} {t : ℕ}, (w c)[t]? = some a →
      (Function.update w i (sheetWord L) c)[if c = i then place L t else t]? = some a := by
    intro c t h
    rcases eq_or_ne c i with rfl | hc
    · rw [← hLw, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨x, hx, rfl⟩ := h
      rw [if_pos rfl, Function.update_self, getElem?_place hx]
    · rwa [if_neg hc, Function.update_of_ne hc]
  rw [← add_sub_assoc]
  refine Space.fourTerm_relation R (isCodeMissing_update i hw (hLw ▸ perm_sheetWord L))
    (hget h₁) (hget h₂) fun h => hne ?_
  obtain ⟨rfl, ht⟩ := Prod.mk.inj h
  rcases eq_or_ne c₁ i with rfl | hc
  · rw [if_pos rfl, if_pos rfl] at ht
    rw [place_inj L (hlen ▸ (List.getElem?_eq_some_iff.1 h₁).1)
      (hlen ▸ (List.getElem?_eq_some_iff.1 h₂).1) ht]
  · rw [if_neg hc, if_neg hc] at ht
    rw [ht]

/-- The sum over all lifts is a function of the chord diagram. -/
theorem lift_coverSum_mk (p : ℕ) {w : Fin k → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).lift (coverSum R i p) = coverSum R i p w :=
  OnCircles.lift_mk _ (fun w r _ => coverSum_rotate R i p w r)
    (fun w g _ hg => coverSum_map R i p w g hg) hw

/-- The sum over all lifts, extended linearly, vanishes on the four-term relations. -/
theorem fourTerm_le_ker_coverSum (p : ℕ) : fourTerm R k ≤ LinearMap.ker
    (Finsupp.linearCombination R fun D : OnCircles k => D.lift (coverSum R i p)) := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  have hw : IsCodeMissing w b :=
    IsCodeMissing.of_isCode_insertAt (List.getElem?_eq_some_iff.1 ha₁).1.le h₁
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.linearCombination_single, one_smul, lift_coverSum_mk]
  exact coverSum_fourTerm R i p hw ha₁ ha₂ hne

end Sum

end Published2.ChordCabling
