/-
State sums over labelled planar tangles are isotopy invariants.
-/
import Canon.Published.PlanarAlgebra.StateSum
import Canon.PlanarAlgebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# State sums are isotopy invariants

The state sum of a list of slices is computed by operators on the functions of a row of indices,
one for each slice. The operators of two lists that differ by an isotopy move agree on the rows of
the right length.

## Main results

* `Published.PlanarAlgebra.wordOp_apply`: the operator of a list of slices has the state sums as its
  entries.
* `Published.PlanarAlgebra.wordOp_eq_of_step`: the operators of isotopic lists agree.
-/

universe u v w

namespace Published.PlanarAlgebra

open PlanarAlgebraB

variable {L : ℕ → Type u} {I : Type v} {K : Type w} [DecidableEq I] [CommRing K] [Fintype I]
  (A : ∀ k, L k → Matrix (Fin k → I) (Fin k → I) K)

/-- The operator of a slice on the functions of a row of indices: its value at the row `r` above
the slice is the sum, over the rows below it that agree with `r` along the other strings, of the
values there weighted by the entries of the tensor of the slice. -/
def sliceOp (g : Slice L) (f : List I → K) (r : List I) : K :=
  ∑ x : Fin g.top → I, ∑ y : Fin g.bot → I,
    if (r.drop g.pos).take g.top = List.ofFn x then
      sliceTensor A g x y * f (r.take g.pos ++ List.ofFn y ++ r.drop (g.pos + g.top))
    else 0

/-- The operator of a list of slices on the functions of a row of indices. -/
def wordOp (w : List (Slice L)) (f : List I → K) : List I → K :=
  w.foldr (sliceOp A) f

@[simp]
theorem wordOp_nil (f : List I → K) : wordOp A [] f = f :=
  rfl

@[simp]
theorem wordOp_cons (g : Slice L) (w : List (Slice L)) (f : List I → K) :
    wordOp A (g :: w) f = sliceOp A g (wordOp A w f) :=
  rfl

theorem wordOp_append (w w' : List (Slice L)) (f : List I → K) :
    wordOp A (w ++ w') f = wordOp A w (wordOp A w' f) :=
  List.foldr_append

theorem stateSum_eq_wordOp (w : List (Slice L)) (r r' : List I) :
    stateSum A w r r' = wordOp A w (fun s => if s = r' then 1 else 0) r := by
  induction w generalizing r with
  | nil => rfl
  | cons g w ih =>
    rw [wordOp_cons]
    simp only [stateSum, sliceOp, ih]

/-- The operator of a slice at a row that is cut at the two ends of the slice. -/
theorem sliceOp_append (g : Slice L) (f : List I → K) {p : List I} (hp : p.length = g.pos)
    (x : Fin g.top → I) (q : List I) :
    sliceOp A g f (p ++ List.ofFn x ++ q) =
      ∑ y : Fin g.bot → I, sliceTensor A g x y * f (p ++ List.ofFn y ++ q) := by
  have h₁ : ((p ++ List.ofFn x ++ q).drop g.pos).take g.top = List.ofFn x := by
    rw [List.append_assoc, ← hp, List.drop_left, List.take_left' (List.length_ofFn)]
  have h₂ : (p ++ List.ofFn x ++ q).take g.pos = p := by
    rw [List.append_assoc, ← hp, List.take_left]
  have h₃ : (p ++ List.ofFn x ++ q).drop (g.pos + g.top) = q := by
    rw [List.drop_left' (by simp [hp])]
  unfold sliceOp
  rw [Finset.sum_eq_single x]
  · simp only [h₁, h₂, h₃, if_true]
  · intro z _ hz
    refine Finset.sum_eq_zero fun y _ => if_neg ?_
    rw [h₁, List.ofFn_inj]
    exact hz.symm
  · simp

omit [DecidableEq I] [Fintype I] in
/-- A row of indices that is long enough is cut at the two ends of a slice. -/
theorem exists_eq_append {r : List I} {i n : ℕ} (h : i + n ≤ r.length) :
    ∃ (p : List I) (x : Fin n → I) (q : List I), p.length = i ∧ r = p ++ List.ofFn x ++ q := by
  refine ⟨r.take i, fun j => r[i + j]'(by omega), r.drop (i + n), by simp; omega, ?_⟩
  apply List.ext_getElem
  · simp
    omega
  · intro j h₁ h₂
    simp only [List.getElem_append, List.length_append, List.length_take, List.length_ofFn,
      List.getElem_take, List.getElem_ofFn, List.getElem_drop]
    split_ifs <;> congr 1 <;> omega

omit [DecidableEq I] [Fintype I] in
/-- The length of the row below a slice. -/
theorem length_of_fits {g : Slice L} {p q : List I} {x : Fin g.top → I} (y : Fin g.bot → I)
    {a : ℕ} (h : (p ++ List.ofFn x ++ q).length = a) :
    (p ++ List.ofFn y ++ q).length = a - g.top + g.bot := by
  simp only [List.length_append, List.length_ofFn] at h ⊢
  omega

/-- On the rows of the right length the operator of a list of slices depends only on the values
of the function at the rows of the right length. -/
theorem wordOp_congr {s : Bool} {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b)
    {f f' : List I → K} (h : ∀ r : List I, r.length = b → f r = f' r) {r : List I}
    (hr : r.length = a) : wordOp A w f r = wordOp A w f' r := by
  induction w generalizing a r with
  | nil => exact h r (hr.trans hw)
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    obtain ⟨p, x, q, hp, rfl⟩ := exists_eq_append (hr ▸ hg.pos_add_top_le)
    rw [wordOp_cons, wordOp_cons, sliceOp_append A g _ hp, sliceOp_append A g _ hp]
    exact Finset.sum_congr rfl fun y _ => by rw [ih hw (length_of_fits y hr)]

/-- The operator of a slice that is moved to the right. -/
theorem sliceOp_shift (g : Slice L) (f : List I → K) {p p' : List I} (hp : p'.length = g.pos)
    (x : Fin g.top → I) (q : List I) :
    sliceOp A (g.shift p.length) f (p ++ (p' ++ List.ofFn x ++ q)) =
      ∑ y : Fin g.bot → I, sliceTensor A g x y * f (p ++ (p' ++ List.ofFn y ++ q)) := by
  have hp' : (p ++ p').length = (g.shift p.length).pos := by simp [Slice.pos_shift, hp]
  simp only [List.append_assoc]
  rcases g with ⟨i, (_ | _) | ⟨k, l⟩⟩ <;>
    · have h := sliceOp_append A (Slice.shift p.length _) f hp' x q
      simp only [List.append_assoc] at h
      exact h

/-- The operator of a list of slices that is moved to the right acts on the middle of a row. -/
theorem wordOp_shift {s : Bool} {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b)
    (f : List I → K) (p q : List I) {r : List I} (hr : r.length = a) :
    wordOp A (w.map (Slice.shift p.length)) f (p ++ (r ++ q)) =
      wordOp A w (fun t => f (p ++ (t ++ q))) r := by
  induction w generalizing a r with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    obtain ⟨p', x, q', hp, rfl⟩ := exists_eq_append (hr ▸ hg.pos_add_top_le)
    rw [wordOp_cons, sliceOp_append A _ _ hp, List.map_cons, wordOp_cons, List.append_assoc _ q' q,
      sliceOp_shift A g _ hp]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← List.append_assoc _ q' q, ih hw (length_of_fits y hr)]

/-- A cap gives its two end points a common index. -/
theorem sliceOp_cap (f : List I → K) (p q : List I) :
    sliceOp A (Slice.cap p.length) f (p ++ q) = ∑ c : I, f (p ++ c :: c :: q) := by
  have h : sliceOp A (Slice.cap p.length) f (p ++ List.ofFn (Fin.elim0 : Fin 0 → I) ++ q) =
      ∑ y : Fin 2 → I, (if y 0 = y 1 then 1 else 0) * f (p ++ List.ofFn y ++ q) :=
    sliceOp_append A (Slice.cap p.length) f rfl _ q
  rw [List.ofFn_zero, List.append_nil] at h
  rw [h]
  rw [← (finTwoArrowEquiv I).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    simp [hd.symm]
  · simp

/-- A cup joins two end points with the same index. -/
theorem sliceOp_cup (f : List I → K) (p q : List I) (c d : I) :
    sliceOp A (Slice.cup p.length) f (p ++ c :: d :: q) = if c = d then f (p ++ q) else 0 := by
  have h : sliceOp A (Slice.cup p.length) f (p ++ List.ofFn ![c, d] ++ q) =
      ∑ y : Fin 0 → I, (if c = d then 1 else 0) * f (p ++ List.ofFn y ++ q) :=
    sliceOp_append A (Slice.cup p.length) f rfl _ q
  simpa using h

/-- A box replaces the indices at its upper end points by those at its lower ones. -/
theorem sliceOp_box (f : List I → K) (p q : List I) {k : ℕ} (l : L k) (x : Fin k → I) :
    sliceOp A (Slice.box p.length l) f (p ++ List.ofFn x ++ q) =
      ∑ y : Fin k → I, A k l x y * f (p ++ List.ofFn y ++ q) :=
  sliceOp_append A (Slice.box p.length l) f rfl x q

omit [DecidableEq I] [Fintype I] in
/-- The row of indices with one more index on the right. -/
theorem ofFn_snoc {n : ℕ} (z : Fin n → I) (c : I) :
    List.ofFn (Fin.snoc z c : Fin (n + 1) → I) = List.ofFn z ++ [c] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

/-- Nested caps give their end points indices that read the same from both sides. -/
theorem wordOp_caps (f : List I → K) (p q : List I) (n : ℕ) :
    wordOp A ((List.range n).map fun t => Slice.cap (p.length + t)) f (p ++ q) =
      ∑ z : Fin n → I, f (p ++ (List.ofFn z ++ ((List.ofFn z).reverse ++ q))) := by
  induction n generalizing f with
  | zero => simp [wordOp]
  | succ n ih =>
    rw [List.range_succ, List.map_append, wordOp_append, ih,
      ← (Fin.snocEquiv fun _ => I).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h := sliceOp_cap A f (p ++ List.ofFn z) ((List.ofFn z).reverse ++ q)
    rw [List.length_append, List.length_ofFn, List.append_assoc] at h
    refine h.trans (Finset.sum_congr rfl fun c _ => ?_)
    have e : List.ofFn (Fin.snocEquiv (fun _ => I) (c, z)) = List.ofFn z ++ [c] := ofFn_snoc z c
    rw [e]
    simp

/-- Nested cups join end points whose indices read the same from both sides. -/
theorem wordOp_cups (f : List I → K) (p q : List I) {n : ℕ} {z z' : List I} (hz : z.length = n)
    (hz' : z'.length = n) :
    wordOp A ((List.range n).reverse.map fun t => Slice.cup (p.length + t)) f
        (p ++ (z ++ (z' ++ q))) = if z' = z.reverse then f (p ++ q) else 0 := by
  induction n generalizing z z' with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hz
    obtain rfl := List.eq_nil_of_length_eq_zero hz'
    simp [wordOp]
  | succ n ih =>
    obtain ⟨z, c, rfl⟩ : ∃ y c, z = y ++ [c] := by
      rcases List.eq_nil_or_concat z with h | ⟨y, c, h⟩
      · simp [h] at hz
      · exact ⟨y, c, by simpa using h⟩
    obtain ⟨d, z', rfl⟩ := List.exists_cons_of_length_eq_add_one hz'
    have hz : z.length = n := by simpa using hz
    have hz' : z'.length = n := by simpa using hz'
    rw [List.range_succ, List.reverse_append, List.map_append, wordOp_append]
    have h := sliceOp_cup A
      (wordOp A ((List.range n).reverse.map fun t => Slice.cup (p.length + t)) f)
      (p ++ z) (z' ++ q) c d
    rw [List.length_append, hz, List.append_assoc p z (z' ++ q), ih hz hz'] at h
    have e : p ++ (z ++ [c] ++ (d :: z' ++ q)) = p ++ z ++ c :: d :: (z' ++ q) := by simp
    rw [e]
    refine h.trans ?_
    by_cases hcd : c = d
    · simp [hcd]
    · simp [hcd, Ne.symm hcd]

/-- A zigzag does not change the operator on the rows that are long enough. -/
theorem wordOp_snake {l : List (Slice L)} (h : Snake l) {s : Bool} {a b : ℕ} (hl : Valid s a l b)
    (f : List I → K) {r : List I} (hr : r.length = a) : wordOp A l f r = f r := by
  obtain ⟨i, rfl | rfl⟩ := h
  · have hi : i + 1 ≤ r.length := by
      have h₁ : i + 1 + 2 ≤ a - 0 + 2 := hl.2.1
      omega
    obtain ⟨p, x, q, hp, rfl⟩ := exists_eq_append hi
    obtain ⟨c, hc⟩ : ∃ c, List.ofFn x = [c] := ⟨x 0, by simp⟩
    rw [hc, List.append_assoc, List.singleton_append, wordOp_cons, wordOp_cons, ← hp, sliceOp_cap,
      Finset.sum_eq_single c]
    · have h := sliceOp_cup A (wordOp A [] f) (p ++ [c]) q c c
      simpa using h
    · intro d _ hd
      have h := sliceOp_cup A (wordOp A [] f) (p ++ [d]) q d c
      simpa [hd] using h
    · simp
  · have hi : i + 1 ≤ r.length := by
      have h₁ : i + 1 ≤ a := hl.1
      omega
    obtain ⟨p, x, q, hp, rfl⟩ := exists_eq_append hi
    obtain ⟨c, hc⟩ : ∃ c, List.ofFn x = [c] := ⟨x 0, by simp⟩
    have h := sliceOp_cap A (wordOp A [Slice.cup i] f) (p ++ [c]) q
    rw [List.length_append, List.length_singleton, hp] at h
    rw [hc, wordOp_cons, h, Finset.sum_eq_single c]
    · have h := sliceOp_cup A (wordOp A [] f) p (c :: q) c c
      rw [hp] at h
      simpa using h
    · intro d _ hd
      have h := sliceOp_cup A (wordOp A [] f) p (d :: q) c d
      rw [hp] at h
      simpa [hd.symm] using h
    · simp

/-- Two distant slices may exchange heights. -/
theorem wordOp_exchange {l l' : List (Slice L)} (h : Exchange l l') {s : Bool} {a b : ℕ}
    (hl : Valid s a l b) (f : List I → K) {r : List I} (hr : r.length = a) :
    wordOp A l f r = wordOp A l' f r := by
  obtain ⟨g, t, d, rfl, rfl⟩ := h
  have h₁ := hl.1.pos_add_top_le
  have h₂ := hl.2.1.pos_add_top_le
  have e (n : ℕ) : ((n, t) : Slice L) = Slice.shift n (0, t) := rfl
  rw [e, Slice.pos_shift, Slice.top_shift] at h₂
  have h₃ : Slice.pos ((0, t) : Slice L) = 0 := rfl
  obtain ⟨p, x, q, hp, rfl⟩ := exists_eq_append (hr ▸ h₁)
  have hq : d + (Slice.top ((0, t) : Slice L)) ≤ q.length := by
    simp only [List.length_append, List.length_ofFn] at hr
    omega
  obtain ⟨m, z, q, hm, rfl⟩ := exists_eq_append hq
  have key₁ (y : Fin g.bot → I) : sliceOp A (g.pos + g.bot + d, t) f
      (p ++ List.ofFn y ++ (m ++ List.ofFn z ++ q)) =
      ∑ v, sliceTensor A (0, t) z v * f (p ++ List.ofFn y ++ (m ++ List.ofFn v ++ q)) := by
    have h := sliceOp_shift A (0, t) f (p := p ++ List.ofFn y ++ m) (p' := []) rfl z q
    have h' : (p ++ List.ofFn y ++ m).length = g.pos + g.bot + d := by simp [hp, hm, Nat.add_assoc]
    rw [h'] at h
    simpa [Slice.shift] using h
  have key₂ : sliceOp A (g.pos + g.top + d, t) (sliceOp A g f)
      (p ++ List.ofFn x ++ (m ++ List.ofFn z ++ q)) =
      ∑ v, sliceTensor A (0, t) z v *
        sliceOp A g f (p ++ List.ofFn x ++ (m ++ List.ofFn v ++ q)) := by
    have h := sliceOp_shift A (0, t) (sliceOp A g f) (p := p ++ List.ofFn x ++ m) (p' := []) rfl z q
    have h' : (p ++ List.ofFn x ++ m).length = g.pos + g.top + d := by simp [hp, hm, Nat.add_assoc]
    rw [h'] at h
    simpa [Slice.shift] using h
  simp only [wordOp_cons, wordOp_nil]
  rw [sliceOp_append A g _ hp, key₂]
  simp only [key₁, sliceOp_append A g _ hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => by ring

omit [DecidableEq I] [Fintype I] in
/-- A row of indices read from the right. -/
theorem reverse_ofFn {n : ℕ} (x : Fin n → I) :
    (List.ofFn x).reverse = List.ofFn (x ∘ Fin.rev) := by
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.getElem_reverse, List.getElem_ofFn, Function.comp_apply, List.length_ofFn]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

/-- A box may make a full turn. -/
theorem wordOp_rotation {P : Sigma L → Prop} {l l' : List (Slice L)} (h : Rotation P l l')
    {s : Bool} {a b : ℕ} (hl : Valid s a l b) (f : List I → K) {r : List I} (hr : r.length = a) :
    wordOp A l f r = wordOp A l' f r := by
  obtain ⟨i, k, l, -, rfl, h⟩ := h
  obtain ⟨p, x, q, rfl, rfl⟩ := exists_eq_append (hr ▸ hl.1.1)
  have key : wordOp A [Slice.box p.length l] f (p ++ List.ofFn x ++ q) =
    ∑ y : Fin k → I, A k l x y * f (p ++ List.ofFn y ++ q) := sliceOp_box A f p q l x
  have happ {s t s' t' : List I} (h : s.length = s'.length) :
      s ++ t = s' ++ t' ↔ s = s' ∧ t = t' :=
    ⟨fun e => List.append_inj e h, fun e => by rw [e.1, e.2]⟩
  have hinj {n : ℕ} {z z' : Fin n → I} :
      List.ofFn z = (List.ofFn z').reverse ↔ z' = z ∘ Fin.rev := by
    rw [reverse_ofFn, List.ofFn_inj]
    exact ⟨fun h => by rw [h]; ext; simp, fun h => by rw [h]; ext; simp⟩
  rw [key]
  rcases h with rfl | rfl
  · rw [wordOp_append, List.append_assoc, wordOp_caps, ← (Fin.appendEquiv k k).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h (z : Fin k → I) : wordOp A (Slice.box (p.length + (k + k)) l ::
          (List.range (k + k)).reverse.map (fun t => Slice.cup (p.length + k + t))) f
        (p ++ (List.ofFn (Fin.append y z) ++ ((List.ofFn (Fin.append y z)).reverse ++
          (List.ofFn x ++ q)))) =
        ∑ v : Fin k → I, A k l (z ∘ Fin.rev) v *
          if (List.ofFn y).reverse ++ List.ofFn x = (List.ofFn z ++ List.ofFn v).reverse then
            f (p ++ List.ofFn y ++ q) else 0 := by
      have h₁ := sliceOp_box A
        (wordOp A ((List.range (k + k)).reverse.map (fun t => Slice.cup (p.length + k + t))) f)
        (p ++ List.ofFn y ++ List.ofFn z) ((List.ofFn y).reverse ++ (List.ofFn x ++ q)) l
        (z ∘ Fin.rev)
      have e : (p ++ List.ofFn y ++ List.ofFn z).length = p.length + (k + k) := by simp
      rw [e, ← reverse_ofFn] at h₁
      rw [List.ofFn_fin_append, List.reverse_append, wordOp_cons]
      simp only [List.append_assoc] at h₁ ⊢
      refine h₁.trans (Finset.sum_congr rfl fun v _ => congrArg _ ?_)
      have h₂ := wordOp_cups A f (p ++ List.ofFn y) q (n := k + k) (z := List.ofFn z ++ List.ofFn v)
        (z' := (List.ofFn y).reverse ++ List.ofFn x) (by simp) (by simp)
      simp only [List.append_assoc, List.length_append, List.length_ofFn] at h₂
      exact h₂
    have hrev : x ∘ Fin.rev ∘ Fin.rev = x := by ext; simp
    have hcond (z v : Fin k → I) : (List.ofFn y).reverse ++ List.ofFn x =
        (List.ofFn z ++ List.ofFn v).reverse ↔ v = y ∧ z = x ∘ Fin.rev := by
      rw [List.reverse_append, happ (by simp), List.reverse_inj, List.ofFn_inj, hinj, eq_comm]
    refine Eq.symm ((Finset.sum_congr rfl fun z _ => h z).trans ?_)
    rw [Finset.sum_eq_single (x ∘ Fin.rev), Finset.sum_eq_single y]
    · rw [if_pos ((hcond _ _).2 ⟨rfl, rfl⟩), Function.comp_assoc, hrev]
    · intro v _ hv
      rw [if_neg fun h => hv ((hcond _ _).1 h).1, mul_zero]
    · simp
    · intro z _ hz
      exact Finset.sum_eq_zero fun v _ => by rw [if_neg fun h => hz ((hcond _ _).1 h).2, mul_zero]
    · simp
  · have hc := wordOp_caps A (wordOp A (Slice.box (p.length + (k + k)) l ::
      (List.range (k + k)).reverse.map (fun t => Slice.cup (p.length + t))) f)
      (p ++ List.ofFn x) q (k + k)
    rw [List.length_append, List.length_ofFn] at hc
    rw [wordOp_append, hc, ← (Fin.appendEquiv k k).sum_comp, Fintype.sum_prod_type]
    have h (y z : Fin k → I) : wordOp A (Slice.box (p.length + (k + k)) l ::
          (List.range (k + k)).reverse.map (fun t => Slice.cup (p.length + t))) f
        (p ++ List.ofFn x ++ (List.ofFn (Fin.append y z) ++
          ((List.ofFn (Fin.append y z)).reverse ++ q))) =
        ∑ v : Fin k → I, A k l z v *
          if List.ofFn v ++ (List.ofFn z).reverse = (List.ofFn x ++ List.ofFn y).reverse then
            f (p ++ ((List.ofFn y).reverse ++ q)) else 0 := by
      have h₁ := sliceOp_box A
        (wordOp A ((List.range (k + k)).reverse.map (fun t => Slice.cup (p.length + t))) f)
        (p ++ List.ofFn x ++ List.ofFn y)
        ((List.ofFn z).reverse ++ ((List.ofFn y).reverse ++ q)) l z
      have e : (p ++ List.ofFn x ++ List.ofFn y).length = p.length + (k + k) := by simp
      rw [e] at h₁
      rw [List.ofFn_fin_append, List.reverse_append, wordOp_cons]
      simp only [List.append_assoc] at h₁ ⊢
      refine h₁.trans (Finset.sum_congr rfl fun v _ => congrArg _ ?_)
      have h₂ := wordOp_cups A f p ((List.ofFn y).reverse ++ q) (n := k + k)
        (z := List.ofFn x ++ List.ofFn y) (z' := List.ofFn v ++ (List.ofFn z).reverse)
        (by simp) (by simp)
      simp only [List.append_assoc] at h₂
      exact h₂
    have hcond (y z v : Fin k → I) : List.ofFn v ++ (List.ofFn z).reverse =
        (List.ofFn x ++ List.ofFn y).reverse ↔ y = v ∘ Fin.rev ∧ z = x := by
      rw [List.reverse_append, happ (by simp), List.reverse_inj, List.ofFn_inj, hinj]
    refine Eq.symm
      ((Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => h y z).trans ?_)
    rw [Finset.sum_comm, Finset.sum_eq_single x, Finset.sum_comm]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single (v ∘ Fin.rev), if_pos ((hcond _ _ _).2 ⟨rfl, rfl⟩), ← reverse_ofFn,
        List.reverse_reverse, List.append_assoc]
      · intro y _ hy
        rw [if_neg fun h => hy ((hcond _ _ _).1 h).1, mul_zero]
      · simp
    · intro z _ hz
      exact Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun v _ => by
        rw [if_neg fun h => hz ((hcond _ _ _).1 h).2, mul_zero]
    · simp

/-- The operators of two lists of slices that differ by an isotopy move agree on the rows of the
right length. -/
theorem wordOp_eq_of_step {P : Sigma L → Prop} {w w' : List (Slice L)} (h : Step P w w')
    {s : Bool} {a b : ℕ} (hw : Valid s a w b) (f : List I → K) {r : List I} (hr : r.length = a) :
    wordOp A w f r = wordOp A w' f r := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  obtain ⟨c', huv, hv⟩ := hw.of_append
  obtain ⟨c, hu, hl⟩ := huv.of_append
  simp only [wordOp_append]
  refine wordOp_congr A hu (fun t ht => ?_) hr
  rcases h with ⟨h, rfl⟩ | h | h
  · exact wordOp_snake A h hl _ ht
  · exact wordOp_exchange A h hl _ ht
  · exact wordOp_rotation A h hl _ ht

/-- The state sum does not change under isotopy moves. -/
theorem stateSum_eq_of_step {P : Sigma L → Prop} {w w' : List (Slice L)} (h : Step P w w')
    {s : Bool} {a b : ℕ} (hw : Valid s a w b) {r : List I} (hr : r.length = a) (r' : List I) :
    stateSum A w r r' = stateSum A w' r r' := by
  rw [stateSum_eq_wordOp, stateSum_eq_wordOp, wordOp_eq_of_step A h hw _ hr]

/-- The operator of a slice is linear. -/
theorem sliceOp_sum {ι : Type*} [Fintype ι] (g : Slice L) (f : ι → List I → K) (c : ι → K)
    (r : List I) : sliceOp A g (fun t => ∑ i, f i t * c i) r = ∑ i, sliceOp A g (f i) r * c i := by
  simp only [sliceOp, Finset.sum_mul]
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) Finset.sum_comm
  refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) Finset.sum_comm
  split_ifs
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  · simp

/-- The operator of a list of slices is linear. -/
theorem wordOp_sum {ι : Type*} [Fintype ι] (w : List (Slice L)) (f : ι → List I → K) (c : ι → K)
    (r : List I) : wordOp A w (fun t => ∑ i, f i t * c i) r = ∑ i, wordOp A w (f i) r * c i := by
  induction w generalizing r with
  | nil => rfl
  | cons g w ih => rw [wordOp_cons, funext ih, sliceOp_sum]; rfl

/-- The entries of the operator of a list of slices are its state sums. -/
theorem wordOp_apply {s : Bool} {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b)
    (f : List I → K) {r : List I} (hr : r.length = a) :
    wordOp A w f r = ∑ y : Fin b → I, stateSum A w r (List.ofFn y) * f (List.ofFn y) := by
  have h (t : List I) (ht : t.length = b) :
      f t = ∑ y : Fin b → I, (if t = List.ofFn y then 1 else 0) * f (List.ofFn y) := by
    obtain ⟨y, rfl⟩ : ∃ y : Fin b → I, t = List.ofFn y := by
      subst ht
      exact ⟨t.get, (List.ofFn_get t).symm⟩
    simp [List.ofFn_inj]
  rw [wordOp_congr A hw h hr, wordOp_sum]
  simp only [stateSum_eq_wordOp]

/-- The state sum of a box is the tensor of its label. -/
theorem stateSum_box {k : ℕ} (l : L k) (x y : Fin k → I) :
    stateSum A [Slice.box 0 l] (List.ofFn x) (List.ofFn y) = A k l x y := by
  have h := sliceOp_box A (fun t => if t = List.ofFn y then 1 else 0) [] [] l x
  simp only [List.nil_append, List.append_nil, List.ofFn_inj] at h
  refine (stateSum_eq_wordOp A [Slice.box 0 l] (List.ofFn x) (List.ofFn y)).trans (h.trans ?_)
  simp

/-- The state sum of two lists of slices one below the other is a matrix product. -/
theorem stateSum_append {s : Bool} {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b)
    (w' : List (Slice L)) {r : List I} (hr : r.length = a) (r' : List I) :
    stateSum A (w ++ w') r r' =
      ∑ y : Fin b → I, stateSum A w r (List.ofFn y) * stateSum A w' (List.ofFn y) r' := by
  rw [stateSum_eq_wordOp, wordOp_append, wordOp_apply A hw _ hr]
  simp only [stateSum_eq_wordOp]

/-- The operator of a list of slices does not change an index on the right of all slices. -/
theorem wordOp_append_singleton {s : Bool} {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b)
    {r : List I} (hr : r.length = a) (f : List I → K) (c : I) :
    wordOp A w f (r ++ [c]) = wordOp A w (fun t => f (t ++ [c])) r := by
  have h := wordOp_shift A hw f [] [c] hr
  have e : w.map (Slice.shift ([] : List I).length) = w :=
    (List.map_congr_left fun g _ => by
      rcases g with ⟨i, t⟩
      exact congrArg (·, t) (Nat.zero_add i)).trans (List.map_id w)
  rwa [e] at h

/-- A string on the right of all slices keeps its index. -/
theorem stateSum_append_singleton {s : Bool} {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b)
    {r : List I} (hr : r.length = a) (r' : List I) (c d : I) :
    stateSum A w (r ++ [c]) (r' ++ [d]) = if c = d then stateSum A w r r' else 0 := by
  rw [stateSum_eq_wordOp, wordOp_append_singleton A hw hr]
  split_ifs with hcd
  · simp [stateSum_eq_wordOp, hcd]
  · refine (wordOp_apply A hw _ hr).trans (Finset.sum_eq_zero fun y _ => ?_)
    rw [if_neg (by simp [hcd]), mul_zero]

/-- A string on the left of all slices keeps its index. -/
theorem stateSum_cons {s : Bool} {a b : ℕ} {w : List (Slice L)} (hw : Valid s a w b)
    {r : List I} (hr : r.length = a) (r' : List I) (c d : I) :
    stateSum A (w.map (Slice.shift 1)) (c :: r) (d :: r') =
      if c = d then stateSum A w r r' else 0 := by
  have h := wordOp_shift A hw (fun t => if t = d :: r' then 1 else 0) [c] [] hr
  simp only [List.length_singleton, List.append_nil, List.singleton_append] at h
  rw [stateSum_eq_wordOp, h]
  split_ifs with hcd
  · simp [stateSum_eq_wordOp, hcd]
  · refine (wordOp_apply A hw _ hr).trans (Finset.sum_eq_zero fun y _ => ?_)
    rw [if_neg (by simp [hcd]), mul_zero]

/-- Closing the last string around the right sums over a common last index. -/
theorem stateSum_closeRight {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (hw : Valid s (a + 1) w (b + 1)) {r : List I} (hr : r.length = a) (r' : List I) :
    stateSum A (Slice.cap a :: (w ++ [Slice.cup b])) r r' =
      ∑ i : I, stateSum A w (r ++ [i]) (r' ++ [i]) := by
  have h₁ := sliceOp_cap A
    (wordOp A (w ++ [Slice.cup b]) fun t => if t = r' then 1 else 0) r []
  rw [hr, List.append_nil] at h₁
  rw [stateSum_eq_wordOp, wordOp_cons, h₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : r ++ [i, i] = r ++ [i] ++ [i] := by simp
  rw [e, wordOp_append, wordOp_append_singleton A hw (by simp [hr]), stateSum_eq_wordOp]
  refine wordOp_congr A hw (fun t ht => ?_) (by simp [hr])
  obtain ⟨t, c, rfl⟩ : ∃ y c, t = y ++ [c] := by
    rcases List.eq_nil_or_concat t with h | ⟨y, c, h⟩
    · simp [h] at ht
    · exact ⟨y, c, by simpa using h⟩
  have ht' : t.length = b := by simpa using ht
  have h₂ := sliceOp_cup A (fun t => if t = r' then 1 else 0) t [] c i
  rw [ht', List.append_nil] at h₂
  have e' : t ++ [c] ++ [i] = t ++ [c, i] := by simp
  rw [e', wordOp_cons, wordOp_nil, h₂]
  by_cases hc : c = i
  · simp [hc]
  · simp [hc]

/-- Closing the first string around the left sums over a common first index. -/
theorem stateSum_closeLeft {s : Bool} {a b : ℕ} {w : List (Slice L)}
    (hw : Valid s (a + 1) w (b + 1)) {r : List I} (hr : r.length = a) (r' : List I) :
    stateSum A (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])) r r' =
      ∑ i : I, stateSum A w (i :: r) (i :: r') := by
  have h₁ := sliceOp_cap A
    (wordOp A (w.map (Slice.shift 1) ++ [Slice.cup 0]) fun t => if t = r' then 1 else 0) [] r
  rw [List.length_nil, List.nil_append] at h₁
  rw [stateSum_eq_wordOp, wordOp_cons, h₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₂ := wordOp_shift A hw (wordOp A [Slice.cup 0] fun t => if t = r' then 1 else 0) [i] []
    (r := i :: r) (by simp [hr])
  simp only [List.length_singleton, List.append_nil, List.singleton_append] at h₂
  rw [List.nil_append, wordOp_append, h₂, stateSum_eq_wordOp]
  refine wordOp_congr A hw (fun t ht => ?_) (by simp [hr])
  obtain ⟨c, t, rfl⟩ := List.exists_cons_of_length_eq_add_one ht
  have h₃ := sliceOp_cup A (fun t => if t = r' then 1 else 0) [] t i c
  rw [List.length_nil, List.nil_append, List.nil_append] at h₃
  rw [wordOp_cons, wordOp_nil, h₃]
  by_cases hc : i = c
  · simp [hc]
  · simp [hc, Ne.symm hc]

end Published.PlanarAlgebra
