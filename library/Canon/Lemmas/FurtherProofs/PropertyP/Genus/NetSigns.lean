/-
Signs of solutions on spaces which are closed up in two ways.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.EigenFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.LoopSigns

/-!
# Spaces with a common part

Two spaces have a common part which is bounded by necks of genus two.  In the second space the ends
of this part are joined by cylinders.  If the largest eigenvalue contributes to all necks of the
first space, then it contributes to those of the second one.

## Main definitions

* `FurtherProofs.PropertyP.NetSigns`: the signs of solutions on both spaces.

## Main results

* `FurtherProofs.PropertyP.NetSigns.sum_loopNumber_ne_zero`
-/

open Finset Function

noncomputable section

namespace FurtherProofs.PropertyP

section Families

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C]

/-- The families of words of given lengths. -/
def wordsAt (C : Type*) [Fintype C] (m : J → ℕ) : Finset (J → List C) :=
  Fintype.piFinset fun j => wordsOf C (m j)

@[simp] theorem mem_wordsAt {m : J → ℕ} {w : J → List C} :
    w ∈ wordsAt C m ↔ ∀ j, (w j).length = m j := by
  simp [wordsAt]

/-- Two families of words, one after the other. -/
def joinWords {J C : Type*} (x y : J → List C) (j : J) : List C := x j ++ y j

omit [Fintype J] [DecidableEq J] [Fintype C] in
theorem joinWords_assoc (x y z : J → List C) :
    joinWords (joinWords x y) z = joinWords x (joinWords y z) :=
  funext fun _ => List.append_assoc _ _ _

omit [Fintype J] [DecidableEq J] [Fintype C] in
@[simp] theorem joinWords_nil (x : J → List C) : joinWords x (fun _ => []) = x :=
  funext fun _ => List.append_nil _

theorem sum_wordsAt_add {M : Type*} [AddCommMonoid M] (m n : J → ℕ) (f : (J → List C) → M) :
    ∑ w ∈ wordsAt C (m + n), f w = ∑ x ∈ wordsAt C m, ∑ y ∈ wordsAt C n, f (joinWords x y) := by
  rw [← sum_product']
  refine (sum_bij' (fun p _ => joinWords p.1 p.2)
    (fun w _ => (fun j => (w j).take (m j), fun j => (w j).drop (m j))) ?_ ?_ ?_ ?_ ?_).symm
  · rintro ⟨x, y⟩ h
    simp only [mem_product, mem_wordsAt] at h
    simp [joinWords, h.1, h.2]
  · intro w h
    simp only [mem_wordsAt, Pi.add_apply] at h
    simp [h]
  · rintro ⟨x, y⟩ h
    simp only [mem_product, mem_wordsAt] at h
    simp [joinWords, ← h.1]
  · intro w h
    ext1 j
    simp [joinWords]
  · rintro ⟨x, y⟩ h
    rfl

end Families

/-- The direction of the ends: at the ends `(i, false)` every insertion leads to the next critical
point, and at the ends `(i, true)` to the one before. -/
def endStep {I : Type*} (j : I × Bool) : ZMod 4 := bif j.2 then -1 else 1

/-- The critical points after some insertions at the ends. -/
def endStop {I C : Type*} (s : I × Bool → ZMod 4) (x : I × Bool → List C) (j : I × Bool) : ZMod 4 :=
  s j + (x j).length * endStep j

/-- Solutions on a space with ends `(i, false)` and `(i, true)`, which is closed up either by a
solution `b` on another space or by cylinders.  There are chains of solutions with one insertion
each at all ends. -/
structure NetSigns (I A B C : Type*) where
  /-- The critical points at the ends. -/
  start : A → I × Bool → ZMod 4
  /-- The sign, or zero if the solutions do not fit together. -/
  sign : A → (I × Bool → List C) → Option B → ℤ
  /-- The sign, if the ends are joined by cylinders with chains of solutions. -/
  loop : A → (I → List C) → ℤ
  sign_none (a : A) (x : I × Bool → List C) :
    sign a x none = loop a fun i => x (i, false) ++ (x (i, true)).reverse
  stop_eq {a : A} {x : I × Bool → List C} : sign a x none ≠ 0 → ∀ i,
    endStop (start a) x (i, false) = endStop (start a) x (i, true)
  ne_zero {a : A} {x y : I × Bool → List C} {b : Option B} : sign a (joinWords x y) b ≠ 0 →
    (∀ i, endStop (start a) x (i, false) = endStop (start a) x (i, true)) → sign a x none ≠ 0
  /-- Two solutions may exchange their outer parts. -/
  sign_mul_sign {a a' : A} {x x' y y' : I × Bool → List C} {b b' : Option B} :
    endStop (start a) x = endStop (start a') x' →
      sign a (joinWords x y) b * sign a' (joinWords x' y') b' =
        sign a (joinWords x y') b' * sign a' (joinWords x' y) b

namespace NetSigns

variable {I A B C : Type*} (S : NetSigns I A B C)

/-- The functions of further insertions and of the way to close up. -/
abbrev Space (I B C : Type*) : Type _ := (I × Bool → List C) × Option B → ℂ

/-- A solution with insertions as a function of further ones. -/
def vector (a : A) (x : I × Bool → List C) : Space I B C := fun p => S.sign a (joinWords x p.1) p.2

/-- The functions which belong to given critical points. -/
def vectors (q : I × Bool → ZMod 4) : Submodule ℂ (Space I B C) :=
  Submodule.span ℂ {F | ∃ a x, endStop (S.start a) x = q ∧ F = S.vector a x}

variable {S} {q : I × Bool → ZMod 4} {F G : Space I B C}

theorem mul_eq_mul (hF : F ∈ S.vectors q) (hG : G ∈ S.vectors q)
    (p p' : (I × Bool → List C) × Option B) : F p * G p' = F p' * G p := by
  induction hF using Submodule.span_induction with
  | zero => simp
  | add F F' _ _ h h' => simp only [Pi.add_apply, add_mul, h, h']
  | smul c F _ h => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, h]
  | mem F hF =>
    obtain ⟨a, x, hx, rfl⟩ := hF
    induction hG using Submodule.span_induction with
    | zero => simp
    | add F F' _ _ h h' => simp only [Pi.add_apply, mul_add, h, h']
    | smul c F _ h => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, h]
    | mem G hG =>
      obtain ⟨a', x', hx', rfl⟩ := hG
      have h1 := S.sign_mul_sign (y := p.1) (y' := p'.1) (b := p.2) (b' := p'.2) (hx.trans hx'.symm)
      simp only [vector]
      exact_mod_cast h1

/-- The value of a function without further insertions, closed up by cylinders. -/
def close (F : Space I B C) : ℂ := F (fun _ => [], none)

theorem close_eq_zero (hF : F ∈ S.vectors q) {i : I} (hq : q (i, false) ≠ q (i, true)) :
    close F = 0 := by
  induction hF using Submodule.span_induction with
  | zero => rfl
  | add F F' _ _ h h' => exact (congrArg₂ (· + ·) h h').trans (add_zero 0)
  | smul c F _ h => exact (congrArg (c * ·) h).trans (mul_zero c)
  | mem F hF =>
    obtain ⟨a, x, rfl, rfl⟩ := hF
    by_contra h
    refine hq (S.stop_eq (x := x) (fun h' => h ?_) i)
    rw [close, vector, joinWords_nil, h', Int.cast_zero]

theorem close_ne_zero (hF : F ∈ S.vectors q) (hq : ∀ i, q (i, false) = q (i, true)) (h0 : F ≠ 0) :
    close F ≠ 0 := by
  obtain ⟨a, x, p, rfl, hp⟩ : ∃ a x p, endStop (S.start a) x = q ∧ S.vector a x p ≠ 0 := by
    by_contra! h
    refine h0 ((Submodule.mem_bot ℂ).1 (Submodule.span_le.2 ?_ hF))
    rintro _ ⟨a, x, hx, rfl⟩
    exact funext fun p => h a x p hx
  have h2 : close (S.vector a x) ≠ 0 := by
    rw [close, vector, joinWords_nil]
    exact_mod_cast S.ne_zero (by simpa [vector] using hp) hq
  refine fun h => h0 (funext fun p => ?_)
  have h3 := mul_eq_mul hF (Submodule.subset_span ⟨a, x, rfl, rfl⟩) p (fun _ => [], none)
  exact (mul_eq_zero.1 (h3.trans (by rw [show F _ = 0 from h, zero_mul]))).resolve_right h2

variable [Fintype I] [DecidableEq I] [Fintype C]

/-- One more insertion at an end. -/
def insert (B C : Type*) [Fintype C] (j : I × Bool) : Space I B C →ₗ[ℂ] Space I B C where
  toFun F p := ∑ e ∈ wordsAt C (Pi.single j 1), F (joinWords e p.1, p.2)
  map_add' _ _ := funext fun _ => sum_add_distrib
  map_smul' _ _ := funext fun _ => (mul_sum _ _ _).symm

variable (S) in
theorem insert_vector (j : I × Bool) (a : A) (x : I × Bool → List C) : insert B C j (S.vector a x) =
    ∑ e ∈ wordsAt C (Pi.single j 1), S.vector a (joinWords x e) := by
  ext p
  rw [Finset.sum_apply]
  simp only [insert, vector, LinearMap.coe_mk, AddHom.coe_mk, joinWords_assoc]

theorem insert_mem {j : I × Bool} (hF : F ∈ S.vectors q) :
    insert B C j F ∈ S.vectors (q + Pi.single j (endStep j)) := by
  induction hF using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add F F' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c F _ h => rw [map_smul]; exact Submodule.smul_mem _ c h
  | mem F hF =>
    obtain ⟨a, x, rfl, rfl⟩ := hF
    rw [insert_vector]
    refine sum_mem fun e he => Submodule.subset_span ⟨a, _, ?_, rfl⟩
    rw [mem_wordsAt] at he
    ext i
    by_cases hi : i = j
    · subst hi
      simp [endStop, joinWords, he]
      ring
    · simp [endStop, joinWords, he, hi]

theorem close_insert (hF : F ∈ S.vectors q) (i : I) :
    close (insert B C (i, false) F) = close (insert B C (i, true) F) := by
  induction hF using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add F F' _ _ h h' =>
    simp only [map_add]
    exact congrArg₂ (· + ·) h h'
  | smul c F _ h =>
    simp only [map_smul]
    exact congrArg (c * ·) h
  | mem F hF =>
    obtain ⟨a, x, rfl, rfl⟩ := hF
    have h1 : ∀ j, close (insert B C j (S.vector a x)) =
        ∑ e ∈ wordsAt C (Pi.single j 1), (S.sign a (joinWords x e) none : ℂ) := fun j => by
      rw [insert_vector, close, Finset.sum_apply]
      exact sum_congr rfl fun e _ => by rw [vector, joinWords_nil]
    have h2 : ∀ b, ∀ e ∈ wordsAt C (Pi.single (i, b) 1),
        (fun j => e (j.1, !j.2)) ∈ wordsAt C (Pi.single (i, !b) 1) := fun b e he => by
      rw [mem_wordsAt] at he ⊢
      rintro ⟨k, d⟩
      rw [he]
      by_cases hk : k = i
      · subst hk
        cases b <;> cases d <;> simp
      · simp [hk]
    rw [h1, h1]
    refine sum_nbij' (fun e j => e (j.1, !j.2)) (fun e j => e (j.1, !j.2)) (h2 false) (h2 true)
      (fun e _ => by simp) (fun e _ => by simp) fun e he => ?_
    rw [S.sign_none, S.sign_none]
    congr 2
    ext1 k
    rw [mem_wordsAt] at he
    have h3 : e (k, true) = [] := List.length_eq_zero_iff.1 (by rw [he]; simp)
    have h4 : (e (k, false)).reverse = e (k, false) := by
      rcases h : e (k, false) with _ | ⟨c, _ | ⟨d, l⟩⟩
      · rfl
      · rfl
      · have h5 := he (k, false)
        rw [h, Pi.single_apply] at h5
        split_ifs at h5
        simp at h5
    simp [joinWords, h3, h4]

variable (S)

/-- All solutions with given numbers of insertions, as a function of further ones. -/
def total (a : A) (m : I × Bool → ℕ) : Space I B C := ∑ w ∈ wordsAt C m, S.vector a w

theorem insert_total (j : I × Bool) (a : A) (m : I × Bool → ℕ) :
    insert B C j (S.total a m) = S.total a (m + Pi.single j 1) := by
  rw [total, total, map_sum, sum_wordsAt_add]
  exact sum_congr rfl fun w _ => S.insert_vector j a w

theorem sum_total (a : A) (m m' : I × Bool → ℕ) (b : Option B) :
    ∑ w ∈ wordsAt C m', S.total a m (w, b) = ∑ w ∈ wordsAt C (m + m'), (S.sign a w b : ℂ) := by
  rw [sum_wordsAt_add, sum_comm]
  exact sum_congr rfl fun w _ => by rw [total, Finset.sum_apply]; rfl

theorem sum_sign_none (a : A) (m : I × Bool → ℕ) : ∑ w ∈ wordsAt C m, S.sign a w none =
    ∑ w ∈ wordsAt C fun i => m (i, false) + m (i, true), S.loop a w := by
  rw [show (fun i => m (i, false) + m (i, true)) =
    (fun i => m (i, false)) + fun i => m (i, true) from rfl, sum_wordsAt_add, ← sum_product']
  refine sum_bij' (fun w _ => (fun i => w (i, false), fun i => (w (i, true)).reverse))
    (fun p _ j => bif j.2 then (p.2 j.1).reverse else p.1 j.1) ?_ ?_ ?_ ?_ ?_
  · intro w h
    rw [mem_wordsAt] at h
    simp [h]
  · rintro ⟨x, y⟩ h
    simp only [mem_product, mem_wordsAt] at h
    rw [mem_wordsAt]
    rintro ⟨i, _ | _⟩
    · exact h.1 i
    · simpa using h.2 i
  · intro w h
    ext1 ⟨i, _ | _⟩
    · rfl
    · simp
  · rintro ⟨x, y⟩ h
    simp
  · intro w h
    exact S.sign_none a w

variable [Fintype B]

/-- The value of a function at all further insertions of given numbers. -/
def value (B C : Type*) [Fintype B] [Fintype C] (m : I × Bool → ℕ) : Space I B C →ₗ[ℂ] ℂ :=
  ∑ b, ∑ w ∈ wordsAt C m, LinearMap.proj (w, some b)

omit [Fintype B] in
/-- The same, closed up by cylinders. -/
def loopValue (B C : Type*) [Fintype C] (m : I × Bool → ℕ) : Space I B C →ₗ[ℂ] ℂ :=
  ∑ w ∈ wordsAt C m, LinearMap.proj (w, none)

/-- The functions which do not contribute to any number. -/
def kernel (I B C : Type*) [Fintype I] [DecidableEq I] [Fintype B] [Fintype C] :
    Submodule ℂ (Space I B C) :=
  ⨅ m, LinearMap.ker (value B C m) ⊓ LinearMap.ker (loopValue B C m)

variable {S}

theorem mem_kernel : F ∈ kernel I B C ↔ ∀ m, value B C m F = 0 ∧ loopValue B C m F = 0 := by
  simp [kernel]

theorem insert_mem_kernel {j : I × Bool} (hF : F ∈ kernel I B C) :
    insert B C j F ∈ kernel I B C := by
  rw [mem_kernel] at hF ⊢
  intro m
  have h1 : ∀ b, ∑ w ∈ wordsAt C m, insert B C j F (w, b) =
      ∑ w ∈ wordsAt C (Pi.single j 1 + m), F (w, b) := fun b => by
    rw [sum_wordsAt_add, sum_comm]
    rfl
  have h2 := hF (Pi.single j 1 + m)
  simp only [value, loopValue, LinearMap.sum_apply, LinearMap.proj_apply] at h2 ⊢
  simpa only [h1] using h2

variable (S) [Fintype A]

/-- The number of solutions. -/
def number (m : I × Bool → ℕ) : ℤ := ∑ a, ∑ b, ∑ w ∈ wordsAt C m, S.sign a w (some b)

omit [Fintype B] in
/-- The number of solutions with loops. -/
def loopNumber (m : I → ℕ) : ℤ := ∑ a, ∑ w ∈ wordsAt C m, S.loop a w

theorem value_total (m m' : I × Bool → ℕ) :
    value B C m' (∑ a, S.total a m) = S.number (m + m') := by
  rw [map_sum, number, Int.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Int.cast_sum, value, LinearMap.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  rw [LinearMap.sum_apply, Int.cast_sum, ← sum_total]
  rfl

omit [Fintype B] in
theorem loopValue_total (m m' : I × Bool → ℕ) : loopValue B C m' (∑ a, S.total a m) =
    S.loopNumber fun i => (m + m') (i, false) + (m + m') (i, true) := by
  rw [map_sum, loopNumber, Int.cast_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sign_none, loopValue, LinearMap.sum_apply, Int.cast_sum, ← sum_total]
  rfl

theorem sum_loopNumber_pair_ne_zero {c w : ℂ} (hw : c * w ^ 4 = 1)
    (hX : ∀ j m, (S.number (m + 1 + Pi.single j 4) : ℂ) = c * S.number (m + 1))
    (hY : ∀ i m, (S.loopNumber (m + 1 + Pi.single i 4) : ℂ) = c * S.loopNumber (m + 1))
    (h : ∑ r : I × Bool → ZMod 4, w ^ (∑ j, (r j).val) * S.number (1 + fun j => (r j).val) ≠ 0) :
    ∑ r : I × Bool → ZMod 4, w ^ (∑ j, (r j).val) *
      S.loopNumber (fun i => 2 + (r (i, false)).val + (r (i, true)).val) ≠ 0 := by
  classical
  have hsum : ∀ m, ∑ q, ∑ a with S.start a = q, S.total a m = ∑ a, S.total a m := fun m =>
    sum_fiberwise _ _ _
  obtain ⟨v, hv, hvT, hvK⟩ := exists_eigenfamily (δ := endStep) (V := S.vectors)
    (T := insert B C) (K := kernel I B C) (U := fun q m => ∑ a with S.start a = q, S.total a m)
    (w := w) (c := c) (fun j q F hF => insert_mem hF) (fun q F hF G hG h0 => by
      obtain ⟨p, hp⟩ := ne_iff.1 h0
      refine ⟨F p / G p, funext fun p' => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hp]
      exact mul_eq_mul hF hG p' p) (fun j F hF => insert_mem_kernel hF) (fun q => by
      refine sum_mem fun a ha => sum_mem fun x hx => Submodule.subset_span ⟨a, x, ?_, rfl⟩
      rw [mem_wordsAt] at hx
      ext j
      simp [endStop, hx, (mem_filter.1 ha).2]) (fun q m j => by
      rw [map_sum]
      exact sum_congr rfl fun a _ => S.insert_total j a m) hw (fun j => by
      rw [hsum, hsum, mem_kernel]
      refine fun m => ⟨?_, ?_⟩
      · rw [map_sub, map_smul, value_total, value_total, add_comm 1 m, smul_eq_mul, ← hX j m,
          add_right_comm, add_comm 1 m, sub_self]
      · rw [map_sub, map_smul, loopValue_total, loopValue_total, smul_eq_mul, sub_eq_zero]
        have h1 := hY j.1 fun i => 1 + m (i, false) + m (i, true)
        convert h1 using 3
        · ext i
          obtain ⟨k, _ | _⟩ := j <;> by_cases hi : i = k
          · subst hi
            simp
            ring
          · simp [hi]
            ring
          · subst hi
            simp
            ring
          · simp [hi]
            ring
        · congr 1
          ext i
          simp
          ring)
  simp only [hsum] at hvK
  rw [mem_kernel] at hvK
  obtain ⟨h1, h2⟩ := hvK 0
  rw [map_sub, map_sum, sub_eq_zero] at h1 h2
  simp only [map_smul, value_total, loopValue_total, add_zero, smul_eq_mul] at h1 h2
  rw [h1] at h
  have h0 : ∀ F : Space I B C, loopValue B C 0 F = close F := fun F => by
    have h3 : wordsAt C (0 : I × Bool → ℕ) = {fun _ => []} := by
      ext w
      simp [funext_iff]
    simp [loopValue, h3, close]
  have hstep : ∀ q j, v q ≠ 0 → v (q + Pi.single j (endStep j)) ≠ 0 := fun q j hq h3 => hq (by
    have h4 : ∀ q', v q' = 0 → v (q' + Pi.single j (endStep j)) = 0 := fun q' h5 => by
      rw [← hvT, h5, map_zero, smul_zero]
    have h5 := h4 _ (h4 _ (h4 _ h3))
    simp only [add_assoc, ← Pi.single_add] at h5
    rwa [show endStep j + (endStep j + (endStep j + endStep j)) = 4 * endStep j by ring,
      show (4 : ZMod 4) = 0 from rfl, zero_mul, Pi.single_zero, add_zero] at h5)
  have hall : ∀ q, v q ≠ 0 := fun q => by
    obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := by
      by_contra! h3
      exact h (by simp [h3])
    have h4 := pi_induction (P := fun k => v (p + fun j => k j * endStep j) ≠ 0) (by
      convert hp using 2
      ext j
      simp)
      (fun k j hk => by
        convert hstep _ j hk using 2
        ext i
        by_cases hi : i = j
        · subst hi
          simp
          ring
        · simp [hi]) fun j => ((q j - p j) * endStep j).val
    have h5 : ∀ j : I × Bool, endStep j * endStep j = 1 := by
      rintro ⟨_, _ | _⟩ <;> rfl
    convert h4 using 2
    ext j
    simp [mul_assoc, h5]
  have hcl : ∀ q i, close (v (q + Pi.single (i, false) 1 + Pi.single (i, true) 1)) = close (v q) :=
    fun q i => by
      have h3 := hvT (q + Pi.single (i, true) 1) (i, false)
      have h4 := hvT (q + Pi.single (i, true) 1) (i, true)
      have h5 : q + Pi.single (i, true) 1 + Pi.single (i, true) (endStep (i, true)) = q := by
        rw [add_assoc, ← Pi.single_add]
        simp [endStep]
      rw [h5] at h4
      rw [add_right_comm, ← h4]
      refine (congrArg close h3).symm.trans ?_
      exact congrArg (w * ·) (close_insert (hv _) i)
  have hdiag : ∀ s : I → ZMod 4, close (v fun j => s j.1) = close (v 0) := fun s => by
    have h3 := pi_induction (P := fun k : I → ℕ => close (v fun j => (k j.1 : ZMod 4)) =
      close (v 0)) (by simp; rfl) (fun k i hk => by
        refine Eq.trans (congrArg (fun q => close (v q)) ?_) ((hcl _ i).trans hk)
        ext ⟨l, b⟩
        by_cases hl : l = i
        · subst hl
          cases b <;> simp
        · simp [hl]) fun i => (s i).val
    simpa using h3
  have h3 : loopValue B C 0 (∑ q, v q) = Fintype.card (I → ZMod 4) * close (v 0) := by
    rw [map_sum]
    simp only [h0]
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← sum_const]
    refine (Fintype.sum_of_injective (fun (s : I → ZMod 4) (j : I × Bool) => s j.1) ?_ _ _ ?_
      fun s => (hdiag s).symm).symm
    · exact fun s s' hs => funext fun i => congrFun hs (i, false)
    · intro q hq
      obtain ⟨i, hi⟩ : ∃ i, q (i, false) ≠ q (i, true) := by
        by_contra! h3
        exact hq ⟨fun i => q (i, true), funext fun ⟨i, b⟩ => by cases b; exacts [(h3 i).symm, rfl]⟩
      exact close_eq_zero (hv q) hi
  have h4 : loopValue B C 0 (∑ q, v q) ≠ 0 := by
    rw [h3]
    exact mul_ne_zero (by simp) (close_ne_zero (hv 0) (fun _ => rfl) (hall 0))
  rw [← h2] at h4
  convert h4 using 6
  simp
  ring

/-- **The largest eigenvalue contributes to the loops**, if it contributes to all ends. -/
theorem sum_loopNumber_ne_zero {c w : ℂ} (hw : c * w ^ 4 = 1)
    (hX : ∀ j m, (S.number (m + 1 + Pi.single j 4) : ℂ) = c * S.number (m + 1))
    (hY : ∀ i m, (S.loopNumber (m + 1 + Pi.single i 4) : ℂ) = c * S.loopNumber (m + 1))
    (h : ∑ r : I × Bool → ZMod 4, w ^ (∑ j, (r j).val) * S.number (1 + fun j => (r j).val) ≠ 0) :
    ∑ r : I → ZMod 4, w ^ (∑ j, (r j).val) * S.loopNumber (1 + fun j => (r j).val) ≠ 0 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  let f : (I → ℕ) → ℂ := fun m => w ^ (∑ i, m i) * S.loopNumber (1 + m)
  have h1 : ∀ m k : I → ℕ, f (m + fun i => 4 * k i) = f m := fun m =>
    pi_induction rfl fun k i hk => by
      rw [← hk]
      have h2 : (m + fun l => 4 * (k + Pi.single i 1 : I → ℕ) l) =
          (m + fun l => 4 * k l) + Pi.single i 4 := by
        ext l
        by_cases hl : l = i
        · subst hl
          simp
          ring
        · simp [hl]
      rw [h2]
      set m' := m + fun l => 4 * k l
      have h3 := hY i m'
      simp only [f]
      rw [← add_assoc, add_comm 1 m', h3]
      simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true, pow_add]
      linear_combination w ^ (∑ i, m' i) * S.loopNumber (m' + 1) * hw
  have h2 : ∀ m, f m = f fun i => (m i : ZMod 4).val := fun m => by
    rw [← h1 (fun i => (m i : ZMod 4).val) fun i => m i / 4]
    congr 1
    ext i
    simp [ZMod.val_natCast, Nat.mod_add_div]
  intro h0
  refine S.sum_loopNumber_pair_ne_zero hw hX hY h ?_
  have h3 : ∀ r : I × Bool → ZMod 4, w ^ (∑ j, (r j).val) *
      S.loopNumber (fun i => 2 + (r (i, false)).val + (r (i, true)).val) =
        (w ^ Fintype.card I)⁻¹ * f fun i => (1 + r (i, false) + r (i, true)).val := fun r => by
    have h4 := h2 fun i => 1 + (r (i, false)).val + (r (i, true)).val
    simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] at h4
    have h5 : ∑ i, (1 + (r (i, false)).val + (r (i, true)).val) =
        Fintype.card I + ∑ j, (r j).val := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, sum_add_distrib, sum_const, Finset.card_univ, smul_eq_mul,
        mul_one]
      ring
    rw [← h4]
    simp only [f]
    rw [h5, pow_add, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hw0)]
    congr 3
    ext i
    simp
    ring
  simp only [h3, ← mul_sum]
  let e : (I × Bool → ZMod 4) ≃ (I → ZMod 4) × (I → ZMod 4) :=
    ⟨fun r => (fun i => r (i, false), fun i => r (i, true)), fun p j => bif j.2 then p.2 j.1 else
      p.1 j.1, fun r => funext fun ⟨i, b⟩ => by cases b <;> rfl, fun p => rfl⟩
  have h4 : ∑ r : I × Bool → ZMod 4, f (fun i => (1 + r (i, false) + r (i, true)).val) =
      ∑ p : (I → ZMod 4) × (I → ZMod 4), f fun i => (1 + p.1 i + p.2 i).val :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [h4, Fintype.sum_prod_type_right, sum_eq_zero fun q _ => ?_, mul_zero]
  refine ((sum_congr rfl fun p _ => congrArg f (funext fun i => ?_)).trans
    (Equiv.sum_comp (Equiv.addRight (1 + q)) fun r => f fun i => (r i).val)).trans h0
  simp only [Equiv.coe_addRight, Pi.add_apply, Pi.one_apply]
  congr 1
  ring

end NetSigns

end FurtherProofs.PropertyP
