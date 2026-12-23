/-
Signs of chains of solutions as products of signs of their letters.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.List.Basic

/-!
# Local signs

A sign belongs to every word whose letters lead from one given point to another.  If two words may
exchange their parts, and if from the end of every letter one comes back to its start, then the
signs are products of signs of the letters, up to a constant.

## Main results

* `FurtherProofs.PropertyP.exists_localSigns`
-/

open Function

namespace FurtherProofs.PropertyP

section Walks

variable {Q C : Type*} (start stop : C → Q)

/-- The letters of the word lead from `p` to `q`. -/
def IsWalk : Q → List C → Q → Prop
  | p, [], q => p = q
  | p, c :: w, q => start c = p ∧ IsWalk (stop c) w q

variable {start stop}

theorem isWalk_append {x y : List C} {p q : Q} : IsWalk start stop p (x ++ y) q ↔
    ∃ r, IsWalk start stop p x r ∧ IsWalk start stop r y q := by
  induction x generalizing p with
  | nil => simp [IsWalk]
  | cons c x ih => simp only [List.cons_append, IsWalk, ih, and_assoc, exists_and_left]

theorem IsWalk.append {x y : List C} {p q r : Q} (h : IsWalk start stop p x r)
    (h' : IsWalk start stop r y q) : IsWalk start stop p (x ++ y) q :=
  isWalk_append.2 ⟨r, h, h'⟩

theorem isWalk_nil (p : Q) : IsWalk start stop p [] p := rfl

theorem isWalk_singleton (c : C) : IsWalk start stop (start c) [c] (stop c) := ⟨rfl, rfl⟩

/-- The points between the letters. -/
theorem isWalk_ofFn {n : ℕ} {c : Fin n → C} {p q : Q} : IsWalk start stop p (List.ofFn c) q ↔
    ∃ P : Fin (n + 1) → Q, P 0 = p ∧ P (Fin.last n) = q ∧
      ∀ i, start (c i) = P i.castSucc ∧ stop (c i) = P i.succ := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun h => ⟨fun _ => p, rfl, by simpa [IsWalk] using h, fun i => i.elim0⟩, ?_⟩
    rintro ⟨P, rfl, rfl, -⟩
    simp [IsWalk]
  | succ n ih =>
    rw [List.ofFn_succ, IsWalk, ih]
    constructor
    · rintro ⟨rfl, P, h, rfl, hP⟩
      refine ⟨Fin.cons (start (c 0)) P, rfl, rfl, Fin.cases ⟨rfl, h.symm⟩ fun i => hP i⟩
    · rintro ⟨P, rfl, rfl, hP⟩
      exact ⟨(hP 0).1, fun i => P i.succ, (hP 0).2.symm, rfl, fun i => hP i.succ⟩

end Walks

section Local

variable {Q C B : Type*} {start stop : C → Q} {left right : B → Q} {T : B → List C → ℤˣ}

/-- Words may exchange their parts. -/
def IsExchangeable (start stop : C → Q) (left right : B → Q) (T : B → List C → ℤˣ) : Prop :=
  ∀ ⦃b b' : B⦄ ⦃x x' y y' z z' : List C⦄ ⦃p q : Q⦄, IsWalk start stop (left b) x p →
    IsWalk start stop (left b') x' p → IsWalk start stop p y q → IsWalk start stop p y' q →
    IsWalk start stop q z (right b) → IsWalk start stop q z' (right b') →
      T b (x ++ (y ++ z)) * T b' (x' ++ (y' ++ z')) = T b (x ++ (y' ++ z)) * T b' (x' ++ (y ++ z'))

/-- The signs of closed words. -/
private theorem IsExchangeable.exists_loop (h : IsExchangeable start stop left right T) :
    ∃ S : Q → List C → ℤˣ, ∀ {p w}, IsWalk start stop p w p → ∀ {b x z},
      IsWalk start stop (left b) x p → IsWalk start stop p z (right b) →
        T b (x ++ (w ++ z)) = S p w * T b (x ++ z) := by
  have h1 : ∀ p w, ∃ s : ℤˣ, IsWalk start stop p w p → ∀ {b x z},
      IsWalk start stop (left b) x p → IsWalk start stop p z (right b) →
        T b (x ++ (w ++ z)) = s * T b (x ++ z) := fun p w => by
    by_cases h1 : ∃ b x z, IsWalk start stop (left b) x p ∧ IsWalk start stop p z (right b)
    · obtain ⟨b', x', z', hx', hz'⟩ := h1
      refine ⟨T b' (x' ++ (w ++ z')) * T b' (x' ++ z'), fun hw b x z hx hz => ?_⟩
      have h2 := h hx hx' hw (isWalk_nil p) hz hz'
      rw [List.nil_append, List.nil_append] at h2
      rw [mul_right_comm, mul_comm _ (T b _), ← h2, mul_assoc, Int.units_mul_self, mul_one]
    · exact ⟨1, fun _ b x z hx hz => (h1 ⟨b, x, z, hx, hz⟩).elim⟩
  choose S hS using h1
  exact ⟨S, fun hw _ _ _ => hS _ _ hw⟩

/-- **Signs of words** are products of signs of their letters. -/
theorem IsExchangeable.exists_localSigns (h : IsExchangeable start stop left right T)
    (hC : ∀ c, ∃ w, IsWalk start stop (stop c) w (start c)) :
    ∃ ε : C → ℤˣ, ∀ b w w', IsWalk start stop (left b) w (right b) →
      IsWalk start stop (left b) w' (right b) →
        T b w * (w.map ε).prod = T b w' * (w'.map ε).prod := by
  obtain ⟨S, hS⟩ := h.exists_loop
  let W := IsWalk start stop
  -- every word has a way back
  have hr : ∀ {w p q}, W p w q → ∃ w', W q w' p := fun {w} => by
    induction w with
    | nil => exact fun {p q} h => ⟨[], h.symm⟩
    | cons c w ih =>
      rintro _ q ⟨rfl, h⟩
      obtain ⟨x, hx⟩ := ih h
      obtain ⟨y, hy⟩ := hC c
      exact ⟨x ++ y, hx.append hy⟩
  -- the points on words which have signs
  let P : Q → Prop := fun p => ∃ b x z, W (left b) x p ∧ W p z (right b)
  have hP : ∀ {p w q}, W p w q → P p → P q := fun h => by
    rintro ⟨b, x, z, hx, hz⟩
    obtain ⟨w', hw'⟩ := hr h
    exact ⟨b, _, _, hx.append h, hw'.append hz⟩
  have hins : ∀ {p q x y w}, P p → W p x q → W q y p → W q w q →
      S p (x ++ (w ++ y)) = S q w * S p (x ++ y) := fun {p q x y w} => by
    rintro ⟨b, u, v, hu, hv⟩ hx hy hw
    have h1 := hS (hx.append (hw.append hy)) hu hv
    have h2 := hS hw (hu.append hx) (hy.append hv)
    have h3 := hS (hx.append hy) hu hv
    simp only [List.append_assoc] at h1 h2 h3
    rw [h2, h3, ← mul_assoc] at h1
    exact (mul_right_cancel h1).symm
  have hmul : ∀ {p x y}, P p → W p x p → W p y p → S p (x ++ y) = S p x * S p y :=
    fun {p x y} h1 hx hy => by
      have h2 := hins h1 (isWalk_nil p) hy hx
      rwa [List.nil_append, List.nil_append] at h2
  have hconj : ∀ {p q x y}, P p → W p x q → W q y p → S p (x ++ y) = S q (y ++ x) :=
    fun {p q x y} h1 hx hy => by
      have h2 := hins h1 hx hy (hy.append hx)
      have h3 := hmul h1 (hx.append hy) (hx.append hy)
      simp only [List.append_assoc] at h2 h3
      rw [h3, mul_left_inj] at h2
      exact h2
  -- the words from and to a base point
  let r : Setoid Q := ⟨fun p q => ∃ w, W p w q, fun p => ⟨[], rfl⟩, fun ⟨w, h⟩ => hr h,
    fun ⟨w, h⟩ ⟨w', h'⟩ => ⟨w ++ w', h.append h'⟩⟩
  let o : Q → Q := fun p => (Quotient.mk r p).out
  have ho : ∀ {p w q}, W p w q → o p = o q := fun h =>
    congrArg Quotient.out (Quotient.sound (s := r) ⟨_, h⟩)
  choose a ha using fun p => (Quotient.mk_out (s := r) p : ∃ w, W (o p) w p)
  choose b hb using fun p => hr (ha p)
  have hab : ∀ {p}, P p → S p (b p ++ a p) = S (o p) (a p ++ b p) := fun h1 =>
    hconj h1 (hb _) (ha _)
  let ε : C → ℤˣ := fun c => S (o (start c)) (a (start c) ++ (c :: b (stop c))) *
    S (o (stop c)) (a (stop c) ++ b (stop c))
  have key : ∀ {w p q}, P p → W p w q →
      S (o p) (a p ++ (w ++ b q)) = (w.map ε).prod * S (o q) (a q ++ b q) := fun {w} => by
    induction w with
    | nil =>
      rintro p _ - rfl
      simp
    | cons c w ih =>
      rintro _ q h1 ⟨rfl, hw⟩
      have hc : W (start c) [c] (stop c) := isWalk_singleton c
      have h2 := hP hc h1
      have h3 : W (o (stop c)) (a (start c)) (start c) := ho hc ▸ ha _
      have h4 : W q (b q) (o (stop c)) := ho hw ▸ hb _
      have h5 := hmul (hP (hb _) h2) (h3.append (hc.append (hb _))) ((ha _).append (hw.append h4))
      have h6 := hins (hP (hb _) h2) (h3.append hc) (hw.append h4) ((hb _).append (ha _))
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h5 h6
      rw [List.map_cons, List.prod_cons, mul_assoc, ← ih h2 hw, ho hc, List.cons_append]
      rw [h5, hab h2] at h6
      have h7 := congrArg (· * S (o (stop c)) (a (stop c) ++ b (stop c))) h6
      simp only [mul_right_comm (S (o _) _) _ (S (o _) _), Int.units_mul_self, one_mul] at h7
      simp only [ε, ho hc]
      rw [mul_right_comm]
      exact h7.symm
  refine ⟨ε, fun c w w' hw hw' => ?_⟩
  have h1 : P (left c) := ⟨c, [], w, isWalk_nil _, hw⟩
  have h2 : W (right c) (b (right c)) (o (left c)) := ho hw ▸ hb _
  have h3 := hS (hw.append (h2.append (ha _))) (isWalk_nil _) hw'
  have h4 := hS (h2.append ((ha _).append hw')) hw (isWalk_nil _)
  have h5 := hconj h1 (hw.append h2) (ha _)
  have h6 := hconj (hP hw h1) h2 ((ha _).append hw')
  have h7 := key h1 hw
  have h8 := key h1 hw'
  simp only [List.append_assoc, List.nil_append, List.append_nil] at h3 h4 h5 h6
  rw [h5, h7] at h3
  rw [h6, h8, h3] at h4
  exact (by decide : ∀ a b c d e : ℤˣ, a * b * c = d * b * e → e * a = c * d) _ _ _ _ _ h4

/-- **Signs of families of words** are products of signs of their letters, if every letter has a way
back to its start. -/
private theorem exists_localSigns_of_back {A : Type*} {ι : A → Type*} [∀ a, Fintype (ι a)]
    [∀ a, DecidableEq (ι a)] {left right : ∀ a, ι a → Q} {T : ∀ a, (ι a → List C) → ℤˣ}
    (h : IsExchangeable start stop
      (fun b : Σ a, Σ i, {w : ι a → List C // ∀ j ≠ i, IsWalk start stop (left a j) (w j)
        (right a j)} => left b.1 b.2.1) (fun b => right b.1 b.2.1)
      fun b w => T b.1 (update b.2.2.1 b.2.1 w))
    (hC : ∀ c, ∃ w, IsWalk start stop (stop c) w (start c)) :
    ∃ (ε : C → ℤˣ) (η : A → ℤˣ), ∀ a w, (∀ i, IsWalk start stop (left a i) (w i) (right a i)) →
      T a w = η a * ∏ i, ((w i).map ε).prod := by
  obtain ⟨ε, hε⟩ := h.exists_localSigns hC
  have key : ∀ a (w w' : ι a → List C), (∀ i, IsWalk start stop (left a i) (w i) (right a i)) →
      (∀ i, IsWalk start stop (left a i) (w' i) (right a i)) →
        T a w * ∏ i, ((w i).map ε).prod = T a w' * ∏ i, ((w' i).map ε).prod :=
    fun a w w' hw hw' => by
      have h1 : ∀ s : Finset (ι a), T a (s.piecewise w w') *
          ∏ i, ((s.piecewise w w' i).map ε).prod = T a w' * ∏ i, ((w' i).map ε).prod := fun s => by
        induction s using Finset.induction with
        | empty => simp
        | insert i s hi ih =>
          have h2 : ∀ j, IsWalk start stop (left a j) (s.piecewise w w' j) (right a j) :=
            fun j => by
              by_cases hj : j ∈ s
              · rw [Finset.piecewise_eq_of_mem _ _ _ hj]
                exact hw j
              · rw [Finset.piecewise_eq_of_notMem _ _ _ hj]
                exact hw' j
          have h3 := hε ⟨a, i, s.piecewise w w', fun j _ => h2 j⟩ (w i) (s.piecewise w w' i) (hw i)
            (h2 i)
          have h4 : ∀ u, ∏ j, ((update (s.piecewise w w') i u j).map ε).prod = (u.map ε).prod *
              ∏ j ∈ Finset.univ \ {i}, ((s.piecewise w w' j).map ε).prod := fun u => by
            rw [← Finset.prod_update_of_mem (Finset.mem_univ i)]
            exact Finset.prod_congr rfl fun j _ => apply_update
              (fun _ (u : List C) => (u.map ε).prod) _ _ _ _
          have h5 := h4 (s.piecewise w w' i)
          rw [update_eq_self] at h3 h5
          rw [← ih, Finset.piecewise_insert, h4, h5, ← mul_assoc, h3, mul_assoc]
      simpa using h1 Finset.univ
  have h1 : ∀ a, ∃ η : ℤˣ, ∀ w : ι a → List C,
      (∀ i, IsWalk start stop (left a i) (w i) (right a i)) →
        T a w = η * ∏ i, ((w i).map ε).prod := fun a => by
    by_cases h1 : ∃ w : ι a → List C, ∀ i, IsWalk start stop (left a i) (w i) (right a i)
    · obtain ⟨w', hw'⟩ := h1
      refine ⟨T a w' * ∏ i, ((w' i).map ε).prod, fun w hw => ?_⟩
      rw [← key a w w' hw hw', mul_assoc, Int.units_mul_self, mul_one]
    · exact ⟨1, fun w hw => (h1 ⟨w, hw⟩).elim⟩
  choose η hη using h1
  exact ⟨ε, η, hη⟩

/-- **Signs of families of words** are products of signs of their letters, if from the end of every
letter there is a way back to its start. -/
theorem exists_localSigns {A : Type*} {ι : A → Type*} [∀ a, Fintype (ι a)]
    [∀ a, DecidableEq (ι a)] {left right : ∀ a, ι a → Q} {T : ∀ a, (ι a → List C) → ℤˣ}
    (h : IsExchangeable start stop
      (fun b : Σ a, Σ i, {w : ι a → List C // ∀ j ≠ i, IsWalk start stop (left a j) (w j)
        (right a j)} => left b.1 b.2.1) (fun b => right b.1 b.2.1)
      fun b w => T b.1 (update b.2.2.1 b.2.1 w)) :
    ∃ (ε : C → ℤˣ) (η : A → ℤˣ), ∀ a w, (∀ i, IsWalk start stop (left a i) (w i) (right a i)) →
      (∀ i, ∀ c ∈ w i, ∃ w', IsWalk start stop (stop c) w' (start c)) →
        T a w = η a * ∏ i, ((w i).map ε).prod := by
  let C' := {c // ∃ w, IsWalk start stop (stop c) w (start c)}
  have h1 : ∀ {w : List C'} {p q}, IsWalk (fun c => start c.1) (fun c => stop c.1) p w q ↔
      IsWalk start stop p (w.map Subtype.val) q := fun {w} => by
    induction w with
    | nil => exact Iff.rfl
    | cons c w ih => exact fun {p q} => and_congr_right fun _ => ih
  have h2 : ∀ {w : List C}, (∀ c ∈ w, ∃ w, IsWalk start stop (stop c) w (start c)) →
      ∃ w' : List C', w'.map Subtype.val = w := fun {w} hw =>
    ⟨w.attachWith _ hw, by simp⟩
  have h3 : ∀ c : C', ∃ w : List C', IsWalk (fun c => start c.1) (fun c => stop c.1) (stop c.1) w
      (start c.1) := by
    rintro ⟨c, w, hw⟩
    obtain ⟨w, rfl⟩ := h2 (w := w) fun d hd => by
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hd
      obtain ⟨r, hu, rfl, hv⟩ := isWalk_append.1 hw
      exact ⟨v ++ c :: u, hv.append ⟨rfl, hu⟩⟩
    exact ⟨w, h1.2 hw⟩
  have h4 : ∀ {a} (w : ι a → List C') (i : ι a) (v : List C'),
      (fun j => (update w i v j).map Subtype.val) =
        update (fun j => (w j).map Subtype.val) i (v.map Subtype.val) := fun {a} w i v =>
    funext fun j => apply_update (fun _ (u : List C') => u.map Subtype.val) w i v j
  obtain ⟨ε, η, h5⟩ := exists_localSigns_of_back (start := fun c : C' => start c.1)
    (stop := fun c => stop c.1) (left := left) (right := right)
    (T := fun a w => T a fun i => (w i).map Subtype.val)
    (fun b b' x x' y y' z z' p q hx hx' hy hy' hz hz' => by
      have h6 := h (b := ⟨b.1, b.2.1, fun i => (b.2.2.1 i).map Subtype.val, fun j hj =>
        h1.1 (b.2.2.2 j hj)⟩) (b' := ⟨b'.1, b'.2.1, fun i => (b'.2.2.1 i).map Subtype.val,
          fun j hj => h1.1 (b'.2.2.2 j hj)⟩) (h1.1 hx) (h1.1 hx') (h1.1 hy) (h1.1 hy') (h1.1 hz)
          (h1.1 hz')
      simpa only [h4, List.map_append] using h6) h3
  classical
  refine ⟨fun c => if hc : ∃ w, IsWalk start stop (stop c) w (start c) then ε ⟨c, hc⟩ else 1, η,
    fun a w hw hc => ?_⟩
  choose w' hw' using fun i => h2 (hc i)
  obtain rfl : (fun i => (w' i).map Subtype.val) = w := funext hw'
  rw [h5 a w' fun i => h1.2 (hw i)]
  refine congrArg _ (Finset.prod_congr rfl fun i _ => congrArg List.prod ?_)
  rw [List.map_map]
  exact List.map_congr_left fun c _ => by simp [c.2]

end Local

end FurtherProofs.PropertyP
