/-
Webs between levels and their colourings on all bricks of the plane.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.Paths
import Canon.Lemmas.FoamCategories.Sl2.Webs.Closures

/-!
# Webs and colourings on all bricks

A web that is read level by level is given by heights on all bricks of the plane, and so are the
heights of the two pigments that colour it. An elementary foam acts on a colouring as it does on
pairs of heights of a closed web.

* `FoamCat.Sl2.AllWebs.HasRows`: the rows of a web.
* `FoamCat.Sl2.AllWebs.Colours`, `FoamCat.Sl2.AllWebs.pairs`: colourings, and their levels.
* `FoamCat.Sl2.AllWebs.exists_colours`: every colouring of a word of rows is one of its web.
* `FoamCat.Sl2.AllWebs.evaluation_membrane`, `FoamCat.Sl2.AllWebs.evaluation_dot`,
  `FoamCat.Sl2.AllWebs.evaluation_rowDot`: the values of elementary foams on them.
-/

open CategoryTheory PresentedBicategory GlFoam.Brick
open Finsupp (single)

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {W V : ℤ × ℤ → ℤ} {a : ℤ} {u v : List Row} {b : Fin 2 → ℤ × ℤ → ℤ}

/-! ### Rows -/

/-- The rows of the web `W` are `u`, from the level `a` on: the first one ends there. -/
def HasRows (W : ℤ × ℤ → ℤ) : ℤ → List Row → Prop
  | _, [] => True
  | a, r :: u => (∀ i, W (i, a) = W (i, a + 1) + r i) ∧ HasRows W (a + 1) u

/-- The rows of a composite. -/
theorem hasRows_append : HasRows W a (u ++ v) ↔ HasRows W a u ∧ HasRows W (a + u.length) v := by
  induction u generalizing a with
  | nil => simp [HasRows]
  | cons r u ih =>
    rw [List.cons_append, HasRows, HasRows, ih, and_assoc, List.length_cons]
    push_cast
    rw [add_assoc, add_comm 1]

/-- The rows depend only on the levels at their ends. -/
theorem HasRows.congr (h : HasRows W a u)
    (hW : ∀ i j, a ≤ j → j ≤ a + u.length → V (i, j) = W (i, j)) : HasRows V a u := by
  induction u generalizing a with
  | nil => trivial
  | cons r u ih =>
    rw [List.length_cons] at hW
    push_cast at hW
    refine ⟨fun i => ?_, ih h.2 fun i j h₁ h₂ => hW i j (by omega) (by omega)⟩
    rw [hW i a le_rfl (by omega), hW i (a + 1) (by omega) (by omega), h.1]

/-- The labels of a web between neighbours. -/
theorem _root_.FoamCat.Sl2.IsPlaneWeb.natAbs_sub_le (hW : IsPlaneWeb W) {p q : ℤ × ℤ}
    (h : IsNearBrick p q) : (W p - W q).natAbs ≤ 2 := by
  by_cases hpq : p = q
  · simp [hpq]
  · obtain ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h.exists_segment hpq
    · have := hW s
      omega
    · exact hW s

/-- The web of its rows. -/
theorem HasRows.wordAct_eq (hW : IsPlaneWeb W) (h : HasRows W a u) :
    wordAct Row.act u (some fun i => W (i, a + u.length)) = some fun i => W (i, a) := by
  classical
  induction u generalizing a with
  | nil => simp
  | cons r u ih =>
    obtain ⟨h₁, h₂⟩ := h
    have e : (fun i => W (i, a + (r :: u).length)) = fun i => W (i, a + 1 + u.length) := by
      funext i
      rw [List.length_cons]
      push_cast
      rw [add_assoc, add_comm 1]
    rw [wordAct_cons, e, ih h₂, Row.act, if_pos]
    · exact congrArg some (funext fun i => (h₁ i).symm)
    · intro i
      have := hW.natAbs_sub_le (p := (i, a)) (q := (i - 1, a)) (by simp [IsNearBrick])
      have := hW.natAbs_sub_le (p := (i, a)) (q := (i, a + 1)) (by simp [IsNearBrick])
      have := hW.natAbs_sub_le (p := (i + 1, a)) (q := (i, a + 1)) (by simp [IsNearBrick])
      have := h₁ i
      have := h₁ (i - 1)
      have := h₁ (i + 1)
      beta_reduce
      omega

/-! ### Colourings -/

/-- The pair of heights `b` colours the web `W`: its sum is the height of the web, and between
neighbours each of the two heights changes by zero or by the sign of the label. -/
def Colours (W : ℤ × ℤ → ℤ) (b : Fin 2 → ℤ × ℤ → ℤ) : Prop :=
  (∀ q, ∑ x, b x q = W q) ∧ ∀ x p q, IsNearBrick p q → Follows (b x p - b x q) (W p - W q)

/-- The other direction of an edge. -/
theorem Follows.neg {x c : ℤ} (h : Follows x c) : Follows (-x) (-c) := by
  rcases h with rfl | rfl
  · exact .inl neg_zero
  · exact .inr (Int.sign_neg c).symm

/-- Which neighbours have to be looked at. -/
theorem colours_of_forall (hb : ∀ q, ∑ x, b x q = W q)
    (h₀ : ∀ x i j, Follows (b x (i, j) - b x (i - 1, j)) (W (i, j) - W (i - 1, j)))
    (h₁ : ∀ x i j, Follows (b x (i, j) - b x (i, j + 1)) (W (i, j) - W (i, j + 1)))
    (h₂ : ∀ x i j, Follows (b x (i + 1, j) - b x (i, j + 1)) (W (i + 1, j) - W (i, j + 1))) :
    Colours W b := by
  have key : ∀ x s, Follows (b x (leftBrick s) - b x (rightBrick s))
      (W (leftBrick s) - W (rightBrick s)) := fun x s => by
    obtain ⟨⟨i, j⟩, k⟩ := s
    fin_cases k
    · simpa [leftBrick, rightBrick] using (h₁ x i (j - 1)).neg
    · simpa [leftBrick, rightBrick] using (h₀ x i j).neg
    · simpa [leftBrick, rightBrick] using (h₂ x (i - 1) j).neg
  refine ⟨hb, fun x p q h => ?_⟩
  by_cases hpq : p = q
  · exact .inl (by rw [hpq, sub_self])
  · obtain ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h.exists_segment hpq
    · exact key x s
    · simpa using (key x s).neg

/-- The levels of a pair of heights, `n` of them from the level `a` on. -/
def pairs (b : Fin 2 → ℤ × ℤ → ℤ) : ℤ → ℕ → List Pair
  | _, 0 => []
  | a, n + 1 => (fun p i => b p (i, a)) :: pairs b (a + 1) n

/-- The number of levels. -/
@[simp]
theorem length_pairs (b : Fin 2 → ℤ × ℤ → ℤ) (a : ℤ) (n : ℕ) : (pairs b a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [pairs, List.length_cons, ih]

/-- Some levels and then others. -/
theorem pairs_add (b : Fin 2 → ℤ × ℤ → ℤ) (a : ℤ) (m n : ℕ) :
    pairs b a (m + n) = pairs b a m ++ pairs b (a + m) n := by
  induction m generalizing a with
  | zero => simp [pairs]
  | succ m ih =>
    rw [Nat.succ_add, pairs, pairs, ih, List.cons_append]
    push_cast
    rw [add_assoc, add_comm 1]

/-- The levels depend only on the heights there. -/
theorem pairs_congr {b b' : Fin 2 → ℤ × ℤ → ℤ} {a : ℤ} {n : ℕ}
    (h : ∀ p i j, a ≤ j → j < a + n → b p (i, j) = b' p (i, j)) : pairs b a n = pairs b' a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [pairs, pairs, ih fun p i j h₁ h₂ => h p i j (by omega) (by push_cast; omega)]
    congr 1
    funext p i
    exact h p i a le_rfl (by push_cast; omega)

/-- **Every colouring of a word of rows** is given by a pair of heights that colours its web, if the
web goes on straight at both ends. -/
theorem exists_colours (h : HasRows W a u) (h₁ : ∀ i j, j ≤ a → W (i, j) = W (i, a))
    (h₂ : ∀ i j, a + u.length ≤ j → W (i, j) = W (i, a + u.length)) {s : List Pair}
    (hs : IsPath fits rowStep (some fun i => W (i, a + u.length)) u s) :
    ∃ b, Colours W b ∧ s = pairs b a (u.length + 1) := by
  induction u generalizing a W s with
  | nil =>
    obtain ⟨⟨c, rfl⟩, c', hc', hc, hcol, -⟩ := hs
    obtain rfl : c = c' := by simpa using hc'
    simp only [List.length_nil, Nat.cast_zero, add_zero, Option.some.injEq] at h₂ hc
    have hW : ∀ i j, W (i, j) = ∑ p, c p i := fun i j => by
      rw [← congrFun hc i]
      rcases le_total j a with hj | hj
      · exact h₁ i j hj
      · exact h₂ i j hj
    refine ⟨fun p z => c p z.1, colours_of_forall (fun q => (hW q.1 q.2).symm) (fun p i j => ?_)
      (fun p i j => ?_) fun p i j => ?_, rfl⟩
    · simpa only [hW] using hcol p i
    · simp [Follows]
    · simpa only [hW, add_sub_cancel_right] using hcol p (i + 1)
  | cons r u ih =>
    obtain ⟨⟨c, d, s, rfl, hcd, hd⟩, e, he, hfit⟩ := hs
    obtain ⟨hr, hu⟩ := h
    have hlen : a + ((r :: u).length : ℤ) = a + 1 + u.length := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hlen] at h₂ hfit
    -- the web without its last row
    obtain ⟨W', hW'⟩ : ∃ W' : ℤ × ℤ → ℤ, ∀ i j, W' (i, j) = W (i, max (a + 1) j) :=
      ⟨fun z => W (z.1, max (a + 1) z.2), fun _ _ => rfl⟩
    have hW'' : ∀ i j, a + 1 ≤ j → W' (i, j) = W (i, j) := fun i j hj => by
      rw [hW', max_eq_right hj]
    obtain ⟨b', hb', hs⟩ := ih (W := W') (s := d :: s) (hu.congr fun i j hj _ => hW'' i j hj)
      (fun i j hj => by rw [hW', hW', max_eq_left hj, max_self])
      (fun i j hj => by rw [hW'' _ _ (by omega), hW'' _ _ (by omega), h₂ _ _ hj])
      ⟨hd, e, by simpa using he, by
        rwa [show (fun i => W' (i, a + 1 + u.length)) = fun i => W (i, a + 1 + u.length) from
          funext fun i => hW'' _ _ (by omega)]⟩
    obtain ⟨rfl, hs⟩ := List.cons.inj hs
    have hd : ∀ i, ∑ p, b' p (i, a + 1) = W (i, a + 1) := fun i => by rw [hb'.1, hW'' _ _ le_rfl]
    have hc : ∀ i j, j ≤ a → ∑ p, c p i = W (i, j) := fun i j hj => by
      rw [hcd.1, hd, h₁ _ _ hj, hr]
    refine ⟨fun p z => if z.2 ≤ a then c p z.1 else b' p z, colours_of_forall (fun q => ?_)
      (fun p i j => ?_) (fun p i j => ?_) fun p i j => ?_, ?_⟩
    · by_cases hq : q.2 ≤ a
      · simp only [if_pos hq, hc _ _ hq, Prod.mk.eta]
      · simp only [if_neg hq]
        rw [hb'.1, ← Prod.mk.eta (p := q), hW'' _ _ (by omega)]
    · by_cases hj : j ≤ a
      · simp only [if_pos hj]
        simpa only [hc _ _ hj] using hcd.2.1 p i
      · simp only [if_neg hj]
        simpa only [hW'' _ _ (show a + 1 ≤ j by omega)] using
          hb'.2 p (i, j) (i - 1, j) (by simp [IsNearBrick])
    · rcases lt_trichotomy j a with hj | rfl | hj
      · simp only [if_pos hj.le, if_pos (show j + 1 ≤ a by omega), sub_self]
        exact .inl rfl
      · simp only [le_refl, if_true, if_neg (show ¬ j + 1 ≤ j by omega)]
        simpa only [hc _ _ le_rfl, hd] using (hcd.2.2 p i).1
      · simp only [if_neg (show ¬ j ≤ a by omega), if_neg (show ¬ j + 1 ≤ a by omega)]
        simpa only [hW'' _ _ (show a + 1 ≤ j by omega),
          hW'' _ _ (show a + 1 ≤ j + 1 by omega)] using
          hb'.2 p (i, j) (i, j + 1) (by simp [IsNearBrick])
    · rcases lt_trichotomy j a with hj | rfl | hj
      · simp only [if_pos hj.le, if_pos (show j + 1 ≤ a by omega)]
        have := hcd.2.1 p (i + 1)
        rwa [add_sub_cancel_right, hc (i + 1) j hj.le, hc i (j + 1) (by omega)] at this
      · simp only [le_refl, if_true, if_neg (show ¬ j + 1 ≤ j by omega)]
        simpa only [hc _ _ le_rfl, hd] using (hcd.2.2 p i).2
      · simp only [if_neg (show ¬ j ≤ a by omega), if_neg (show ¬ j + 1 ≤ a by omega)]
        simpa only [hW'' _ _ (show a + 1 ≤ j by omega),
          hW'' _ _ (show a + 1 ≤ j + 1 by omega)] using
          hb'.2 p (i + 1, j) (i, j + 1) (by simp [IsNearBrick])
    · rw [List.length_cons, pairs]
      refine congrArg₂ List.cons (funext fun p => funext fun i => by simp) ?_
      rw [hs]
      exact pairs_congr fun p i j hj _ => by simp only [if_neg (show ¬ j ≤ a by omega)]

/-- A web with a colouring has labels at most `2`. -/
theorem Colours.isPlaneWeb (hb : Colours W b) : IsPlaneWeb W := fun s => by
  have h : IsNearBrick (rightBrick s) (leftBrick s) := by
    have := isNearBrick_of_segment s
    simp only [IsNearBrick] at this ⊢
    omega
  rw [← hb.1, ← hb.1, ← Finset.sum_sub_distrib]
  exact Follows.natAbs_le fun p => by
    rw [Finset.sum_sub_distrib, hb.1, hb.1]
    exact hb.2 p _ _ h

/-- Neighbouring levels of a colouring. -/
theorem Colours.isNext (hb : Colours W b) (j : ℤ) :
    IsNext (fun p i => b p (i, j)) fun p i => b p (i, j + 1) := by
  refine ⟨fun p i => ?_, fun p i => ⟨?_, ?_⟩⟩ <;> simp only [hb.1]
  · exact hb.2 p (i, j) (i - 1, j) (by simp [IsNearBrick])
  · exact hb.2 p (i, j) (i, j + 1) (by simp [IsNearBrick])
  · exact hb.2 p (i + 1, j) (i, j + 1) (by simp [IsNearBrick])

/-! ### Membranes -/

/-- The pair of heights `b` after the heights of the pigments in `S` have changed by `ε` at the
brick `q`. -/
def raiseAt (b : Fin 2 → ℤ × ℤ → ℤ) (q : ℤ × ℤ) (ε : ℤ) (S : Finset (Fin 2)) :
    Fin 2 → ℤ × ℤ → ℤ := fun x z => b x z + if x ∈ S ∧ z = q then ε else 0

/-- Round the brick `q` the pair `b` colours its sum. -/
def IsTameAt (q : ℤ × ℤ) (b : Fin 2 → ℤ × ℤ → ℤ) : Prop :=
  ∀ x p, IsNearBrick p q → Follows (b x p - b x q) (∑ y, b y p - ∑ y, b y q)

/-- The sum of a raised pair. -/
theorem sum_raiseAt (b : Fin 2 → ℤ × ℤ → ℤ) (q : ℤ × ℤ) (ε : ℤ) (S : Finset (Fin 2)) (z : ℤ × ℤ) :
    ∑ x, raiseAt b q ε S x z = ∑ x, b x z + if z = q then S.card * ε else 0 := by
  simp only [raiseAt, Finset.sum_add_distrib]
  by_cases hz : z = q
  · simp [hz, Finset.sum_ite_mem]
  · simp [hz]

/-- A raised pair colours the raised web if it does so round the brick. -/
theorem Colours.raiseAt (hb : Colours W b) {q : ℤ × ℤ} {ε c : ℤ} {S : Finset (Fin 2)}
    (hc : S.card * ε = c) (h : IsTameAt q (raiseAt b q ε S)) :
    Colours (fun z => W z + if z = q then c else 0) (AllWebs.raiseAt b q ε S) := by
  have hs : ∀ z, ∑ x, AllWebs.raiseAt b q ε S x z = W z + if z = q then c else 0 := fun z => by
    rw [sum_raiseAt, hb.1, hc]
  refine ⟨hs, fun x p p' hp => ?_⟩
  by_cases h₁ : p' = q
  · subst h₁
    simpa only [hs] using h x p hp
  by_cases h₂ : p = q
  · subst h₂
    have := h x p' (by simp only [IsNearBrick] at hp ⊢; omega)
    simp only [hs] at this
    simpa using this.neg
  · simpa [AllWebs.raiseAt, h₁, h₂] using hb.2 x p p' hp

/-- A pair that colours a web round a brick is seen from the levels next to it. -/
theorem Colours.isNext_iff (hb : Colours W b) {i j ε : ℤ} {S : Finset (Fin 2)} :
    (IsNext (fun p i => b p (i, j - 1)) (raise (fun p i => b p (i, j)) i ε S) ∧
      IsNext (raise (fun p i => b p (i, j)) i ε S) fun p i => b p (i, j + 1)) ↔
    IsTameAt (i, j) (AllWebs.raiseAt b (i, j) ε S) := by
  have e : ∀ j', (fun p i' => AllWebs.raiseAt b (i, j) ε S p (i', j')) =
      if j' = j then raise (fun p i => b p (i, j)) i ε S else fun p i => b p (i, j') := by
    intro j'
    funext p i'
    by_cases h : j' = j
    · simp [AllWebs.raiseAt, raise, h]
    · simp [AllWebs.raiseAt, h]
  constructor
  · rintro ⟨h₁, h₂⟩ x ⟨i', j'⟩ hq
    have e' : ∀ x i' j', AllWebs.raiseAt b (i, j) ε S x (i', j') =
        (if j' = j then raise (fun p i => b p (i, j)) i ε S else fun p i => b p (i, j')) x i' :=
      fun x i' j' => congrFun (congrFun (e j') x) i'
    have hj₁ : j - 1 ≠ j := by omega
    have hj₂ : j + 1 ≠ j := by omega
    simp only [IsNearBrick] at hq
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (i = i' ∧ j = j') ∨ (i' = i - 1 ∧ j = j') ∨ (i' = i + 1 ∧ j = j') ∨ (i = i' ∧ j' = j - 1) ∨
          (i' = i + 1 ∧ j' = j - 1) ∨ (i = i' ∧ j' = j + 1) ∨ i' = i - 1 ∧ j' = j + 1 := by omega
    · exact .inl (sub_self _)
    · simpa only [e', if_true, neg_sub] using (h₂.1 x i).neg
    · simpa only [e', if_true, add_sub_cancel_right] using h₂.1 x (i + 1)
    · simpa only [e', if_true, if_neg hj₁] using (h₁.2 x i).1
    · simpa only [e', if_true, if_neg hj₁] using (h₁.2 x i).2
    · simpa only [e', if_true, if_neg hj₂, neg_sub] using (h₂.2 x i).1.neg
    · simpa only [e', if_true, if_neg hj₂, neg_sub, sub_add_cancel] using (h₂.2 x (i - 1)).2.neg
  · intro h
    have h' := hb.raiseAt rfl h
    have h₁ := h'.isNext (j - 1)
    have h₂ := h'.isNext j
    rw [sub_add_cancel, e, e, if_neg (by omega), if_pos rfl] at h₁
    rw [e, e, if_neg (show ¬ j + 1 = j by omega), if_pos rfl] at h₂
    exact ⟨h₁, h₂⟩

section Values

variable {K : Type*} [Field K] (x : Fin 2 → K) {z : Option Level} {r' r : Row} {i c : ℤ}

/-- The weight with which the heights of the pigments in `S` change by `ε` at a brick. -/
def weightAt (b : Fin 2 → ℤ × ℤ → ℤ) (q : ℤ × ℤ) (ε : ℤ) (S : Finset (Fin 2)) : K :=
  weight x (fun p i => b p (i, q.2 - 1)) (fun p i => b p (i, q.2))
    (raise (fun p i => b p (i, q.2)) q.1 ε S) (fun p i => b p (i, q.2 + 1)) q.1

/-- A membrane exists where a colouring can be raised. -/
theorem isFoam_membrane (hb : Colours W b) (hu : HasRows W a [r', r])
    (hc : c.natAbs = 1 ∨ c.natAbs = 2) {S : Finset (Fin 2)} (hS : S.card = c.natAbs)
    (h : IsTameAt (i, a + 1) (raiseAt b (i, a + 1) c.sign S)) :
    (Piece.membrane r' r i c).IsFoam fun i => W (i, a + 2) := by
  have hW := hu.wordAct_eq hb.isPlaneWeb
  have hb' := hb.raiseAt (c := c) (by rw [hS, mul_comm, Int.sign_mul_natAbs]) h
  have hu' : HasRows (fun z => W z + if z = (i, a + 1) then c else 0) a
      [r' - single i c, r + single i c] := by
    obtain ⟨h₁, h₂, -⟩ := hu
    refine ⟨fun i' => ?_, fun i' => ?_, trivial⟩
    · rcases eq_or_ne i' i with rfl | hi
      · simp [h₁]
      · simp [h₁, hi]
    · rcases eq_or_ne i' i with rfl | hi
      · simp [h₂, add_assoc]
      · simp [h₂, hi]
  have hW' := hu'.wordAct_eq hb'.isPlaneWeb
  simp at hW hW'
  exact ⟨Option.isSome_iff_exists.2 ⟨_, hW⟩, hW.trans hW'.symm, hc⟩

open Classical in
/-- **The value of a membrane** on a colouring: the pigments change their heights at the brick. -/
theorem evaluation_membrane (hb : Colours W b) (hu : HasRows W a (u ++ [r', r] ++ v))
    (hv : wordAct Row.act v z = some fun i => W (i, a + u.length + 2))
    (hc : c.natAbs = 1 ∨ c.natAbs = 2) {q : ℤ × ℤ} (hq : q = (i, a + u.length + 1)) {n : ℕ}
    (hn : n = u.length + 3 + v.length) :
    evaluation x (foamCell z u (.membrane r' r i c) v) (single (pairs b a n) 1) =
      ∑ S : Finset (Fin 2), if S.card = c.natAbs ∧ IsTameAt q (raiseAt b q c.sign S) then
        single (pairs (raiseAt b q c.sign S) a n) (weightAt x b q c.sign S) else 0 := by
  subst hq hn
  have hrows := (hasRows_append.1 (hasRows_append.1 hu).1).2
  by_cases hp : (Piece.membrane r' r i c).IsFoam fun i => W (i, a + u.length + 2)
  · have e : ∀ b' : Fin 2 → ℤ × ℤ → ℤ, pairs b' a (u.length + 3 + v.length) =
        pairs b' a u.length ++
          [fun p i => b' p (i, a + u.length), fun p i => b' p (i, a + u.length + 1),
          fun p i => b' p (i, a + u.length + 1 + 1)] ++ pairs b' (a + u.length + 3) v.length :=
      fun b' => by
        rw [pairs_add, pairs_add]
        push_cast
        rw [← add_assoc]
        rfl
    rw [e, evaluation_foamCell x hv hp (length_pairs ..) (length_pairs ..)]
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun S _ => ?_)
    rw [apply_ite (embed K _ _), embed_single, map_zero]
    refine if_ctx_congr (and_congr_right fun _ => ?_) (fun h => ?_) fun _ => rfl
    · have := hb.isNext_iff (i := i) (j := a + u.length + 1) (ε := c.sign) (S := S)
      rwa [add_sub_cancel_right] at this
    · have hne : ∀ p i' j, j ≠ a + u.length + 1 →
          raiseAt b (i, a + u.length + 1) c.sign S p (i', j) = b p (i', j) := fun p i' j hj => by
        simp [raiseAt, hj]
      rw [e, weightAt]
      simp only [add_sub_cancel_right]
      congr 1
      refine congrArg₂ _ (congrArg₂ _ (pairs_congr fun p i' j _ hj => (hne p i' j (by omega)).symm)
        ?_) (pairs_congr fun p i' j hj _ => (hne p i' j (by omega)).symm)
      simp only [hne _ _ _ (show a + (u.length : ℤ) ≠ a + u.length + 1 by omega),
        hne _ _ _ (show a + (u.length : ℤ) + 1 + 1 ≠ a + u.length + 1 by omega)]
      congr 2
      funext p i'
      simp [raiseAt, raise]
  · rw [foamCell, hv]
    dsimp only
    rw [dif_neg hp, evaluation, map_zero, LinearMap.zero_apply]
    refine (Finset.sum_eq_zero fun S _ => if_neg fun h => hp ?_).symm
    exact isFoam_membrane hb hrows hc h.1 h.2

/-- A dot on an edge that is not labelled `1` has the value zero. -/
theorem sum_vars_eq_zero {x : Fin 2 → K} (hx : x 0 + x 1 = 0) {p q : ℤ × ℤ} (hb : Colours W b)
    (hpq : IsNearBrick p q) (h : (W p - W q).natAbs ≠ 1) :
    ∑ y, (if b y p = b y q then 0 else x y) = 0 := by
  have h₀ := hb.2 0 p q hpq
  have h₁ := hb.2 1 p q hpq
  have hs : b 0 p - b 0 q + (b 1 p - b 1 q) = W p - W q := by
    rw [← hb.1, ← hb.1, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  rw [Fin.sum_univ_two]
  simp only [Follows] at h₀ h₁
  rcases lt_trichotomy (W p - W q) 0 with hW | hW | hW
  · rw [Int.sign_eq_neg_one_of_neg hW] at h₀ h₁
    rw [if_neg (by omega), if_neg (by omega), hx]
  · rw [hW, Int.sign_zero, or_self] at h₀ h₁
    rw [if_pos (by omega), if_pos (by omega), add_zero]
  · rw [Int.sign_eq_one_of_pos hW] at h₀ h₁
    rw [if_neg (by omega), if_neg (by omega), hx]

/-- **The value of a dot** on the edge between two bricks of a level. -/
theorem evaluation_dot {x : Fin 2 → K} (hx : x 0 + x 1 = 0) (hb : Colours W b) {j : ℤ}
    (hj : j = a + u.length) (hv : wordAct Row.act v z = some fun i => W (i, j)) {n : ℕ}
    (hn : n = u.length + 1 + v.length) :
    evaluation x (foamCell z u (.dot i) v) (single (pairs b a n) 1) =
      (-∑ p, if b p (i, j) = b p (i - 1, j) then 0 else x p) • single (pairs b a n) 1 := by
  subst hj hn
  by_cases hp : (Piece.dot i).IsFoam fun i => W (i, a + u.length)
  · have e : pairs b a (u.length + 1 + v.length) = pairs b a u.length ++
        [fun p i => b p (i, a + u.length)] ++ pairs b (a + u.length + 1) v.length := by
      rw [pairs_add, pairs_add]
      push_cast
      rw [← add_assoc]
      rfl
    rw [e, evaluation_foamCell x hv hp (length_pairs ..) (length_pairs ..), Finsupp.smul_single,
      smul_eq_mul, mul_one]
    exact embed_single ..
  · rw [foamCell, hv]
    dsimp only
    rw [dif_neg hp, evaluation, map_zero, LinearMap.zero_apply, sum_vars_eq_zero hx hb
      (by simp [IsNearBrick]) fun h => hp ⟨rfl, rfl, h⟩, neg_zero, zero_smul]

/-- **The value of a dot** on an edge between two levels. -/
theorem evaluation_rowDot {x : Fin 2 → K} (hx : x 0 + x 1 = 0) (hb : Colours W b) {j : ℤ}
    (hu : HasRows W a (u ++ [r] ++ v)) (hj : j = a + u.length)
    (hv : wordAct Row.act v z = some fun i => W (i, j + 1)) (t : Bool) {n : ℕ}
    (hn : n = u.length + 2 + v.length) :
    evaluation x (foamCell z u (.rowDot r i t) v) (single (pairs b a n) 1) =
      (-∑ p, if b p (if t then i + 1 else i, j) = b p (i, j + 1) then 0 else x p) •
        single (pairs b a n) 1 := by
  subst hj hn
  have hrows := (hasRows_append.1 (hasRows_append.1 hu).1).2
  by_cases hp : (Piece.rowDot r i t).IsFoam fun i => W (i, a + u.length + 1)
  · have e : pairs b a (u.length + 2 + v.length) = pairs b a u.length ++
        [fun p i => b p (i, a + u.length), fun p i => b p (i, a + u.length + 1)] ++
          pairs b (a + u.length + 2) v.length := by
      rw [pairs_add, pairs_add]
      push_cast
      rw [← add_assoc]
      rfl
    rw [e, evaluation_foamCell x hv hp (length_pairs ..) (length_pairs ..), Finsupp.smul_single,
      smul_eq_mul, mul_one]
    exact embed_single ..
  · rw [foamCell, hv]
    dsimp only
    rw [dif_neg hp, evaluation, map_zero, LinearMap.zero_apply, sum_vars_eq_zero hx hb
      (by cases t <;> simp [IsNearBrick]) fun h => hp ?_, neg_zero, zero_smul]
    have hact := hrows.wordAct_eq hb.isPlaneWeb
    refine ⟨Option.isSome_iff_exists.2 ⟨_, by simpa using hact⟩, rfl, ?_⟩
    have := hrows.1
    cases t
    · simpa [this] using h
    · simpa [this, add_comm] using h

end Values

end FoamCat.Sl2.AllWebs
