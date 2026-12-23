/-
Runs of integer polygons with large coordinates, checked on packed coordinates.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.PackedPolygons

/-!
# Polygons with large packed coordinates

The three coordinates of a point, of 39 bits each, are packed into one natural number, and the six
bounds of the box about an edge into another one.  A subtraction tells whether a coordinate
separates an edge from a triangle.  For the few edges near the triangle the functional that is
constant on the triangle is tried next; it is computed once for all edges.

## Main results

* `FurtherNotions.WidePolygons.eq_some_of_runsB`: a run ends at a state.
-/

open Knot.PolygonChain
open FurtherProofs.PackedPolygons (minNat maxNat minNat_eq maxNat_eq besideNat_of_lt allEdgesB
  forall_of_allEdgesB turn rotate_of_turn)

namespace FurtherNotions.WidePolygons

/-- The number is evaluated before the function is applied to it. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.casesOn n (f 0) fun k => f (Nat.succ k)

/-- The first coordinate of a packed point. -/
def fst (v : ℕ) : ℕ := Nat.mod v 549755813888

/-- The second coordinate of a packed point. -/
def snd (v : ℕ) : ℕ := Nat.mod (Nat.div v 549755813888) 549755813888

/-- The third coordinate of a packed point. -/
def trd (v : ℕ) : ℕ := Nat.mod (Nat.div v 302231454903657293676544) 549755813888

/-- The point that is packed, translated back by `K`. -/
def unpack (K v : ℕ) : Point := fromNat K (fst v, snd v, trd v)

/-- The point translated by `K` and packed. -/
def pack (K : ℕ) (p : Point) : ℕ :=
  Nat.add (p.1 + K).toNat (Nat.mul 549755813888
    (Nat.add (p.2.1 + K).toNat (Nat.mul 549755813888 (p.2.2 + K).toNat)))

/-- The state that is packed. -/
def unpackState (K : ℕ) (S : List (List ℕ)) : List (List Point) := S.map (List.map (unpack K))

/-- A number with six digits of forty bits. -/
def digits (a b c d e f : ℕ) : ℕ :=
  Nat.add a (Nat.mul 1099511627776 (Nat.add b (Nat.mul 1099511627776 (Nat.add c
    (Nat.mul 1099511627776 (Nat.add d (Nat.mul 1099511627776 (Nat.add e
      (Nat.mul 1099511627776 f)))))))))

/-- The bounds of an edge, with the highest bit of each digit set. -/
def edgeBox (p q : ℕ) : ℕ :=
  digits (Nat.add 549755813888 (minNat (fst p) (fst q)))
    (Nat.add 549755813888 (minNat (snd p) (snd q))) (Nat.add 549755813888 (minNat (trd p) (trd q)))
    (Nat.sub 1099511627775 (maxNat (fst p) (fst q)))
    (Nat.sub 1099511627775 (maxNat (snd p) (snd q)))
    (Nat.sub 1099511627775 (maxNat (trd p) (trd q)))

/-- The bounds of a triangle, opposite to those of an edge. -/
def triangleBox (a b c : ℕ) : ℕ :=
  digits (Nat.succ (maxNat (fst a) (maxNat (fst b) (fst c))))
    (Nat.succ (maxNat (snd a) (maxNat (snd b) (snd c))))
    (Nat.succ (maxNat (trd a) (maxNat (trd b) (trd c))))
    (Nat.sub 549755813888 (minNat (fst a) (minNat (fst b) (fst c))))
    (Nat.sub 549755813888 (minNat (snd a) (minNat (snd b) (snd c))))
    (Nat.sub 549755813888 (minNat (trd a) (minNat (trd b) (trd c))))

/-- No coordinate separates an edge from a triangle. -/
def boxesMeet (t e : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub e t)
    883423532389995633813778976260048905075985629474549338060915719513571328) 0

/-- The linear form with coefficients `u`, `v`, `w` at a packed point, increased by `g`. -/
def form (u v w g p : ℕ) : ℕ := Nat.add (formAt u v w (fst p) (snd p) (trd p)) g

/-- The ends `p` and `q` of an edge lie on one side of a plane through `a` and `b`, or one of them
is `a` or `b` and the other is not in the plane.  The last numbers are the values at the ends of two
forms whose difference vanishes on the plane. -/
def sideApart (a b p q s s' t t' : ℕ) : Bool :=
  orCase (Nat.ble 1 (Nat.add (Nat.mul (Nat.sub s s') (Nat.sub t t'))
      (Nat.mul (Nat.sub s' s) (Nat.sub t' t))))
    (orCase (andCase (orCase (Nat.beq p a) (Nat.beq p b)) (!Nat.beq t t'))
      (andCase (orCase (Nat.beq q a) (Nat.beq q b)) (!Nat.beq s s')))

/-- The vector product of the vectors from `s` to `t` and from `p` to `q` separates. -/
def productApart (s t a b c p q : ℕ) : Bool :=
  separatedByCross (fst s) (snd s) (trd s) (fst t) (snd t) (trd t) (fst p) (snd p) (trd p)
    (fst q) (snd q) (trd q) (fst a) (snd a) (trd a) (fst b) (snd b) (trd b) (fst c) (snd c) (trd c)
    (fst p) (snd p) (trd p) (fst q) (snd q) (trd q)

/-- The vector product of `(u - u', v - v', w - w')` and the vector from `s` to `t` separates. -/
def normalApart (u u' v v' w w' s t a b c p q : ℕ) : Bool :=
  separatedAt
    (crossPlus v v' (Nat.sub (trd t) (trd s)) (Nat.sub (trd s) (trd t))
      w w' (Nat.sub (snd t) (snd s)) (Nat.sub (snd s) (snd t)))
    (crossPlus w w' (Nat.sub (snd t) (snd s)) (Nat.sub (snd s) (snd t))
      v v' (Nat.sub (trd t) (trd s)) (Nat.sub (trd s) (trd t)))
    (crossPlus w w' (Nat.sub (fst t) (fst s)) (Nat.sub (fst s) (fst t))
      u u' (Nat.sub (trd t) (trd s)) (Nat.sub (trd s) (trd t)))
    (crossPlus u u' (Nat.sub (trd t) (trd s)) (Nat.sub (trd s) (trd t))
      w w' (Nat.sub (fst t) (fst s)) (Nat.sub (fst s) (fst t)))
    (crossPlus u u' (Nat.sub (snd t) (snd s)) (Nat.sub (snd s) (snd t))
      v v' (Nat.sub (fst t) (fst s)) (Nat.sub (fst s) (fst t)))
    (crossPlus v v' (Nat.sub (fst t) (fst s)) (Nat.sub (fst s) (fst t))
      u u' (Nat.sub (snd t) (snd s)) (Nat.sub (snd s) (snd t)))
    (fst a) (snd a) (trd a) (fst b) (snd b) (trd b) (fst c) (snd c) (trd c)
    (fst p) (snd p) (trd p) (fst q) (snd q) (trd q)

/-- One of the other functionals separates, tried in the order of their use. -/
def otherApart (K u u' v v' w w' a b c p q : ℕ) : Bool :=
  orCase (andCase (Nat.beq p a) (Nat.beq q b)) (orCase (productApart a b a b c p q)
    (orCase (productApart a c a b c p q) (orCase (productApart b c a b c p q)
      (orCase (normalApart u u' v v' w w' a b a b c p q)
        (orCase (normalApart u u' v v' w w' a c a b c p q)
          (orCase (normalApart u u' v v' w w' b c a b c p q)
            (decidedApart K (fst a) (snd a) (trd a) (fst b) (snd b) (trd b) (fst c) (snd c) (trd c)
              (fst p) (snd p) (trd p) (fst q) (snd q) (trd q))))))))

/-- A test for the edges near the triangle, whose normal is `(u - u', v - v', w - w')`. -/
def nearApart (K u u' v v' w w' g g' a b c p q : ℕ) : Bool :=
  orCase (sideApart a b p q (form u v w g p) (form u' v' w' g' p) (form u v w g q)
    (form u' v' w' g' q)) (otherApart K u u' v v' w w' a b c p q)

/-- An edge is apart from the triangle with box `t`, by a coordinate or by the test `f`. -/
def apartP (t : ℕ) (f : ℕ → ℕ → Bool) (p q : ℕ) : Bool :=
  Bool.casesOn (boxesMeet t (edgeBox p q)) true (f p q)

/-- The positive part of the third entry of the vector product of two sides of a triangle. -/
def sidesPlus (a₁ a₂ b₁ b₂ c₁ c₂ : ℕ) : ℕ :=
  crossPlus (Nat.sub b₁ a₁) (Nat.sub a₁ b₁) (Nat.sub c₂ a₂) (Nat.sub a₂ c₂)
    (Nat.sub b₂ a₂) (Nat.sub a₂ b₂) (Nat.sub c₁ a₁) (Nat.sub a₁ c₁)

/-- The vertex `c` may be put into the edge from `a` to `b`; the normal of the triangle is
`(u - u', v - v', w - w')`. -/
def canInsertAt (K : ℕ) (S : List (List ℕ)) (a b c u u' v v' w w' : ℕ) : Bool :=
  andCase (orCase (!Nat.beq w w') (spansB K (fst a, snd a, trd a) (fst b, snd b, trd b)
      (fst c, snd c, trd c)))
    (force (form u' v' w' 0 a) fun g => force (form u v w 0 a) fun g' => force (triangleBox a b c)
      fun t => allEdgesB (apartP t (nearApart K u u' v v' w w' g g' a b c)) S)

/-- The vertex `c` may be put into the edge from `a` to `b`. -/
def canInsertP (K : ℕ) (S : List (List ℕ)) (a b c : ℕ) : Bool :=
  force (sidesPlus (snd a) (trd a) (snd b) (trd b) (snd c) (trd c)) fun u =>
  force (sidesPlus (trd a) (snd a) (trd b) (snd b) (trd c) (snd c)) fun u' =>
  force (sidesPlus (trd a) (fst a) (trd b) (fst b) (trd c) (fst c)) fun v =>
  force (sidesPlus (fst a) (trd a) (fst b) (trd b) (fst c) (trd c)) fun v' =>
  force (sidesPlus (fst a) (snd a) (fst b) (snd b) (fst c) (snd c)) fun w =>
  force (sidesPlus (snd a) (fst a) (snd b) (fst b) (snd c) (fst c)) fun w' =>
    canInsertAt K S a b c u u' v v' w w'

/-- The component of number `i`. -/
def component (S : List (List ℕ)) : ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun l _ ih i => Nat.casesOn i l ih) S

/-- The state with `l` as its component of number `i`. -/
def replace (l : List ℕ) (S : List (List ℕ)) : ℕ → List (List ℕ) :=
  List.rec (motive := fun _ => ℕ → List (List ℕ)) (fun _ => [])
    (fun m S ih i => Nat.casesOn i (l :: S) fun i => m :: ih i) S

/-- The list turned by `k` entries; it is not copied if `k = 0`. -/
def turned (k : ℕ) (l : List ℕ) : List ℕ := Nat.casesOn k l fun k => turn (Nat.succ k) l

/-- A checked step of a packed state. -/
def stepP (K : ℕ) (S : List (List ℕ)) : Step → Option (List (List ℕ))
  | .insert i k C =>
    match turned k (component S i) with
    | a :: b :: l => force (pack K C) fun c =>
      bif decide (unpack K c = C) && canInsertP K S a b c then some (replace (a :: c :: b :: l) S i)
      else none
    | _ => none
  | .delete i k =>
    match turned k (component S i) with
    | a :: c :: b :: d :: l =>
      bif canInsertP K (replace (a :: b :: d :: l) S i) a b c then
        some (replace (a :: b :: d :: l) S i)
      else none
    | _ => none

/-- A checked run of packed states. -/
def runP (K : ℕ) : List Step → List (List ℕ) → Option (List (List ℕ))
  | [], S => some S
  | s :: steps, S =>
    match stepP K S s with
    | some T => runP K steps T
    | none => none

/-- The run from `S` ends in the state `T`. -/
def runsB (K : ℕ) (steps : List Step) (S T : List (List Point)) : Bool :=
  decide (unpackState K (S.map (List.map (pack K))) = S) &&
    match runP K steps (S.map (List.map (pack K))) with
    | some U => decide (unpackState K U = T)
    | none => false

theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by cases n <;> rfl

/-- A digit without its highest bit does not meet the highest bits. -/
theorem land_digit {f : ℕ} (hf : f < 549755813888) (n g : ℕ) :
    (f + 1099511627776 * n) &&& (549755813888 + 1099511627776 * g) = 1099511627776 * (n &&& g) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : f + 1099511627776 * n = 2 ^ 40 * n + f := by ring
  have h2 : 549755813888 + 1099511627776 * g = 2 ^ 40 * g + 549755813888 := by ring
  have h3 : 1099511627776 * (n &&& g) = 2 ^ 40 * (n &&& g) + 0 := by ring
  rw [Nat.testBit_and, h1, h2, h3, Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ (by omega)]
  split
  · by_cases hi : i = 39
    · subst hi
      rw [Nat.testBit_lt_two_pow (by omega)]
      simp
    · have : Nat.testBit 549755813888 i = false := by
        rw [show 549755813888 = 2 ^ 39 by norm_num, Nat.testBit_two_pow_of_ne (Ne.symm hi)]
      rw [this]
      simp
  · simp

/-- If two numbers meet, no digit of the second exceeds that of the first by the highest bit. -/
theorem exists_le_of_boxesMeet {t₁ t₂ t₃ t₄ t₅ t₆ u₁ u₂ u₃ u₄ u₅ u₆ : ℕ} (h₁ : t₁ ≤ u₁)
    (h₂ : t₂ ≤ u₂) (h₃ : t₃ ≤ u₃) (h₄ : t₄ ≤ u₄) (h₅ : t₅ ≤ u₅) (h₆ : t₆ ≤ u₆)
    (h : boxesMeet (digits t₁ t₂ t₃ t₄ t₅ t₆) (digits u₁ u₂ u₃ u₄ u₅ u₆) = false) :
    549755813888 + t₁ ≤ u₁ ∨ 549755813888 + t₂ ≤ u₂ ∨ 549755813888 + t₃ ≤ u₃ ∨
      549755813888 + t₄ ≤ u₄ ∨ 549755813888 + t₅ ≤ u₅ ∨ 549755813888 + t₆ ≤ u₆ := by
  by_contra! hc
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := hc
  refine Bool.false_ne_true (h.symm.trans ?_)
  rw [boxesMeet, Nat.beq_eq]
  have hsub : Nat.sub (digits u₁ u₂ u₃ u₄ u₅ u₆) (digits t₁ t₂ t₃ t₄ t₅ t₆) =
      (u₁ - t₁) + 1099511627776 * ((u₂ - t₂) + 1099511627776 * ((u₃ - t₃) +
        1099511627776 * ((u₄ - t₄) + 1099511627776 * ((u₅ - t₅) +
          1099511627776 * ((u₆ - t₆) + 1099511627776 * 0))))) := by
    simp only [digits, Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
    omega
  have hg : 883423532389995633813778976260048905075985629474549338060915719513571328 =
      549755813888 + 1099511627776 * (549755813888 + 1099511627776 * (549755813888 +
        1099511627776 * (549755813888 + 1099511627776 * (549755813888 +
          1099511627776 * (549755813888 + 1099511627776 * 0))))) := by norm_num
  rw [hsub, hg]
  change _ &&& _ = 0
  rw [land_digit (by omega), land_digit (by omega), land_digit (by omega), land_digit (by omega),
    land_digit (by omega), land_digit (by omega)]
  simp

theorem fst_lt (v : ℕ) : fst v < 549755813888 := Nat.mod_lt _ (by norm_num)

theorem snd_lt (v : ℕ) : snd v < 549755813888 := Nat.mod_lt _ (by norm_num)

theorem trd_lt (v : ℕ) : trd v < 549755813888 := Nat.mod_lt _ (by norm_num)

/-- Boxes that do not meet are apart. -/
theorem boxApart_of_boxesMeet {K a b c p q : ℕ}
    (h : boxesMeet (triangleBox a b c) (edgeBox p q) = false) :
    boxApart (unpack K a) (unpack K b) (unpack K c) (unpack K p) (unpack K q) = true := by
  have ha := fst_lt a
  have ha' := snd_lt a
  have ha'' := trd_lt a
  have hb := fst_lt b
  have hb' := snd_lt b
  have hb'' := trd_lt b
  have hc := fst_lt c
  have hc' := snd_lt c
  have hc'' := trd_lt c
  have hp := fst_lt p
  have hp' := snd_lt p
  have hp'' := trd_lt p
  have hq := fst_lt q
  have hq' := snd_lt q
  have hq'' := trd_lt q
  simp only [boxApart, unpack, fromNat, Bool.or_eq_true, ← besideNat_eq K]
  simp only [triangleBox, edgeBox, minNat_eq, maxNat_eq, Nat.add_eq, Nat.sub_eq,
    Nat.succ_eq_add_one] at h
  rcases exists_le_of_boxesMeet (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h
    with h | h | h | h | h | h
  · exact .inl (.inl (besideNat_of_lt (.inl (by omega))))
  · exact .inl (.inr (besideNat_of_lt (.inl (by omega))))
  · exact .inr (besideNat_of_lt (.inl (by omega)))
  · exact .inl (.inl (besideNat_of_lt (.inr (by omega))))
  · exact .inl (.inr (besideNat_of_lt (.inr (by omega))))
  · exact .inr (besideNat_of_lt (.inr (by omega)))

/-- Two values on one side of three others. -/
theorem beside_of_lt {a b c p q : ℤ} (h : a < p ∧ b < p ∧ c < p ∧ a < q ∧ b < q ∧ c < q ∨
    p < a ∧ p < b ∧ p < c ∧ q < a ∧ q < b ∧ q < c) : beside a b c p q = true := by
  simp only [beside, ltB_eq_decide]
  rcases h with h | h
  · simp [h]
  · simp [h, not_lt.2 h.1.le]

/-- The value of `(u - u', v - v', w - w')` at `p`, compared with its value at `a`. -/
theorem dot_sub_dot (K : ℕ) {N : Point} {u u' v v' w w' : ℕ}
    (hN : N = ((u : ℤ) - u', (v : ℤ) - v', (w : ℤ) - w')) (a p : ℕ) :
    dot N (unpack K p) - dot N (unpack K a) =
      (form u v w (form u' v' w' 0 a) p : ℕ) - (form u' v' w' (form u v w 0 a) p : ℕ) := by
  rw [unpack, unpack, dot_fromNat hN, dot_fromNat hN]
  simp only [form, Nat.add_eq]
  push_cast
  ring

/-- The functional that is constant on the triangle separates the edge. -/
theorem separatedBy_of_sideApart {A B C P Q N : Point} {a b p q s s' t t' : ℕ}
    (hB : dot N B = dot N A) (hC : dot N C = dot N A) (hs : dot N P - dot N A = (s : ℤ) - s')
    (ht : dot N Q - dot N A = (t : ℤ) - t') (hp : p = a ∨ p = b → P = A ∨ P = B)
    (hq : q = a ∨ q = b → Q = A ∨ Q = B) (h : sideApart a b p q s s' t t' = true) :
    SeparatedBy N A B C P Q := by
  simp only [sideApart, orCase_eq, andCase_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.beq_eq, Bool.not_eq_true', ← Bool.not_eq_true, Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · refine .inl (beside_of_lt ?_)
    rcases Nat.eq_zero_or_pos ((s - s') * (t - t')) with h0 | h0
    · have h1 : 0 < (s' - s) * (t' - t) := by omega
      have := Nat.pos_of_mul_pos_left h1
      have := Nat.pos_of_mul_pos_right h1
      omega
    · have := Nat.pos_of_mul_pos_left h0
      have := Nat.pos_of_mul_pos_right h0
      omega
  · have hP : dot N P = dot N A := by rcases hp h with rfl | rfl <;> simp [hB]
    exact .inr (.inl ⟨hp h, by omega⟩)
  · have hQ : dot N Q = dot N A := by rcases hq h with rfl | rfl <;> simp [hB]
    exact .inr (.inr ⟨hq h, by omega⟩)

/-- The entries of the vector product of two sides of a triangle. -/
theorem sidesPlus_sub (a₁ a₂ b₁ b₂ c₁ c₂ : ℕ) :
    (sidesPlus a₁ a₂ b₁ b₂ c₁ c₂ : ℤ) - sidesPlus a₂ a₁ b₂ b₁ c₂ c₁ =
      ((b₁ : ℤ) - a₁) * (c₂ - a₂) - (b₂ - a₂) * (c₁ - a₁) := by
  rw [← cast_sub_sub_cast_sub b₁ a₁, ← cast_sub_sub_cast_sub b₂ a₂, ← cast_sub_sub_cast_sub c₁ a₁,
    ← cast_sub_sub_cast_sub c₂ a₂]
  simp only [sidesPlus, crossPlus, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-- A separation by the product of a side and the edge separates. -/
theorem separatedBy_of_productApart {K s t a b c p q : ℕ} (h : productApart s t a b c p q = true) :
    SeparatedBy (vecProd (diff (unpack K t) (unpack K s)) (diff (unpack K q) (unpack K p)))
      (unpack K a) (unpack K b) (unpack K c) (unpack K p) (unpack K q) :=
  separatedBy_of_separatedByCross h

/-- A separation by the product of the normal and a side separates. -/
theorem separatedBy_of_normalApart {K u u' v v' w w' s t a b c p q : ℕ} {N : Point}
    (hN : N = ((u : ℤ) - u', (v : ℤ) - v', (w : ℤ) - w'))
    (h : normalApart u u' v v' w w' s t a b c p q = true) :
    SeparatedBy (vecProd N (diff (unpack K t) (unpack K s))) (unpack K a) (unpack K b) (unpack K c)
      (unpack K p) (unpack K q) := by
  refine separatedBy_of_separatedAt ?_ h
  subst hN
  simp only [vecProd, diff, unpack, fromNat, crossPlus, Nat.add_eq, Nat.mul_eq,
    sub_sub_sub_cancel_right]
  push_cast
  rw [← cast_sub_sub_cast_sub (fst t), ← cast_sub_sub_cast_sub (snd t),
    ← cast_sub_sub_cast_sub (trd t)]
  simp only [Prod.mk.injEq, Nat.sub_eq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- An edge near the triangle that passes the test is apart from it. -/
theorem apart_of_nearApart {K a b c p q u u' v v' w w' : ℕ}
    (hN : vecProd (diff (unpack K b) (unpack K a)) (diff (unpack K c) (unpack K a)) =
      ((u : ℤ) - u', (v : ℤ) - v', (w : ℤ) - w'))
    (h : nearApart K u u' v v' w w' (form u' v' w' 0 a) (form u v w 0 a) a b c p q = true) :
    Apart (unpack K a) (unpack K b) (unpack K c) (unpack K p) (unpack K q) := by
  simp only [nearApart, otherApart, orCase_eq, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h | h | h | h
  · refine .inr (.inr ⟨_, List.mem_cons_self, separatedBy_of_sideApart ?_ ?_
      (dot_sub_dot K hN a p) (dot_sub_dot K hN a q) (Or.imp (congrArg _) (congrArg _))
      (Or.imp (congrArg _) (congrArg _)) h⟩)
    · simp only [dot, vecProd, diff]
      ring
    · simp only [dot, vecProd, diff]
      ring
  · simp only [andCase_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr (.inl rfl)
  · exact .inr (.inr ⟨_, by simp [candidates], separatedBy_of_productApart h⟩)
  · exact .inr (.inr ⟨_, by simp [candidates], separatedBy_of_productApart h⟩)
  · exact .inr (.inr ⟨_, by simp [candidates], separatedBy_of_productApart h⟩)
  · exact .inr (.inr ⟨_, by simp [candidates], separatedBy_of_normalApart hN h⟩)
  · exact .inr (.inr ⟨_, by simp [candidates], separatedBy_of_normalApart hN h⟩)
  · exact .inr (.inr ⟨_, by simp [candidates], separatedBy_of_normalApart hN h⟩)
  · exact of_decide_eq_true h

/-- The edges of the state that is packed. -/
theorem exists_of_mem_allEdges {K : ℕ} {S : List (List ℕ)} {e : Point × Point}
    (he : e ∈ allEdges (unpackState K S)) :
    ∃ l ∈ S, ∃ d ∈ l.zip (l.rotate 1), e = (unpack K d.1, unpack K d.2) := by
  simp only [allEdges, unpackState, edgesOf, List.mem_flatMap, List.mem_map] at he
  obtain ⟨_, ⟨l, hl, rfl⟩, he⟩ := he
  rw [← List.map_rotate, List.zip_map, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  exact ⟨l, hl, d, hd, rfl⟩

/-- An insertion allowed on the packed state is allowed. -/
theorem canInsert_of_canInsertP {K : ℕ} {S : List (List ℕ)} {a b c : ℕ}
    (h : canInsertP K S a b c = true) :
    CanInsert (unpackState K S) (unpack K a) (unpack K b) (unpack K c) := by
  simp only [canInsertP, canInsertAt, force_eq, andCase_eq, orCase_eq, Bool.and_eq_true,
    Bool.or_eq_true] at h
  have hN : vecProd (diff (unpack K b) (unpack K a)) (diff (unpack K c) (unpack K a)) =
      ((sidesPlus (snd a) (trd a) (snd b) (trd b) (snd c) (trd c) : ℤ) -
          sidesPlus (trd a) (snd a) (trd b) (snd b) (trd c) (snd c),
        (sidesPlus (trd a) (fst a) (trd b) (fst b) (trd c) (fst c) : ℤ) -
          sidesPlus (fst a) (trd a) (fst b) (trd b) (fst c) (trd c),
        (sidesPlus (fst a) (snd a) (fst b) (snd b) (fst c) (snd c) : ℤ) -
          sidesPlus (snd a) (fst a) (snd b) (fst b) (snd c) (fst c)) := by
    simp only [sidesPlus_sub, vecProd, diff, unpack, fromNat, sub_sub_sub_cancel_right]
  refine ⟨h.1.elim (fun h' => .inl fun h0 => ?_) fun h' => ?_, fun e he => ?_⟩
  · rw [hN] at h0
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h'
    exact h' (Int.ofNat_inj.1 (sub_eq_zero.1 (congrArg (fun p : Point => p.2.2) h0)))
  · simp only [spansB, orCase_eq, Bool.or_eq_true, decide_eq_true_eq] at h'
    exact h'.elim (fun h' => .inl (vecProd_ne_zero_of_crossNonzero h')) id
  · obtain ⟨l, hl, d, hd, rfl⟩ := exists_of_mem_allEdges he
    have h' := forall_of_allEdgesB h.2 l hl d hd
    rw [apartP] at h'
    cases hb : boxesMeet (triangleBox a b c) (edgeBox d.1 d.2)
    · exact .inl (boxApart_of_boxesMeet hb)
    · rw [hb] at h'
      exact apart_of_nearApart hN h'

theorem component_eq : ∀ (S : List (List ℕ)) (i : ℕ), component S i = S.getD i []
  | [], _ => by simp [component]
  | _ :: _, 0 => rfl
  | _ :: S, i + 1 => component_eq S i

theorem replace_eq (l : List ℕ) : ∀ (S : List (List ℕ)) (i : ℕ), replace l S i = S.set i l
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | m :: S, i + 1 => congrArg (m :: ·) (replace_eq l S i)

/-- A turned list with an entry is a rotation. -/
theorem rotate_of_turned {l m : List ℕ} {a : ℕ} : ∀ {k : ℕ}, turned k l = a :: m →
    l.rotate k = a :: m
  | 0, h => (List.rotate_zero l).trans h
  | _ + 1, h => rotate_of_turn h

/-- A step checked on the packed state is a checked step. -/
theorem applyStep_of_stepP {K : ℕ} {S T : List (List ℕ)} {s : Step} (h : stepP K S s = some T) :
    applyStep (unpackState K S) s = some (unpackState K T) := by
  have hget : ∀ {i k a m}, turned k (component S i) = a :: m →
      ((unpackState K S).getD i []).rotate k = unpack K a :: m.map (unpack K) := by
    intro i k a m h
    have h1 : (unpackState K S).getD i [] = (S.getD i []).map (unpack K) := by
      rw [unpackState, ← List.getD_map (f := List.map (unpack K))]
      rfl
    rw [h1, ← List.map_rotate, ← component_eq, rotate_of_turned h, List.map_cons]
  cases s with
  | insert i k C =>
    simp only [stepP] at h
    split at h
    · rename_i a b l heq
      rw [force_eq, cond_eq_ite] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Option.some.injEq, replace_eq] at h
        have hins := canInsert_of_canInsertP hc.2
        rw [hc.1] at hins
        simp only [applyStep, hget heq, List.map_cons]
        rw [if_pos hins, ← h]
        simp only [unpackState, List.map_set, List.map_cons, hc.1]
      · simp at h
    · simp at h
  | delete i k =>
    simp only [stepP] at h
    split at h
    · rename_i a c b d l heq
      rw [cond_eq_ite] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq, replace_eq] at h hc
        have hins := canInsert_of_canInsertP hc
        have hset : unpackState K (S.set i (a :: b :: d :: l)) = (unpackState K S).set i
            (unpack K a :: unpack K b :: unpack K d :: l.map (unpack K)) := by
          simp only [unpackState, List.map_set, List.map_cons]
        rw [hset] at hins
        simp only [applyStep, hget heq, List.map_cons]
        rw [if_pos hins, ← h, hset]
      · simp at h
    · simp at h

/-- A run checked on packed states is a checked run. -/
theorem eq_some_of_runP {K : ℕ} : ∀ {steps : List Step} {S T : List (List ℕ)},
    runP K steps S = some T → run steps (unpackState K S) = some (unpackState K T)
  | [], _, _, h => by
    simp only [runP, Option.some.injEq] at h
    rw [run, h]
  | s :: steps, S, T, h => by
    simp only [runP] at h
    split at h
    · rename_i U hU
      rw [run, applyStep_of_stepP hU, Option.bind_some]
      exact eq_some_of_runP h
    · simp at h

/-- **A run that passes the test ends at the state.** -/
theorem eq_some_of_runsB (K : ℕ) {steps : List Step} {S T : List (List Point)}
    (h : runsB K steps S T = true) : run steps S = some T := by
  simp only [runsB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hS, h⟩ := h
  split at h
  · rename_i U hU
    rw [decide_eq_true_eq] at h
    rw [← hS, ← h]
    exact eq_some_of_runP hU
  · simp at h

end FurtherNotions.WidePolygons
