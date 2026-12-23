/-
Runs of integer polygons checked on packed coordinates.
-/
import Canon.Lemmas.Knot.PolygonChain.BoolCheck

/-!
# Polygons with packed coordinates

The three coordinates of a point are packed into one natural number, and the six bounds of the box
about an edge into another one.  One subtraction then tells whether a coordinate separates an edge
from a triangle.  Only the few edges near the triangle need another test.

## Main results

* `FurtherProofs.PackedPolygons.isValid_of_validB`: a state is embedded.
* `FurtherProofs.PackedPolygons.eq_some_of_runsB`: a run ends at a state.
-/

open Knot.PolygonChain

namespace FurtherProofs.PackedPolygons

/-- The first coordinate of a packed point. -/
def fst (v : ℕ) : ℕ := Nat.mod v 32768

/-- The second coordinate of a packed point. -/
def snd (v : ℕ) : ℕ := Nat.mod (Nat.div v 32768) 32768

/-- The third coordinate of a packed point. -/
def trd (v : ℕ) : ℕ := Nat.mod (Nat.div v 1073741824) 32768

/-- The point that is packed, translated back by `K`. -/
def unpack (K v : ℕ) : Point := fromNat K (fst v, snd v, trd v)

/-- The point translated by `K` and packed. -/
def pack (K : ℕ) (p : Point) : ℕ :=
  Nat.add (p.1 + K).toNat (Nat.mul 32768
    (Nat.add (p.2.1 + K).toNat (Nat.mul 32768 (p.2.2 + K).toNat)))

/-- The state that is packed. -/
def unpackState (K : ℕ) (S : List (List ℕ)) : List (List Point) := S.map (List.map (unpack K))

/-- The smaller of two numbers. -/
def minNat (a b : ℕ) : ℕ := Nat.sub a (Nat.sub a b)

/-- The larger of two numbers. -/
def maxNat (a b : ℕ) : ℕ := Nat.add a (Nat.sub b a)

/-- A number with six digits of sixteen bits. -/
def digits (a b c d e f : ℕ) : ℕ :=
  Nat.add a (Nat.mul 65536 (Nat.add b (Nat.mul 65536 (Nat.add c (Nat.mul 65536
    (Nat.add d (Nat.mul 65536 (Nat.add e (Nat.mul 65536 f)))))))))

/-- The bounds of an edge, with the highest bit of each digit set. -/
def edgeBox (p q : ℕ) : ℕ :=
  digits (Nat.add 32768 (minNat (fst p) (fst q))) (Nat.add 32768 (minNat (snd p) (snd q)))
    (Nat.add 32768 (minNat (trd p) (trd q))) (Nat.sub 65535 (maxNat (fst p) (fst q)))
    (Nat.sub 65535 (maxNat (snd p) (snd q))) (Nat.sub 65535 (maxNat (trd p) (trd q)))

/-- The bounds of a triangle, opposite to those of an edge. -/
def triangleBox (a b c : ℕ) : ℕ :=
  digits (Nat.succ (maxNat (fst a) (maxNat (fst b) (fst c))))
    (Nat.succ (maxNat (snd a) (maxNat (snd b) (snd c))))
    (Nat.succ (maxNat (trd a) (maxNat (trd b) (trd c))))
    (Nat.sub 32768 (minNat (fst a) (minNat (fst b) (fst c))))
    (Nat.sub 32768 (minNat (snd a) (minNat (snd b) (snd c))))
    (Nat.sub 32768 (minNat (trd a) (minNat (trd b) (trd c))))

/-- No coordinate separates an edge from a triangle. -/
def boxesMeet (t e : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.sub e t) 39614685729265488887849975808) 0

/-- The value `p` is extreme among `a`, `b`, `c` and `q`, and `q` differs from it. -/
def extremeNat (a b c p q : ℕ) : Bool :=
  orCase (andCase (Nat.ble a p) (andCase (Nat.ble b p) (andCase (Nat.ble c p) (Nat.blt p q))))
    (andCase (Nat.ble p a) (andCase (Nat.ble p b) (andCase (Nat.ble p c) (Nat.blt q p))))

/-- The end `p` of an edge is an end of the base, and a coordinate separates the rest. -/
def endApart (a b c p q : ℕ) : Bool :=
  andCase (orCase (Nat.beq p a) (Nat.beq p b))
    (orCase (extremeNat (fst a) (fst b) (fst c) (fst p) (fst q))
      (orCase (extremeNat (snd a) (snd b) (snd c) (snd p) (snd q))
        (extremeNat (trd a) (trd b) (trd c) (trd p) (trd q))))

/-- The plane of a triangle separates it from an edge. -/
def planeApart (a b c p q : ℕ) : Bool :=
  separatedByCross (fst a) (snd a) (trd a) (fst b) (snd b) (trd b) (fst a) (snd a) (trd a)
    (fst c) (snd c) (trd c) (fst a) (snd a) (trd a) (fst b) (snd b) (trd b) (fst c) (snd c) (trd c)
    (fst p) (snd p) (trd p) (fst q) (snd q) (trd q)

/-- A test for the edges near a triangle. -/
def nearApart (K a b c p q : ℕ) : Bool :=
  orCase (endApart a b c p q) (orCase (endApart a b c q p) (orCase (planeApart a b c p q)
    (crossApart K (fst a) (snd a) (trd a) (fst b) (snd b) (trd b) (fst c) (snd c) (trd c)
      (fst p) (snd p) (trd p) (fst q) (snd q) (trd q))))

/-- An edge is apart from a triangle. -/
def apartP (K a b c p q : ℕ) : Bool :=
  Bool.casesOn (boxesMeet (triangleBox a b c) (edgeBox p q)) true (nearApart K a b c p q)

/-- The edges from `p` along `l` and back to `v` pass the test. -/
def allAlong (f : ℕ → ℕ → Bool) (v : ℕ) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun p => f p v)
    (fun q _ ih p => Bool.casesOn (f p q) false (ih q)) l

/-- The edges of a closed polygon pass the test. -/
def allRound (f : ℕ → ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun v l _ => allAlong f v l v) l

/-- The edges of a state pass the test. -/
def allEdgesB (f : ℕ → ℕ → Bool) (S : List (List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun l _ ih => Bool.casesOn (allRound f l) false ih) S

/-- The number is in the list. -/
def memB (a : ℕ) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun b _ ih => Bool.casesOn (Nat.beq a b) ih true) l

/-- No number is repeated. -/
def nodupB (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a l ih => Bool.casesOn (memB a l) ih false) l

/-- The state is embedded. -/
def validB (K : ℕ) (S : List (List Point)) : Bool :=
  let T := S.map (List.map (pack K))
  decide (unpackState K T = S) && decide (∀ l ∈ S, 3 ≤ l.length) && nodupB T.flatten &&
    allEdgesB (fun a b => allEdgesB (apartP K a b b) T) T

/-- The reversed first list in front of the second one. -/
def revOnto (r l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun l => l) (fun a _ ih l => ih (a :: l)) r l

/-- The first list in front of the second one. -/
def onto (l m : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) m (fun a _ ih => a :: ih) l

/-- The list with its first `k` entries at the end, or nothing if it is too short. -/
def turn (k : ℕ) (l : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun r l => onto l (revOnto r []))
    (fun _ ih r l => List.rec (motive := fun _ => List ℕ) [] (fun a l _ => ih (a :: r) l) l) k [] l

/-- The vertex `c` may be put into the edge from `a` to `b`. -/
def canInsertP (K : ℕ) (S : List (List ℕ)) (a b c : ℕ) : Bool :=
  andCase (spansB K (fst a, snd a, trd a) (fst b, snd b, trd b) (fst c, snd c, trd c))
    (allEdgesB (apartP K a b c) S)

/-- A checked step of a packed state. -/
def stepP (K : ℕ) (S : List (List ℕ)) : Step → Option (List (List ℕ))
  | .insert i k C =>
    match turn k (S.getD i []) with
    | a :: b :: l =>
      bif decide (unpack K (pack K C) = C) && canInsertP K S a b (pack K C) then
        some (S.set i (a :: pack K C :: b :: l))
      else none
    | _ => none
  | .delete i k =>
    match turn k (S.getD i []) with
    | a :: c :: b :: d :: l =>
      bif canInsertP K (S.set i (a :: b :: d :: l)) a b c then some (S.set i (a :: b :: d :: l))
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

/-- A digit without its highest bit does not meet the highest bits. -/
theorem land_digit {f : ℕ} (hf : f < 32768) (n g : ℕ) :
    (f + 65536 * n) &&& (32768 + 65536 * g) = 65536 * (n &&& g) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 : f + 65536 * n = 2 ^ 16 * n + f := by ring
  have h2 : 32768 + 65536 * g = 2 ^ 16 * g + 32768 := by ring
  have h3 : 65536 * (n &&& g) = 2 ^ 16 * (n &&& g) + 0 := by ring
  rw [Nat.testBit_and, h1, h2, h3, Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ (by omega)]
  split
  · by_cases hi : i = 15
    · subst hi
      rw [Nat.testBit_lt_two_pow (by omega)]
      simp
    · have : Nat.testBit 32768 i = false := by
        rw [show 32768 = 2 ^ 15 by norm_num, Nat.testBit_two_pow_of_ne (Ne.symm hi)]
      rw [this]
      simp
  · simp

/-- If two numbers meet, no digit of the second exceeds that of the first by the highest bit. -/
theorem exists_le_of_boxesMeet {t₁ t₂ t₃ t₄ t₅ t₆ u₁ u₂ u₃ u₄ u₅ u₆ : ℕ} (h₁ : t₁ ≤ u₁)
    (h₂ : t₂ ≤ u₂) (h₃ : t₃ ≤ u₃) (h₄ : t₄ ≤ u₄) (h₅ : t₅ ≤ u₅) (h₆ : t₆ ≤ u₆)
    (h : boxesMeet (digits t₁ t₂ t₃ t₄ t₅ t₆) (digits u₁ u₂ u₃ u₄ u₅ u₆) = false) :
    32768 + t₁ ≤ u₁ ∨ 32768 + t₂ ≤ u₂ ∨ 32768 + t₃ ≤ u₃ ∨ 32768 + t₄ ≤ u₄ ∨ 32768 + t₅ ≤ u₅ ∨
      32768 + t₆ ≤ u₆ := by
  by_contra! hc
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := hc
  refine Bool.false_ne_true (h.symm.trans ?_)
  rw [boxesMeet, Nat.beq_eq]
  have hsub : Nat.sub (digits u₁ u₂ u₃ u₄ u₅ u₆) (digits t₁ t₂ t₃ t₄ t₅ t₆) =
      (u₁ - t₁) + 65536 * ((u₂ - t₂) + 65536 * ((u₃ - t₃) + 65536 * ((u₄ - t₄) +
        65536 * ((u₅ - t₅) + 65536 * ((u₆ - t₆) + 65536 * 0))))) := by
    simp only [digits, Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
    omega
  have hg : 39614685729265488887849975808 = 32768 + 65536 * (32768 + 65536 * (32768 + 65536 *
      (32768 + 65536 * (32768 + 65536 * (32768 + 65536 * 0))))) := by norm_num
  rw [hsub, hg]
  change _ &&& _ = 0
  rw [land_digit (by omega), land_digit (by omega), land_digit (by omega), land_digit (by omega),
    land_digit (by omega), land_digit (by omega)]
  simp

theorem minNat_eq (a b : ℕ) : minNat a b = min a b := by
  simp only [minNat, Nat.sub_eq]
  omega

theorem maxNat_eq (a b : ℕ) : maxNat a b = max a b := by
  simp only [maxNat, Nat.sub_eq, Nat.add_eq]
  omega

theorem fst_lt (v : ℕ) : fst v < 32768 := Nat.mod_lt _ (by norm_num)

theorem snd_lt (v : ℕ) : snd v < 32768 := Nat.mod_lt _ (by norm_num)

theorem trd_lt (v : ℕ) : trd v < 32768 := Nat.mod_lt _ (by norm_num)

/-- Numbers on both sides of a gap are beside each other. -/
theorem besideNat_of_lt {a b c p q : ℕ} (h : max a (max b c) < min p q ∨
    max p q < min a (min b c)) : besideNat a b c p q = true := by
  simp only [besideNat, andCase_eq]
  rcases h with h | h
  · have h' : ∀ {x y : ℕ}, x < y → Nat.blt x y = true := fun h => Nat.blt_eq.mpr h
    rw [h' (by omega : a < p), h' (by omega : b < p), h' (by omega : c < p), h' (by omega : a < q),
      h' (by omega : b < q), h' (by omega : c < q)]
    rfl
  · have h' : ∀ {x y : ℕ}, x < y → Nat.blt x y = true := fun h => Nat.blt_eq.mpr h
    have h0 : Nat.blt a p = false := by
      rw [← Bool.not_eq_true, Nat.blt_eq]
      omega
    rw [h0, h' (by omega : p < a), h' (by omega : p < b), h' (by omega : p < c),
      h' (by omega : q < a), h' (by omega : q < b), h' (by omega : q < c)]
    rfl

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

/-- An extreme number has an extreme value after the translation. -/
theorem extremeNat_iff (K : ℕ) {a b c p q : ℕ} : extremeNat a b c p q = true ↔
    (((a : ℤ) - K ≤ p - K ∧ (b : ℤ) - K ≤ p - K ∧ (c : ℤ) - K ≤ p - K ∧ (p : ℤ) - K < q - K) ∨
      ((p : ℤ) - K ≤ a - K ∧ (p : ℤ) - K ≤ b - K ∧ (p : ℤ) - K ≤ c - K ∧ (q : ℤ) - K < p - K)) := by
  simp only [extremeNat, andCase_eq, orCase_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
    Nat.blt_eq]
  omega

/-- An end of the edge on the base of the triangle, with a coordinate that separates the rest. -/
theorem exists_coordinate_of_endApart {K a b c p q : ℕ} (h : endApart a b c p q = true) :
    (unpack K p = unpack K a ∨ unpack K p = unpack K b) ∧
      ∃ w ∈ [((1, 0, 0) : Point), (0, 1, 0), (0, 0, 1)],
        (dot w (unpack K a) ≤ dot w (unpack K p) ∧ dot w (unpack K b) ≤ dot w (unpack K p) ∧
          dot w (unpack K c) ≤ dot w (unpack K p) ∧ dot w (unpack K p) < dot w (unpack K q)) ∨
        (dot w (unpack K p) ≤ dot w (unpack K a) ∧ dot w (unpack K p) ≤ dot w (unpack K b) ∧
          dot w (unpack K p) ≤ dot w (unpack K c) ∧ dot w (unpack K q) < dot w (unpack K p)) := by
  simp only [endApart, andCase_eq, orCase_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
    extremeNat_iff K] at h
  refine ⟨h.1.imp (congrArg _) (congrArg _), ?_⟩
  rcases h.2 with h | h | h
  · exact ⟨(1, 0, 0), by simp, by simpa [dot, unpack, fromNat] using h⟩
  · exact ⟨(0, 1, 0), by simp, by simpa [dot, unpack, fromNat] using h⟩
  · exact ⟨(0, 0, 1), by simp, by simpa [dot, unpack, fromNat] using h⟩

/-- An edge that passes the test is apart from the triangle. -/
theorem apart_of_apartP {K a b c p q : ℕ} (h : apartP K a b c p q = true) :
    Apart (unpack K a) (unpack K b) (unpack K c) (unpack K p) (unpack K q) := by
  have hmem : ∀ {A B C P Q w : Point}, w ∈ [((1, 0, 0) : Point), (0, 1, 0), (0, 0, 1)] →
      w ∈ candidates A B C P Q := fun {A B C P Q w} hw => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> simp [candidates]
  rw [apartP] at h
  cases hb : boxesMeet (triangleBox a b c) (edgeBox p q)
  · exact .inl (boxApart_of_boxesMeet hb)
  · rw [hb] at h
    simp only [nearApart, orCase_eq, Bool.or_eq_true] at h
    rcases h with h | h | h | h
    · obtain ⟨hp, w, hw, h⟩ := exists_coordinate_of_endApart (K := K) h
      exact .inr (.inr ⟨w, hmem hw, .inr (.inl ⟨hp, h⟩)⟩)
    · obtain ⟨hq, w, hw, h⟩ := exists_coordinate_of_endApart (K := K) h
      exact .inr (.inr ⟨w, hmem hw, .inr (.inr ⟨hq, h⟩)⟩)
    · exact .inr (.inr ⟨_, List.mem_cons_self, separatedBy_of_separatedByCross h⟩)
    · refine apart_of_apartB ?_
      simp only [apartB, orCase_eq, Bool.or_eq_true]
      exact .inr (.inr (.inr h))

/-- The edges along a list that pass the test. -/
theorem forall_of_allAlong {f : ℕ → ℕ → Bool} {v : ℕ} : ∀ {l : List ℕ} {p : ℕ},
    allAlong f v l p = true → ∀ e ∈ (p :: l).zip (l ++ [v]), f e.1 e.2 = true
  | [], p, h => by simpa [allAlong] using h
  | q :: l, p, h => by
    have h' : f p q = true ∧ allAlong f v l q = true := by
      change Bool.casesOn (f p q) false (allAlong f v l q) = true at h
      cases hf : f p q <;> simp_all
    exact List.forall_mem_cons.2 ⟨h'.1, forall_of_allAlong h'.2⟩

/-- The edges of a state that pass the test. -/
theorem forall_of_allEdgesB {f : ℕ → ℕ → Bool} : ∀ {S : List (List ℕ)}, allEdgesB f S = true →
    ∀ l ∈ S, ∀ e ∈ l.zip (l.rotate 1), f e.1 e.2 = true
  | [], _ => by simp
  | l :: S, h => by
    have h' : allRound f l = true ∧ allEdgesB f S = true := by
      change Bool.casesOn (allRound f l) false (allEdgesB f S) = true at h
      cases hf : allRound f l <;> simp_all
    refine List.forall_mem_cons.2 ⟨?_, forall_of_allEdgesB h'.2⟩
    cases l with
    | nil => simp
    | cons v l =>
      rw [List.rotate_cons_succ, List.rotate_zero]
      exact forall_of_allAlong h'.1

/-- The edges of the state that is packed. -/
theorem exists_of_mem_allEdges {K : ℕ} {S : List (List ℕ)} {e : Point × Point}
    (he : e ∈ allEdges (unpackState K S)) :
    ∃ l ∈ S, ∃ d ∈ l.zip (l.rotate 1), e = (unpack K d.1, unpack K d.2) := by
  simp only [allEdges, unpackState, edgesOf, List.mem_flatMap, List.mem_map] at he
  obtain ⟨_, ⟨l, hl, rfl⟩, he⟩ := he
  rw [← List.map_rotate, List.zip_map, List.mem_map] at he
  obtain ⟨d, hd, rfl⟩ := he
  exact ⟨l, hl, d, hd, rfl⟩

theorem mem_of_memB {a : ℕ} : ∀ {l : List ℕ}, a ∈ l → memB a l = true
  | b :: l, h => by
    change Bool.casesOn (Nat.beq a b) (memB a l) true = true
    cases hb : Nat.beq a b
    · exact mem_of_memB ((List.mem_cons.1 h).resolve_left fun e => by simp [e] at hb)
    · rfl

theorem nodup_of_nodupB : ∀ {l : List ℕ}, nodupB l = true → l.Nodup
  | [], _ => .nil
  | a :: l, h => by
    change Bool.casesOn (memB a l) (nodupB l) false = true at h
    cases ha : memB a l
    · rw [ha] at h
      exact List.nodup_cons.2 ⟨fun hm => by simp [mem_of_memB hm] at ha, nodup_of_nodupB h⟩
    · simp [ha] at h

/-- **A state that passes the test is embedded.** -/
theorem isValid_of_validB (K : ℕ) {S : List (List Point)} (h : validB K S = true) : IsValid S := by
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hS, hl⟩, hn⟩, he⟩ := h
  set T := S.map (List.map (pack K)) with hT
  refine ⟨hl, ?_, fun e h e' h' => ?_⟩
  · refine List.Nodup.of_map (pack K) ?_
    rw [List.map_flatten]
    exact nodup_of_nodupB hn
  · rw [← hS] at h h'
    obtain ⟨l, hl, d, hd, rfl⟩ := exists_of_mem_allEdges h
    obtain ⟨l', hl', d', hd', rfl⟩ := exists_of_mem_allEdges h'
    exact apart_of_apartP (forall_of_allEdgesB (forall_of_allEdgesB he l hl d hd) l' hl' d' hd')

theorem revOnto_eq : ∀ r l : List ℕ, revOnto r l = r.reverse ++ l
  | [], _ => rfl
  | a :: r, l => (revOnto_eq r (a :: l)).trans (by simp)

theorem onto_eq : ∀ l m : List ℕ, onto l m = l ++ m
  | [], _ => rfl
  | a :: l, m => congrArg (a :: ·) (onto_eq l m)

/-- A turned list with an entry is a rotation. -/
theorem rotate_of_turn {k : ℕ} {l m : List ℕ} {a : ℕ} (h : turn k l = a :: m) :
    l.rotate k = a :: m := by
  have key : ∀ (k : ℕ) (r l : List ℕ),
      Nat.rec (motive := fun _ => List ℕ → List ℕ → List ℕ) (fun r l => onto l (revOnto r []))
        (fun _ ih r l => List.rec (motive := fun _ => List ℕ) [] (fun a l _ => ih (a :: r) l) l)
        k r l = a :: m → (l ++ r.reverse).rotate k = a :: m := by
    intro k
    induction k with
    | zero =>
      intro r l h
      rw [← h, List.rotate_zero]
      exact ((onto_eq _ _).trans (by rw [revOnto_eq, List.append_nil])).symm
    | succ k ih =>
      intro r l h
      cases l with
      | nil => simp at h
      | cons b l =>
        rw [List.cons_append, List.rotate_cons_succ]
        simpa using ih (b :: r) l h
  simpa using key k [] l h

/-- An insertion allowed on the packed state is allowed. -/
theorem canInsert_of_canInsertP {K : ℕ} {S : List (List ℕ)} {a b c : ℕ}
    (h : canInsertP K S a b c = true) :
    CanInsert (unpackState K S) (unpack K a) (unpack K b) (unpack K c) := by
  simp only [canInsertP, spansB, andCase_eq, orCase_eq, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at h
  refine ⟨h.1.elim (fun h' => .inl (vecProd_ne_zero_of_crossNonzero h')) id, fun e he => ?_⟩
  obtain ⟨l, hl, d, hd, rfl⟩ := exists_of_mem_allEdges he
  exact apart_of_apartP (forall_of_allEdgesB h.2 l hl d hd)

/-- A step checked on the packed state is a checked step. -/
theorem applyStep_of_stepP {K : ℕ} {S T : List (List ℕ)} {s : Step} (h : stepP K S s = some T) :
    applyStep (unpackState K S) s = some (unpackState K T) := by
  have hget : ∀ {i k a m}, turn k (S.getD i []) = a :: m →
      ((unpackState K S).getD i []).rotate k = unpack K a :: m.map (unpack K) := by
    intro i k a m h
    have h1 : (unpackState K S).getD i [] = (S.getD i []).map (unpack K) := by
      rw [unpackState, ← List.getD_map (f := List.map (unpack K))]
      rfl
    rw [h1, ← List.map_rotate, rotate_of_turn h, List.map_cons]
  cases s with
  | insert i k C =>
    simp only [stepP] at h
    split at h
    · rename_i a b l heq
      rw [cond_eq_ite] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Option.some.injEq] at h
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
        simp only [Option.some.injEq] at h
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

end FurtherProofs.PackedPolygons
