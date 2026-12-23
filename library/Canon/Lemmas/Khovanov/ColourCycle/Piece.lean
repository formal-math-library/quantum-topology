/-
Reduced chains of tangles in colour coordinates, glued two by two.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Coefficient

/-!
# Pieces of a diagram with reduced chains

A piece is a list of crossings; the crossing `c` has the points `2 c` and `2 c + 1`.  A layer lists
generators of a reduced complex of the piece: each has a pairing of the points of the piece, a
height, a degree, its expansion in products of generators of two smaller pieces and its boundary.
`KhovanovB.ColourCycle.IsPiece` says that the expanded generators satisfy Lee's local equation
with these boundaries and have these degrees; a check on numbers shows that the union of two
pieces is again a piece.

* `KhovanovB.ColourCycle.isPiece_leaf`: a single crossing.
* `KhovanovB.ColourCycle.isPiece_node`: the union of two pieces.
-/

namespace KhovanovB

namespace ColourCycle

open Equiv

/-- A property of all entries of a list. -/
def allOf {β : Type} (f : β → Bool) (l : List β) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => Bool.rec false ih (f a)) l

/-- The property holds of every entry. -/
theorem allOf_eq_true {β : Type} {f : β → Bool} {l : List β} :
    allOf f l = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp [show allOf f [] = true from rfl]
  | cons a l ih =>
    rw [show allOf f (a :: l) = Bool.rec (motive := fun _ => Bool) false (allOf f l) (f a) from rfl,
      List.forall_mem_cons, ← ih]
    cases f a <;> simp

/-- The end of the pair at `x` in a table, or `x` itself. -/
def follow (l : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) x (fun q _ ih => Bool.rec ih q.2 (Nat.beq q.1 x)) l

/-- The end of the pair at `x` in a longer table. -/
theorem follow_cons (q : ℕ × ℕ) (l : List (ℕ × ℕ)) (x : ℕ) :
    follow (q :: l) x = if q.1 = x then q.2 else follow l x := by
  show Bool.rec (motive := fun _ => ℕ) (follow l x) q.2 (Nat.beq q.1 x) = _
  split_ifs with h
  · rw [h, Nat.beq_refl]
  · cases hb : Nat.beq q.1 x
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- A table moves only its first entries. -/
theorem follow_eq_self : ∀ {l : List (ℕ × ℕ)} {x : ℕ}, (∀ q ∈ l, q.1 ≠ x) → follow l x = x := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons q l ih =>
    intro x h
    rw [follow_cons, if_neg (h q List.mem_cons_self),
      ih fun r hr => h r (List.mem_cons_of_mem _ hr)]

/-- The transposition of a pair applied to a number. -/
def swapStep (q : ℕ × ℕ) (r : ℕ) : ℕ :=
  Bool.rec (Bool.rec r q.1 (Nat.beq r q.2)) q.2 (Nat.beq r q.1)

/-- The transpositions of a list, applied to a number, the last one first. -/
def swaps (l : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) x (fun q _ ih => force ih (swapStep q)) l

/-- The transpositions of a longer list. -/
theorem swaps_cons (q : ℕ × ℕ) (l : List (ℕ × ℕ)) (x : ℕ) :
    swaps (q :: l) x =
      if swaps l x = q.1 then q.2 else if swaps l x = q.2 then q.1 else swaps l x := by
  show force (swaps l x) (swapStep q) = _
  rw [force_eq]
  unfold swapStep
  split_ifs with h1 h2
  · rw [h1, Nat.beq_refl]
  · rw [h2, Nat.beq_refl]
    cases hb : Nat.beq q.2 q.1
    · rfl
    · exact absurd (h2.trans (Nat.eq_of_beq_eq_true hb)) h1
  · cases hb : Nat.beq (swaps l x) q.1
    · cases hc : Nat.beq (swaps l x) q.2
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hc) h2
    · exact absurd (Nat.eq_of_beq_eq_true hb) h1

/-- A number outside all transpositions is fixed. -/
theorem swaps_eq_self : ∀ {l : List (ℕ × ℕ)} {x : ℕ}, (∀ q ∈ l, q.1 ≠ x ∧ q.2 ≠ x) →
    swaps l x = x := by
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons q l ih =>
    intro x h
    rw [swaps_cons, ih fun r hr => h r (List.mem_cons_of_mem _ hr),
      if_neg (h q List.mem_cons_self).1.symm, if_neg (h q List.mem_cons_self).2.symm]

/-- The transpositions of points of one colour keep the colour. -/
theorem colour_swaps {k : ℕ → Bool} : ∀ {l : List (ℕ × ℕ)}, (∀ q ∈ l, k q.1 = k q.2) →
    ∀ x, k (swaps l x) = k x := by
  intro l
  induction l with
  | nil => exact fun _ _ => rfl
  | cons q l ih =>
    intro h x
    have hq := h q List.mem_cons_self
    have h1 := ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) x
    rw [swaps_cons]
    split_ifs with e1 e2
    · rw [← h1, e1, hq]
    · rw [← h1, e2, hq]
    · exact h1

/-- The transpositions turn one table into the other. -/
def Carries (t : List (ℕ × ℕ)) (fl : List (ℕ × ℕ)) (t' : List (ℕ × ℕ)) : Prop :=
  ∀ x, follow t' x = follow t (swaps fl x)

/-- The check that transpositions turn one table into the other. -/
def carriesBool (t : List (ℕ × ℕ)) (fl : List (ℕ × ℕ)) (t' : List (ℕ × ℕ)) : Bool :=
  allOf (fun q => Nat.beq (follow t' q.1) (follow t (swaps fl q.1))) t &&
    (allOf (fun q => Nat.beq (follow t' q.1) (follow t (swaps fl q.1))) t' &&
      (allOf (fun q => Nat.beq (follow t' q.1) (follow t (swaps fl q.1))) fl &&
        allOf (fun q => Nat.beq (follow t' q.2) (follow t (swaps fl q.2))) fl))

/-- The check is sound. -/
theorem carries_of_carriesBool {t fl t' : List (ℕ × ℕ)} (h : carriesBool t fl t' = true) :
    Carries t fl t' := by
  intro x
  simp only [carriesBool, Bool.and_eq_true, allOf_eq_true, Nat.beq_eq] at h
  by_cases hx : (∃ q ∈ t, q.1 = x) ∨ (∃ q ∈ t', q.1 = x) ∨ (∃ q ∈ fl, q.1 = x) ∨ ∃ q ∈ fl, q.2 = x
  · obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hx
    · exact h.1 q hq
    · exact h.2.1 q hq
    · exact h.2.2.1 q hq
    · exact h.2.2.2 q hq
  · simp only [not_or, not_exists, not_and] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    rw [follow_eq_self h2, swaps_eq_self fun q hq => ⟨h3 q hq, h4 q hq⟩, follow_eq_self h1]

/-- A colouring constant on the pairs of a table. -/
def TableInvariant (t : List (ℕ × ℕ)) (k : ℕ → Bool) : Prop :=
  ∀ x, k (follow t x) = k x

/-- A nonzero coefficient carries invariance from one table to the other. -/
theorem TableInvariant.of_carries {t t' : List (ℕ × ℕ)} {E : Coefficient} {k : ℕ → Bool}
    (h : TableInvariant t k) (hc : Carries t E.flips t') (hE : E.value k ≠ 0) :
    TableInvariant t' k := fun x => by
  rw [hc x, h, colour_swaps (fun q hq => Coefficient.eq_of_value_ne_zero hE hq)]

/-- A generator: its pairing, height, degree, expansion and boundary. -/
structure Generator where
  /-- The pairing of the points: each pair sends a point to another. -/
  tab : List (ℕ × ℕ)
  /-- The number of 1-smoothed crossings. -/
  ones : ℕ
  /-- The degree. -/
  deg : ℤ
  /-- The expansion in products of generators of the two halves. -/
  inc : List (ℕ × ℕ × Coefficient)
  /-- The boundary. -/
  bd : List (ℕ × Coefficient)

/-- The generator with nothing in it. -/
def blankGenerator : Generator := ⟨[], 0, 0, [], []⟩

/-- A binary tree of generators indexed by the bits of a number. -/
inductive GeneratorStore where
  /-- One generator. -/
  | tip (g : Generator)
  /-- The even and the odd numbers. -/
  | fork (even odd : GeneratorStore)

/-- The generator at a number. -/
def GeneratorStore.get : GeneratorStore → ℕ → Generator
  | .tip g, _ => g
  | .fork l r, i => Bool.rec (r.get (Nat.div i 2)) (l.get (Nat.div i 2)) (Nat.beq (Nat.mod i 2) 0)

/-- The generators of a reduced complex of a piece. -/
structure Layer where
  /-- The number of generators. -/
  size : ℕ
  /-- The generators below this number satisfy the equation. -/
  checked : ℕ
  /-- The denominator of the boundary. -/
  delta : ℤ
  /-- The generators. -/
  store : GeneratorStore

/-- The generator of a layer at a number. -/
def Layer.gen (T : Layer) (g : ℕ) : Generator :=
  Bool.rec blankGenerator (T.store.get g) (Nat.blt g T.size)

/-- A number beyond the size has the blank generator. -/
theorem Layer.gen_of_le {T : Layer} {g : ℕ} (h : T.size ≤ g) : T.gen g = blankGenerator := by
  unfold Layer.gen
  cases hb : Nat.blt g T.size
  · rfl
  · exact absurd (Nat.blt_eq ▸ hb : g < T.size) (by omega)

/-- The points of a list of crossings. -/
def crossingPoints (L : List ℕ) : List ℕ :=
  L.flatMap fun c => [2 * c, 2 * c + 1]

/-- The crossing of a point is half of it. -/
theorem mem_crossingPoints {L : List ℕ} {x : ℕ} : x ∈ crossingPoints L ↔ x / 2 ∈ L := by
  simp only [crossingPoints, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨c, hc, h | h⟩
    · rwa [show x / 2 = c by omega]
    · rwa [show x / 2 = c by omega]
  · exact fun h => ⟨x / 2, h, by omega⟩

variable (N : ℕ) [NeZero N]

/-- A number as a point. -/
def point (x : ℕ) : Fin N := Fin.ofNat N x

variable {N}

/-- Different numbers below `N` are different points. -/
theorem point_injective {x y : ℕ} (hx : x < N) (hy : y < N) (h : point N x = point N y) :
    x = y := by
  simpa [point, Fin.ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using congrArg Fin.val h

/-- A colouring of the points read at numbers. -/
def onNumbers (κ : Fin N → Bool) (x : ℕ) : Bool := κ (point N x)

/-- The product of the transpositions of a list. -/
def swapsPerm (N : ℕ) [NeZero N] (l : List (ℕ × ℕ)) : Perm (Fin N) :=
  (l.map fun q => swap (point N q.1) (point N q.2)).prod

/-- The product of transpositions of numbers below `N`. -/
theorem swapsPerm_point : ∀ {l : List (ℕ × ℕ)}, (∀ q ∈ l, q.1 < N ∧ q.2 < N) → ∀ {x}, x < N →
    swapsPerm N l (point N x) = point N (swaps l x) ∧ swaps l x < N := by
  intro l
  induction l with
  | nil => exact fun _ x hx => ⟨rfl, hx⟩
  | cons q l ih =>
    intro h x hx
    obtain ⟨h1, h2⟩ := h q List.mem_cons_self
    obtain ⟨h3, h4⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) hx
    have e : swapsPerm N (q :: l) (point N x) =
        swap (point N q.1) (point N q.2) (swapsPerm N l (point N x)) := by
      simp [swapsPerm, Perm.mul_apply]
    rw [e, h3, swaps_cons]
    split_ifs with e1 e2
    · rw [e1, swap_apply_left]
      exact ⟨rfl, h2⟩
    · rw [e2, swap_apply_right]
      exact ⟨rfl, h1⟩
    · rw [swap_apply_of_ne_of_ne (fun e => e1 (point_injective h4 h1 e))
        (fun e => e2 (point_injective h4 h2 e))]
      exact ⟨rfl, h4⟩

/-- The chains of the transpositions lower the degree by their number. -/
theorem flips_mul_mem_fil : ∀ {l : List (ℕ × ℕ)},
    (∀ q ∈ l, point N q.1 ≠ point N q.2) → ∀ {e : Perm (Fin N)} {M : ℤ}
    {v : (Fin N → Bool) → ℂ}, v ∈ Fil e M →
    (fun κ => (l.map (pairValue (onNumbers κ))).prod * v κ) ∈
      Fil (e * swapsPerm N l) (M - l.length) := by
  intro l
  induction l with
  | nil =>
    intro _ e M v hv
    simpa [swapsPerm] using hv
  | cons q l ih =>
    intro h e M v hv
    have h1 := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      (flip_mem_fil hv (h q List.mem_cons_self))
    have e1 : e * swapsPerm N (q :: l) =
        e * swap (point N q.1) (point N q.2) * swapsPerm N l := by
      simp [swapsPerm, mul_assoc]
    have e2 : M - ((q :: l).length : ℤ) = M - 1 - (l.length : ℤ) := by
      rw [List.length_cons]
      push_cast
      ring
    rw [e1, e2]
    convert h1 using 1
    funext κ
    rw [List.map_cons, List.prod_cons]
    show pairValue (onNumbers κ) q * _ * v κ = _ * (pairValue (onNumbers κ) q * v κ)
    ring

/-- A coefficient lowers the degree by its saddles and twice its monomials. -/
theorem coefficient_mul_mem_fil {E : Coefficient} {d : ℤ}
    (hd : ∀ t ∈ E.terms, (E.flips.length : ℤ) + 2 * t.2.length ≤ d)
    (hne : ∀ q ∈ E.flips, point N q.1 ≠ point N q.2) {e : Perm (Fin N)} {M : ℤ}
    {v : (Fin N → Bool) → ℂ} (hv : v ∈ Fil e M) :
    (fun κ => E.value (onNumbers κ) * v κ) ∈ Fil (e * swapsPerm N E.flips) (M - d) := by
  obtain ⟨fl, ts⟩ := E
  simp only [Coefficient.value] at hd ⊢
  induction ts with
  | nil =>
    convert (Fil (e * swapsPerm N fl) (M - d)).zero_mem using 1
    funext κ
    simp
  | cons t ts ih =>
    have h1 := flips_mul_mem_fil hne (mon_mul_mem_fil hv (t.2.map (point N)))
    have h2 := ih (fun r hr => hd r (List.mem_cons_of_mem _ hr)) hne
    have h3 : M - d ≤ M - 2 * ((t.2.map (point N)).length : ℤ) - (fl.length : ℤ) := by
      have h4 : (fl.length : ℤ) + 2 * t.2.length ≤ d := hd t List.mem_cons_self
      rw [List.length_map]
      omega
    convert (Fil _ _).add_mem ((Fil _ _).smul_mem (t.1 : ℂ) (fil_antitone _ h3 h1)) h2 using 1
    funext κ
    have hm : mon (t.2.map (point N)) κ = monValue (onNumbers κ) t.2 := by
      simp [mon, monValue, onNumbers, List.map_map, Function.comp_def]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.map_cons, List.sum_cons, hm]
    ring

/-- The signed sum over the 1-smoothed crossings of a list of their saddle factors times a value at
the state with that crossing changed back. -/
noncomputable def edgeSum (k : ℕ → Bool) : List ℕ → (ℕ → Bool) → ((ℕ → Bool) → ℂ) → ℂ
  | [], _, _ => 0
  | c :: L, s, F =>
    (if s c then pairValue k (2 * c, 2 * c + 1) * F (Function.update s c false) else 0) +
      (if s c then -1 else 1) * edgeSum k L s F

/-- The sum of a concatenation. -/
theorem edgeSum_append (k : ℕ → Bool) (s : ℕ → Bool) (F : (ℕ → Bool) → ℂ) :
    ∀ L L' : List ℕ, edgeSum k (L ++ L') s F =
      edgeSum k L s F + (-1) ^ L.countP s * edgeSum k L' s F := by
  intro L L'
  induction L with
  | nil => simp [edgeSum]
  | cons c L ih =>
    simp only [List.cons_append, edgeSum, ih]
    cases h : s c
    · simp [h]
    · simp [h, pow_succ]
      ring

/-- The sum sees a value only at the changed states. -/
theorem edgeSum_congr (k : ℕ → Bool) (s : ℕ → Bool) {F G : (ℕ → Bool) → ℂ} :
    ∀ {L : List ℕ}, (∀ c ∈ L, F (Function.update s c false) = G (Function.update s c false)) →
      edgeSum k L s F = edgeSum k L s G := by
  intro L
  induction L with
  | nil => exact fun _ => rfl
  | cons c L ih =>
    intro h
    simp only [edgeSum, h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- The sum is additive. -/
theorem edgeSum_add (k : ℕ → Bool) (s : ℕ → Bool) (F G : (ℕ → Bool) → ℂ) : ∀ L : List ℕ,
    edgeSum k L s (fun s' => F s' + G s') = edgeSum k L s F + edgeSum k L s G := by
  intro L
  induction L with
  | nil => simp [edgeSum]
  | cons c L ih =>
    simp only [edgeSum, ih]
    split_ifs <;> ring

/-- The sum is linear. -/
theorem edgeSum_list_sum {β : Type*} (k : ℕ → Bool) (s : ℕ → Bool) (F : β → (ℕ → Bool) → ℂ)
    (L : List ℕ) : ∀ r : List β,
    edgeSum k L s (fun s' => (r.map fun t => F t s').sum) =
      (r.map fun t => edgeSum k L s (F t)).sum := by
  intro r
  induction r with
  | nil =>
    induction L with
    | nil => simp [edgeSum]
    | cons c L ih => simp only [edgeSum, ih]; simp
  | cons t r ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [edgeSum_add, ih]

/-- The sum of multiples. -/
theorem edgeSum_mul (k : ℕ → Bool) (s : ℕ → Bool) (a : ℂ) (F : (ℕ → Bool) → ℂ) : ∀ L : List ℕ,
    edgeSum k L s (fun s' => a * F s') = a * edgeSum k L s F := by
  intro L
  induction L with
  | nil => simp [edgeSum]
  | cons c L ih =>
    simp only [edgeSum, ih]
    split_ifs <;> ring

/-- A permutation moves only points of a list of crossings. -/
def SupportedOn (L : List ℕ) (σ : Perm (Fin N)) : Prop :=
  ∀ z, (∀ x ∈ crossingPoints L, point N x ≠ z) → σ z = z

/-- A permutation follows a table at the points of a list of crossings. -/
def Follows (L : List ℕ) (t : List (ℕ × ℕ)) (e : Perm (Fin N)) : Prop :=
  ∀ x ∈ crossingPoints L, e (point N x) = point N (follow t x)

variable (π : (ℕ → Bool) → Perm (Fin N))

/-- **A piece**: reduced chains of the crossings `L` with the equation and the degrees of the
layer. -/
structure IsPiece (L : List ℕ) (T : Layer)
    (val : ℕ → (ℕ → Bool) → (Fin N → Bool) → ℂ) : Prop where
  /-- The points are below `N`. -/
  lt : ∀ x ∈ crossingPoints L, x < N
  /-- The denominator is not zero. -/
  delta_ne : T.delta ≠ 0
  /-- A chain depends on the state only at the crossings of the piece. -/
  congr : ∀ g s s', (∀ c ∈ L, s c = s' c) → val g s = val g s'
  /-- The pairings move only points of the piece. -/
  keys : ∀ g, ∀ q ∈ (T.gen g).tab, q.1 ∈ crossingPoints L
  /-- The boundary carries pairings to pairings. -/
  carries : ∀ g < T.checked, ∀ t ∈ (T.gen g).bd,
    Carries (T.gen g).tab t.2.flips (T.gen t.1).tab
  /-- The height. -/
  ones : ∀ g < T.checked, ∀ s, val g s ≠ 0 → L.countP s = (T.gen g).ones
  /-- Lee's equation. -/
  equation : ∀ g < T.checked, ∀ s κ, TableInvariant (T.gen g).tab (onNumbers κ) →
    (T.delta : ℂ) * edgeSum (onNumbers κ) L s (fun s' => val g s' κ) =
      ((T.gen g).bd.map fun t => t.2.value (onNumbers κ) * val t.1 s κ).sum
  /-- The degree. -/
  degree : ∀ g < T.checked, ∀ s, val g s = 0 ∨
    ∀ e, Follows L (T.gen g).tab e → ∃ σ, SupportedOn L σ ∧
      (∀ x ∈ crossingPoints L, (e * σ) (point N x) = π s (point N x)) ∧
      ∀ M v, v ∈ Fil e M →
        (fun κ => v κ * val g s κ) ∈ Fil (e * σ) (M + (T.gen g).deg - L.countP s)

/-- The expanded generators of a union. -/
noncomputable def glue (T : Layer) (va vb : ℕ → (ℕ → Bool) → (Fin N → Bool) → ℂ) (g : ℕ)
    (s : ℕ → Bool) (κ : Fin N → Bool) : ℂ :=
  ((T.gen g).inc.map fun t => t.2.2.value (onNumbers κ) * va t.1 s κ * vb t.2.1 s κ).sum

/-- A binary tree of lists keyed by the bits of a number. -/
inductive Buckets (β : Type) where
  /-- Nothing. -/
  | nil
  /-- The entries of one key. -/
  | bucket (l : List β)
  /-- The even and the odd keys. -/
  | fork (even odd : Buckets β)

variable {β : Type}

/-- All entries. -/
def Buckets.flatten : Buckets β → List β
  | .nil => []
  | .bucket l => l
  | .fork l r => l.flatten ++ r.flatten

/-- Insert an entry at a key of a number of bits. -/
def Buckets.insert (d : ℕ) : ℕ → β → Buckets β → Buckets β :=
  Nat.rec (motive := fun _ => ℕ → β → Buckets β → Buckets β)
    (fun _ b t =>
      match t with
      | .nil => .bucket [b]
      | .bucket l => .bucket (b :: l)
      | .fork l r => .fork (.bucket [b]) (.fork l r))
    (fun _ ih i b t => force (Nat.div i 2) fun j =>
      match t with
      | .nil =>
        Bool.rec (.fork .nil (ih j b .nil)) (.fork (ih j b .nil) .nil) (Nat.beq (Nat.mod i 2) 0)
      | .bucket l => .bucket (b :: l)
      | .fork l r =>
        Bool.rec (.fork l (ih j b r)) (.fork (ih j b l) r) (Nat.beq (Nat.mod i 2) 0)) d

/-- Inserting adds the entry. -/
theorem Buckets.flatten_insert : ∀ (d i : ℕ) (b : β) (t : Buckets β),
    ((Buckets.insert d i b t).flatten).Perm (b :: t.flatten) := by
  intro d
  induction d with
  | zero =>
    intro i b t
    cases t with
    | nil => show ([b] : List β).Perm [b]; rfl
    | bucket l => show (b :: l).Perm (b :: l); rfl
    | fork l r =>
      show (Buckets.flatten (.fork (.bucket [b]) (.fork l r))).Perm _
      simp [Buckets.flatten]
  | succ d ih =>
    intro i b t
    cases t with
    | nil =>
      rw [show Buckets.insert (d + 1) i b .nil = force (i / 2) (fun j => Bool.rec
        (.fork .nil (Buckets.insert d j b .nil)) (.fork (Buckets.insert d j b .nil) .nil)
        (Nat.beq (Nat.mod i 2) 0)) from rfl, force_eq]
      cases Nat.beq (Nat.mod i 2) 0 <;> simpa [Buckets.flatten] using ih (i / 2) b .nil
    | bucket l =>
      rw [show Buckets.insert (d + 1) i b (.bucket l) =
        force (i / 2) (fun _ => .bucket (b :: l)) from rfl, force_eq]
      simp [Buckets.flatten]
    | fork l r =>
      rw [show Buckets.insert (d + 1) i b (.fork l r) = force (i / 2) (fun j => Bool.rec
        (.fork l (Buckets.insert d j b r)) (.fork (Buckets.insert d j b l) r)
        (Nat.beq (Nat.mod i 2) 0)) from rfl, force_eq]
      cases Nat.beq (Nat.mod i 2) 0
      · simp only [Buckets.flatten]
        exact ((ih (i / 2) b r).append_left l.flatten).trans List.perm_middle
      · simp only [Buckets.flatten]
        exact ((ih (i / 2) b l).append_right r.flatten).trans (by simp)

/-- The check of every bucket. -/
def Buckets.all (f : List β → Bool) : Buckets β → Bool
  | .nil => true
  | .bucket l => f l
  | .fork l r => Bool.rec false (r.all f) (l.all f)

/-- The check of two parts. -/
theorem Buckets.all_fork (f : List β → Bool) (l r : Buckets β) :
    (Buckets.fork l r).all f = (l.all f && r.all f) := by
  show Bool.rec (motive := fun _ => Bool) false (r.all f) (l.all f) = _
  cases l.all f <;> rfl

/-- A product with the numbers of the two generators that it multiplies. -/
abbrev Product : Type := (ℕ × ℕ) × Summand

/-- Put the images of a list before another. -/
def mapOnto {γ δ : Type} (f : γ → δ) (r : List γ) (acc : List δ) : List δ :=
  List.rec (motive := fun _ => List δ) acc (fun a _ ih => f a :: ih) r

/-- Putting images before a list is mapping and appending. -/
theorem mapOnto_eq {γ δ : Type} (f : γ → δ) (r : List γ) (acc : List δ) :
    mapOnto f r acc = r.map f ++ acc := by
  induction r with
  | nil => rfl
  | cons a r ih => rw [show mapOnto f (a :: r) acc = f a :: mapOnto f r acc from rfl, ih]; rfl

/-- Put several images before a list. -/
def flatOnto {γ δ : Type} (f : γ → List δ → List δ) (r : List γ) (acc : List δ) : List δ :=
  List.rec (motive := fun _ => List δ) acc (fun a _ ih => f a ih) r

/-- Putting several images before a list is mapping, flattening and appending. -/
theorem flatOnto_eq {γ γ' δ : Type} (G : γ → γ' → δ) (F : γ → List γ') (r : List γ)
    (acc : List δ) :
    flatOnto (fun t acc => mapOnto (G t) (F t) acc) r acc =
      (r.flatMap fun t => (F t).map (G t)) ++ acc := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [show flatOnto (fun t acc => mapOnto (G t) (F t) acc) (a :: r) acc = mapOnto (G a) (F a)
        (flatOnto (fun t acc => mapOnto (G t) (F t) acc) r acc) from rfl, mapOnto_eq, ih,
      List.flatMap_cons, List.append_assoc]

/-- All products in the equation of a generator of a union. -/
def products (T A B : Layer) (g : ℕ) : List Product :=
  flatOnto (fun t acc => force t.1 fun a => mapOnto (fun u =>
      ((u.1, t.2.1), (Int.mul T.delta B.delta, t.2.2, u.2))) (A.gen a).bd acc) (T.gen g).inc
    (flatOnto (fun t acc => force t.1 fun a => force t.2.1 fun b => mapOnto (fun u =>
        ((t.1, u.1), (Bool.rec (Int.neg (Int.mul T.delta A.delta)) (Int.mul T.delta A.delta)
          (Nat.beq (Nat.mod (A.gen a).ones 2) 0), t.2.2, u.2))) (B.gen b).bd acc)
      (T.gen g).inc
      (flatOnto (fun u acc => force u.1 fun x => mapOnto (fun t =>
          ((t.1, t.2.1), (Int.neg (Int.mul A.delta B.delta), u.2, t.2.2))) (T.gen x).inc acc)
        (T.gen g).bd []))

/-- The products as lists over the entries. -/
theorem products_eq (T A B : Layer) (g : ℕ) :
    products T A B g =
      ((T.gen g).inc.flatMap fun t => (A.gen t.1).bd.map fun u =>
        ((u.1, t.2.1), (T.delta * B.delta, t.2.2, u.2))) ++
      (((T.gen g).inc.flatMap fun t => (B.gen t.2.1).bd.map fun u =>
        ((t.1, u.1), (if (A.gen t.1).ones % 2 == 0 then T.delta * A.delta
          else -(T.delta * A.delta), t.2.2, u.2))) ++
      ((T.gen g).bd.flatMap fun u => (T.gen u.1).inc.map fun t =>
        ((t.1, t.2.1), (-(A.delta * B.delta), u.2, t.2.2)))) := by
  unfold products
  simp only [force_eq]
  rw [flatOnto_eq, flatOnto_eq, flatOnto_eq, List.append_nil]
  refine congrArg₂ _ rfl (congrArg₂ _ ?_ rfl)
  refine congrArg (List.flatMap · _) (funext fun t => ?_)
  refine List.map_congr_left fun u _ => ?_
  have h : ∀ (n : ℕ) (X Y : ℤ),
      Bool.rec (motive := fun _ => ℤ) X Y (Nat.beq n 0) = if n == 0 then Y else X := by
    intro n X Y
    cases n <;> simp [Nat.beq]
  exact Prod.ext rfl (Prod.ext (h _ _ _) rfl)

/-- The pairs of a table. -/
def tablePairs (t : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  mapOnto (fun q => (q.1, follow t q.1)) t []

/-- The check of the products of one pair of generators. -/
def groupOK (tg : List (ℕ × ℕ)) (A B : Layer) : List Product → Bool
  | [] => true
  | p :: l => allOf (fun q => Nat.beq q.1.1 p.1.1 && Nat.beq q.1.2 p.1.2) l &&
      force p.1.1 fun a => force p.1.2 fun b =>
        checkVanishes (mapOnto id (tablePairs tg) (mapOnto id (tablePairs (A.gen a).tab)
          (tablePairs (B.gen b).tab))) (mapOnto Prod.snd (p :: l) [])

/-- The check of the equation of one generator of a union. -/
def equationOK (T A B : Layer) (depth width : ℕ) (g : ℕ) : Bool :=
  (List.rec (motive := fun _ => Buckets Product) .nil
    (fun p _ ih => force (Nat.add (Nat.mul p.1.1 width) p.1.2) fun i =>
      Buckets.insert depth i p ih) (products T A B g)).all (groupOK (T.gen g).tab A B)

/-- The mask of a list of crossings. -/
def crossingMask (L : List ℕ) : ℕ :=
  L.foldr (fun c m => (1 <<< c) ||| m) 0

/-- The mask has the bits of the list. -/
theorem bit_crossingMask {L : List ℕ} {c : ℕ} : bit (crossingMask L) c = true ↔ c ∈ L := by
  induction L with
  | nil => simp [crossingMask, bit_eq_testBit]
  | cons d L ih =>
    have e : crossingMask (d :: L) = (1 <<< d) ||| crossingMask L := rfl
    rw [e, bit_lor, Bool.or_eq_true, bit_one_shiftLeft, ih, List.mem_cons, eq_comm (a := d)]

/-- The check of one generator and its expansion. -/
def generatorOK (T A B : Layer) (ma mb : ℕ) (g : ℕ) : Bool :=
  (allOf (fun q => bit (ma ||| mb) (q.1 / 2)) (T.gen g).tab) &&
  (allOf (fun t =>
    carriesBool (T.gen g).tab t.2.2.flips (mapOnto id (A.gen t.1).tab (B.gen t.2.1).tab))
    (T.gen g).inc)

/-- The check of the expansion and boundary of a generator that satisfies the equation. -/
def checkedOK (N : ℕ) (T A B : Layer) (ma mb : ℕ) (g : ℕ) : Bool :=
  allOf (fun t =>
    Nat.blt t.1 A.checked && Nat.blt t.2.1 B.checked &&
    (Nat.beq (Nat.add (A.gen t.1).ones (B.gen t.2.1).ones) (T.gen g).ones) &&
    allOf (fun q => bit (ma ||| mb) (q.1 / 2) && bit (ma ||| mb) (q.2 / 2) &&
      Nat.blt q.1 N && Nat.blt q.2 N && !(Nat.beq q.1 q.2)) t.2.2.flips &&
    allOf (fun r => decide ((T.gen g).deg + (t.2.2.flips.length + 2 * r.2.length : ℕ) ≤
      (A.gen t.1).deg + (B.gen t.2.1).deg)) t.2.2.terms) (T.gen g).inc &&
  allOf (fun u =>
    Nat.blt u.1 T.size && carriesBool (T.gen g).tab u.2.flips (T.gen u.1).tab) (T.gen g).bd

/-- The check of a union of two pieces without the equations. -/
def structureOK (N : ℕ) (T A B : Layer) (La Lb : List ℕ) : Bool :=
  decide ((La ++ Lb).Nodup) && decide (T.checked ≤ T.size) && !(T.delta == 0) &&
  (List.range T.size).all (generatorOK T A B (crossingMask La) (crossingMask Lb)) &&
  (List.range T.checked).all (checkedOK N T A B (crossingMask La) (crossingMask Lb))

/-- A key of the first table is followed there. -/
theorem follow_append_left {t s : List (ℕ × ℕ)} {x : ℕ} (hx : ∃ q ∈ t, q.1 = x) :
    follow (t ++ s) x = follow t x := by
  induction t with
  | nil => simp at hx
  | cons q t ih =>
    rw [List.cons_append, follow_cons, follow_cons]
    split_ifs with e
    · rfl
    · obtain ⟨r, hr, hrx⟩ := hx
      rcases List.mem_cons.1 hr with rfl | hr
      · simp [hrx] at e
      · exact ih ⟨r, hr, hrx⟩

/-- A number that is no key of the first table is followed in the second. -/
theorem follow_append_right {s t : List (ℕ × ℕ)} {x : ℕ} (hx : ∀ q ∈ s, q.1 ≠ x) :
    follow (s ++ t) x = follow t x := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    rw [List.cons_append, follow_cons, if_neg (hx q List.mem_cons_self),
      ih fun r hr => hx r (List.mem_cons_of_mem _ hr)]

omit [NeZero N] in
/-- Invariance under two tables together is invariance under each. -/
theorem TableInvariant.split {La Lb : List ℕ} {ta tb : List (ℕ × ℕ)} {k : ℕ → Bool}
    (ha : ∀ q ∈ ta, q.1 ∈ crossingPoints La) (hb : ∀ q ∈ tb, q.1 ∈ crossingPoints Lb)
    (hd : ∀ x ∈ crossingPoints La, x ∉ crossingPoints Lb) (h : TableInvariant (ta ++ tb) k) :
    TableInvariant ta k ∧ TableInvariant tb k := by
  constructor <;> intro x
  · by_cases hx : ∃ q ∈ ta, q.1 = x
    · rw [← follow_append_left hx, h]
    · simp only [not_exists, not_and] at hx
      rw [follow_eq_self hx]
  · by_cases hx : ∃ q ∈ tb, q.1 = x
    · obtain ⟨q, hq, rfl⟩ := hx
      rw [← follow_append_right (t := tb) (s := ta) (x := q.1)
        (fun r hr e => hd _ (ha r hr) (e.symm ▸ hb q hq)), h]
    · simp only [not_exists, not_and] at hx
      rw [follow_eq_self hx]

end ColourCycle

end KhovanovB
