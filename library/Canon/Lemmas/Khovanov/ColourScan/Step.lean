/-
One step of a scan: a crossing is added, its dead points are cut out and pairs are cancelled.
-/
import Canon.Lemmas.Khovanov.ColourScan.Cuts

/-!
# A step of a scan

A step goes from a stage to the stage with one more crossing scanned.  The chains of the old stage
are the tuples of chains on the slots of the new crossing's cuts.  Some slots are kept, and the
others are paired as sources and targets of pivots.  The combinations of slots that the kept and
the source slots stand for are given by lists of coefficients.

* `KhovanovB.ColourScan.Step.embed`: the map from the new stage to the old one.
* `KhovanovB.ColourScan.Step.place`, `KhovanovB.ColourScan.Step.spread`: the combinations.
* `KhovanovB.ColourScan.Step.psi_mem`, `KhovanovB.ColourScan.Step.exists_psi`,
  `KhovanovB.ColourScan.Step.eq_zero_of_psi_row`: the chains of the slots.
-/

namespace KhovanovB

namespace ColourScan

open ColourCycle Equiv LeeCube

/-- The part of a slot in a step. -/
inductive Role where
  /-- The slot of a new generator. -/
  | keep (j : ℕ)
  /-- The source of a pivot. -/
  | source (i : ℕ)
  /-- The target of a pivot. -/
  | target (i : ℕ)

/-- A kept slot: the slot, its scale and its corrections at the sources of pivots. -/
structure Kept where
  /-- The slot. -/
  slot : ℕ
  /-- The scale. -/
  scale : ℤ
  /-- The corrections, by pivot. -/
  into : List (ℕ × Coefficient)

/-- A pivot: its source and target, the scalar between them, the corrections of the source at the
sources of earlier pivots, and coordinates of the boundary of the corrected source. -/
structure Pivot where
  /-- The source slot. -/
  src : ℕ
  /-- The target slot. -/
  tgt : ℕ
  /-- The scale of the source. -/
  srcScale : ℤ
  /-- The scalar. -/
  scalar : ℤ
  /-- The corrections, by pivot. -/
  corr : List (ℕ × Coefficient)
  /-- The boundary, by slot. -/
  image : List (ℕ × Coefficient)

/-- The data of a step. -/
structure Step where
  /-- The points that die. -/
  points : List ℕ
  /-- The cuts of an old generator with a smoothing of the new crossing. -/
  cuts : ℕ → List (ℕ × ℕ)
  /-- The number of its first slot. -/
  first : ℕ → ℕ
  /-- The generator and smoothing of a slot, and its number there. -/
  origin : ℕ → ℕ × ℕ
  /-- The number of slots. -/
  numSlots : ℕ
  /-- The kept slots. -/
  kept : ℕ → Kept
  /-- The number of pivots. -/
  numPivots : ℕ
  /-- The pivots. -/
  pivot : ℕ → Pivot
  /-- The part of each slot. -/
  role : ℕ → Role
  /-- Pairs of points of one colour at an old generator with a smoothing. -/
  rowPairs : ℕ → List (ℕ × ℕ)
  /-- Pairs of points of one colour at a new generator. -/
  newPairs : ℕ → List (ℕ × ℕ)
  /-- Pairs of points of one colour at the source of a pivot. -/
  srcPairs : ℕ → List (ℕ × ℕ)

variable (T T' : Stage) (X : Step)

/-- The height of an old generator with a smoothing. -/
def Stage.rowHeight (r : ℕ) : ℕ := (T.gen (r / 2)).height + r % 2

/-- The moves of an old generator with a smoothing. -/
def Stage.rowMoves (r : ℕ) : List (ℕ × ℕ) :=
  if r % 2 = 1 then cat (T.gen (r / 2)).moves [(2 * T.pos, 2 * T.pos + 1)]
  else (T.gen (r / 2)).moves

/-- The degree of an old generator with a smoothing. -/
def Stage.rowDeg (r : ℕ) : ℤ := (T.gen (r / 2)).deg + (r % 2 : ℕ)

/-- A slot of a step. -/
def Step.slot (σ : ℕ) : Slot :=
  slotAt (X.cuts (X.origin σ).1) (T.rowMoves (X.origin σ).1) (T.rowDeg (X.origin σ).1)
    (X.origin σ).2

/-- The slots of a step as generators of the new crossing position. -/
def Step.slots : Stage where
  pos := T.pos + 1
  size := X.numSlots
  delta := 1
  dead := T'.dead
  gen σ := ⟨(X.slot T σ).moves, T.rowHeight (X.origin σ).1, (X.slot T σ).deg, []⟩

/-- The sources of the pivots as generators. -/
def Step.sources : Stage where
  pos := T.pos + 1
  size := X.numPivots
  delta := 1
  dead := T'.dead
  gen i := (X.slots T T').gen (X.pivot i).src

/-- A scalar as a coefficient. -/
def scalarCoefficient (c : ℤ) : Coefficient := ⟨[], [(c, [])]⟩

/-- The coefficients of a new generator on the slots. -/
def Step.placeList (j : ℕ) : List (ℕ × Coefficient) :=
  ((X.kept j).slot, scalarCoefficient (X.kept j).scale) ::
    (X.kept j).into.map fun e => ((X.pivot e.1).src, e.2)

/-- The coefficients of a corrected source on the slots. -/
def Step.spreadList (i : ℕ) : List (ℕ × Coefficient) :=
  ((X.pivot i).src, scalarCoefficient (X.pivot i).srcScale) ::
    (X.pivot i).corr.map fun e => ((X.pivot e.1).src, e.2)

/-- The smoothing of a crossing in a state, as a number. -/
def bitOf (s : ℕ → Bool) (k : ℕ) : ℕ := if s k then 1 else 0

/-- The product of two coefficients. -/
def mulCoefficient (A B : Coefficient) : Coefficient :=
  ⟨cat A.flips B.flips, flatOnto (fun a acc =>
    mapOnto (fun b => (Int.mul a.1 b.1, cat a.2 b.2)) B.terms acc) A.terms []⟩

variable {N : ℕ} [NeZero N] {n : ℕ} {π : (ℕ → Bool) → Perm (Fin N)} {t₀ : List (ℕ × ℕ)}

omit [NeZero N] in
/-- The value of a product. -/
theorem value_mulCoefficient (A B : Coefficient) (k : ℕ → Bool) :
    (mulCoefficient A B).value k = A.value k * B.value k := by
  obtain ⟨fa, ta⟩ := A
  obtain ⟨fb, tb⟩ := B
  have : ((ta.flatMap fun a => tb.map fun b => (a.1 * b.1, a.2 ++ b.2)).map
      fun t => (t.1 : ℂ) * monValue k t.2).sum =
      (ta.map fun t => (t.1 : ℂ) * monValue k t.2).sum *
        (tb.map fun t => (t.1 : ℂ) * monValue k t.2).sum := by
    induction ta with
    | nil => simp
    | cons a ta ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons,
        add_mul, List.map_map]
      congr 1
      rw [← List.sum_map_mul_left]
      refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun b _ => ?_)
      simp [monValue]
      ring
  simp only [mulCoefficient, cat_eq, flatOnto_eq, List.append_nil, Coefficient.value,
    List.map_append, List.prod_append]
  simp only [show ∀ a b : ℤ, Int.mul a b = a * b from fun _ _ => rfl, this]
  ring

omit [NeZero N] in
/-- The value of a scalar. -/
theorem value_scalarCoefficient (c : ℤ) (k : ℕ → Bool) : (scalarCoefficient c).value k = c := by
  simp [scalarCoefficient, Coefficient.value, monValue]

/-- A chain with values at one generator. -/
noncomputable def single (i : ℕ) (x : (ℕ → Bool) → (Fin N → Bool) → ℂ) : Chain N :=
  fun g => if g = i then x else 0

/-- The combination of the generators of `pl` on the slots. -/
noncomputable def combine (pl : ℕ → List (ℕ × Coefficient)) (m : ℕ) : Chain N →ₗ[ℂ] Chain N where
  toFun v σ s κ := ∑ j ∈ Finset.range m, ((pl j).map fun e =>
    if e.1 = σ then e.2.value (onNumbers κ) * v j s κ else 0).sum
  map_add' u v := by
    funext σ s κ
    simp only [Pi.add_apply, ← Finset.sum_add_distrib, ← List.sum_map_add]
    refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun e _ => ?_)
    split_ifs <;> ring
  map_smul' c u := by
    funext σ s κ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      ← List.sum_map_mul_left]
    refine Finset.sum_congr rfl fun j _ => congrArg List.sum (List.map_congr_left fun e _ => ?_)
    split_ifs <;> ring

/-- The chain of the old stage with given values on the slots. -/
noncomputable def Step.psi (N : ℕ) [NeZero N] : Chain N →ₗ[ℂ] Chain N where
  toFun η g s κ := ∑ σ ∈ Finset.range X.numSlots,
    if (X.origin σ).1 = 2 * g + bitOf s T.pos then
      (X.slot T σ).coefficient.value (onNumbers κ) *
        liftList X.points (η σ (Function.update s T.pos false)) κ
    else 0
  map_add' u v := by
    funext g s κ
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp [liftList] <;> ring
  map_smul' c u := by
    funext g s κ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs <;> simp [liftList] <;> ring

/-- The combinations of the new generators. -/
noncomputable def Step.place (N : ℕ) [NeZero N] : Chain N →ₗ[ℂ] Chain N :=
  combine X.placeList T'.size

/-- The combinations of the corrected sources. -/
noncomputable def Step.spread (N : ℕ) [NeZero N] : Chain N →ₗ[ℂ] Chain N :=
  combine X.spreadList X.numPivots

/-- The map from the new stage to the old one. -/
noncomputable def Step.embed (N : ℕ) [NeZero N] : Chain N →ₗ[ℂ] Chain N :=
  X.psi T N ∘ₗ X.place T' N

/-! ### Checks -/

/-- The check of one old generator with a smoothing. -/
def Step.rowOK (t₀ : List (ℕ × ℕ)) (r : ℕ) : Bool :=
  pairsBelow (2 * T.pos) (T.gen (r / 2)).moves &&
    cutsOK t₀ (2 * (T.pos + 1)) (X.cuts r) (T.rowMoves r) &&
    decide ((X.cuts r).map Prod.fst = X.points) &&
    (List.range (ColourScan.numSlots (X.cuts r))).all fun i =>
      Nat.blt (X.first r + i) X.numSlots && decide (X.origin (X.first r + i) = (r, i))

/-- The check of one slot: it lies at the generator and smoothing that it names. -/
def Step.slotOK (σ : ℕ) : Bool :=
  Nat.blt (X.origin σ).1 (2 * T.size) &&
    Nat.blt (X.origin σ).2 (ColourScan.numSlots (X.cuts (X.origin σ).1)) &&
      Nat.beq (X.first (X.origin σ).1 + (X.origin σ).2) σ

/-- The check of the points, cuts and slots of a step. -/
def Step.shapeOK (N n : ℕ) (t₀ : List (ℕ × ℕ)) : Bool :=
  Nat.ble (2 * n) N && Nat.blt T.pos n && Nat.beq T'.pos (T.pos + 1) &&
    decide (T'.dead = X.points ++ T.dead) && decide (T'.dead.Nodup) &&
    allOf (fun x => Nat.blt x N) T'.dead && allOf (fun x => Nat.blt x (2 * (T.pos + 1))) X.points &&
    ((List.range (2 * T.size)).all (X.rowOK T t₀) && (List.range X.numSlots).all (X.slotOK T))

/-- The check of a combination: the slot, the height and the degree of every coefficient. -/
noncomputable def Step.combineOK (N : ℕ) (A : Stage) (dh : ℕ) (pl : ℕ →
    List (ℕ × Coefficient)) (j : ℕ) : Bool :=
  force j fun j => pairsBelow N (A.gen j).moves && allOf (fun e => force e.1 fun σ =>
    Nat.blt σ X.numSlots && Nat.beq ((X.slots T T').gen σ).height ((A.gen j).height + dh) &&
    entryOK N e.2 (A.gen j).moves ((X.slots T T').gen σ).moves
      (((X.slots T T').gen σ).deg - (A.gen j).deg) &&
    allOf (fun x => allOf (fun z => !(Nat.beq z x)) X.points && Nat.blt x N) e.2.points) (pl j)

variable {T T' X}

omit [NeZero N] in
/-- What the check of the shape gives. -/
theorem shape_spec (h : X.shapeOK T T' N n t₀ = true) :
    2 * n ≤ N ∧ T.pos < n ∧ T'.pos = T.pos + 1 ∧ T'.dead = X.points ++ T.dead ∧ T'.dead.Nodup ∧
      (∀ x ∈ T'.dead, x < N) ∧ (∀ x ∈ X.points, x < 2 * (T.pos + 1)) ∧
      (∀ r < 2 * T.size, cutsOK t₀ (2 * (T.pos + 1)) (X.cuts r) (T.rowMoves r) = true ∧
        (X.cuts r).map Prod.fst = X.points ∧ ∀ i < ColourScan.numSlots (X.cuts r),
          X.first r + i < X.numSlots ∧ X.origin (X.first r + i) = (r, i)) ∧
      ∀ σ < X.numSlots, (X.origin σ).1 < 2 * T.size ∧
        (X.origin σ).2 < ColourScan.numSlots (X.cuts (X.origin σ).1) ∧
        X.first (X.origin σ).1 + (X.origin σ).2 = σ := by
  simp only [Step.shapeOK, Step.rowOK, Step.slotOK, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, decide_eq_true_eq, allOf_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun r hr => ⟨(h8 r hr).1.1.2, (h8 r hr).1.2, (h8 r hr).2⟩,
    fun σ hσ => ⟨(h9 σ hσ).1.1, (h9 σ hσ).1.2, (h9 σ hσ).2⟩⟩

omit [NeZero N] in
/-- The smoothing of a crossing in a state. -/
theorem bitOf_lt (s : ℕ → Bool) (k : ℕ) : bitOf s k < 2 := by
  unfold bitOf
  split <;> omega

omit [NeZero N] in
/-- An old generator with the smoothing read from a state. -/
theorem div_mod_bitOf (g : ℕ) (s : ℕ → Bool) (k : ℕ) :
    (2 * g + bitOf s k) / 2 = g ∧ (2 * g + bitOf s k) % 2 = bitOf s k := by
  have := bitOf_lt s k
  omega

omit [NeZero N] in
/-- The states of a position and of the next. -/
theorem admissible_succ {k : ℕ} (hk : k < n) (s : ℕ → Bool) :
    Admissible n (k + 1) (Function.update s k false) ↔ Admissible n k s := by
  constructor <;> intro h c hc <;> by_cases e : c = k
  · omega
  · have := h c (by rwa [Function.update_of_ne e])
    omega
  · rw [e, Function.update_self] at hc
    exact absurd hc Bool.false_ne_true
  · have := h c (by rwa [Function.update_of_ne e] at hc)
    omega

omit [NeZero N] in
/-- The list of the crossings from a position on. -/
theorem tail_succ {k : ℕ} (hk : k < n) : tail n k = k :: tail n (k + 1) := by
  rw [tail, tail, show n - k = n - (k + 1) + 1 by omega, List.range'_succ]

omit [NeZero N] in
/-- The count of a position and of the next. -/
theorem ones_succ {k : ℕ} (hk : k < n) (s : ℕ → Bool) :
    ones n k s = bitOf s k + ones n (k + 1) (Function.update s k false) := by
  have h : (tail n (k + 1)).countP (Function.update s k false) = (tail n (k + 1)).countP s :=
    List.countP_congr fun c hc => by
      rw [Function.update_of_ne fun e : c = k => by have := mem_tail.1 hc; omega]
  rw [ones, ones, tail_succ hk, List.countP_cons, h, bitOf]
  cases s k <;> simp [add_comm]

omit [NeZero N] in
/-- The moves of an old generator lie below the new crossing. -/
theorem moves_lt (h : X.shapeOK T T' N n t₀ = true) {g : ℕ} (hg : g < T.size) :
    ∀ q ∈ (T.gen g).moves, q.1 < 2 * T.pos ∧ q.2 < 2 * T.pos := by
  simp only [Step.shapeOK, Step.rowOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have h' := (h.2.1 (2 * g) (by omega)).1.1.1
  rw [show 2 * g / 2 = g by omega] at h'
  exact fun q hq => ⟨(of_pairsBelow h' q hq).1, (of_pairsBelow h' q hq).2.1⟩

/-- The permutation of an old generator is that of the generator with the smoothing. -/
theorem perm_eq_rowMoves (hπ : IsSetting n t₀ π) (h : X.shapeOK T T' N n t₀ = true) {g : ℕ}
    (hg : g < T.size) (s : ℕ → Bool) :
    T.perm π g s = π (Function.update s T.pos false) *
      swapsPerm N (T.rowMoves (2 * g + bitOf s T.pos)) := by
  obtain ⟨hn, hkn, -⟩ := shape_spec h
  obtain ⟨hd, hm⟩ := div_mod_bitOf g s T.pos
  rw [Stage.perm, Stage.rowMoves, hd, hm, bitOf]
  cases hs : s T.pos
  · rw [← hs, Function.update_eq_self]
    simp [hs]
  · have e : s = Function.update (Function.update s T.pos false) T.pos true := by
      rw [Function.update_idem, ← hs, Function.update_eq_self]
    conv_lhs => rw [e, hπ.update _ T.pos hkn (Function.update_self ..)]
    rw [mul_assoc, swap_mul_swapsPerm (by omega) (by omega) fun q hq => ?_]
    · simp [swapsPerm]
    · have := moves_lt h hg q hq
      omega

/-- The dead points of the new stage. -/
theorem deadSet_eq (h : X.shapeOK T T' N n t₀ = true) {r : ℕ} (hr : r < 2 * T.size) :
    (X.slots T T').deadSet N = T.deadSet N ∪ cutSet N (X.cuts r) ∧
      Disjoint (T.deadSet N) (cutSet N (X.cuts r)) := by
  obtain ⟨-, -, -, hd, hnd, hlt, -, hrow, -⟩ := shape_spec h
  have hc : (X.cuts r).map (fun q => point N q.1) = X.points.map (point N) := by
    rw [← (hrow r hr).2.1, List.map_map]; rfl
  refine ⟨?_, ?_⟩
  · ext z
    simp only [Stage.deadSet, Step.slots, cutSet, hd, hc, List.map_append, List.mem_toFinset,
      List.mem_append, Finset.mem_union, or_comm]
  · rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Stage.deadSet, cutSet, hc, List.mem_toFinset, List.mem_map] at hz hz'
    obtain ⟨a, ha, rfl⟩ := hz
    obtain ⟨b, hb, e⟩ := hz'
    have := point_injective (hlt b (by simp [hd, hb])) (hlt a (by simp [hd, ha])) e
    subst this
    rw [hd] at hnd
    exact (List.nodup_append.1 hnd).2.2 b hb b ha rfl

/-- The values of `psi` on one old generator with a smoothing. -/
theorem psi_apply_eq_glue (h : X.shapeOK T T' N n t₀ = true) {g : ℕ} {s : ℕ → Bool}
    (hg : g < T.size) (η : Chain N) :
    X.psi T N η g s = glue (X.cuts (2 * g + bitOf s T.pos)) fun i =>
      η (X.first (2 * g + bitOf s T.pos) + i) (Function.update s T.pos false) := by
  obtain ⟨hn, hpos, -, -, -, -, -, hrow, hslot⟩ := shape_spec h
  have hr : 2 * g + bitOf s T.pos < 2 * T.size := by have := bitOf_lt s T.pos; omega
  obtain ⟨hcut, hfst, hnum⟩ := hrow _ hr
  funext κ
  rw [glue_apply (N := N) (by omega) hcut (T.rowDeg (2 * g + bitOf s T.pos)), hfst]
  show ∑ σ ∈ Finset.range X.numSlots, _ = _
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun σ => (X.origin σ).2)
    (fun i => X.first (2 * g + bitOf s T.pos) + i) (fun σ hσ => ?_) (fun i hi => ?_)
    (fun σ hσ => ?_) (fun i hi => ?_) fun σ hσ => ?_
  · simp only [Finset.mem_filter, Finset.mem_range] at hσ ⊢
    have := (hslot σ hσ.1).2.1
    rwa [hσ.2] at this
  · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨(hnum i hi).1, by rw [(hnum i hi).2]⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hσ
    have := (hslot σ hσ.1).2.2
    rwa [hσ.2] at this
  · simp only [Finset.mem_range] at hi
    simp only [(hnum i hi).2]
  · simp only [Finset.mem_filter, Finset.mem_range] at hσ
    have := (hslot σ hσ.1).2.2
    rw [hσ.2] at this
    rw [Step.slot, hσ.2, this]

omit [NeZero N] in
/-- A number of a slot in its old generator and smoothing. -/
theorem slot_gen (h : X.shapeOK T T' N n t₀ = true) {r i : ℕ} (hr : r < 2 * T.size)
    (hi : i < ColourScan.numSlots (X.cuts r)) :
    (X.slots T T').gen (X.first r + i) =
      ⟨(slotAt (X.cuts r) (T.rowMoves r) (T.rowDeg r) i).moves, T.rowHeight r,
        (slotAt (X.cuts r) (T.rowMoves r) (T.rowDeg r) i).deg, []⟩ := by
  obtain ⟨-, -, -, -, -, -, -, hrow, -⟩ := shape_spec h
  simp only [Step.slots, Step.slot, ((hrow r hr).2.2 i hi).2]

omit [NeZero N] in
/-- The place of a slot matches that of its old generator and smoothing. -/
theorem inPlace_slot_iff (hpos : T.pos < n) {g : ℕ} {s : ℕ → Bool} (hg : g < T.size) {σ : ℕ}
    (hσ : σ < X.numSlots) (ho : (X.origin σ).1 = 2 * g + bitOf s T.pos) (i : ℤ) :
    (X.slots T T').InPlace n i σ (Function.update s T.pos false) ↔ T.InPlace n i g s := by
  have hh : ((X.slots T T').gen σ).height = (T.gen g).height + bitOf s T.pos := by
    simp only [Step.slots, Stage.rowHeight, ho, (div_mod_bitOf g s T.pos).1,
      (div_mod_bitOf g s T.pos).2]
  have h1 := ones_succ hpos s
  simp only [Stage.InPlace, hh, show (X.slots T T').size = X.numSlots from rfl,
    show (X.slots T T').pos = T.pos + 1 from rfl, admissible_succ hpos, hσ, hg, true_and]
  constructor <;> rintro ⟨h2, h3⟩ <;> exact ⟨h2, by omega⟩

/-- **Chains on the slots give chains of the old stage.** -/
theorem Step.psi_mem (hπ : IsSetting n t₀ π) (h : X.shapeOK T T' N n t₀ = true) {i p : ℤ}
    {η : Chain N} (hη : η ∈ (X.slots T T').complex n π i p) :
    X.psi T N η ∈ T.complex n π i p := by
  obtain ⟨hn, hpos, -, -, -, -, -, hrow, hslot⟩ := shape_spec h
  rw [Stage.mem_complex] at hη ⊢
  intro g s
  refine ⟨fun hip => ?_, fun hip => ?_⟩
  · have hr : 2 * g + bitOf s T.pos < 2 * T.size := by
      have := bitOf_lt s T.pos; have := hip.1; omega
    obtain ⟨hdead, hdisj⟩ := deadSet_eq h hr
    rw [psi_apply_eq_glue h hip.1, perm_eq_rowMoves hπ h hip.1 s]
    have hM := glue_mem hπ hn (m := 2 * (T.pos + 1)) (by omega)
      (s := Function.update s T.pos false) (fun c hc => ?_) (hrow _ hr).1 hdisj
      (T.rowDeg (2 * g + bitOf s T.pos))
      (p - ones n (T.pos + 1) (Function.update s T.pos false))
      (fun i => η (X.first (2 * g + bitOf s T.pos) + i) (Function.update s T.pos false))
      (fun j hj => ?_)
    · refine rfil_antitone _ _ (le_of_eq ?_) hM
      rw [ones_succ hpos s, Stage.rowDeg, (div_mod_bitOf g s T.pos).1, (div_mod_bitOf g s T.pos).2]
      push_cast
      ring
    · by_contra hne
      have := (admissible_succ hpos s).2 hip.2.1 c (by simpa using hne)
      omega
    · obtain ⟨hlt, ho⟩ := (hrow _ hr).2.2 j hj
      have hmem := (hη _ _).1 ((inPlace_slot_iff (T' := T') hpos hip.1 hlt (by rw [ho]) i).2 hip)
      rw [Stage.perm, slot_gen h hr hj, hdead] at hmem
      refine rfil_antitone _ _ (le_of_eq ?_) hmem
      rw [show (X.slots T T').pos = T.pos + 1 from rfl]
      ring
  · funext κ
    show ∑ σ ∈ Finset.range X.numSlots, _ = _
    refine Finset.sum_eq_zero fun σ hσ => ?_
    split_ifs with ho
    · rw [Finset.mem_range] at hσ
      have hg : g < T.size := by
        have := (hslot σ hσ).1; omega
      rw [(hη σ _).2 (mt (inPlace_slot_iff hpos hg hσ ho i).1 hip)]
      simp [liftList]
    · rfl

/-- **Every chain of the old stage is one on the slots.** -/
theorem Step.exists_psi (hπ : IsSetting n t₀ π) (h : X.shapeOK T T' N n t₀ = true) {i p : ℤ}
    {u : Chain N} (hu : u ∈ T.complex n π i p) :
    ∃ η ∈ (X.slots T T').complex n π i p, X.psi T N η = u := by
  obtain ⟨hn, hpos, -, -, -, -, -, hrow, hslot⟩ := shape_spec h
  rw [Stage.mem_complex] at hu
  have key : ∀ g s, T.InPlace n i g s → ∃ θ : ℕ → (Fin N → Bool) → ℂ,
      (∀ j < ColourScan.numSlots (X.cuts (2 * g + bitOf s T.pos)),
        θ j ∈ RFil ((X.slots T T').deadSet N)
          ((X.slots T T').perm π (X.first (2 * g + bitOf s T.pos) + j)
            (Function.update s T.pos false))
          (p - ((X.slots T T').gen (X.first (2 * g + bitOf s T.pos) + j)).deg -
            ones n (T.pos + 1) (Function.update s T.pos false))) ∧
      glue (X.cuts (2 * g + bitOf s T.pos)) θ = u g s := by
    intro g s hip
    have hr : 2 * g + bitOf s T.pos < 2 * T.size := by
      have := bitOf_lt s T.pos; have := hip.1; omega
    obtain ⟨hdead, hdisj⟩ := deadSet_eq h hr
    have hmem := (hu g s).1 hip
    rw [perm_eq_rowMoves hπ h hip.1 s] at hmem
    obtain ⟨θ, hθ, -, hglue⟩ := exists_glue hπ hn (m := 2 * (T.pos + 1)) (by omega)
      (s := Function.update s T.pos false) (fun c hc => by
        by_contra hne
        have := (admissible_succ hpos s).2 hip.2.1 c (by simpa using hne)
        omega) (hrow _ hr).1 hdisj (T.rowDeg (2 * g + bitOf s T.pos))
      (p - ones n (T.pos + 1) (Function.update s T.pos false)) (u := u g s) (by
        refine rfil_antitone _ _ (le_of_eq ?_) hmem
        rw [ones_succ hpos s, Stage.rowDeg, (div_mod_bitOf g s T.pos).1,
          (div_mod_bitOf g s T.pos).2]
        push_cast
        ring)
    refine ⟨θ, fun j hj => ?_, hglue⟩
    rw [Stage.perm, slot_gen h hr hj, hdead]
    exact rfil_antitone _ _ (le_of_eq (by ring)) (hθ j hj)
  choose! θ hθ hglue using key
  -- a slot sees the old generator and the state with its smoothing put in
  let old : ℕ → (ℕ → Bool) → (ℕ → Bool) := fun σ s' =>
    Function.update s' T.pos (decide ((X.origin σ).1 % 2 = 1))
  classical
  let η : Chain N := fun σ s' =>
    if σ < X.numSlots ∧ s' T.pos = false ∧ T.InPlace n i ((X.origin σ).1 / 2) (old σ s') then
      θ ((X.origin σ).1 / 2) (old σ s') (X.origin σ).2
    else 0
  have hold : ∀ σ s', s' T.pos = false →
      Function.update (old σ s') T.pos false = s' ∧
        (X.origin σ).1 = 2 * ((X.origin σ).1 / 2) + bitOf (old σ s') T.pos := by
    intro σ s' hs'
    refine ⟨?_, ?_⟩
    · rw [Function.update_idem, ← hs', Function.update_eq_self]
    · simp only [bitOf, old, Function.update_self, decide_eq_true_eq]
      split_ifs <;> omega
  refine ⟨η, ?_, ?_⟩
  · rw [Stage.mem_complex]
    intro σ s'
    refine ⟨fun hip => ?_, fun hip => ?_⟩
    · have hσ : σ < X.numSlots := hip.1
      have hs' : s' T.pos = false := by
        by_contra hne
        have h' : T.pos + 1 ≤ T.pos := (hip.2.1 T.pos (by simpa using hne)).1
        omega
      obtain ⟨h1, h2⟩ := hold σ s' hs'
      obtain ⟨ho1, -, ho3⟩ := hslot σ hσ
      have hip' : T.InPlace n i ((X.origin σ).1 / 2) (old σ s') :=
        (inPlace_slot_iff (by omega) (by omega) hσ h2 i).1 (h1.symm ▸ hip)
      rw [show η σ s' = θ ((X.origin σ).1 / 2) (old σ s') (X.origin σ).2 from
        if_pos ⟨hσ, hs', hip'⟩]
      have := hθ _ _ hip' (X.origin σ).2 (by rw [← h2]; exact (hslot σ hσ).2.1)
      rw [← h2, h1, ho3] at this
      exact this
    · simp only [η]
      rw [if_neg fun hh => hip ?_]
      obtain ⟨h1, h2⟩ := hold σ s' hh.2.1
      have := (inPlace_slot_iff (T' := T') hpos hh.2.2.1 hh.1 h2 i).2 hh.2.2
      rwa [h1] at this
  · funext g s
    by_cases hip : T.InPlace n i g s
    · rw [psi_apply_eq_glue h hip.1, ← hglue g s hip]
      have hr : 2 * g + bitOf s T.pos < 2 * T.size := by
        have := bitOf_lt s T.pos; have := hip.1; omega
      refine glue_congr _ fun j hj => ?_
      obtain ⟨hlt, ho⟩ := (hrow _ hr).2.2 j hj
      have e1 : old (X.first (2 * g + bitOf s T.pos) + j) (Function.update s T.pos false) = s := by
        simp only [old, ho, (div_mod_bitOf g s T.pos).2, Function.update_idem]
        rw [show decide (bitOf s T.pos = 1) = s T.pos by cases hs : s T.pos <;> simp [bitOf, hs],
          Function.update_eq_self]
      simp only [η, ho, (div_mod_bitOf g s T.pos).1, e1, hlt, hip, Function.update_self, and_self,
        if_true]
    · rw [(hu g s).2 hip]
      funext κ
      show ∑ σ ∈ Finset.range X.numSlots, _ = _
      refine Finset.sum_eq_zero fun σ hσ => ?_
      split_ifs with ho
      · rw [Finset.mem_range] at hσ
        have e1 : old σ (Function.update s T.pos false) = s := by
          simp only [old, ho, (div_mod_bitOf g s T.pos).2, Function.update_idem]
          rw [show decide (bitOf s T.pos = 1) = s T.pos by cases hs : s T.pos <;> simp [bitOf, hs],
            Function.update_eq_self]
        simp only [η, ho, (div_mod_bitOf g s T.pos).1, e1]
        rw [if_neg fun hh => hip hh.2.2]
        simp [liftList]
      · rfl

/-- **Chains on the slots of one old generator and smoothing are determined.** -/
theorem Step.eq_zero_of_psi_row (hπ : IsSetting n t₀ π) (h : X.shapeOK T T' N n t₀ = true)
    {i p : ℤ} {η : Chain N} (hη : η ∈ (X.slots T T').complex n π i p) {r : ℕ}
    (hr : r < 2 * T.size)
    (hzero : ∀ s, bitOf s T.pos = r % 2 → T.InPlace n i (r / 2) s → X.psi T N η (r / 2) s = 0)
    {j : ℕ} (hj : j < ColourScan.numSlots (X.cuts r)) : η (X.first r + j) = 0 := by
  obtain ⟨hn, hpos, -, -, -, -, -, hrow, -⟩ := shape_spec h
  rw [Stage.mem_complex] at hη
  funext s'
  by_cases hip : (X.slots T T').InPlace n i (X.first r + j) s'
  swap
  · exact (hη _ _).2 hip
  obtain ⟨hlt, ho⟩ := (hrow r hr).2.2 j hj
  have hs' : s' T.pos = false := by
    by_contra hne
    have h' : T.pos + 1 ≤ T.pos := (hip.2.1 T.pos (by simpa using hne)).1
    omega
  set s := Function.update s' T.pos (decide (r % 2 = 1)) with hs
  have hb : bitOf s T.pos = r % 2 := by
    simp only [bitOf, hs, Function.update_self, decide_eq_true_eq]
    split_ifs <;> omega
  have hup : Function.update s T.pos false = s' := by
    rw [hs, Function.update_idem, ← hs', Function.update_eq_self]
  have hr2 : 2 * (r / 2) + bitOf s T.pos = r := by omega
  have hip' : T.InPlace n i (r / 2) s :=
    (inPlace_slot_iff hpos (by omega) hlt (by rw [ho, hr2]) i).1 (hup.symm ▸ hip)
  have hz := hzero s hb hip'
  rw [psi_apply_eq_glue h hip'.1, hr2, hup] at hz
  obtain ⟨hdead, hdisj⟩ := deadSet_eq h hr
  refine eq_zero_of_glue hπ hn (m := 2 * (T.pos + 1)) (by omega) (s := s') (fun c hc => ?_)
    (hrow r hr).1 hdisj (T.rowDeg r) (fun j => η (X.first r + j) s') (fun k hk => ?_) hz j hj
  · by_contra hne
    have h' : T.pos + 1 ≤ c := (hip.2.1 c (by simpa using hne)).1
    omega
  · obtain ⟨hlt', ho'⟩ := (hrow r hr).2.2 k hk
    have := (hη _ _).1 ((inPlace_slot_iff (T' := T') hpos hip'.1 hlt' (by rw [ho', hr2]) i).2 hip')
    rw [hup, Stage.perm, slot_gen h hr hk, hdead] at this
    exact ⟨_, this⟩

omit [NeZero N] in
/-- The moves of a slot lie below the bound. -/
theorem slot_gen_moves_lt (h : X.shapeOK T T' N n t₀ = true) {σ : ℕ} (hσ : σ < X.numSlots) :
    ∀ q ∈ ((X.slots T T').gen σ).moves, q.1 < N ∧ q.2 < N := fun q hq => by
  obtain ⟨hn, hpos, -, -, -, -, -, hrow, hslot⟩ := shape_spec h
  obtain ⟨ho, hoi, -⟩ := hslot σ hσ
  have := slotMoves_lt (hrow _ ho).1 (T.rowDeg (X.origin σ).1) hoi q hq
  omega

/-- **A checked combination keeps the filtration and raises the degree by its shift.** -/
theorem combine_mem (hshape : X.shapeOK T T' N n t₀ = true) {A : Stage} (hA : A.pos = T.pos + 1)
    (hdead : A.dead = T'.dead) {dh : ℕ}
    {pl : ℕ → List (ℕ × Coefficient)}
    (h : (List.range A.size).all (X.combineOK T T' N A dh pl) = true) {i p : ℤ} {v : Chain N}
    (hv : v ∈ A.complex n π i p) :
    combine pl A.size v ∈ (X.slots T T').complex n π (i + dh) p := by
  simp only [Step.combineOK, force_eq, List.all_eq_true, List.mem_range, allOf_eq_true,
      Bool.and_eq_true,
    Nat.blt_eq, Nat.beq_eq] at h
  have hP : (X.slots T T').deadSet N = A.deadSet N := by
    simp only [Stage.deadSet, Step.slots, hdead]
  rw [Stage.mem_complex] at hv ⊢
  intro σ s
  have hpt : ∀ q : Submodule ℂ ((Fin N → Bool) → ℂ),
      (∀ j < A.size, ∀ e ∈ pl j, e.1 = σ → A.InPlace n i j s →
        (fun κ => e.2.value (onNumbers κ) * v j s κ) ∈ q) → combine pl A.size v σ s ∈ q := by
    intro q hq
    have e1 : combine pl A.size v σ s = ∑ j ∈ Finset.range A.size, ((pl j).map
        fun e : ℕ × Coefficient => (fun κ : Fin N → Bool =>
          if e.1 = σ then e.2.value (onNumbers κ) * v j s κ else (0 : ℂ))).sum := by
      funext κ
      simp only [combine, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      induction pl j with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
    rw [e1]
    refine Submodule.sum_mem _ fun j hj => listSum_mem fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    by_cases heσ : e.1 = σ
    · simp only [heσ, if_true]
      by_cases hj' : A.InPlace n i j s
      · exact hq j (Finset.mem_range.1 hj) e he heσ hj'
      · rw [(hv j s).2 hj']
        convert q.zero_mem using 1
        funext κ
        simp
    · simp only [heσ, if_false]
      exact q.zero_mem
  refine ⟨fun hip => hpt _ fun j hj e he heσ hj' => ?_, fun hip => ?_⟩
  · obtain ⟨hf, hall⟩ := h j hj
    obtain ⟨⟨⟨hσ, hh⟩, hE⟩, -⟩ := hall e he
    subst heσ
    rw [hP]
    refine entry_mul_mem (fun q hq => ⟨(of_pairsBelow hf q hq).1, (of_pairsBelow hf q hq).2.1⟩)
      (fun q hq => slot_gen_moves_lt hshape hσ q hq) hE (le_of_eq ?_)
      ((hv j s).1 hj')
    rw [hA, show (X.slots T T').pos = T.pos + 1 from rfl]
    ring
  · refine (Submodule.mem_bot ℂ).1 (hpt ⊥ fun j hj e he heσ hj' => absurd ?_ hip)
    obtain ⟨⟨⟨hσ, hh⟩, -⟩, -⟩ := (h j hj).2 e he
    subst heσ
    refine ⟨hσ, ?_, ?_⟩
    · rw [show (X.slots T T').pos = T.pos + 1 from rfl, ← hA]; exact hj'.2.1
    · have := hj'.2.2
      rw [hA] at this
      rw [show (X.slots T T').pos = T.pos + 1 from rfl, hh]
      push_cast
      omega

end ColourScan

end KhovanovB
