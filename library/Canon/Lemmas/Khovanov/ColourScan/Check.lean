/-
The equations of a step of a scan, checked on bit masks.
-/
import Canon.Lemmas.Khovanov.ColourScan.Rows
import Canon.Lemmas.Khovanov.ColourScan.Step

/-!
# The equations of a step

The differential of the old stage on chains given on the slots is the saddles of the later
crossings and a sum over entries.  That the map of a step commutes with the differentials at the
rows of kept slots and of targets, and what the boundary of a pivot's source is at the rows of
earlier targets, are identities between sums of products of coefficients, decided by
`KhovanovB.ColourScan.vanishesByRow` on a mask of these rows.  At the other rows, which hold
sources only, nothing is to be checked (`KhovanovB.ColourScan.IsSplit.of_defect`).

* `KhovanovB.ColourScan.Step.diff_psi`: the differential on the slots.
* `KhovanovB.ColourScan.Step.diff_sub_embed_apply`: a checked step commutes with the differentials
  at the rows of the mask.
* `KhovanovB.ColourScan.Step.exists_boundary_single`: the boundary of a checked pivot.
-/

namespace KhovanovB

namespace ColourScan

open ColourCycle Equiv LeeCube

/-- The entries out of an old generator with a smoothing, times the denominator. -/
def Stage.rowOut (T : Stage) (r : ℕ) : List (ℕ × Coefficient) :=
  ((T.gen (r / 2)).out.map fun e => (2 * e.1 + r % 2, e.2)) ++
    if r % 2 = 0 then
      [(r + 1, ⟨[(2 * T.pos, 2 * T.pos + 1)],
        [(if (T.gen (r / 2)).height % 2 = 0 then T.delta else -T.delta, [])]⟩)]
    else []

variable (T T' : Stage) (X : Step)

/-- The products in the equation of a new generator at an old generator with a smoothing. -/
def Step.chainProducts (j r : ℕ) : List Summand :=
  ((X.placeList j).flatMap fun e =>
    ((T.rowOut (X.origin e.1).1).filter fun w => Nat.beq w.1 r).map fun w =>
      (T'.delta, w.2, mulCoefficient (X.slot T e.1).coefficient e.2)) ++
  (T'.gen j).out.flatMap fun d =>
    ((X.placeList d.1).filter fun e => Nat.beq (X.origin e.1).1 r).map fun e =>
      (-T.delta, d.2, mulCoefficient (X.slot T e.1).coefficient e.2)

/-- The products in the boundary of a pivot's source at an old generator with a smoothing. -/
def Step.pivotProducts (i r : ℕ) : List Summand :=
  ((X.spreadList i).flatMap fun e =>
    ((T.rowOut (X.origin e.1).1).filter fun w => Nat.beq w.1 r).map fun w =>
      (1, w.2, mulCoefficient (X.slot T e.1).coefficient e.2)) ++
  ((X.pivot i).image.filter fun e => Nat.beq (X.origin e.1).1 r).map fun e =>
    (-1, e.2, (X.slot T e.1).coefficient)

/-- The entries out of an old generator with a smoothing, put through a function before a list. -/
def Stage.rowOutOnto {δ : Type} (T : Stage) (r : ℕ) (F : ℕ → Coefficient → δ) (acc : List δ) :
    List δ :=
  force (Nat.div r 2) fun g => force (Nat.mod r 2) fun b =>
    mapOnto (fun e => F (Nat.add (Nat.mul 2 e.1) b) e.2) (T.gen g).out
      (Bool.rec acc
        (F (Nat.succ r) ⟨[(2 * T.pos, 2 * T.pos + 1)],
          [(Bool.rec (-T.delta) T.delta (Nat.beq (Nat.mod (T.gen g).height 2) 0), [])]⟩ :: acc)
        (Nat.beq b 0))

/-- All products in the equation of a new generator, with their rows. -/
def Step.chainTagged (j : ℕ) : List (ℕ × Summand) :=
  flatOnto (fun e acc => force (X.origin e.1).1 fun r₀ => T.rowOutOnto r₀ (fun r E =>
      (r, (T'.delta, E, mulCoefficient (X.slot T e.1).coefficient e.2))) acc)
    (X.placeList j)
    (flatOnto (fun d acc => mapOnto (fun e =>
        ((X.origin e.1).1, (-T.delta, d.2, mulCoefficient (X.slot T e.1).coefficient e.2)))
      (X.placeList d.1) acc) (T'.gen j).out [])

/-- All products in the boundary of a pivot's source, with their rows. -/
def Step.pivotTagged (i : ℕ) : List (ℕ × Summand) :=
  flatOnto (fun e acc => force (X.origin e.1).1 fun r₀ => T.rowOutOnto r₀ (fun r E =>
      (r, ((1 : ℤ), E, mulCoefficient (X.slot T e.1).coefficient e.2))) acc)
    (X.spreadList i)
    (mapOnto (fun e => ((X.origin e.1).1, ((-1 : ℤ), e.2, (X.slot T e.1).coefficient)))
      (X.pivot i).image [])

/-- A slot is the target of a pivot up to a number. -/
def Role.isTargetUpTo : Role → ℕ → Bool
  | .target l, i => Nat.ble l i
  | _, _ => false

/-- The check that a mask holds the row of every slot that is no source. -/
def Step.keepOK (keep : ℕ) : Bool :=
  (List.range X.numSlots).all fun σ => match X.role σ with
    | .source _ => true
    | _ => bit keep (X.origin σ).1

/-- The check of the equation of one new generator at the rows of a mask. -/
noncomputable def Step.chainOK (keep j : ℕ) : Bool :=
  vanishesByRow keep (fun _ => true) (fun r => cat (X.rowPairs r) (X.newPairs j))
    (X.chainTagged T T' j)

/-- The check of the boundary of one pivot at the rows of the targets up to its own, which are
rows of the mask. -/
noncomputable def Step.pivotOK (keep i : ℕ) : Bool :=
  vanishesByRow keep
    (fun r => (List.range (ColourScan.numSlots (X.cuts r))).any fun l =>
      (X.role (X.first r + l)).isTargetUpTo i)
    (fun r => cat (X.rowPairs r) (X.srcPairs i)) (X.pivotTagged T i)

/-- The check of pairs of one colour below a bound. -/
def pairsOK (t₀ : List (ℕ × ℕ)) (m : ℕ) (f : List (ℕ × ℕ)) (ps : List (ℕ × ℕ)) : Bool :=
  allOf (fun q => Nat.blt q.1 m && imageBelow t₀ m f q.1 q.2) ps

/-- The check of pairs away from the points that die. -/
def Step.pairsAwayOK (N : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  allOf (fun q => Nat.blt q.1 N && Nat.blt q.2 N &&
    allOf (fun z => !(Nat.beq z q.1) && !(Nat.beq z q.2)) X.points) ps

/-- The check of the pairs of a step and of the points of the new entries. -/
def Step.linksOK (N : ℕ) (t₀ : List (ℕ × ℕ)) : Bool :=
  (List.range (2 * T.size)).all (fun r =>
    pairsBelow (2 * (T.pos + 1)) (T.rowMoves r) &&
      pairsOK t₀ (2 * (T.pos + 1)) (T.rowMoves r) (X.rowPairs r)) &&
  (List.range T'.size).all (fun j =>
    pairsBelow (2 * (T.pos + 1)) (T'.gen j).moves &&
      pairsOK t₀ (2 * (T.pos + 1)) (T'.gen j).moves (X.newPairs j) &&
      X.pairsAwayOK N (X.newPairs j) &&
      allOf (fun d => allOf (fun x => Nat.blt x N && allOf (fun z => !(Nat.beq z x)) X.points)
        d.2.points) (T'.gen j).out) &&
  (List.range X.numPivots).all fun i =>
    pairsBelow (2 * (T.pos + 1)) ((X.sources T T').gen i).moves &&
      pairsOK t₀ (2 * (T.pos + 1)) ((X.sources T T').gen i).moves (X.srcPairs i) &&
      X.pairsAwayOK N (X.srcPairs i)

variable {N : ℕ} [NeZero N] {n : ℕ} {π : (ℕ → Bool) → Perm (Fin N)} {t₀ : List (ℕ × ℕ)}

/-- The sum over the entries into rows. -/
noncomputable def Step.reach (N : ℕ) [NeZero N] : Chain N →ₗ[ℂ] Chain N where
  toFun η g s κ := ∑ σ ∈ Finset.range X.numSlots, ((T.rowOut (X.origin σ).1).map fun w =>
    if w.1 = 2 * g + bitOf s T.pos then w.2.value (onNumbers κ) else 0).sum *
      (X.slot T σ).coefficient.value (onNumbers κ) *
        liftList X.points (η σ (Function.update s T.pos false)) κ
  map_add' u v := by
    funext g s κ
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [liftList]
    ring
  map_smul' c u := by
    funext g s κ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [liftList]
    ring

variable {T T' X}

/-- Put the dead points of a list to the colour `false`. -/
def clearPoints (N : ℕ) [NeZero N] (l : List ℕ) (κ : Fin N → Bool) (z : Fin N) : Bool :=
  if z ∈ l.map (point N) then false else κ z

/-- A chain read back on a list of points. -/
theorem liftList_eq (l : List ℕ) (v : (Fin N → Bool) → ℂ) (κ : Fin N → Bool) :
    liftList l v κ =
      ((l.map fun x => root false / root (κ (point N x))).prod) * v (clearPoints N l κ) := rfl

/-- Reading back commutes with a factor that does not see the points. -/
theorem liftList_mul {l : List ℕ} {f : (Fin N → Bool) → ℂ} {κ : Fin N → Bool}
    (hf : f (clearPoints N l κ) = f κ) (v : (Fin N → Bool) → ℂ) :
    liftList l (fun κ => f κ * v κ) κ = f κ * liftList l v κ := by
  simp only [liftList_eq, hf]
  ring

/-- Reading back of a sum. -/
theorem liftList_sum {ι : Type*} (l : List ℕ) (A : Finset ι) (F : ι → (Fin N → Bool) → ℂ)
    (κ : Fin N → Bool) :
    liftList l (fun κ => ∑ j ∈ A, F j κ) κ = ∑ j ∈ A, liftList l (F j) κ := by
  simp only [liftList_eq, Finset.mul_sum]

/-- Reading back of a list sum. -/
theorem liftList_listSum {β : Type*} (l : List ℕ) (A : List β) (F : β → (Fin N → Bool) → ℂ)
    (κ : Fin N → Bool) :
    liftList l (fun κ => (A.map fun e => F e κ).sum) κ =
      (A.map fun e => liftList l (F e) κ).sum := by
  simp only [liftList_eq, ← List.sum_map_mul_left]

/-- The value of a coefficient that avoids the points does not see them. -/
theorem value_clearPoints {E : Coefficient} {l : List ℕ} (hl : ∀ z ∈ l, z < N)
    (hE : ∀ x ∈ E.points, x < N ∧ x ∉ l) (κ : Fin N → Bool) :
    E.value (onNumbers (clearPoints N l κ)) = E.value (onNumbers κ) := by
  refine Coefficient.value_congr fun x hx => ?_
  simp only [onNumbers, clearPoints]
  rw [if_neg]
  simp only [List.mem_map, not_exists, not_and]
  exact fun z hz e => (hE x hx).2 (point_injective (hl z hz) (hE x hx).1 e ▸ hz)

omit [NeZero N] in
/-- A sum over a filtered list. -/
theorem sum_map_filter {β : Type*} (l : List β) (p : β → Bool) (f : β → ℂ) :
    ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : p a <;> simp [h, ih]

/-- **A combination read back**: a weighted sum over the slots is one over the generators. -/
theorem sum_combine {A : Stage} (hX : ∀ z ∈ X.points, z < N) {pl : ℕ → List (ℕ × Coefficient)}
    (hpl : ∀ j < A.size, ∀ e ∈ pl j, e.1 < X.numSlots ∧ ∀ x ∈ e.2.points, x < N ∧ x ∉ X.points)
    (c : ℕ → ℂ) (v : Chain N) (s : ℕ → Bool) (κ : Fin N → Bool) :
    ∑ σ ∈ Finset.range X.numSlots, c σ * liftList X.points (combine pl A.size v σ s) κ =
      ∑ j ∈ Finset.range A.size, ((pl j).map fun e => c e.1 * e.2.value (onNumbers κ)).sum *
        liftList X.points (v j s) κ := by
  have h1 : ∀ σ, liftList X.points (combine pl A.size v σ s) κ =
      ∑ j ∈ Finset.range A.size, ((pl j).map fun e =>
        if e.1 = σ then e.2.value (onNumbers κ) * liftList X.points (v j s) κ else 0).sum := by
    intro σ
    show liftList X.points (fun κ => ∑ j ∈ Finset.range A.size, ((pl j).map fun e =>
      if e.1 = σ then e.2.value (onNumbers κ) * v j s κ else 0).sum) κ = _
    rw [liftList_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [liftList_listSum]
    refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun e he => ?_)
    by_cases h : e.1 = σ
    · simp only [h, if_true]
      exact liftList_mul (f := fun κ => e.2.value (onNumbers κ))
        (value_clearPoints hX (hpl j (Finset.mem_range.1 hj) e he).2 κ) _
    · simp [h, liftList_eq]
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h2 : ∀ l : List (ℕ × Coefficient), (∀ e ∈ l, e.1 < X.numSlots) →
      ∑ σ ∈ Finset.range X.numSlots, c σ * (l.map fun e =>
        if e.1 = σ then e.2.value (onNumbers κ) * liftList X.points (v j s) κ else 0).sum =
      (l.map fun e => c e.1 * e.2.value (onNumbers κ)).sum * liftList X.points (v j s) κ := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, add_mul,
        ih fun e he => hl e (List.mem_cons_of_mem _ he)]
      congr 1
      simp only [mul_ite, mul_zero]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (hl a List.mem_cons_self))]
      ring
  exact h2 _ fun e he => (hpl j (Finset.mem_range.1 hj) e he).1

omit [NeZero N] in
/-- The signed sum is additive over a finite sum. -/
theorem edgeSum_sum {ι : Type*} (k : ℕ → Bool) (s : ℕ → Bool) (L : List ℕ) (A : Finset ι)
    (F : ι → (ℕ → Bool) → ℂ) :
    edgeSum k L s (fun s' => ∑ j ∈ A, F j s') = ∑ j ∈ A, edgeSum k L s (F j) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact edgeSum_eq_zero fun _ _ _ => rfl
  | insert a A ha ih => simp only [Finset.sum_insert ha, edgeSum_add, ih]

omit [NeZero N] in
/-- The signed sum sees a state only on its crossings. -/
theorem edgeSum_congr_state (k : ℕ → Bool) {s s' : ℕ → Bool} {G G' : (ℕ → Bool) → ℂ} :
    ∀ {L : List ℕ}, (∀ c ∈ L, s c = s' c ∧
      G (Function.update s c false) = G' (Function.update s' c false)) →
    edgeSum k L s G = edgeSum k L s' G' := by
  intro L
  induction L with
  | nil => exact fun _ => rfl
  | cons c L ih =>
    intro h
    simp only [edgeSum, (h c List.mem_cons_self).1, (h c List.mem_cons_self).2,
      ih fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- The saddles of the later crossings on the slots, read back. -/
theorem psi_outer (h : X.shapeOK T T' N n t₀ = true) (η : Chain N) (g : ℕ) (s : ℕ → Bool)
    (κ : Fin N → Bool) :
    X.psi T N ((X.slots T T').outer n η) g s κ =
      (-1) ^ ((T.gen g).height + bitOf s T.pos) *
        edgeSum (onNumbers κ) (tail n (T.pos + 1)) s fun s' => X.psi T N η g s' κ := by
  obtain ⟨hn, hpos, -, hd, -, hlt, hXlt, -, -⟩ := shape_spec h
  show ∑ σ ∈ Finset.range X.numSlots, _ =
    _ * edgeSum _ _ _ fun s' => ∑ σ ∈ Finset.range X.numSlots, _
  rw [edgeSum_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hbit : ∀ c ∈ tail n (T.pos + 1),
      bitOf (Function.update s c false) T.pos = bitOf s T.pos ∧
      Function.update (Function.update s c false) T.pos false =
        Function.update (Function.update s T.pos false) c false := fun c hc => by
    have hne : T.pos ≠ c := by have := mem_tail.1 hc; omega
    exact ⟨by simp only [bitOf, Function.update_of_ne hne], Function.update_comm hne.symm _ _ _⟩
  by_cases ho : (X.origin σ).1 = 2 * g + bitOf s T.pos
  swap
  · rw [if_neg ho, edgeSum_eq_zero, mul_zero]
    intro c hc _
    rw [if_neg (by rw [(hbit c hc).1]; exact ho)]
  rw [if_pos ho]
  have hh : ((X.slots T T').gen σ).height = (T.gen g).height + bitOf s T.pos := by
    simp only [Step.slots, Stage.rowHeight, ho, (div_mod_bitOf g s T.pos).1,
      (div_mod_bitOf g s T.pos).2]
  show _ * liftList X.points (fun κ => (-1) ^ ((X.slots T T').gen σ).height *
      edgeSum (onNumbers κ) (tail n (T.pos + 1)) (Function.update s T.pos false)
        fun s' => η σ s' κ) κ = _
  rw [hh, liftList_eq]
  -- the saddles do not see the points that die
  have hpts : ∀ c ∈ tail n (T.pos + 1), ∀ x, x = 2 * c ∨ x = 2 * c + 1 →
      onNumbers (clearPoints N X.points κ) x = onNumbers κ x := by
    intro c hc x hx
    have := mem_tail.1 hc
    simp only [onNumbers, clearPoints]
    rw [if_neg]
    simp only [List.mem_map, not_exists, not_and]
    intro z hz e
    have h1 := hXlt z hz
    have h2 := point_injective (by omega) (by omega) e
    omega
  have hedge : ∀ (L : List ℕ), (∀ c ∈ L, c ∈ tail n (T.pos + 1)) → ∀ G : (ℕ → Bool) → ℂ,
      edgeSum (onNumbers (clearPoints N X.points κ)) L (Function.update s T.pos false) G =
        edgeSum (onNumbers κ) L (Function.update s T.pos false) G := by
    intro L
    induction L with
    | nil => exact fun _ _ => rfl
    | cons c L ih =>
      intro hL G
      simp only [edgeSum, pairValue, hpts c (hL c List.mem_cons_self) _ (Or.inl rfl),
        hpts c (hL c List.mem_cons_self) _ (Or.inr rfl),
        ih fun d hd => hL d (List.mem_cons_of_mem _ hd)]
  rw [hedge _ fun _ hc => hc]
  have h3 : edgeSum (onNumbers κ) (tail n (T.pos + 1)) s
      (fun s' => if (X.origin σ).1 = 2 * g + bitOf s' T.pos then
        (X.slot T σ).coefficient.value (onNumbers κ) *
          liftList X.points (η σ (Function.update s' T.pos false)) κ else 0) =
      edgeSum (onNumbers κ) (tail n (T.pos + 1)) (Function.update s T.pos false)
        fun s' => ((X.slot T σ).coefficient.value (onNumbers κ) *
          (X.points.map fun x => root false / root (κ (point N x))).prod) *
          η σ s' (clearPoints N X.points κ) := by
    refine edgeSum_congr_state _ fun c hc => ⟨?_, ?_⟩
    · rw [Function.update_of_ne]
      have := mem_tail.1 hc
      omega
    · rw [if_pos (by rw [(hbit c hc).1]; exact ho), (hbit c hc).2, liftList_eq, mul_assoc]
  rw [h3, edgeSum_mul]
  ring

/-- **The differential on chains given on the slots.** -/
theorem Step.diff_psi (h : X.shapeOK T T' N n t₀ = true) (hδ : T.delta ≠ 0) (η : Chain N) :
    T.diff n (X.psi T N η) =
      X.psi T N ((X.slots T T').outer n η) + (T.delta : ℂ)⁻¹ • X.reach T N η := by
  obtain ⟨hn, hpos, -, -, -, -, -, -, hslot⟩ := shape_spec h
  funext g s κ
  simp only [Stage.diff, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, psi_outer h]
  obtain ⟨hbdiv, hbmod⟩ := div_mod_bitOf g s T.pos
  have hb2 := bitOf_lt s T.pos
  -- the entries of the old stage
  have hin : T.inner (X.psi T N η) g s κ = ∑ σ ∈ Finset.range X.numSlots,
      (if (X.origin σ).1 % 2 = bitOf s T.pos then
        ((T.gen ((X.origin σ).1 / 2)).out.map fun e =>
          if e.1 = g then e.2.value (onNumbers κ) else 0).sum else 0) *
      (X.slot T σ).coefficient.value (onNumbers κ) *
        liftList X.points (η σ (Function.update s T.pos false)) κ := by
    show ∑ g₀ ∈ Finset.range T.size, ((T.gen g₀).out.map fun e =>
      if e.1 = g then e.2.value (onNumbers κ) * X.psi T N η g₀ s κ else 0).sum = _
    have e1 : ∀ g₀, ((T.gen g₀).out.map fun e =>
        if e.1 = g then e.2.value (onNumbers κ) * X.psi T N η g₀ s κ else 0).sum =
        ((T.gen g₀).out.map fun e => if e.1 = g then e.2.value (onNumbers κ) else 0).sum *
          X.psi T N η g₀ s κ := by
      intro g₀
      rw [← List.sum_map_mul_right]
      refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun e _ => ?_)
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun g₀ _ => e1 g₀]
    show ∑ g₀ ∈ Finset.range T.size, _ * ∑ σ ∈ Finset.range X.numSlots, _ = _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    have ho := (hslot σ (Finset.mem_range.1 hσ)).1
    rw [Finset.sum_eq_single ((X.origin σ).1 / 2)]
    · by_cases hp : (X.origin σ).1 % 2 = bitOf s T.pos
      · rw [if_pos hp, if_pos (by omega)]
        ring
      · rw [if_neg hp, if_neg (by omega)]
        ring
    · intro g₀ _ hne
      rw [if_neg (by omega), mul_zero]
    · intro hne
      exact absurd (Finset.mem_range.2 (by omega)) hne
  -- the saddle of the new crossing
  have hnew : (if s T.pos then pairValue (onNumbers κ) (2 * T.pos, 2 * T.pos + 1) *
      X.psi T N η g (Function.update s T.pos false) κ else 0) =
      ∑ σ ∈ Finset.range X.numSlots,
        (if (X.origin σ).1 + 1 = 2 * g + bitOf s T.pos ∧ (X.origin σ).1 % 2 = 0 then
          pairValue (onNumbers κ) (2 * T.pos, 2 * T.pos + 1) else 0) *
        (X.slot T σ).coefficient.value (onNumbers κ) *
          liftList X.points (η σ (Function.update s T.pos false)) κ := by
    cases hs : s T.pos
    · rw [if_neg Bool.false_ne_true]
      refine (Finset.sum_eq_zero fun σ _ => ?_).symm
      have : bitOf s T.pos = 0 := by simp [bitOf, hs]
      rw [if_neg (by omega), zero_mul, zero_mul]
    · rw [if_pos rfl]
      show _ * ∑ σ ∈ Finset.range X.numSlots, _ = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hb1 : bitOf s T.pos = 1 := by simp [bitOf, hs]
      have hb0 : bitOf (Function.update s T.pos false) T.pos = 0 := by simp [bitOf]
      rw [hb0, Function.update_idem, hb1]
      by_cases hp : (X.origin σ).1 = 2 * g + 0
      · rw [if_pos hp, if_pos ⟨by omega, by omega⟩]
        ring
      · rw [if_neg hp, if_neg (by omega)]
        ring
  have htail : T.outer n (X.psi T N η) g s κ = (-1) ^ (T.gen g).height *
      ((if s T.pos then pairValue (onNumbers κ) (2 * T.pos, 2 * T.pos + 1) *
        X.psi T N η g (Function.update s T.pos false) κ else 0) +
      (if s T.pos then -1 else 1) *
        edgeSum (onNumbers κ) (tail n (T.pos + 1)) s fun s' => X.psi T N η g s' κ) := by
    show _ * edgeSum _ (tail n T.pos) _ _ = _
    rw [tail_succ hpos, edgeSum]
  have hsign : (-1 : ℂ) ^ (T.gen g).height * (if s T.pos then -1 else 1) =
      (-1) ^ ((T.gen g).height + bitOf s T.pos) := by
    cases hs : s T.pos <;> simp [bitOf, hs, pow_succ]
  rw [htail, mul_add, ← mul_assoc _ (if s T.pos then (-1 : ℂ) else 1), hsign, hin, hnew]
  have hreach : X.reach T N η g s κ = ∑ σ ∈ Finset.range X.numSlots,
      ((if (X.origin σ).1 % 2 = bitOf s T.pos then
        ((T.gen ((X.origin σ).1 / 2)).out.map fun e =>
          if e.1 = g then e.2.value (onNumbers κ) else 0).sum else 0) +
        (T.delta : ℂ) * (-1) ^ (T.gen g).height *
          (if (X.origin σ).1 + 1 = 2 * g + bitOf s T.pos ∧ (X.origin σ).1 % 2 = 0 then
            pairValue (onNumbers κ) (2 * T.pos, 2 * T.pos + 1) else 0)) *
      (X.slot T σ).coefficient.value (onNumbers κ) *
        liftList X.points (η σ (Function.update s T.pos false)) κ := by
    show ∑ σ ∈ Finset.range X.numSlots, _ = _
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 2
    rw [Stage.rowOut, List.map_append, List.sum_append]
    congr 1
    · rw [List.map_map]
      by_cases hp : (X.origin σ).1 % 2 = bitOf s T.pos
      · rw [if_pos hp]
        refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun e _ => ?_)
        show (if 2 * e.1 + _ = _ then _ else _) = _
        by_cases he : e.1 = g
        · rw [if_pos (by omega), if_pos he]
        · rw [if_neg (by omega), if_neg he]
      · rw [if_neg hp]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
        exact if_neg fun e' : 2 * e.1 + (X.origin σ).1 % 2 = 2 * g + bitOf s T.pos => hp (by omega)
    · by_cases hp : (X.origin σ).1 % 2 = 0
      · rw [if_pos hp]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hp,
          and_true]
        by_cases he : (X.origin σ).1 + 1 = 2 * g + bitOf s T.pos
        · rw [if_pos he, if_pos he, show (X.origin σ).1 / 2 = g by omega]
          simp only [Coefficient.value, monValue, List.map_cons, List.map_nil, List.prod_cons,
            List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero]
          rcases Nat.mod_two_eq_zero_or_one (T.gen g).height with hh | hh
          · rw [if_pos hh, (Nat.even_iff.2 hh).neg_one_pow]; ring
          · rw [if_neg (by omega), (Nat.odd_iff.2 hh).neg_one_pow]; push_cast; ring
        · rw [if_neg he, if_neg he, mul_zero]
      · rw [if_neg hp, if_neg fun hh => hp hh.2]
        simp
  rw [hreach]
  have hne : (T.delta : ℂ) ≠ 0 := by exact_mod_cast hδ
  simp only [Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]
  have e2 : ∀ σ : ℕ, (T.delta : ℂ)⁻¹ * ((T.delta : ℂ) * (-1) ^ (T.gen g).height *
      (if (X.origin σ).1 + 1 = 2 * g + bitOf s T.pos ∧ (X.origin σ).1 % 2 = 0 then
        pairValue (onNumbers κ) (2 * T.pos, 2 * T.pos + 1) else 0) *
      (X.slot T σ).coefficient.value (onNumbers κ) *
      liftList X.points (η σ (Function.update s T.pos false)) κ) =
      (-1) ^ (T.gen g).height * ((if (X.origin σ).1 + 1 = 2 * g + bitOf s T.pos ∧
        (X.origin σ).1 % 2 = 0 then pairValue (onNumbers κ) (2 * T.pos, 2 * T.pos + 1) else 0) *
      (X.slot T σ).coefficient.value (onNumbers κ) *
      liftList X.points (η σ (Function.update s T.pos false)) κ) := by
    intro σ
    field_simp
  simp only [e2]
  ring

omit [NeZero N] in
/-- The row of a slot that is no source is in a checked mask. -/
theorem bit_of_keepOK {keep σ : ℕ} (h : X.keepOK keep = true) (hσ : σ < X.numSlots)
    (hs : ∀ i, X.role σ ≠ .source i) : bit keep (X.origin σ).1 = true := by
  simp only [Step.keepOK, List.all_eq_true, List.mem_range] at h
  have := h σ hσ
  split at this
  · exact absurd ‹X.role σ = _› (hs _)
  · exact this

omit [NeZero N] in
/-- The row of the targets up to a number is in a checked mask. -/
theorem bit_of_isTargetUpTo {keep r k : ℕ} (hkeep : X.keepOK keep = true)
    (h : X.shapeOK T T' N n t₀ = true) (hr : r < 2 * T.size)
    (hany : ((List.range (ColourScan.numSlots (X.cuts r))).any fun l =>
      (X.role (X.first r + l)).isTargetUpTo k) = true) : bit keep r = true := by
  obtain ⟨-, -, -, -, -, -, -, hrow, -⟩ := shape_spec h
  obtain ⟨l, hl, hl'⟩ := List.any_eq_true.1 hany
  obtain ⟨hlt, ho⟩ := (hrow r hr).2.2 l (List.mem_range.1 hl)
  rw [show r = (X.origin (X.first r + l)).1 by rw [ho]]
  refine bit_of_keepOK hkeep hlt fun i hi => ?_
  rw [hi] at hl'
  exact Bool.false_ne_true hl'

omit [NeZero N] in
/-- The entries out of a row before a list. -/
theorem rowOutOnto_eq {δ : Type} (T : Stage) (r : ℕ) (F : ℕ → Coefficient → δ) (acc : List δ) :
    T.rowOutOnto r F acc = (T.rowOut r).map (fun w => F w.1 w.2) ++ acc := by
  simp only [Stage.rowOutOnto, force_eq, mapOnto_eq, Stage.rowOut, List.map_append, List.map_map,
    List.append_assoc, show ∀ a b, Nat.add a b = a + b from fun _ _ => rfl,
    show ∀ a b, Nat.mul a b = a * b from fun _ _ => rfl,
    show ∀ a b, Nat.mod a b = a % b from fun _ _ => rfl,
    show ∀ a b, Nat.div a b = a / b from fun _ _ => rfl]
  congr 1
  rcases Nat.mod_two_eq_zero_or_one r with e | e
  · rw [e, if_pos rfl]
    rcases Nat.mod_two_eq_zero_or_one (T.gen (r / 2)).height with e' | e'
    · simp [e']
    · simp [e']
      rfl
  · rw [e, if_neg (by omega)]
    rfl

omit [NeZero N] in
/-- The products at a row in the equation of a new generator. -/
theorem atRow_chainTagged (j r : ℕ) :
    atRow r (X.chainTagged T T' j) = X.chainProducts T T' j r := by
  have h : ∀ (l : List (ℕ × Coefficient)) (G : ℕ × Coefficient → ℕ → Coefficient → ℕ × Summand)
      (acc : List (ℕ × Summand)),
      flatOnto (fun e acc => force (X.origin e.1).1 fun r₀ => T.rowOutOnto r₀ (G e) acc) l acc =
        (l.flatMap fun e => (T.rowOut (X.origin e.1).1).map fun w => G e w.1 w.2) ++ acc := by
    intro l G acc
    simp only [force_eq, rowOutOnto_eq, ← mapOnto_eq]
    exact flatOnto_eq (fun e w => G e w.1 w.2) (fun e => T.rowOut (X.origin e.1).1) l acc
  unfold Step.chainTagged atRow
  rw [h, flatOnto_eq, List.append_nil]
  simp only [Step.chainProducts, List.filter_append, List.map_append, List.filter_flatMap,
    List.map_flatMap, List.filter_map, List.map_map]
  rfl

omit [NeZero N] in
/-- The products at a row in the boundary of a pivot's source. -/
theorem atRow_pivotTagged (i r : ℕ) :
    atRow r (X.pivotTagged T i) = X.pivotProducts T i r := by
  have h : ∀ (l : List (ℕ × Coefficient)) (G : ℕ × Coefficient → ℕ → Coefficient → ℕ × Summand)
      (acc : List (ℕ × Summand)),
      flatOnto (fun e acc => force (X.origin e.1).1 fun r₀ => T.rowOutOnto r₀ (G e) acc) l acc =
        (l.flatMap fun e => (T.rowOut (X.origin e.1).1).map fun w => G e w.1 w.2) ++ acc := by
    intro l G acc
    simp only [force_eq, rowOutOnto_eq, ← mapOnto_eq]
    exact flatOnto_eq (fun e w => G e w.1 w.2) (fun e => T.rowOut (X.origin e.1).1) l acc
  unfold Step.pivotTagged atRow
  rw [h, mapOnto_eq, List.append_nil]
  simp only [Step.pivotProducts, List.filter_append, List.map_append, List.filter_flatMap,
    List.map_flatMap, List.filter_map, List.map_map]
  rfl

/-- Checked pairs have one colour in an invariant colouring. -/
theorem eq_of_pairsOK (hπ : IsSetting n t₀ π) (hn : 2 * n ≤ N) {m : ℕ} (hm : m ≤ 2 * n)
    {f ps : List (ℕ × ℕ)} (hf : pairsBelow m f = true) (h : pairsOK t₀ m f ps = true)
    {s : ℕ → Bool} (hs : ∀ c, 2 * c < m → s c = false) {κ : Fin N → Bool}
    (hκ : Invariant (π s * swapsPerm N f) κ) {q : ℕ × ℕ} (hq : q ∈ ps) :
    onNumbers κ q.1 = onNumbers κ q.2 := by
  simp only [pairsOK, allOf_eq_true, Bool.and_eq_true, Nat.blt_eq, imageBelow, force_eq,
    Nat.beq_eq] at h
  obtain ⟨hx, hw, hz⟩ := h q hq
  have hf' : ∀ r ∈ f, r.1 < N ∧ r.2 < N := fun r hr => by
    have := of_pairsBelow hf r hr
    omega
  have e : (π s * swapsPerm N f) (point N q.1) = point N q.2 := by
    rw [Perm.mul_apply, (swapsPerm_point hf' (by omega)).1, hπ.table s _ (by omega)
      (hs _ (by omega)), hz]
  rw [onNumbers, onNumbers, ← e]
  exact (hκ _).symm

/-- **A checked product sum kills a chain read back.** -/
theorem sum_mul_liftList_eq_zero (hX : ∀ z ∈ X.points, z < N) {ps qs : List (ℕ × ℕ)}
    {l : List Summand} {κ : Fin N → Bool}
    (hl : (∀ q ∈ ps ++ qs, onNumbers κ q.1 = onNumbers κ q.2) →
      (l.map (summandValue (onNumbers κ))).sum = 0)
    (hps : ∀ q ∈ ps, onNumbers κ q.1 = onNumbers κ q.2) (hqs : X.pairsAwayOK N qs = true)
    {P : Finset (Fin N)} {e : Perm (Fin N)} {M : ℤ} {v : (Fin N → Bool) → ℂ}
    (hv : v ∈ RFil P e M)
    (hq' : ∀ κ' : Fin N → Bool, Invariant e κ' → ∀ q ∈ qs, onNumbers κ' q.1 = onNumbers κ' q.2) :
    (l.map (summandValue (onNumbers κ))).sum * liftList X.points v κ = 0 := by
  by_cases hne : v (clearPoints N X.points κ) = 0
  · rw [liftList_eq, hne]
    ring
  have hinv : Invariant e (clearPoints N X.points κ) := by
    by_contra hh
    exact hne (eq_zero_of_mem_rfil hv fun h => hh h.2)
  have hq := hq' _ hinv
  simp only [Step.pairsAwayOK, allOf_eq_true, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true']
    at hqs
  rw [hl fun q hq1 => ?_, zero_mul]
  rcases List.mem_append.1 hq1 with hq1 | hq1
  · exact hps q hq1
  · obtain ⟨⟨hlt1, hlt2⟩, haway⟩ := hqs q hq1
    have e1 : ∀ x, x < N → (∀ z ∈ X.points, z ≠ x) →
        onNumbers (clearPoints N X.points κ) x = onNumbers κ x := by
      intro x hx hne'
      simp only [onNumbers, clearPoints]
      rw [if_neg]
      simp only [List.mem_map, not_exists, not_and]
      exact fun z hz e => hne' z hz (point_injective (hX z hz) hx e)
    have := hq q hq1
    rwa [e1 _ hlt1 fun z hz e => by have := (haway z hz).1; subst e; simp at this,
      e1 _ hlt2 fun z hz e => by have := (haway z hz).2; subst e; simp at this] at this

omit [NeZero N] in
/-- The coefficients of a checked combination avoid the points that die. -/
theorem of_combineOK {A : Stage} {dh : ℕ} {pl : ℕ → List (ℕ × Coefficient)}
    (h : (List.range A.size).all (X.combineOK T T' N A dh pl) = true) :
    ∀ j < A.size, ∀ e ∈ pl j, (e.1 < X.numSlots ∧ ∀ x ∈ e.2.points, x < N ∧ x ∉ X.points) ∧
      ((X.slots T T').gen e.1).height = (A.gen j).height + dh := by
  simp only [Step.combineOK, force_eq, List.all_eq_true, List.mem_range, allOf_eq_true,
    Bool.and_eq_true,
    Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true'] at h
  intro j hj e he
  obtain ⟨⟨⟨hσ, hh⟩, -⟩, hpt⟩ := (h j hj).2 e he
  refine ⟨⟨hσ, fun x hx => ⟨(hpt x hx).2, fun hm => ?_⟩⟩, hh⟩
  have := (hpt x hx).1 x hm
  simp at this

/-- The saddles of the later crossings commute with a checked combination. -/
theorem combine_outer {A : Stage} (hA : A.pos = T.pos + 1) {dh : ℕ}
    {pl : ℕ → List (ℕ × Coefficient)}
    (h : (List.range A.size).all (X.combineOK T T' N A dh pl) = true) (v : Chain N) :
    (X.slots T T').outer n (combine pl A.size v) =
      ((-1 : ℂ) ^ dh) • combine pl A.size (A.outer n v) := by
  funext σ s κ
  simp only [Pi.smul_apply, smul_eq_mul]
  show _ * edgeSum _ _ _ (fun s' => ∑ j ∈ Finset.range A.size, _) =
    _ * ∑ j ∈ Finset.range A.size, _
  rw [edgeSum_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [edgeSum_list_sum, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun e he => ?_)
  by_cases heσ : e.1 = σ
  · simp only [heσ, if_true]
    rw [edgeSum_mul, ← heσ, (of_combineOK h j (Finset.mem_range.1 hj) e he).2]
    show _ = _ * (_ * (_ * edgeSum _ (tail n A.pos) _ _))
    rw [hA, show (X.slots T T').pos = T.pos + 1 from rfl, pow_add]
    ring
  · simp only [heσ, if_false, mul_zero]
    rw [edgeSum_eq_zero fun _ _ _ => rfl, mul_zero]

omit [NeZero N] in
/-- What the check of the pairs gives. -/
theorem links_spec (h : X.linksOK T T' N t₀ = true) :
    (∀ r < 2 * T.size, pairsBelow (2 * (T.pos + 1)) (T.rowMoves r) = true ∧
      pairsOK t₀ (2 * (T.pos + 1)) (T.rowMoves r) (X.rowPairs r) = true) ∧
    (∀ j < T'.size, pairsBelow (2 * (T.pos + 1)) (T'.gen j).moves = true ∧
      pairsOK t₀ (2 * (T.pos + 1)) (T'.gen j).moves (X.newPairs j) = true ∧
      X.pairsAwayOK N (X.newPairs j) = true ∧
      ∀ d ∈ (T'.gen j).out, ∀ x ∈ d.2.points, x < N ∧ x ∉ X.points) ∧
    ∀ i < X.numPivots, pairsBelow (2 * (T.pos + 1)) ((X.sources T T').gen i).moves = true ∧
      pairsOK t₀ (2 * (T.pos + 1)) ((X.sources T T').gen i).moves (X.srcPairs i) = true ∧
      X.pairsAwayOK N (X.srcPairs i) = true := by
  simp only [Step.linksOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, allOf_eq_true,
    Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, fun j hj => ?_, fun i hi => ⟨(h3 i hi).1.1, (h3 i hi).1.2, (h3 i hi).2⟩⟩
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h2 j hj
  refine ⟨a, b, c, fun e he x hx => ⟨(d e he x hx).1, fun hm => ?_⟩⟩
  have := (d e he x hx).2 x hm
  simp at this

/-- A state of a row in place smooths the scanned crossings to `0`. -/
theorem smoothed_of_inPlace {i : ℤ} {g : ℕ} {s : ℕ → Bool} (hpos : T.pos < n)
    (hip : T.InPlace n i g s) :
    ∀ c, 2 * c < 2 * (T.pos + 1) → Function.update s T.pos false c = false := fun c hc => by
  by_contra hne
  have := (admissible_succ hpos s).2 hip.2.1 c (by simpa using hne)
  omega

/-- The pairs of a row have one colour where a chain of the old stage does not vanish. -/
theorem rowPairs_eq (hπ : IsSetting n t₀ π) (h : X.shapeOK T T' N n t₀ = true)
    (hlk : X.linksOK T T' N t₀ = true) {i : ℤ} {g : ℕ} {s : ℕ → Bool} (hip : T.InPlace n i g s)
    {κ : Fin N → Bool} (hκ : Invariant (T.perm π g s) κ) :
    ∀ q ∈ X.rowPairs (2 * g + bitOf s T.pos), onNumbers κ q.1 = onNumbers κ q.2 := by
  obtain ⟨hn, hpos, -, -, -, -, -, -, -⟩ := shape_spec h
  have hr : 2 * g + bitOf s T.pos < 2 * T.size := by
    have := bitOf_lt s T.pos; have := hip.1; omega
  rw [perm_eq_rowMoves hπ h hip.1 s] at hκ
  obtain ⟨hf, hp⟩ := (links_spec hlk).1 _ hr
  exact fun q hq =>
    eq_of_pairsOK hπ hn (by omega) hf hp (smoothed_of_inPlace hpos hip) hκ hq

/-- The sum over entries at a row is a combination of the chains read back. -/
theorem reach_combine (h : X.shapeOK T T' N n t₀ = true) {A : Stage} {dh : ℕ}
    {pl : ℕ → List (ℕ × Coefficient)}
    (hA : (List.range A.size).all (X.combineOK T T' N A dh pl) = true) (v : Chain N) (g : ℕ)
    (s : ℕ → Bool) (κ : Fin N → Bool) :
    X.reach T N (combine pl A.size v) g s κ = ∑ j ∈ Finset.range A.size,
      (((pl j).flatMap fun e => ((T.rowOut (X.origin e.1).1).filter fun w =>
        Nat.beq w.1 (2 * g + bitOf s T.pos)).map fun w => ((1 : ℤ), w.2,
          mulCoefficient (X.slot T e.1).coefficient e.2)).map (summandValue (onNumbers κ))).sum *
      liftList X.points (v j (Function.update s T.pos false)) κ := by
  obtain ⟨-, -, -, hd, -, hlt, -, -, -⟩ := shape_spec h
  show ∑ σ ∈ Finset.range X.numSlots, _ = _
  rw [sum_combine (fun z hz => hlt z (by simp [hd, hz]))
    (fun j hj e he => (of_combineOK hA j hj e he).1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  induction pl j with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_map, sum_map_filter, mul_assoc, ← List.sum_map_mul_right]
    congr 1
    refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun w _ => ?_)
    simp only [Function.comp_apply, summandValue, value_mulCoefficient, Nat.beq_eq]
    split_ifs <;> simp

/-- A combination on the slots is a combination of the chains read back. -/
theorem psi_combine (h : X.shapeOK T T' N n t₀ = true) {A : Stage} {dh : ℕ}
    {pl : ℕ → List (ℕ × Coefficient)}
    (hA : (List.range A.size).all (X.combineOK T T' N A dh pl) = true) (v : Chain N) (g : ℕ)
    (s : ℕ → Bool) (κ : Fin N → Bool) :
    X.psi T N (combine pl A.size v) g s κ = ∑ j ∈ Finset.range A.size,
      (((pl j).filter fun e => Nat.beq (X.origin e.1).1 (2 * g + bitOf s T.pos)).map fun e =>
        e.2.value (onNumbers κ) * (X.slot T e.1).coefficient.value (onNumbers κ)).sum *
      liftList X.points (v j (Function.update s T.pos false)) κ := by
  obtain ⟨-, -, -, hd, -, hlt, -, -, -⟩ := shape_spec h
  have e1 : ∀ (σ : ℕ) (w : (Fin N → Bool) → ℂ),
      (if (X.origin σ).1 = 2 * g + bitOf s T.pos then
        (X.slot T σ).coefficient.value (onNumbers κ) * liftList X.points w κ else 0) =
      (if (X.origin σ).1 = 2 * g + bitOf s T.pos then
        (X.slot T σ).coefficient.value (onNumbers κ) else 0) * liftList X.points w κ :=
    fun σ w => by split_ifs <;> simp
  show ∑ σ ∈ Finset.range X.numSlots, _ = _
  rw [Finset.sum_congr rfl fun σ _ => e1 σ _,
    sum_combine (fun z hz => hlt z (by simp [hd, hz]))
      (fun j hj e he => (of_combineOK hA j hj e he).1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [sum_map_filter]
  refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun e _ => ?_)
  simp only [Nat.beq_eq]
  split_ifs <;> ring

/-- **A checked step commutes with the differentials at the rows of its mask.** -/
theorem Step.diff_sub_embed_apply (hπ : IsSetting n t₀ π) (hT : stageOK N n T = true)
    (hT' : stageOK N n T' = true) (h : X.shapeOK T T' N n t₀ = true)
    (hpl : (List.range T'.size).all (X.combineOK T T' N T' 0 X.placeList) = true)
    (hlk : X.linksOK T T' N t₀ = true) {keep : ℕ}
    (hchk : ∀ j < T'.size, X.chainOK T T' keep j = true) {i p : ℤ} {v : Chain N}
    (hv : v ∈ T'.complex n π i p) {g : ℕ} {s : ℕ → Bool}
    (hrow : bit keep (2 * g + bitOf s T.pos) = true) :
    (T.diff n (X.embed T T' N v) - X.embed T T' N (T'.diff n v)) g s = 0 := by
  obtain ⟨hn, hpos, hpos', hdd, -, hlt, -, -, -⟩ := shape_spec h
  obtain ⟨-, -, hδ, -⟩ := stage_spec hT
  obtain ⟨-, -, hδ', hT'spec⟩ := stage_spec hT'
  have hδc : (T.delta : ℂ) ≠ 0 := by exact_mod_cast hδ
  have hδc' : (T'.delta : ℂ) ≠ 0 := by exact_mod_cast hδ'
  have hin : ∀ {i} {w : Chain N}, w ∈ T'.complex n π i p →
      X.embed T T' N w ∈ T.complex n π i p := fun {i} {w} hw => by
    refine Step.psi_mem hπ h ?_
    simpa [Step.place] using combine_mem h hpos' rfl hpl hw
  have hD : T.diff n (X.embed T T' N v) - X.embed T T' N (T'.diff n v) ∈
      T.complex n π (i + 1) p :=
    Submodule.sub_mem _ ((isFiltered_of_stageOK hπ hT).map_mem _ _ _ (hin hv))
      (hin ((isFiltered_of_stageOK hπ hT').map_mem _ _ _ hv))
  have hplace : (X.slots T T').outer n (X.place T' N v) = X.place T' N (T'.outer n v) := by
    have := combine_outer (n := n) hpos' hpl v
    rwa [pow_zero, one_smul] at this
  by_cases hip : T.InPlace n (i + 1) g s
  swap
  · exact ((Stage.mem_complex.1 hD) g s).2 hip
  funext κ
  by_cases hinv : Invariant (T.perm π g s) κ
  swap
  · exact eq_zero_of_mem_rfil (((Stage.mem_complex.1 hD) g s).1 hip) fun hh => hinv hh.2
  have heq : T.diff n (X.embed T T' N v) - X.embed T T' N (T'.diff n v) =
      (T.delta : ℂ)⁻¹ • X.reach T N (X.place T' N v) -
        (T'.delta : ℂ)⁻¹ • X.psi T N (X.place T' N (T'.inner v)) := by
    rw [Step.embed, LinearMap.comp_apply, LinearMap.comp_apply, Step.diff_psi h hδ, hplace]
    simp only [Stage.diff, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    abel
  rw [heq]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Step.place]
  rw [reach_combine h hpl, psi_combine h hpl]
  set r := 2 * g + bitOf s T.pos with hr
  set s' := Function.update s T.pos false with hs'
  set B : ℕ → ℂ := fun j' =>
    (((X.placeList j').filter fun e => Nat.beq (X.origin e.1).1 r).map fun e =>
      e.2.value (onNumbers κ) * (X.slot T e.1).coefficient.value (onNumbers κ)).sum with hB
  have hX : ∀ z ∈ X.points, z < N := fun z hz => hlt z (by simp [hdd, hz])
  have hinner : ∀ j', liftList X.points (T'.inner v j' s') κ = ∑ j ∈ Finset.range T'.size,
      ((T'.gen j).out.map fun d => if d.1 = j' then d.2.value (onNumbers κ) else 0).sum *
        liftList X.points (v j s') κ := by
    intro j'
    show liftList X.points (fun κ => ∑ j ∈ Finset.range T'.size, ((T'.gen j).out.map fun d =>
      if d.1 = j' then d.2.value (onNumbers κ) * v j s' κ else 0).sum) κ = _
    rw [liftList_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [liftList_listSum, ← List.sum_map_mul_right]
    refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun d hd => ?_)
    by_cases hd' : d.1 = j'
    · simp only [hd', if_true]
      exact liftList_mul (f := fun κ => d.2.value (onNumbers κ)) (value_clearPoints hX
        (((links_spec hlk).2.1 j (Finset.mem_range.1 hj)).2.2.2 d hd) κ) _
    · simp [hd', liftList_eq]
  simp only [hinner, Finset.mul_sum]
  rw [show (∑ x ∈ Finset.range T'.size, ∑ j ∈ Finset.range T'.size,
      (T'.delta : ℂ)⁻¹ * (B x * (((T'.gen j).out.map fun d =>
        if d.1 = x then d.2.value (onNumbers κ) else 0).sum * liftList X.points (v j s') κ))) =
      ∑ j ∈ Finset.range T'.size, (T'.delta : ℂ)⁻¹ *
        ((((T'.gen j).out.map fun d => B d.1 * d.2.value (onNumbers κ)).sum) *
          liftList X.points (v j s') κ) from ?_]
  swap
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← Finset.mul_sum]
    congr 1
    suffices hl : ∀ l : List (ℕ × Coefficient), (∀ d ∈ l, d.1 < T'.size) →
        ∑ x ∈ Finset.range T'.size, B x * ((l.map fun d =>
          if d.1 = x then d.2.value (onNumbers κ) else 0).sum * liftList X.points (v j s') κ) =
        (l.map fun d => B d.1 * d.2.value (onNumbers κ)).sum * liftList X.points (v j s') κ from
      hl _ fun d hd => ((hT'spec j (Finset.mem_range.1 hj)).2 d hd).1
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hout
      simp only [List.map_cons, List.sum_cons, add_mul, mul_add, Finset.sum_add_distrib,
        ih fun d hd => hout d (List.mem_cons_of_mem _ hd), ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range, hout a List.mem_cons_self, if_true]
      ring
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hip' : T'.InPlace n i j s'
  swap
  · rw [(Stage.mem_complex.1 hv j s').2 hip']
    simp [liftList_eq]
  obtain ⟨hf, hp, haway, -⟩ := (links_spec hlk).2.1 j hj
  have hkill : ((X.chainProducts T T' j r).map (summandValue (onNumbers κ))).sum *
      liftList X.points (v j s') κ = 0 := by
    refine sum_mul_liftList_eq_zero hX (fun hq => ?_) (rowPairs_eq hπ h hlk hip hinv) haway
      ((Stage.mem_complex.1 hv j s').1 hip') fun κ' hκ' q hq =>
        eq_of_pairsOK hπ hn (by omega) hf hp (fun c hc => ?_) hκ' hq
    · rw [← atRow_chainTagged]
      exact sum_atRow_eq_zero (hchk j hj) hrow rfl fun q hq' => hq q (cat_eq _ _ ▸ hq')
    · exact smoothed_of_inPlace hpos hip c hc
  have hval : ((X.chainProducts T T' j r).map (summandValue (onNumbers κ))).sum =
      (T'.delta : ℂ) * (((X.placeList j).flatMap fun e => ((T.rowOut (X.origin e.1).1).filter
        fun w => Nat.beq w.1 r).map fun w => ((1 : ℤ), w.2,
          mulCoefficient (X.slot T e.1).coefficient e.2)).map (summandValue (onNumbers κ))).sum -
      (T.delta : ℂ) * ((T'.gen j).out.map fun d => B d.1 * d.2.value (onNumbers κ)).sum := by
    rw [Step.chainProducts, List.map_append, List.sum_append, sub_eq_add_neg,
      ← List.sum_map_mul_left, ← neg_mul, ← List.sum_map_mul_left, List.map_flatMap,
      List.map_flatMap]
    congr 1
    · rw [List.map_flatMap]
      refine congrArg (List.sum (α := ℂ)) (List.flatMap_congr fun e _ => ?_)
      simp only [List.map_map]
      refine List.map_congr_left fun w _ => ?_
      simp [summandValue]
      ring
    · induction (T'.gen j).out with
      | nil => rfl
      | cons a l ih =>
        simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]
        congr 1
        rw [List.map_map, hB, ← List.sum_map_mul_right, ← List.sum_map_mul_left]
        refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun e _ => ?_)
        simp [summandValue, value_mulCoefficient]
        ring
  rw [hval] at hkill
  field_simp
  linear_combination hkill

omit [NeZero N] in
/-- A chain with values at one generator, read at that generator. -/
theorem single_self (i : ℕ) (x : (ℕ → Bool) → (Fin N → Bool) → ℂ) : single i x i = x :=
  if_pos rfl

omit [NeZero N] in
/-- A chain with values at one generator, read elsewhere. -/
theorem single_of_ne {i j : ℕ} (hne : j ≠ i) (x : (ℕ → Bool) → (Fin N → Bool) → ℂ) :
    single i x j = 0 :=
  if_neg hne

/-- **The boundary of a checked pivot's source at the rows of the targets up to its own.** -/
theorem Step.exists_boundary_single (hπ : IsSetting n t₀ π) (hT : stageOK N n T = true)
    (h : X.shapeOK T T' N n t₀ = true)
    (hsp : (List.range X.numPivots).all
      (X.combineOK T T' N (X.sources T T') 0 X.spreadList) = true)
    (him : (List.range X.numPivots).all
      (X.combineOK T T' N (X.sources T T') 1 fun i => (X.pivot i).image) = true)
    (hlk : X.linksOK T T' N t₀ = true) {k : ℕ} (hk : k < X.numPivots)
    {keep : ℕ} (hkeep : X.keepOK keep = true) (hchk : X.pivotOK T keep k =
        true) {i p : ℤ} {x : (ℕ → Bool) → (Fin N → Bool) → ℂ}
    (hx : single k x ∈ (X.sources T T').complex n π i p) :
    ∃ ζ ∈ (X.slots T T').complex n π (i + 1) p,
      X.psi T N ζ = T.diff n (X.psi T N (X.spread N (single k x))) ∧
      ∀ r j, r < 2 * T.size → j < ColourScan.numSlots (X.cuts r) →
        ((List.range (ColourScan.numSlots (X.cuts r))).any fun l =>
          (X.role (X.first r + l)).isTargetUpTo k) = true →
        ζ (X.first r + j) =
          ((X.slots T T').outer n (X.spread N (single k x)) + (T.delta : ℂ)⁻¹ •
            combine (fun i => (X.pivot i).image) X.numPivots (single k x)) (X.first r + j) := by
  obtain ⟨hn, hpos, -, hdd, -, hlt, -, -, -⟩ := shape_spec h
  obtain ⟨-, -, hδ, -⟩ := stage_spec hT
  have hX : ∀ z ∈ X.points, z < N := fun z hz => hlt z (by simp [hdd, hz])
  have ha : X.spread N (single k x) ∈ (X.slots T T').complex n π i p := by
    have h' := combine_mem (A := X.sources T T') h rfl rfl hsp hx
    rw [Nat.cast_zero, add_zero] at h'
    exact h'
  have himg : combine (fun i => (X.pivot i).image) X.numPivots (single k x) ∈
      (X.slots T T').complex n π (i + 1) p := by
    have h' := combine_mem (A := X.sources T T') h rfl rfl him hx
    rw [Nat.cast_one] at h'
    exact h'
  obtain ⟨ζ, hζ, hpsi⟩ := Step.exists_psi hπ h
    ((isFiltered_of_stageOK hπ hT).map_mem _ _ _ (Step.psi_mem hπ h ha))
  refine ⟨ζ, hζ, hpsi, fun r j hr hj hany => ?_⟩
  set ζ' := (X.slots T T').outer n (X.spread N (single k x)) + (T.delta : ℂ)⁻¹ •
    combine (fun i => (X.pivot i).image) X.numPivots (single k x) with hζ'
  have hζ'mem : ζ' ∈ (X.slots T T').complex n π (i + 1) p := by
    refine Submodule.add_mem _ (outer_mem hπ hn (fun σ hσ => ?_) ha) (Submodule.smul_mem _ _ himg)
    intro q hq
    obtain ⟨-, -, -, -, -, -, -, hrow, hslot⟩ := shape_spec h
    obtain ⟨ho, hoi, hfirst⟩ := hslot σ hσ
    have hm := slotMoves_lt (hrow _ ho).1 (T.rowDeg (X.origin σ).1) hoi q hq
    exact ⟨hm.1, hm.2⟩
  refine sub_eq_zero.1 (Step.eq_zero_of_psi_row hπ h (Submodule.sub_mem _ hζ hζ'mem) hr
    (fun s hbit hip => ?_) hj)
  funext κ
  have hmem := Submodule.sub_mem _ (Step.psi_mem hπ h hζ) (Step.psi_mem hπ h hζ'mem)
  rw [map_sub]
  by_cases hinv : Invariant (T.perm π (r / 2) s) κ
  swap
  · exact eq_zero_of_mem_rfil (((Stage.mem_complex.1 hmem) (r / 2) s).1 hip) fun hh => hinv hh.2
  have hr2 : 2 * (r / 2) + bitOf s T.pos = r := by omega
  have heq : X.psi T N ζ - X.psi T N ζ' = (T.delta : ℂ)⁻¹ •
      (X.reach T N (X.spread N (single k x)) -
        X.psi T N (combine (fun i => (X.pivot i).image) X.numPivots (single k x))) := by
    rw [hpsi, Step.diff_psi h hδ, hζ', map_add, map_smul, smul_sub]
    abel
  rw [heq]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply, Step.spread]
  rw [show X.numPivots = (X.sources T T').size from rfl,
    reach_combine (A := X.sources T T') h hsp,
    psi_combine (A := X.sources T T') h him, hr2]
  refine mul_eq_zero_of_right _ ?_
  show ∑ j ∈ Finset.range X.numPivots, _ - ∑ j ∈ Finset.range X.numPivots, _ = _
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k (fun j _ hne => ?_)
    fun hne => absurd (Finset.mem_range.2 hk) hne]
  swap
  · rw [single_of_ne hne]
    simp [liftList_eq]
  rw [single_self]
  set s' := Function.update s T.pos false with hs'
  by_cases hx' : x s' = 0
  · rw [hx']
    simp [liftList_eq]
  have hip' : (X.sources T T').InPlace n i k s' := by
    by_contra hh
    have := (Stage.mem_complex.1 hx k s').2 hh
    rw [single_self] at this
    exact hx' this
  obtain ⟨hf, hp, haway⟩ := (links_spec hlk).2.2 k hk
  have hkill : ((X.pivotProducts T k r).map (summandValue (onNumbers κ))).sum *
      liftList X.points (x s') κ = 0 := by
    refine sum_mul_liftList_eq_zero hX (fun hq => ?_) (hr2 ▸ rowPairs_eq hπ h hlk hip hinv) haway
      (v := x s') (by have := (Stage.mem_complex.1 hx k s').1 hip'; rwa [single_self] at this)
      fun κ' hκ' q hq =>
        eq_of_pairsOK hπ hn (by omega) hf hp (smoothed_of_inPlace hpos hip) hκ' hq
    rw [← atRow_pivotTagged]
    exact sum_atRow_eq_zero hchk (bit_of_isTargetUpTo hkeep h hr hany) hany fun q hq' =>
      hq q (cat_eq _ _ ▸ hq')
  rw [← hkill, Step.pivotProducts, List.map_append, List.sum_append, List.map_map, add_mul,
    sub_eq_add_neg, ← neg_mul]
  congr 2
  rw [← neg_one_mul, ← List.sum_map_mul_left]
  refine congrArg (List.sum (α := ℂ)) (List.map_congr_left fun e _ => ?_)
  simp [summandValue]

end ColourScan

end KhovanovB
