/-
Cutting the dead points out of the circles of a scanned diagram.
-/
import Canon.Lemmas.Khovanov.ColourScan.Stage

/-!
# Cutting dead points

When a crossing is scanned some points become interior.  Each is cut out of its circle: a point on
a circle with other points is merged with the next one by a saddle, and a point that is a circle
of its own is delooped.  The chains on the circles with these points live are in bijection, degree
by degree, with tuples of chains with the points dead, one for each slot.

* `KhovanovB.ColourScan.slotAt`: the slots of a list of cuts.
* `KhovanovB.ColourScan.glue`: the bijection.
* `KhovanovB.ColourScan.exists_glue`, `KhovanovB.ColourScan.eq_zero_of_glue`: it is one.
* `KhovanovB.ColourScan.glue_apply`: its values as a sum of coefficients.
-/

namespace KhovanovB

namespace ColourScan

open ColourCycle Equiv LeeCube

/-- A slot: its moves, its degree, and the saddles and monomial of its coefficient. -/
structure Slot where
  /-- The moves. -/
  moves : List (ℕ × ℕ)
  /-- The degree. -/
  deg : ℤ
  /-- The saddles of the coefficient. -/
  saddles : List (ℕ × ℕ)
  /-- The monomial of the coefficient. -/
  monomial : List ℕ

/-- The coefficient of a slot. -/
def Slot.coefficient (σ : Slot) : Coefficient := ⟨σ.saddles, [(1, σ.monomial)]⟩

/-- A slot with a saddle before its coefficient. -/
def Slot.merge (q : ℕ × ℕ) (σ : Slot) : Slot :=
  ⟨σ.moves, σ.deg, q :: σ.saddles, σ.monomial⟩

/-- A slot with a point before its monomial. -/
def Slot.mark (x : ℕ) (σ : Slot) : Slot :=
  ⟨σ.moves, σ.deg, σ.saddles, x :: σ.monomial⟩

/-- The number of slots of a list of cuts. -/
def numSlots : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (x, y) :: cs => if x = y then numSlots cs + numSlots cs else numSlots cs

/-- The slot at a number of a list of cuts: a cut `(x, x)` deloops and gives two halves, the
second with a mark, and a cut `(x, y)` merges.  The number is read only below the number of
slots. -/
def slotAt (cs f : List (ℕ × ℕ)) (q : ℤ) (i : ℕ) : Slot :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → ℤ → ℕ → Slot) (fun f q _ => ⟨f, q, [], []⟩)
    (fun c rest ih f q i => Bool.rec (Slot.merge c (ih (cat f [c]) q i))
      (force (numSlots rest) fun m =>
        Bool.rec (Slot.mark c.1 (ih f (q - 1) (Nat.sub i m))) (ih f (q + 1) i) (Nat.blt i m))
      (Nat.beq c.1 c.2))
    cs f q i

/-- The slot of no cuts. -/
theorem slotAt_nil (f : List (ℕ × ℕ)) (q : ℤ) (i : ℕ) : slotAt [] f q i = ⟨f, q, [], []⟩ := rfl

/-- The slot of a longer list of cuts. -/
theorem slotAt_cons (x y : ℕ) (cs f : List (ℕ × ℕ)) (q : ℤ) (i : ℕ) :
    slotAt ((x, y) :: cs) f q i =
      if x = y then
        if i < numSlots cs then slotAt cs f (q + 1) i
        else (slotAt cs f (q - 1) (i - numSlots cs)).mark x
      else (slotAt cs (f ++ [(x, y)]) q i).merge (x, y) := by
  rw [← cat_eq f]
  show Bool.rec (motive := fun _ => Slot) _ (force (numSlots cs) _) (Nat.beq x y) = _
  rw [force_eq]
  split_ifs with hxy hi
  · subst hxy
    rw [Nat.beq_refl]
    show Bool.rec (motive := fun _ => Slot) _ _ (Nat.blt i (numSlots cs)) = _
    rw [(Nat.blt_eq ▸ hi : Nat.blt i (numSlots cs) = true)]
    rfl
  · subst hxy
    rw [Nat.beq_refl]
    show Bool.rec (motive := fun _ => Slot) _ _ (Nat.blt i (numSlots cs)) = _
    rw [Bool.eq_false_iff.2 fun e => hi (Nat.blt_eq ▸ e)]
    rfl
  · rw [Bool.eq_false_iff.2 fun e => hxy (Nat.eq_of_beq_eq_true e)]
    rfl

/-- A slot of a deloop in the first half. -/
theorem slotAt_left {x : ℕ} {cs f : List (ℕ × ℕ)} {q : ℤ} {i : ℕ} (hi : i < numSlots cs) :
    slotAt ((x, x) :: cs) f q i = slotAt cs f (q + 1) i := by
  rw [slotAt_cons, if_pos rfl, if_pos hi]

/-- A slot of a deloop in the second half. -/
theorem slotAt_right {x : ℕ} {cs f : List (ℕ × ℕ)} {q : ℤ} {i : ℕ} :
    slotAt ((x, x) :: cs) f q (numSlots cs + i) = (slotAt cs f (q - 1) i).mark x := by
  rw [slotAt_cons, if_pos rfl, if_neg (by omega), Nat.add_sub_cancel_left]

/-- A slot of a merge. -/
theorem slotAt_merge {x y : ℕ} (hxy : x ≠ y) {cs f : List (ℕ × ℕ)} {q : ℤ} {i : ℕ} :
    slotAt ((x, y) :: cs) f q i = (slotAt cs (f ++ [(x, y)]) q i).merge (x, y) := by
  rw [slotAt_cons, if_neg hxy]

/-- The image of a point below a bound under moves and the table of the 0-smoothings. -/
def imageBelow (t₀ : List (ℕ × ℕ)) (m : ℕ) (f : List (ℕ × ℕ)) (x z : ℕ) : Bool :=
  force (swaps f x) fun w => Nat.blt w m && Nat.beq (follow t₀ w) z

/-- The check of a list of cuts below a bound, the moves starting at `f`. -/
def cutsOK (t₀ : List (ℕ × ℕ)) (m : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], f => pairsBelow m f
  | (x, y) :: cs, f =>
    pairsBelow m f && Nat.blt x m && Nat.blt y m &&
      allOf (fun q => !(Nat.beq q.1 x) && !(Nat.beq q.2 x)) cs &&
      if x = y then imageBelow t₀ m f x x && cutsOK t₀ m cs f
      else imageBelow t₀ m (cat f [(x, y)]) x x && cutsOK t₀ m cs (cat f [(x, y)])

variable {N : ℕ} [NeZero N] {n : ℕ} {π : (ℕ → Bool) → Perm (Fin N)} {t₀ : List (ℕ × ℕ)}

/-- The points of a list of cuts. -/
def cutSet (N : ℕ) [NeZero N] (cs : List (ℕ × ℕ)) : Finset (Fin N) :=
  (cs.map fun q => point N q.1).toFinset

/-- The bijection of the slots. -/
noncomputable def glue : List (ℕ × ℕ) → (ℕ → (Fin N → Bool) → ℂ) → (Fin N → Bool) → ℂ
  | [], η => η 0
  | (x, y) :: cs, η =>
    if x = y then
      lift (point N x) (glue cs η) + fun κ =>
        (sg (κ (point N x)) : ℂ) * lift (point N x) (glue cs fun i => η (numSlots cs + i)) κ
    else fun κ => ColourCycle.flip (point N x) (point N y) κ * lift (point N x) (glue cs η) κ

/-- The data of a first cut. -/
theorem of_cutsOK_cons {x y : ℕ} {cs f : List (ℕ × ℕ)} {m : ℕ}
    (h : cutsOK t₀ m ((x, y) :: cs) f = true) :
    (∀ q ∈ f, q.1 < m ∧ q.2 < m) ∧ x < m ∧ y < m ∧ (∀ q ∈ cs, q.1 ≠ x ∧ q.2 ≠ x) ∧
      (x = y → imageBelow t₀ m f x x = true ∧ cutsOK t₀ m cs f = true) ∧
      (x ≠ y → imageBelow t₀ m (f ++ [(x, y)]) x x = true ∧
        cutsOK t₀ m cs (f ++ [(x, y)]) = true) := by
  simp only [cutsOK, Bool.and_eq_true, Nat.blt_eq, allOf_eq_true] at h
  obtain ⟨⟨⟨⟨hf, hx⟩, hy⟩, hcs⟩, hrest⟩ := h
  refine ⟨fun q hq => ⟨(of_pairsBelow hf q hq).1, (of_pairsBelow hf q hq).2.1⟩, hx, hy,
    fun q hq => by simpa [← Bool.not_eq_true, Nat.beq_eq] using hcs q hq, fun e => ?_, fun e => ?_⟩
  · rw [if_pos e] at hrest; simpa using hrest
  · rw [if_neg e] at hrest; simpa using hrest

/-- A point that passes the image check is fixed. -/
theorem fixed_of_imageBelow (hπ : IsSetting n t₀ π) {m : ℕ} (hm : m ≤ 2 * n) (hn : 2 * n ≤ N)
    {f : List (ℕ × ℕ)} (hf : ∀ q ∈ f, q.1 < m ∧ q.2 < m) {x : ℕ} (hx : x < m)
    (h : imageBelow t₀ m f x x = true) {s : ℕ → Bool} (hs : ∀ c, 2 * c < m → s c = false) :
    (π s * swapsPerm N f) (point N x) = point N x := by
  simp only [imageBelow, force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rw [Perm.mul_apply, (swapsPerm_point (fun q hq => by have := hf q hq; omega) (by omega)).1,
    hπ.table s _ (by omega) (hs _ (by omega)), h.2]

/-- A later cut is not the first point. -/
theorem point_notMem_cutSet {x : ℕ} {cs : List (ℕ × ℕ)} (hx : x < N)
    (hcs : ∀ q ∈ cs, q.1 ≠ x) (hlt : ∀ q ∈ cs, q.1 < N) : point N x ∉ cutSet N cs := by
  simp only [cutSet, List.mem_toFinset, List.mem_map]
  rintro ⟨q, hq, e⟩
  exact hcs q hq (point_injective (hlt q hq) hx e)

/-- The points of checked cuts are below the bound. -/
theorem lt_of_cutsOK {m : ℕ} : ∀ {cs f : List (ℕ × ℕ)}, cutsOK t₀ m cs f = true →
    ∀ q ∈ cs, q.1 < m
  | [], _, _ => by simp
  | (x, y) :: cs, f, h => by
    obtain ⟨-, hx, -, -, he, hne⟩ := of_cutsOK_cons h
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hx
    · by_cases e : x = y
      · exact lt_of_cutsOK (he e).2 q hq
      · exact lt_of_cutsOK (hne e).2 q hq

/-- The points of a first cut and of the later ones. -/
theorem cutSet_cons (x y : ℕ) (cs : List (ℕ × ℕ)) (P : Finset (Fin N)) :
    insert (point N x) P ∪ cutSet N cs = P ∪ cutSet N ((x, y) :: cs) := by
  ext z
  simp [cutSet]

/-- The moves of a merge. -/
theorem swapsPerm_append_single (f : List (ℕ × ℕ)) (x y : ℕ) :
    swapsPerm N (f ++ [(x, y)]) = swapsPerm N f * swap (point N x) (point N y) := by
  simp [swapsPerm]

/-- The bijection sees only the slots. -/
theorem glue_congr : ∀ (cs : List (ℕ × ℕ)) {η η' : ℕ → (Fin N → Bool) → ℂ},
    (∀ i < numSlots cs, η i = η' i) → glue cs η = glue cs η'
  | [], η, η', h => h 0 Nat.one_pos
  | (x, y) :: cs, η, η', h => by
    by_cases e : x = y
    · subst e
      simp only [numSlots, if_true] at h
      simp only [glue, if_true, glue_congr cs fun i hi => h i (by omega),
        glue_congr cs (η := fun i => η (numSlots cs + i)) (η' := fun i => η' (numSlots cs + i))
          fun i hi => h _ (by omega)]
    · simp only [numSlots, if_neg e] at h
      simp only [glue, if_neg e, glue_congr cs h]

section Bijection

variable (hπ : IsSetting n t₀ π) (hn : 2 * n ≤ N) {m : ℕ} (hm : m ≤ 2 * n) {s : ℕ → Bool}
  (hs : ∀ c, 2 * c < m → s c = false)

include hπ hn hm hs

/-- **The bijection keeps the degree.** -/
theorem glue_mem : ∀ {cs f : List (ℕ × ℕ)}, cutsOK t₀ m cs f = true → ∀ {P : Finset (Fin N)},
    Disjoint P (cutSet N cs) → ∀ (q M : ℤ) (η : ℕ → (Fin N → Bool) → ℂ),
    (∀ i < numSlots cs, η i ∈ RFil (P ∪ cutSet N cs)
      (π s * swapsPerm N (slotAt cs f q i).moves) (M - (slotAt cs f q i).deg)) →
    glue cs η ∈ RFil P (π s * swapsPerm N f) (M - q) := by
  intro cs
  induction cs with
  | nil =>
    intro f _ P _ q M η hη
    simpa [glue, slotAt_nil, cutSet] using hη 0 Nat.one_pos
  | cons c cs ih =>
    obtain ⟨x, y⟩ := c
    intro f h P hP q M η hη
    obtain ⟨hf, hx, hy, hcs, he, hne⟩ := of_cutsOK_cons h
    have hxP : point N x ∉ P := fun hh =>
      Finset.disjoint_left.1 hP hh (by simp [cutSet])
    have hxcs : ∀ f', cutsOK t₀ m cs f' = true → point N x ∉ cutSet N cs := fun f' h' =>
      point_notMem_cutSet (by omega) (fun r hr => (hcs r hr).1)
        fun r hr => by have := lt_of_cutsOK h' r hr; omega
    have hP' : ∀ f', cutsOK t₀ m cs f' = true →
        Disjoint (insert (point N x) P) (cutSet N cs) := fun f' h' =>
      Finset.disjoint_insert_left.2 ⟨hxcs f' h', hP.mono_right (by simp [cutSet])⟩
    by_cases e : x = y
    · subst e
      obtain ⟨hfix, hrest⟩ := he rfl
      have hfx := fixed_of_imageBelow hπ hm hn hf hx hfix hs
      simp only [glue, if_true]
      have h0 := ih hrest (hP' _ hrest) (q + 1) M η fun i hi => by
        have := hη i (by simp only [numSlots, if_true]; omega)
        rwa [slotAt_left hi, ← cutSet_cons] at this
      have h1 := ih hrest (hP' _ hrest) (q - 1) M (fun i => η (numSlots cs + i)) fun i hi => by
        have := hη (numSlots cs + i) (by simp only [numSlots, if_true]; omega)
        rwa [slotAt_right, ← cutSet_cons] at this
      refine Submodule.add_mem _ (rfil_antitone _ _ (by omega) (lift_mem hfx hxP h0)) ?_
      refine mul_mem_rfil (fun w hw => ?_) (lift_mem hfx hxP h1)
      have h2 := mon_mul_mem_fil hw [point N x]
      refine fil_antitone _ (le_of_eq ?_) (by simpa [mon] using h2)
      ring
    · obtain ⟨hfix, hrest⟩ := hne e
      have hf' : ∀ r ∈ f ++ [(x, y)], r.1 < m ∧ r.2 < m := fun r hr => by
        rcases List.mem_append.1 hr with hr | hr
        · exact hf r hr
        · rw [List.mem_singleton.1 hr]; exact ⟨hx, hy⟩
      have hfx := fixed_of_imageBelow hπ hm hn hf' hx hfix hs
      simp only [glue, if_neg e]
      have h0 := ih hrest (hP' _ hrest) q M η fun i hi => by
        have := hη i (by simp only [numSlots, if_neg e]; omega)
        rwa [slotAt_merge e, ← cutSet_cons] at this
      refine mul_mem_rfil (fun w hw => ?_) (lift_mem hfx hxP h0)
      have h2 := flip_mem_fil hw (fun e' => e (point_injective (by omega) (by omega) e') :
        point N x ≠ point N y)
      rw [swapsPerm_append_single, ← mul_assoc, mul_assoc, swap_mul_self, mul_one] at h2
      exact fil_antitone _ (le_of_eq (by ring)) h2

/-- **The bijection is onto.** -/
theorem exists_glue : ∀ {cs f : List (ℕ × ℕ)}, cutsOK t₀ m cs f = true → ∀ {P : Finset (Fin N)},
    Disjoint P (cutSet N cs) → ∀ (q M : ℤ) {u : (Fin N → Bool) → ℂ},
    u ∈ RFil P (π s * swapsPerm N f) (M - q) → ∃ η : ℕ → (Fin N → Bool) → ℂ,
      (∀ i < numSlots cs, η i ∈ RFil (P ∪ cutSet N cs)
        (π s * swapsPerm N (slotAt cs f q i).moves) (M - (slotAt cs f q i).deg)) ∧
      (∀ i, numSlots cs ≤ i → η i = 0) ∧ glue cs η = u := by
  intro cs
  induction cs with
  | nil =>
    intro f _ P _ q M u hu
    refine ⟨fun i => if i = 0 then u else 0, fun i hi => ?_, fun i hi => ?_, rfl⟩
    · obtain rfl : i = 0 := by simp only [numSlots] at hi; omega
      simpa [slotAt_nil, cutSet] using hu
    · simp only [numSlots] at hi
      exact if_neg (show ¬ i = 0 by omega)
  | cons c cs ih =>
    obtain ⟨x, y⟩ := c
    intro f h P hP q M u hu
    obtain ⟨hf, hx, hy, hcs, he, hne⟩ := of_cutsOK_cons h
    have hxP : point N x ∉ P := fun hh =>
      Finset.disjoint_left.1 hP hh (by simp [cutSet])
    have hP' : ∀ f', cutsOK t₀ m cs f' = true →
        Disjoint (insert (point N x) P) (cutSet N cs) := fun f' h' =>
      Finset.disjoint_insert_left.2 ⟨point_notMem_cutSet (by omega) (fun r hr => (hcs r hr).1)
        (fun r hr => by have := lt_of_cutsOK h' r hr; omega), hP.mono_right (by simp [cutSet])⟩
    by_cases e : x = y
    · subst e
      obtain ⟨hfix, hrest⟩ := he rfl
      have hfx := fixed_of_imageBelow hπ hm hn hf hx hfix hs
      obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := exists_deloop hfx hxP hu
      obtain ⟨η₀, hη₀, hz₀, he₀⟩ := ih hrest (hP' _ hrest) (q + 1) M
        (u := v₀) (by convert hv₀ using 2; ring)
      obtain ⟨η₁, hη₁, hz₁, he₁⟩ := ih hrest (hP' _ hrest) (q - 1) M
        (u := v₁) (by convert hv₁ using 2; ring)
      refine ⟨fun i => if i < numSlots cs then η₀ i else η₁ (i - numSlots cs), fun i hi => ?_,
        fun i hi => ?_, ?_⟩
      · simp only [numSlots, if_true] at hi
        rw [← cutSet_cons]
        by_cases hlt : i < numSlots cs
        · simp only [if_pos hlt]
          rw [slotAt_left hlt]
          exact hη₀ i hlt
        · obtain ⟨j, rfl⟩ : ∃ j, i = numSlots cs + j := ⟨i - numSlots cs, by omega⟩
          simp only [if_neg hlt, Nat.add_sub_cancel_left]
          rw [slotAt_right]
          exact hη₁ j (by omega)
      · simp only [numSlots, if_true] at hi
        simp only [if_neg (show ¬ i < numSlots cs by omega)]
        exact hz₁ _ (by omega)
      · simp only [glue, if_true]
        have c₀ : glue cs (fun i => if i < numSlots cs then η₀ i else η₁ (i - numSlots cs)) =
            glue cs η₀ := glue_congr cs fun i hi => if_pos hi
        have c₁ : glue cs (fun i => if numSlots cs + i < numSlots cs then η₀ (numSlots cs + i)
            else η₁ (numSlots cs + i - numSlots cs)) = glue cs η₁ := glue_congr cs fun i hi => by
          simp only [if_neg (show ¬ numSlots cs + i < numSlots cs by omega),
            Nat.add_sub_cancel_left]
        rw [c₀, c₁, he₀, he₁]
    · obtain ⟨hfix, hrest⟩ := hne e
      have hf' : ∀ r ∈ f ++ [(x, y)], r.1 < m ∧ r.2 < m := fun r hr => by
        rcases List.mem_append.1 hr with hr | hr
        · exact hf r hr
        · rw [List.mem_singleton.1 hr]; exact ⟨hx, hy⟩
      have hfx := fixed_of_imageBelow hπ hm hn hf' hx hfix hs
      have e1 : π s * swapsPerm N f =
          π s * swapsPerm N (f ++ [(x, y)]) * swap (point N x) (point N y) := by
        rw [swapsPerm_append_single, ← mul_assoc, mul_assoc, swap_mul_self, mul_one]
      rw [e1] at hu
      obtain ⟨v, hv, rfl⟩ := exists_merge hfx hxP
        (fun e' => e (point_injective (by omega) (by omega) e'.symm) :
          point N y ≠ point N x) hu
      obtain ⟨η, hη, hz, he'⟩ := ih hrest (hP' _ hrest) q M hv
      refine ⟨η, fun i hi => ?_, fun i hi => hz i (by simpa [numSlots, e] using hi), ?_⟩
      · simp only [numSlots, if_neg e] at hi
        rw [← cutSet_cons, slotAt_merge e]
        exact hη i hi
      · simp only [glue, if_neg e, he']
/-- **The bijection is one to one.** -/
theorem eq_zero_of_glue : ∀ {cs f : List (ℕ × ℕ)}, cutsOK t₀ m cs f = true →
    ∀ {P : Finset (Fin N)}, Disjoint P (cutSet N cs) → ∀ (q : ℤ) (η : ℕ → (Fin N → Bool) → ℂ),
    (∀ i < numSlots cs, ∃ M, η i ∈ RFil (P ∪ cutSet N cs)
      (π s * swapsPerm N (slotAt cs f q i).moves) M) →
    glue cs η = 0 → ∀ i < numSlots cs, η i = 0 := by
  intro cs
  induction cs with
  | nil =>
    intro f _ P _ q η _ h i hi
    obtain rfl : i = 0 := by simp only [numSlots] at hi; omega
    exact h
  | cons c cs ih =>
    obtain ⟨x, y⟩ := c
    intro f h P hP q η hη hzero i hi
    obtain ⟨hf, hx, hy, hcs, he, hne⟩ := of_cutsOK_cons h
    have hxP : point N x ∉ P := fun hh =>
      Finset.disjoint_left.1 hP hh (by simp [cutSet])
    have hP' : ∀ f', cutsOK t₀ m cs f' = true →
        Disjoint (insert (point N x) P) (cutSet N cs) := fun f' h' =>
      Finset.disjoint_insert_left.2 ⟨point_notMem_cutSet (by omega) (fun r hr => (hcs r hr).1)
        (fun r hr => by have := lt_of_cutsOK h' r hr; omega), hP.mono_right (by simp [cutSet])⟩
    -- a common lower bound for the degrees of the slots
    choose! lvl hlvl using hη
    obtain ⟨L, hL⟩ : ∃ L : ℤ, ∀ j < numSlots ((x, y) :: cs),
        L - (slotAt ((x, y) :: cs) f q j).deg ≤ lvl j := by
      obtain ⟨B, hB⟩ := ((Finset.range (numSlots ((x, y) :: cs))).image
        fun j => lvl j + (slotAt ((x, y) :: cs) f q j).deg).bddBelow
      exact ⟨B, fun j hj => by
        linarith [hB (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj)))]⟩
    have hmem : ∀ j < numSlots ((x, y) :: cs), η j ∈ RFil (P ∪ cutSet N ((x, y) :: cs))
        (π s * swapsPerm N (slotAt ((x, y) :: cs) f q j).moves)
        (L - (slotAt ((x, y) :: cs) f q j).deg) := fun j hj =>
      rfil_antitone _ _ (hL j hj) (hlvl j hj)
    by_cases e : x = y
    · subst e
      obtain ⟨hfix, hrest⟩ := he rfl
      simp only [glue, if_true] at hzero
      simp only [numSlots, if_true] at hi hmem
      have g0 : ∀ j < numSlots cs, η j ∈ RFil (insert (point N x) P ∪ cutSet N cs)
          (π s * swapsPerm N (slotAt cs f (q + 1) j).moves) (L - (slotAt cs f (q + 1) j).deg) :=
        fun j hj => by
          have := hmem j (by omega)
          rwa [slotAt_left hj, ← cutSet_cons] at this
      have g1 : ∀ j < numSlots cs, η (numSlots cs + j) ∈
          RFil (insert (point N x) P ∪ cutSet N cs)
            (π s * swapsPerm N (slotAt cs f (q - 1) j).moves) (L - (slotAt cs f (q - 1) j).deg) :=
        fun j hj => by
          have := hmem (numSlots cs + j) (by omega)
          rwa [slotAt_right, ← cutSet_cons] at this
      obtain ⟨z0, z1⟩ := eq_zero_of_deloop
        (glue_mem hπ hn hm hs hrest (hP' _ hrest) (q + 1) L η g0)
        (glue_mem hπ hn hm hs hrest (hP' _ hrest) (q - 1) L _ g1) hzero
      by_cases hlt : i < numSlots cs
      · exact ih hrest (hP' _ hrest) (q + 1) η (fun j hj => ⟨_, g0 j hj⟩) z0 i hlt
      · obtain ⟨j, rfl⟩ : ∃ j, i = numSlots cs + j := ⟨i - numSlots cs, by omega⟩
        exact ih hrest (hP' _ hrest) (q - 1) (fun k => η (numSlots cs + k))
          (fun k hk => ⟨_, g1 k hk⟩) z1 j (by omega)
    · obtain ⟨hfix, hrest⟩ := hne e
      simp only [glue, if_neg e] at hzero
      simp only [numSlots, if_neg e] at hi hmem
      have g0 : ∀ j < numSlots cs, η j ∈ RFil (insert (point N x) P ∪ cutSet N cs)
          (π s * swapsPerm N (slotAt cs (f ++ [(x, y)]) q j).moves)
          (L - (slotAt cs (f ++ [(x, y)]) q j).deg) := fun j hj => by
        have := hmem j hj
        rwa [slotAt_merge e, ← cutSet_cons] at this
      have z0 := eq_zero_of_merge
        (fun e' => e (point_injective (by omega) (by omega) e'.symm) : point N y ≠ point N x)
        (glue_mem hπ hn hm hs hrest (hP' _ hrest) q L η g0) hzero
      exact ih hrest (hP' _ hrest) q η (fun j hj => ⟨_, g0 j hj⟩) z0 i hi

end Bijection

/-- Read a chain back on all points of a list. -/
noncomputable def liftList (X : List ℕ) (v : (Fin N → Bool) → ℂ) (κ : Fin N → Bool) : ℂ :=
  ((X.map fun x => root false / root (κ (point N x))).prod) *
    v fun z => if z ∈ X.map (point N) then false else κ z

/-- A slot coefficient with a saddle before it. -/
theorem value_merge (q : ℕ × ℕ) (σ : Slot) (k : ℕ → Bool) :
    (σ.merge q).coefficient.value k = pairValue k q * σ.coefficient.value k := by
  simp [Slot.merge, Slot.coefficient, Coefficient.value, mul_assoc]

/-- A slot coefficient with a point before it. -/
theorem value_mark (x : ℕ) (σ : Slot) (k : ℕ → Bool) :
    (σ.mark x).coefficient.value k = (sg (k x) : ℂ) * σ.coefficient.value k := by
  simp [Slot.mark, Slot.coefficient, Coefficient.value, monValue]
  ring

/-- The points of the slots of cuts are points of the cuts. -/
theorem mem_points_slotAt : ∀ (cs f : List (ℕ × ℕ)) (q : ℤ) {i : ℕ}, i < numSlots cs →
    ∀ z ∈ (slotAt cs f q i).coefficient.points, ∃ r ∈ cs, z = r.1 ∨ z = r.2
  | [], f, q, i, hi => by
    obtain rfl : i = 0 := by simp only [numSlots] at hi; omega
    simp [slotAt_nil, Slot.coefficient, Coefficient.points]
  | (x, y) :: cs, f, q, i, hi => by
    intro z hz
    by_cases e : x = y
    · subst e
      simp only [numSlots, if_true] at hi
      by_cases hlt : i < numSlots cs
      · rw [slotAt_left hlt] at hz
        obtain ⟨r, hr, h⟩ := mem_points_slotAt cs f (q + 1) hlt z hz
        exact ⟨r, List.mem_cons_of_mem _ hr, h⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = numSlots cs + j := ⟨i - numSlots cs, by omega⟩
        rw [slotAt_right] at hz
        have hz' : z = x ∨ z ∈ (slotAt cs f (q - 1) j).coefficient.points := by
          revert hz
          simp only [Slot.mark, Slot.coefficient, Coefficient.points]
          induction (slotAt cs f (q - 1) j).saddles with
          | nil => simp
          | cons a l ih =>
            simp at ih ⊢
            tauto
        rcases hz' with rfl | hz'
        · exact ⟨_, List.mem_cons_self, Or.inl rfl⟩
        · obtain ⟨r, hr, h⟩ := mem_points_slotAt cs f (q - 1) (by omega) z hz'
          exact ⟨r, List.mem_cons_of_mem _ hr, h⟩
    · simp only [numSlots, if_neg e] at hi
      rw [slotAt_merge e] at hz
      have hz' : (z = x ∨ z = y) ∨ z ∈ (slotAt cs (f ++ [(x, y)]) q i).coefficient.points := by
        simpa [Slot.merge, Slot.coefficient, Coefficient.points, or_assoc] using hz
      rcases hz' with h | hz'
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨r, hr, h⟩ := mem_points_slotAt cs _ q hi z hz'
        exact ⟨r, List.mem_cons_of_mem _ hr, h⟩

/-- Reading back one point more. -/
theorem lift_coefficient_mul {m : ℕ} (hmN : m ≤ N) {x : ℕ} {cs : List (ℕ × ℕ)} (hx : x < m)
    (hcs : ∀ r ∈ cs, r.1 ≠ x ∧ r.2 ≠ x) (hlt : ∀ r ∈ cs, r.1 < m ∧ r.2 < m) {E : Coefficient}
    (hE : ∀ z ∈ E.points, ∃ r ∈ cs, z = r.1 ∨ z = r.2) (v : (Fin N → Bool) → ℂ)
    (κ : Fin N → Bool) :
    lift (point N x) (fun κ => E.value (onNumbers κ) * liftList (cs.map Prod.fst) v κ) κ =
      E.value (onNumbers κ) * liftList (x :: cs.map Prod.fst) v κ := by
  have hne : ∀ z, (∃ r ∈ cs, z = r.1 ∨ z = r.2) → point N z ≠ point N x := by
    rintro z ⟨r, hr, h | h⟩ e <;>
      have h1 := hlt r hr <;>
      have h2 := point_injective (by omega) (by omega) e
    · exact (hcs r hr).1 (h ▸ h2)
    · exact (hcs r hr).2 (h ▸ h2)
  have hval : E.value (onNumbers (Function.update κ (point N x) false)) = E.value (onNumbers κ) :=
    Coefficient.value_congr fun z hz => Function.update_of_ne (hne z (hE z hz)) _ _
  have hprod : ((cs.map Prod.fst).map fun y =>
      root false / root (Function.update κ (point N x) false (point N y))) =
      (cs.map Prod.fst).map fun y => root false / root (κ (point N y)) := by
    refine List.map_congr_left fun y hy => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    rw [Function.update_of_ne (hne r.1 ⟨r, hr, Or.inl rfl⟩)]
  have harg : (fun z => if z ∈ (cs.map Prod.fst).map (point N) then false
      else Function.update κ (point N x) false z) =
      fun z => if z ∈ (x :: cs.map Prod.fst).map (point N) then false else κ z := by
    funext z
    simp only [List.map_cons, List.mem_cons]
    by_cases hz : z = point N x
    · subst hz
      simp
    · simp [hz]
  simp only [lift_apply, liftList, hval, hprod, harg, List.map_cons, List.prod_cons]
  ring

/-- **The values of the bijection.** -/
theorem glue_apply {m : ℕ} (hmN : m ≤ N) : ∀ {cs f : List (ℕ × ℕ)}, cutsOK t₀ m cs f = true →
    ∀ (q : ℤ) (η : ℕ → (Fin N → Bool) → ℂ) (κ : Fin N → Bool),
    glue cs η κ = ∑ i ∈ Finset.range (numSlots cs),
      (slotAt cs f q i).coefficient.value (onNumbers κ) * liftList (cs.map Prod.fst) (η i) κ := by
  intro cs
  induction cs with
  | nil =>
    intro f _ q η κ
    simp [glue, numSlots, slotAt_nil, Slot.coefficient, Coefficient.value, monValue, liftList]
  | cons c cs ih =>
    obtain ⟨x, y⟩ := c
    intro f h q η κ
    obtain ⟨hf, hx, hy, hcs, he, hne⟩ := of_cutsOK_cons h
    have hlt : ∀ (cs : List (ℕ × ℕ)) (f : List (ℕ × ℕ)), cutsOK t₀ m cs f = true →
        ∀ r ∈ cs, r.1 < m ∧ r.2 < m := by
      intro cs
      induction cs with
      | nil => simp
      | cons a cs ihc =>
        obtain ⟨a, b⟩ := a
        intro f' h' r hr
        obtain ⟨-, ha, hb, -, hae, hane⟩ := of_cutsOK_cons h'
        rcases List.mem_cons.1 hr with rfl | hr
        · exact ⟨ha, hb⟩
        · by_cases e : a = b
          · exact ihc _ (hae e).2 r hr
          · exact ihc _ (hane e).2 r hr
    have key : ∀ {f' : List (ℕ × ℕ)} {q' : ℤ}, cutsOK t₀ m cs f' = true →
        ∀ η' : ℕ → (Fin N → Bool) → ℂ, lift (point N x) (glue cs η') κ =
          ∑ i ∈ Finset.range (numSlots cs), (slotAt cs f' q' i).coefficient.value (onNumbers κ) *
            liftList (x :: cs.map Prod.fst) (η' i) κ := by
      intro f' q' h' η'
      rw [show glue cs η' = ∑ i ∈ Finset.range (numSlots cs), fun κ =>
          (slotAt cs f' q' i).coefficient.value (onNumbers κ) *
            liftList (cs.map Prod.fst) (η' i) κ from funext fun κ => by
        rw [Finset.sum_apply]; exact ih h' q' η' κ, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i hi => lift_coefficient_mul hmN hx hcs (hlt cs f' h')
        (mem_points_slotAt cs f' q' (Finset.mem_range.1 hi)) _ κ
    by_cases e : x = y
    · subst e
      obtain ⟨-, hrest⟩ := he rfl
      simp only [glue, if_true, numSlots, Pi.add_apply]
      rw [Finset.sum_range_add, key (q' := q + 1) hrest, key (q' := q - 1) hrest, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
        (Finset.sum_congr rfl fun i hi => ?_)
      · rw [slotAt_left (Finset.mem_range.1 hi)]
        rfl
      · rw [slotAt_right, value_mark, mul_assoc]
        rfl
    · obtain ⟨-, hrest⟩ := hne e
      simp only [glue, if_neg e, numSlots]
      rw [key (q' := q) hrest, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [slotAt_merge e, value_merge, mul_assoc]
      simp only [pairValue, ColourCycle.flip, onNumbers]
      rfl

/-- The moves of the slots of checked cuts lie below the bound. -/
theorem slotMoves_lt {m : ℕ} : ∀ {cs f : List (ℕ × ℕ)}, cutsOK t₀ m cs f = true →
    ∀ (q : ℤ) {i : ℕ}, i < numSlots cs → ∀ r ∈ (slotAt cs f q i).moves, r.1 < m ∧ r.2 < m
  | [], f, h, q, i, hi => by
    obtain rfl : i = 0 := by simp only [numSlots] at hi; omega
    simp only [cutsOK] at h
    exact fun r hr => ⟨(of_pairsBelow h r hr).1, (of_pairsBelow h r hr).2.1⟩
  | (x, y) :: cs, f, h, q, i, hi => by
    obtain ⟨-, -, -, -, he, hne⟩ := of_cutsOK_cons h
    by_cases e : x = y
    · subst e
      simp only [numSlots, if_true] at hi
      by_cases hlt : i < numSlots cs
      · rw [slotAt_left hlt]
        exact slotMoves_lt (he rfl).2 _ hlt
      · obtain ⟨j, rfl⟩ : ∃ j, i = numSlots cs + j := ⟨i - numSlots cs, by omega⟩
        rw [slotAt_right]
        exact slotMoves_lt (he rfl).2 _ (by omega)
    · simp only [numSlots, if_neg e] at hi
      rw [slotAt_merge e]
      exact slotMoves_lt (hne e).2 _ hi

end ColourScan

end KhovanovB
