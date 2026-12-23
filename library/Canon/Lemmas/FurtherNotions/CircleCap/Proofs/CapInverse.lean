/-
The surface whose capped surface is given, as a function with signs.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.MergeAt
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.CapBeside

/-!
# Uncapping as a function with signs

`uncap` reads the disc of the new interval.  If it is joined to a triangle at both ends, or to
itself, the value is the surface with a circle there, and for other lists it is zero.

## Main definitions

* `FurtherNotions.CircleCap.uncap`: the surface whose capped surface is given.

## Main results

* `FurtherNotions.CircleCap.isKoszul_uncap`: it has the signs of changes of representative.
* `FurtherNotions.CircleCap.uncap_map`: it does not change when slots are renamed.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem FurtherTheory.Costello

variable {L : Type u} {K : Type w} [Field K] [CharZero K] {d : ℤ} {α β X : OpenClosedBoundary L}
  {b : L}
  {Q : Type*} [AddCommGroup Q]

/-- A function of the slot of the outgoing interval `o`. -/
def onOut (o : Fin β.numOpen) (T : ℕ → CellList α β → Q) : Item α β → CellList α β → Q
  | openOut o' a, l => if o' = o then T a l else 0
  | _, _ => 0

section Uncap

variable (K d α X b)

/-- The surface with the circle of word `W` beside the other items of a list. -/
def uncapValue (W : List (ℕ × Option L)) (l : CellList α (X.union (capInterval b))) :
    SurfaceChains K d α (X.union (circleBoundary L)) :=
  chainClass K d (annulus (capCircle X) W :: l.map (besideCircle X b))

/-- Two discs around the interval, the second one read after its first edge: a triangle whose other
edge ends at `y`. -/
def uncapTriangle (B : List (ℕ × Option L)) (y : ℕ) : List (ℕ × Option L) →
    CellList α (X.union (capInterval b)) → SurfaceChains K d α (X.union (circleBoundary L))
  | [q, w], l => pull d (onEdge d fun a c l =>
      if a = y ∧ c = q.1 then uncapValue K d α X b (w :: B) l else 0) l
  | _, _ => 0

/-- The edge at the slot `x` after the interval ends at the slot `y` before it or at another
disc. -/
def uncapEdge (x : ℕ × Option L) (B : List (ℕ × Option L)) (y : ℕ) :
    CellList α (X.union (capInterval b)) → SurfaceChains K d α (X.union (circleBoundary L)) :=
  pull d (onEdge d fun a c l => if a = x.1 then
    if c = y then uncapValue K d α X b (x :: B) (disc [(y, x.2)] :: edge x.1 y :: l)
    else pull d (onDisc fun w l => after c (fun A => uncapTriangle K d α X b B y A l) w) l else 0)

/-- The disc of the interval, read after it. -/
def uncapDisc (W : List (ℕ × Option L)) (l : CellList α (X.union (capInterval b))) :
    SurfaceChains K d α (X.union (circleBoundary L)) :=
  match W with
  | [] => 0
  | x :: W => match W.getLast? with
    | none => 0
    | some y => uncapEdge K d α X b x W.dropLast y.1 l

/-- **The surface whose capped surface is given**, with a sign, if the list has no partner in the
pairing at the new interval, and `0` for other lists. -/
def uncap : CellList α (X.union (capInterval b)) →
    SurfaceChains K d α (X.union (circleBoundary L)) :=
  pull d (onOut (capSlot X b) fun s => pull d (onDisc fun w l =>
    after s (fun A => uncapDisc K d α X b A l) w))

end Uncap

section Signs

/-- Taking out an item keeps the signs on lists of any length. -/
theorem isKoszul_pull {F : Item α β → CellList α β → Q} (hF : ∀ n, IsKoszulPair d n F) (n : ℕ) :
    IsKoszul d n (pull d F) := by
  cases n with
  | zero =>
    exact ⟨fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega, fun _ _ _ _ h => by omega⟩
  | succ n => exact (hF n).pull

/-- Functions of an outgoing interval have the signs of changes of representative. -/
theorem isKoszulPair_onOut {n : ℕ} (o : Fin β.numOpen) {T : ℕ → CellList α β → Q}
    (hT : ∀ a, IsKoszul d n (T a)) : IsKoszulPair d n (onOut o T) where
  koszul x := by
    cases x with
    | openOut o' a =>
      by_cases h : o' = o
      · have e : onOut o T (openOut o' a) = T a := funext fun _ => if_pos h
        exact e ▸ hT a
      · have e : onOut o T (openOut o' a) = fun _ => 0 := funext fun _ => if_neg h
        exact e ▸ isKoszul_zero
    | _ => exact isKoszul_zero
  rotate h t l := by simp [onOut]
  reverse a b l := by simp [onOut]

/-- A value under a condition has the signs of changes of representative. -/
theorem isKoszul_ite {n : ℕ} {P : Prop} [Decidable P] {f g : CellList α β → Q}
    (hf : IsKoszul d n f) (hg : IsKoszul d n g) : IsKoszul d n fun l => if P then f l else g l := by
  split_ifs
  exacts [hf, hg]

omit [CharZero K] in
/-- The value has the signs of changes of representative. -/
theorem isKoszul_uncapValue (W : List (ℕ × Option L)) (n : ℕ) :
    IsKoszul d n (uncapValue K d α X b W) := by
  have h := (isKoszul_chainClass (K := K) (d := d) (α := α) (β := X.union (circleBoundary L))
    (n + 1)).cons (annulus (capCircle X) W)
  refine ⟨fun pre post x y hn => ?_, fun pre post q v hn => ?_, fun pre post a c hn => ?_⟩
  · have := h.exchange (pre.map (besideCircle X b)) (post.map (besideCircle X b))
      (besideCircle X b x) (besideCircle X b y) (by simpa using hn)
    simp only [uncapValue, List.map_append, List.map_cons]
    rwa [degree_besideCircle, degree_besideCircle] at this
  · have := h.rotate (pre.map (besideCircle X b)) (post.map (besideCircle X b)) q v
      (by simpa using hn)
    simp only [uncapValue, List.map_append, List.map_cons]
    exact this
  · have := h.reverse (pre.map (besideCircle X b)) (post.map (besideCircle X b)) a c
      (by simpa using hn)
    simp only [uncapValue, List.map_append, List.map_cons]
    exact this

omit [CharZero K] in
/-- Reading a triangle keeps the signs. -/
theorem isKoszul_uncapTriangle (B : List (ℕ × Option L)) (y : ℕ) (A : List (ℕ × Option L))
    (n : ℕ) : IsKoszul d n (uncapTriangle K d α X b B y A) := by
  match A with
  | [] | [_] | _ :: _ :: _ :: _ => exact isKoszul_zero
  | [q, w] =>
    exact isKoszul_pull (fun n => isKoszulPair_onEdge fun a c =>
      isKoszul_ite (isKoszul_uncapValue _ n) isKoszul_zero) n

omit [CharZero K] in
/-- Reading an edge keeps the signs. -/
theorem isKoszul_uncapEdge (x : ℕ × Option L) (B : List (ℕ × Option L)) (y n : ℕ) :
    IsKoszul d n (uncapEdge K d α X b x B y) :=
  isKoszul_pull (fun n => isKoszulPair_onEdge fun _ c => isKoszul_ite (isKoszul_ite
    (((isKoszul_uncapValue _ (n + 2)).cons (disc [(y, x.2)])).cons (edge x.1 y))
      (isKoszul_pull (fun _ => isKoszulPair_onDisc (isKoszul_after c fun A =>
        isKoszul_uncapTriangle B y A _)) n)) isKoszul_zero) n

omit [CharZero K] in
/-- Reading the disc of the interval keeps the signs. -/
theorem isKoszul_uncapDisc (W : List (ℕ × Option L)) (n : ℕ) :
    IsKoszul d n (uncapDisc K d α X b W) := by
  match W with
  | [] => exact isKoszul_zero
  | x :: W =>
    rcases h : W.getLast? with _ | y
    · have e : uncapDisc K d α X b (x :: W) = fun _ => 0 :=
        funext fun l => by simp only [uncapDisc, h]
      exact e ▸ isKoszul_zero
    · have e : uncapDisc K d α X b (x :: W) = uncapEdge K d α X b x W.dropLast y.1 :=
        funext fun l => by simp only [uncapDisc, h]
      exact e ▸ isKoszul_uncapEdge x W.dropLast y.1 n

omit [CharZero K] in
/-- **Uncapping keeps the signs.** -/
theorem isKoszul_uncap (n : ℕ) : IsKoszul d n (uncap K d α X b) :=
  isKoszul_pull (fun _ => isKoszulPair_onOut _ fun s => isKoszul_pull (fun _ =>
    isKoszulPair_onDisc (isKoszul_after s fun A => isKoszul_uncapDisc A _)) _) n

end Signs

section Rename

variable (σ : Equiv.Perm ℕ)

/-- Taking out an item after renaming the slots. -/
theorem pull_map {F G : Item α β → CellList α β → Q}
    (h : ∀ x l, F (x.mapSlots σ) (l.map (mapSlots σ)) = G x l) (l : CellList α β) :
    pull d F (l.map (mapSlots σ)) = pull d G l := by
  rw [pull_rename]
  exact congrArg (pull d · l) (funext fun x => funext fun l => h x l)

/-- A function of a disc after renaming the slots. -/
theorem onDisc_map {T S : List (ℕ × Option L) → CellList α β → Q}
    (h : ∀ w l, T (w.map (Prod.map σ id)) (l.map (mapSlots σ)) = S w l) (x : Item α β)
    (l : CellList α β) : onDisc T (x.mapSlots σ) (l.map (mapSlots σ)) = onDisc S x l := by
  rw [onDisc_rename]
  cases x with
  | disc w => exact Finset.sum_congr rfl fun i _ => congrArg _ (h _ l)
  | _ => rfl

/-- A function of an edge after renaming the slots. -/
theorem onEdge_map {T S : ℕ → ℕ → CellList α β → Q}
    (h : ∀ a c l, T (σ a) (σ c) (l.map (mapSlots σ)) = S a c l) (x : Item α β) (l : CellList α β) :
    onEdge d T (x.mapSlots σ) (l.map (mapSlots σ)) = onEdge d S x l := by
  cases x with
  | edge a c => simp only [mapSlots, onEdge, h]
  | _ => rfl

/-- A function of an outgoing interval after renaming the slots. -/
theorem onOut_map {o : Fin β.numOpen} {T S : ℕ → CellList α β → Q}
    (h : ∀ a l, T (σ a) (l.map (mapSlots σ)) = S a l) (x : Item α β) (l : CellList α β) :
    onOut o T (x.mapSlots σ) (l.map (mapSlots σ)) = onOut o S x l := by
  cases x with
  | openOut o' a => simp only [mapSlots, onOut, h]
  | _ => rfl

/-- Reading a word from a slot after renaming the slots. -/
theorem after_map {a : ℕ} {G H : List (ℕ × Option L) → Q}
    (h : ∀ w, G (w.map (Prod.map σ id)) = H w) (w : List (ℕ × Option L)) :
    after (σ a) G (w.map (Prod.map σ id)) = after a H w := by
  cases w with
  | nil => rfl
  | cons z w => simp [after, h]

omit [CharZero K] in
/-- Renaming the slots does not change the value. -/
theorem uncapValue_map (W : List (ℕ × Option L)) (l : CellList α (X.union (capInterval b))) :
    uncapValue K d α X b (W.map (Prod.map σ id)) (l.map (mapSlots σ)) =
      uncapValue K d α X b W l := by
  have h (z : Item α (X.union (capInterval b))) :
      besideCircle X b (z.mapSlots σ) = (besideCircle X b z).mapSlots σ := by
    cases z with
    | openOut o a =>
      by_cases h : o.val < X.numOpen
      · have h₁ (a : ℕ) : besideCircle X b (openOut o a : Item α _) = openOut ⟨o.val, h⟩ a :=
          dif_pos h
        exact (h₁ _).trans (congrArg (mapSlots σ) (h₁ a)).symm
      · have h₁ (a : ℕ) : besideCircle X b (openOut o a : Item α _) = edge a a := dif_neg h
        exact (h₁ _).trans (congrArg (mapSlots σ) (h₁ a)).symm
    | _ => rfl
  have h' : (l.map (mapSlots σ)).map (besideCircle X b) =
      (l.map (besideCircle X b)).map (mapSlots σ) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun z _ => h z
  rw [uncapValue, h']
  exact chainClass_map_mapSlots σ (annulus (capCircle X) W :: l.map (besideCircle X b))

omit [CharZero K] in
/-- Renaming the slots does not change the value of a triangle. -/
theorem uncapTriangle_map (B : List (ℕ × Option L)) (y : ℕ) (A : List (ℕ × Option L))
    (l : CellList α (X.union (capInterval b))) :
    uncapTriangle K d α X b (B.map (Prod.map σ id)) (σ y) (A.map (Prod.map σ id))
      (l.map (mapSlots σ)) = uncapTriangle K d α X b B y A l := by
  match A with
  | [] | [_] | _ :: _ :: _ :: _ => rfl
  | [q, w] =>
    refine pull_map σ (onEdge_map σ fun a c l => ?_) l
    have h := uncapValue_map (K := K) (d := d) (α := α) (X := X) (b := b) σ (w :: B) l
    rw [List.map_cons] at h
    simp [h]

omit [CharZero K] in
/-- Renaming the slots does not change the value of an edge. -/
theorem uncapEdge_map (x : ℕ × Option L) (B : List (ℕ × Option L)) (y : ℕ)
    (l : CellList α (X.union (capInterval b))) :
    uncapEdge K d α X b (x.map σ id) (B.map (Prod.map σ id)) (σ y) (l.map (mapSlots σ)) =
      uncapEdge K d α X b x B y l := by
  refine pull_map σ (onEdge_map σ fun a c l => if_congr σ.injective.eq_iff
    (if_congr σ.injective.eq_iff ?_ ?_) rfl) l
  · exact uncapValue_map σ (x :: B) (disc [(y, x.2)] :: edge x.1 y :: l)
  · exact pull_map σ (onDisc_map σ fun w l =>
      after_map σ (fun A => uncapTriangle_map σ B y A l) w) l

omit [CharZero K] in
/-- Renaming the slots does not change the value of the disc of the interval. -/
theorem uncapDisc_map (W : List (ℕ × Option L)) (l : CellList α (X.union (capInterval b))) :
    uncapDisc K d α X b (W.map (Prod.map σ id)) (l.map (mapSlots σ)) =
      uncapDisc K d α X b W l := by
  match W with
  | [] => rfl
  | x :: W =>
    rcases List.eq_nil_or_concat W with rfl | ⟨B, y, rfl⟩
    · rfl
    · simpa [uncapDisc] using uncapEdge_map σ x B y.1 l

omit [CharZero K] in
/-- **Renaming the slots** does not change the value. -/
theorem uncap_map (l : CellList α (X.union (capInterval b))) :
    uncap K d α X b (l.map (mapSlots σ)) = uncap K d α X b l :=
  pull_map σ (onOut_map σ fun _ l => pull_map σ (onDisc_map σ fun w l =>
    after_map σ (fun A => uncapDisc_map σ A l) w) l) l

end Rename

end FurtherNotions.CircleCap

end
