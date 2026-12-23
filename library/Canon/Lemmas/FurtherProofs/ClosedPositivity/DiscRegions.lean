import Canon.Lemmas.Perm.CycleCount
import Canon.Lemmas.Perm.InvolutionPair
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Regions
import Canon.Lemmas.StateCircles.ThreeTransitions

/-!
# Disc regions of a partly smoothed diagram

A crossing without a value that is smoothed joins two opposite corners, and the regions of these two
corners become one (`region_update`). So the regions of Euler characteristic one arise from disc
faces by joining two different regions of this kind, one crossing at a time. This gives an induction
principle for them (`disc_induction`), and with it the main properties:

* every region has Euler characteristic at most one (`exists_eulerTwice_eq`);
* the boundary of a region of Euler characteristic one is a single closed walk
  (`sameCycle_of_eulerTwice_eq`).
-/

namespace FurtherProofs.ClosedPositivity

open StateCircles Finset

section ClassSum

variable {X : Type*} [Fintype X]

open Classical in
/-- The sum of `w` over the class of `x`. -/
noncomputable def classSum (S : Setoid X) (w : X → ℤ) (x : X) : ℤ := ∑ y with S x y, w y

variable {S : Setoid X} {w : X → ℤ}

/-- The sum over a class does not depend on its representative. -/
theorem classSum_eq_of_rel {x y : X} (h : S x y) : classSum S w x = classSum S w y := by
  classical
  refine sum_congr (filter_congr fun z _ => ?_) fun _ _ => rfl
  exact ⟨S.trans' (S.symm' h), S.trans' h⟩

/-- A class away from `a` and `b` keeps its sum when `a` and `b` are identified. -/
theorem classSum_sup_of_not_rel {a b x : X} (h : ¬ (S ⊔ Setoid.ofPair a b) x a) :
    classSum (S ⊔ Setoid.ofPair a b) w x = classSum S w x := by
  classical
  refine sum_congr (filter_congr fun z _ => ?_) fun _ _ => rfl
  rw [Setoid.sup_ofPair_rel] at h ⊢
  constructor
  · rintro (h1 | ⟨h1, -⟩ | ⟨h1, -⟩)
    · exact h1
    · exact absurd (Or.inl h1) h
    · exact absurd (Or.inr (Or.inr ⟨h1, S.refl' a⟩)) h
  · exact Or.inl

/-- If two different classes are identified, their sums are added. -/
theorem classSum_sup_of_rel {a b x : X} (hab : ¬ S a b) (h : (S ⊔ Setoid.ofPair a b) x a) :
    classSum (S ⊔ Setoid.ofPair a b) w x = classSum S w a + classSum S w b := by
  classical
  rw [classSum_eq_of_rel h, classSum, classSum, classSum, ← sum_union]
  · refine sum_congr ?_ fun _ _ => rfl
    ext z
    rw [mem_filter, mem_union, mem_filter, mem_filter, Setoid.sup_ofPair_rel]
    constructor
    · rintro ⟨-, h1 | ⟨-, h1⟩ | ⟨h1, -⟩⟩
      · exact Or.inl ⟨mem_univ _, h1⟩
      · exact Or.inr ⟨mem_univ _, h1⟩
      · exact absurd h1 hab
    · rintro (⟨-, h1⟩ | ⟨-, h1⟩)
      · exact ⟨mem_univ _, Or.inl h1⟩
      · exact ⟨mem_univ _, Or.inr (Or.inl ⟨S.refl' a, h1⟩)⟩
  · exact disjoint_filter.mpr fun z _ h1 h2 => hab (S.trans' h1 (S.symm' h2))

/-- The sum over a class is additive in the weights. -/
theorem classSum_add (S : Setoid X) (w w' : X → ℤ) (x : X) :
    classSum S (fun y => w y + w' y) x = classSum S w x + classSum S w' x :=
  sum_add_distrib

open Classical in
/-- The sum over a class of a weight at one point. -/
theorem classSum_single [DecidableEq X] (S : Setoid X) (a : X) (k : ℤ) (x : X) :
    classSum S (fun y => if y = a then k else 0) x = if S x a then k else 0 := by
  rw [classSum, sum_ite_eq']
  simp

end ClassSum

variable {C : Type*} {e : C × ZMod 4 → C × ZMod 4} {u : C × ZMod 4 → ℤ} {p : C → Option Bool}

/-- Induction over the partial states: smooth one crossing after the other. -/
theorem partialState_induction [Finite C] [DecidableEq C] {Q : (C → Option Bool) → Prop}
    (h0 : Q fun _ => none)
    (h1 : ∀ p c b, p c = none → Q p → Q (Function.update p c (some b))) (p : C → Option Bool) :
    Q p := by
  have := Fintype.ofFinite C
  induction hn : (univ.filter fun c => p c ≠ none).card generalizing p with
  | zero =>
    have hp : p = fun _ => none := by
      funext c
      by_contra hc
      exact notMem_empty c (card_eq_zero.mp hn ▸ mem_filter.mpr ⟨mem_univ c, hc⟩)
    exact hp ▸ h0
  | succ n ih =>
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < (univ.filter fun c => p c ≠ none).card)
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hc).2
    have hp : p = Function.update (Function.update p c none) c (some b) := by
      rw [Function.update_idem, ← hb, Function.update_eq_self]
    rw [hp]
    refine h1 _ c b (Function.update_self c none p) (ih _ ?_)
    have : (univ.filter fun x => Function.update p c none x ≠ none) =
        (univ.filter fun x => p x ≠ none).erase c := by
      ext x
      by_cases hx : x = c
      · subst hx; simp
      · simp [hx]
    rw [this, card_erase_of_mem hc, hn, Nat.add_sub_cancel]

/-- If a crossing without a value gets one, the regions of the two joined corners become one. -/
theorem region_update [DecidableEq C] {c : C} (hc : p c = none) (j : ZMod 4) :
    region e (Function.update p c (some (isEven j))) =
      region e p ⊔ Setoid.ofPair (c, j) (c, j + 2) := by
  have hjoin : ∀ i : ZMod 4, isEven j = isEven i → i = j ∨ i = j + 2 := by
    revert j; decide
  have h4 : j + 2 + 2 = j := by revert j; decide
  apply le_antisymm
  · refine circleSetoid_le (fun d => (le_sup_left : region e p ≤ _) (circleSetoid_left _ _ d)) ?_
    rintro ⟨c', i⟩
    by_cases hcc : c' = c
    · subst hcc
      have hp := (le_sup_right : Setoid.ofPair (c', j) (c', j + 2) ≤
        region e p ⊔ Setoid.ofPair (c', j) (c', j + 2)) (Setoid.ofPair_rel _ _)
      simp only [join, Function.update_self, Option.some.injEq]
      split_ifs with h
      · rcases hjoin i h with rfl | rfl
        · exact hp
        · rw [h4]
          exact Setoid.symm' _ hp
      · exact Setoid.refl' _ _
    · have : join (Function.update p c (some (isEven j))) (c', i) = join p (c', i) := by
        simp [join, hcc]
      rw [this]
      exact (le_sup_left : region e p ≤ _) (circleSetoid_right _ _ _)
  · refine sup_le (circleSetoid_le (fun d => circleSetoid_left _ _ d) ?_) ?_
    · rintro ⟨c', i⟩
      by_cases hcc : c' = c
      · subst hcc
        have : join p (c', i) = (c', i) := by simp [join, hc]
        rw [this]
      · have : join p (c', i) = join (Function.update p c (some (isEven j))) (c', i) := by
          simp [join, hcc]
        rw [this]
        exact circleSetoid_right _ _ _
    · refine Setoid.eqvGen_le ?_
      rintro x y ⟨rfl, rfl⟩
      have : join (Function.update p c (some (isEven j))) (c, j) = (c, j + 2) := by simp [join]
      rw [← this]
      exact circleSetoid_right _ _ _

/-- The joined corners of a partial state have the weight `1`. -/
def joint (p : C → Option Bool) (d : C × ZMod 4) : ℤ := if p d.1 = some (isEven d.2) then 1 else 0

/-- Twice the Euler characteristic of the region of a corner: twice the sum of the Euler
characteristics of its faces minus the number of its joined corners. -/
noncomputable def eulerTwice [Fintype C] (e : C × ZMod 4 → C × ZMod 4) (u : C × ZMod 4 → ℤ)
    (p : C → Option Bool) (d : C × ZMod 4) : ℤ :=
  classSum (region e p) (fun d' => 2 * u d' - joint p d') d

/-- A new value at a crossing joins two of its corners. -/
theorem joint_update [DecidableEq C] {c : C} (hc : p c = none) (j : ZMod 4) (d : C × ZMod 4) :
    joint (Function.update p c (some (isEven j))) d =
      joint p d + ((if d = (c, j) then 1 else 0) + if d = (c, j + 2) then 1 else 0) := by
  have key : ∀ i j : ZMod 4, (if isEven j = isEven i then (1 : ℤ) else 0) =
      (if i = j then 1 else 0) + if i = j + 2 then 1 else 0 := by decide
  obtain ⟨c', i⟩ := d
  by_cases hcc : c' = c
  · subst hcc
    simp [joint, hc, key]
  · simp [joint, hcc]

/-- The weight of a corner splits in two parts. -/
theorem cornerWeight_eq (p : C → Option Bool) (d : C × ZMod 4) :
    cornerWeight p d = joint p d + if p d.1 = none ∧ isEven d.2 = false then 1 else 0 := by
  have key : ∀ (o : Option Bool) (b : Bool), (if b = decide (o = some true) then (1 : ℤ) else 0) =
      (if o = some b then 1 else 0) + if o = none ∧ b = false then 1 else 0 := by decide
  exact key _ _

variable [Fintype C]

variable [DecidableEq C]

/-- A new joint takes two off twice the Euler characteristic of the region in which it lies. -/
theorem eulerTwice_update_of_rel {c : C} (hc : p c = none) {j : ZMod 4} {d : C × ZMod 4}
    (h : (region e p ⊔ Setoid.ofPair (c, j) (c, j + 2)) d (c, j)) :
    eulerTwice e u (Function.update p c (some (isEven j))) d =
      classSum (region e p ⊔ Setoid.ofPair (c, j) (c, j + 2)) (fun d' => 2 * u d' - joint p d') d -
        2 := by
  have hw : (fun d' => 2 * u d' - joint (Function.update p c (some (isEven j))) d') =
      fun d' => 2 * u d' - joint p d' +
        ((if d' = (c, j) then -1 else 0) + if d' = (c, j + 2) then -1 else 0) := by
    funext d'
    rw [joint_update hc]
    split_ifs <;> ring
  rw [eulerTwice, region_update hc, hw, classSum_add, classSum_add, classSum_single,
    classSum_single, if_pos h, if_pos (Setoid.trans' _ h ((le_sup_right : Setoid.ofPair _ _ ≤ _)
      (Setoid.ofPair_rel _ _)))]
  ring

/-- A new joint does not change the Euler characteristic of the other regions. -/
theorem eulerTwice_update_of_not_rel {c : C} (hc : p c = none) {j : ZMod 4} {d : C × ZMod 4}
    (h : ¬ (region e p ⊔ Setoid.ofPair (c, j) (c, j + 2)) d (c, j)) :
    eulerTwice e u (Function.update p c (some (isEven j))) d = eulerTwice e u p d := by
  have hw : (fun d' => 2 * u d' - joint (Function.update p c (some (isEven j))) d') =
      fun d' => 2 * u d' - joint p d' +
        ((if d' = (c, j) then -1 else 0) + if d' = (c, j + 2) then -1 else 0) := by
    funext d'
    rw [joint_update hc]
    split_ifs <;> ring
  rw [eulerTwice, region_update hc, hw, classSum_add, classSum_add, classSum_single,
    classSum_single, if_neg h, if_neg fun h' => h (Setoid.trans' _ h' (Setoid.symm' _
      ((le_sup_right : Setoid.ofPair _ _ ≤ _) (Setoid.ofPair_rel _ _)))),
    classSum_sup_of_not_rel h, eulerTwice, add_zero, add_zero]

/-- **Every region has Euler characteristic at most one.** -/
theorem exists_eulerTwice_eq (hu : ∀ d, classSum (region e fun _ => none) u d ≤ 1)
    (p : C → Option Bool) : ∀ d, ∃ k : ℤ, k ≤ 1 ∧ eulerTwice e u p d = 2 * k := by
  classical
  induction p using partialState_induction with
  | h0 =>
    intro d
    refine ⟨_, hu d, ?_⟩
    simp [eulerTwice, joint, classSum, mul_sum]
  | h1 p c b hc ih =>
    obtain ⟨j, rfl⟩ : ∃ j, isEven j = b := by revert b; decide
    intro d
    by_cases h : (region e p ⊔ Setoid.ofPair (c, j) (c, j + 2)) d (c, j)
    · rw [eulerTwice_update_of_rel hc h]
      by_cases hab : region e p (c, j) (c, j + 2)
      · obtain ⟨k, hk, hk'⟩ := ih d
        rw [Setoid.sup_ofPair_eq_self _ hab]
        exact ⟨k - 1, by omega, by rw [← eulerTwice, hk']; ring⟩
      · obtain ⟨k, hk, hk'⟩ := ih (c, j)
        obtain ⟨l, hl, hl'⟩ := ih (c, j + 2)
        rw [classSum_sup_of_rel hab h]
        exact ⟨k + l - 1, by omega, by rw [← eulerTwice, ← eulerTwice, hk', hl']; ring⟩
    · rw [eulerTwice_update_of_not_rel hc h]
      exact ih d

/-- **Induction over disc regions.** A property of disc faces that other regions keep when a new
joint is made, and that passes from two different disc regions to the region that arises when they
are joined, holds for all regions of Euler characteristic one of all partial states. -/
theorem disc_induction (hu : ∀ d, classSum (region e fun _ => none) u d ≤ 1)
    {P : (C → Option Bool) → C × ZMod 4 → Prop}
    (hface : ∀ d, classSum (region e fun _ => none) u d = 1 → P (fun _ => none) d)
    (hkeep : ∀ (p : C → Option Bool) (c : C) (j : ZMod 4) (d : C × ZMod 4), p c = none →
      ¬ (region e p ⊔ Setoid.ofPair (c, j) (c, j + 2)) d (c, j) → P p d →
      P (Function.update p c (some (isEven j))) d)
    (hjoin : ∀ (p : C → Option Bool) (c : C) (j : ZMod 4) (d : C × ZMod 4), p c = none →
      ¬ region e p (c, j) (c, j + 2) →
      (region e p ⊔ Setoid.ofPair (c, j) (c, j + 2)) d (c, j) → P p (c, j) → P p (c, j + 2) →
      P (Function.update p c (some (isEven j))) d)
    (p : C → Option Bool) : ∀ d, eulerTwice e u p d = 2 → P p d := by
  induction p using partialState_induction with
  | h0 =>
    intro d hd
    refine hface d ?_
    have h2 : eulerTwice e u (fun _ => none) d = 2 * classSum (region e fun _ => none) u d := by
      simp [eulerTwice, joint, classSum, mul_sum]
    omega
  | h1 p c b hc ih =>
    obtain ⟨j, rfl⟩ : ∃ j, isEven j = b := by revert b; decide
    intro d hd
    by_cases h : (region e p ⊔ Setoid.ofPair (c, j) (c, j + 2)) d (c, j)
    · rw [eulerTwice_update_of_rel hc h] at hd
      obtain ⟨k, hk, hk'⟩ := exists_eulerTwice_eq hu p (c, j)
      by_cases hab : region e p (c, j) (c, j + 2)
      · rw [Setoid.sup_ofPair_eq_self _ hab] at hd h
        rw [classSum_eq_of_rel h, ← eulerTwice] at hd
        omega
      · obtain ⟨l, hl, hl'⟩ := exists_eulerTwice_eq hu p (c, j + 2)
        rw [classSum_sup_of_rel hab h, ← eulerTwice, ← eulerTwice] at hd
        exact hjoin p c j d hc hab h (ih _ (by omega)) (ih _ (by omega))
    · rw [eulerTwice_update_of_not_rel hc h] at hd
      exact hkeep p c j d hc h (ih d hd)

omit [DecidableEq C] in
open Classical in
/-- The chips of a region: its odd corners at crossings without a value, minus twice its Euler
characteristic. -/
theorem chips_eq (p : C → Option Bool) (d : C × ZMod 4) :
    chips e u p d = #{d' | region e p d d' ∧ p d'.1 = none ∧ isEven d'.2 = false} -
      eulerTwice e u p d := by
  have hw : (fun d' => cornerWeight p d' - 2 * u d') = fun d' =>
      (if p d'.1 = none ∧ isEven d'.2 = false then 1 else 0) + -(2 * u d' - joint p d') := by
    funext d'
    rw [cornerWeight_eq]
    ring
  have h1 : chips e u p d = classSum (region e p) (fun d' => cornerWeight p d' - 2 * u d') d := rfl
  rw [h1, hw, classSum_add, eulerTwice, classSum, classSum, classSum, sum_neg_distrib,
    ← sub_eq_add_neg, ← sum_filter, sum_const, filter_filter, nsmul_eq_mul, mul_one]

omit [DecidableEq C] in
open Classical in
/-- A region without a spare chip that has an odd corner at a crossing without a value is a disc. -/
theorem eulerTwice_eq_of_chips_le (hu : ∀ d, classSum (region e fun _ => none) u d ≤ 1)
    {d d' : C × ZMod 4} (h : chips e u p d ≤ 0) (hd : region e p d d') (hfree : p d'.1 = none)
    (hodd : isEven d'.2 = false) : eulerTwice e u p d = 2 := by
  obtain ⟨k, hk, hk'⟩ := exists_eulerTwice_eq hu p d
  have hcard : 0 < #{d' | region e p d d' ∧ p d'.1 = none ∧ isEven d'.2 = false} :=
    card_pos.mpr ⟨d', mem_filter.mpr ⟨mem_univ _, hd, hfree, hodd⟩⟩
  rw [chips_eq] at h
  omega

omit [DecidableEq C] [Fintype C] in
/-- Joining corners is an involution. -/
theorem join_join (p : C → Option Bool) (d : C × ZMod 4) : join p (join p d) = d := by
  have h4 : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
  by_cases h : p d.1 = some (isEven d.2)
  · simp [join, h, h4]
  · simp [join, h]

omit [DecidableEq C] [Fintype C] in
/-- The step from a corner to the next corner of its face is a permutation. -/
def facePerm (he : ∀ d, e (e d) = d) : Equiv.Perm (C × ZMod 4) where
  toFun := faceNext e
  invFun d := e (d.1, d.2 + 1)
  left_inv d := by simp [faceNext, he]
  right_inv d := by simp [faceNext, he]

/-- The next corner along the boundary of a region, with the region on the left. -/
def boundaryPerm {C : Type*} {e : C × ZMod 4 → C × ZMod 4} (he : ∀ d, e (e d) = d)
    (p : C → Option Bool) : Equiv.Perm (C × ZMod 4) :=
  Function.Involutive.toPerm (join p) (join_join p) * facePerm he

omit [DecidableEq C] [Fintype C] in
/-- The next corner along the boundary is the next corner of the face, joined to its partner. -/
theorem boundaryPerm_apply (he : ∀ d, e (e d) = d) (p : C → Option Bool) (d : C × ZMod 4) :
    boundaryPerm he p d = join p (faceNext e d) := rfl

omit [Fintype C] in
/-- A new joint changes the boundary walks by a transposition. -/
theorem boundaryPerm_update (he : ∀ d, e (e d) = d) {c : C} (hc : p c = none) (j : ZMod 4) :
    boundaryPerm he (Function.update p c (some (isEven j))) =
      Equiv.swap (c, j) (c, j + 2) * boundaryPerm he p := by
  have hjoin : ∀ i : ZMod 4, (isEven j = isEven i ∧ (i = j ∨ i = j + 2 ∧ i + 2 = j)) ∨
      (isEven j ≠ isEven i ∧ i ≠ j ∧ i ≠ j + 2) := by
    revert j; decide
  ext1 d
  rw [Equiv.Perm.mul_apply, boundaryPerm_apply, boundaryPerm_apply]
  obtain ⟨c', i⟩ := faceNext e d
  by_cases hcc : c' = c
  · subst hcc
    have h1 : join p (c', i) = (c', i) := by simp [join, hc]
    rw [h1]
    rcases hjoin i with ⟨h, rfl | ⟨rfl, h2⟩⟩ | ⟨h, h2, h3⟩
    · simp [join]
    · simp [join, h2]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h2) (by simpa using h3)]
      simp [join, h]
  · have h1 : join (Function.update p c (some (isEven j))) (c', i) = join p (c', i) := by
      simp [join, hcc]
    have h2 : (join p (c', i)).1 ≠ c := by
      unfold join
      split_ifs <;> exact hcc
    rw [h1, Equiv.swap_apply_of_ne_of_ne (fun h => h2 (congrArg Prod.fst h))
      (fun h => h2 (congrArg Prod.fst h))]

omit [DecidableEq C] in
/-- The boundary of a region lies in the region. -/
theorem region_of_sameCycle (he : ∀ d, e (e d) = d) {d d' : C × ZMod 4}
    (h : (boundaryPerm he p).SameCycle d d') : region e p d d' :=
  Equiv.Perm.sameCycle_setoid_le_of_step _ (region e p) (fun d => Setoid.trans' _
    (circleSetoid_left _ _ d) (circleSetoid_right _ _ _)) h

/-- **The boundary of a disc region is one closed walk.** -/
theorem sameCycle_of_eulerTwice_eq (hu : ∀ d, classSum (region e fun _ => none) u d ≤ 1)
    (he : ∀ d, e (e d) = d) {d d' : C × ZMod 4} (hd : eulerTwice e u p d = 2)
    (h : region e p d d') : (boundaryPerm he p).SameCycle d d' := by
  refine disc_induction hu (P := fun p d => ∀ d', region e p d d' →
    (boundaryPerm he p).SameCycle d d') ?_ ?_ ?_ p d hd d' h
  · intro d _ d' h
    refine (circleSetoid_le (fun x => ?_) fun x => ?_ :
      region e (fun _ => none) ≤ Equiv.Perm.SameCycle.setoid _) h
    · exact ⟨1, by simp [boundaryPerm_apply, join]⟩
    · exact ⟨0, by simp [join]⟩
  · intro p c j d hc hd ih d' h
    rw [region_update hc] at h
    have hda : ¬ region e p d (c, j) := fun h' => hd ((le_sup_left : region e p ≤ _) h')
    have hdb : ¬ region e p d (c, j + 2) := fun h' => hd (Setoid.trans' _
      ((le_sup_left : region e p ≤ _) h') (Setoid.symm' _ ((le_sup_right : Setoid.ofPair _ _ ≤ _)
        (Setoid.ofPair_rel _ _))))
    have hdd : region e p d d' := by
      rcases (Setoid.sup_ofPair_rel _ _ _ _ _).mp h with h' | ⟨h', -⟩ | ⟨h', -⟩
      · exact h'
      · exact absurd h' hda
      · exact absurd h' hdb
    have hstep : ∀ x, region e p d x → region e p d (boundaryPerm he p x) := fun x hx =>
      Setoid.trans' _ hx (region_of_sameCycle he ⟨1, by simp⟩)
    refine (InvolutionPair.sameCycle_congr_of_agree (P := region e p d) hstep (fun x hx => ?_)
      (Setoid.refl' _ d) d').mp (ih d' hdd)
    rw [boundaryPerm_update he hc, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h' => hda (h' ▸ hstep x hx)
    · exact fun h' => hdb (h' ▸ hstep x hx)
  · intro p c j d hc hab hd iha ihb d' h
    rw [region_update hc] at h
    have hnot : ¬ (boundaryPerm he p).SameCycle (c, j) (c, j + 2) := fun h' =>
      hab (region_of_sameCycle he h')
    have hg := Equiv.Perm.sameCycle_swap_mul_of_not_sameCycle _ hnot
    have hle := Equiv.Perm.sameCycle_setoid_le_swap_mul (boundaryPerm he p) hg
    rw [boundaryPerm_update he hc]
    have key : ∀ x, (region e p ⊔ Setoid.ofPair (c, j) (c, j + 2)) x (c, j) →
        (Equiv.swap (c, j) (c, j + 2) * boundaryPerm he p).SameCycle (c, j) x := by
      intro x hx
      rcases (Setoid.sup_ofPair_rel _ _ _ _ _).mp hx with h' | ⟨h', -⟩ | ⟨h', -⟩
      · exact hle (iha x (Setoid.symm' _ h'))
      · exact hle (iha x (Setoid.symm' _ h'))
      · exact hg.trans (hle (ihb x (Setoid.symm' _ h')))
    exact (key d hd).symm.trans (key d' (Setoid.trans' _ (Setoid.symm' _ h) hd))

end FurtherProofs.ClosedPositivity
