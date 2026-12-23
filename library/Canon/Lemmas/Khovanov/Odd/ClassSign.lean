/-
A sign for joining two classes of an equivalence relation, anticommuting for two joins.
-/
import Canon.Lemmas.StateCircles.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The sign of joining two classes

Let `S` be an equivalence relation on a finite type, whose classes are put in order by the least
value of a function `rank` on them.  The free abelian group on the classes has the wedge of all
classes, in this order, as orientation.  Joining the class of `x` to the class of `y` sends this
orientation to the orientation of the coarser relation up to a sign, `KhovanovOdd.joinSign`.  It
changes sign when `x` and `y` are exchanged and the two orders of making two joins give opposite
products.  These are the signs from which a sign assignment of an odd cube of resolutions is
built.

* `KhovanovOdd.orderSign`: the sign for an ordered pair in a finite set of natural numbers.
* `KhovanovOdd.orderSign_anticomm`: two joins anticommute, on the level of sets of numbers.
* `KhovanovOdd.joinSign`, `KhovanovOdd.joinSign_swap`, `KhovanovOdd.joinSign_congr`,
  `KhovanovOdd.joinSign_anticomm`: the same for classes.
-/

namespace KhovanovOdd

/-- The sign of taking the larger of `x`, `y` out of the ordered set `P` and joining it to the
smaller one, negated when `x` is the larger one. -/
def orderSign (P : Finset ℕ) (x y : ℕ) : ℤ :=
  if x < y then (-1) ^ (P.filter (· < y)).card else -(-1) ^ (P.filter (· < x)).card

/-- An order sign squares to `1`. -/
theorem orderSign_mul_self (P : Finset ℕ) (x y : ℕ) : orderSign P x y * orderSign P x y = 1 := by
  unfold orderSign
  split_ifs <;> simp [← pow_add]

/-- Exchanging two different elements negates the order sign. -/
theorem orderSign_swap (P : Finset ℕ) {x y : ℕ} (h : x ≠ y) :
    orderSign P y x = -orderSign P x y := by
  unfold orderSign
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [if_neg (by omega), if_pos h']
  · rw [if_pos h', if_neg (by omega), neg_neg]

/-- Removing a member changes the parity of the members below exactly the numbers above it. -/
theorem neg_one_pow_card_filter_erase {P : Finset ℕ} {m : ℕ} (hm : m ∈ P) (z : ℕ) :
    (-1 : ℤ) ^ ((P.erase m).filter (· < z)).card =
      if m < z then -(-1) ^ (P.filter (· < z)).card else (-1) ^ (P.filter (· < z)).card := by
  rw [Finset.filter_erase]
  split_ifs with h
  · have h' : m ∈ P.filter (· < z) := Finset.mem_filter.2 ⟨hm, h⟩
    rw [← Finset.card_erase_add_one h', pow_succ, mul_neg_one, neg_neg]
  · rw [Finset.erase_eq_of_notMem (show m ∉ P.filter (· < z) from
      fun h' => h (Finset.mem_filter.1 h').2)]

/-- A member of `P` after `a` and `b` have been joined. -/
def image (a b z : ℕ) : ℕ := if z = max a b then min a b else z

/-- The sign of a second join does not change when the first pair is reversed. -/
theorem image_comm (a b z : ℕ) : image a b z = image b a z := by
  rw [image, image, max_comm, min_comm]

/-- Two joins in the two orders have opposite sign products, for ordered pairs. -/
theorem orderSign_anticomm_aux {P : Finset ℕ} {a a' b b' : ℕ} (ha' : a' ∈ P) (hb' : b' ∈ P)
    (hlt : a < a') (hlt' : b < b') (h : image a a' b ≠ image a a' b') :
    orderSign P a a' * orderSign (P.erase (max a a')) (image a a' b) (image a a' b') =
      -(orderSign P b b' * orderSign (P.erase (max b b')) (image b b' a) (image b b' a')) := by
  unfold orderSign image at *
  rw [max_eq_right hlt.le, min_eq_left hlt.le, max_eq_right hlt'.le, min_eq_left hlt'.le] at *
  simp only [neg_one_pow_card_filter_erase ha', neg_one_pow_card_filter_erase hb']
  split_ifs at * <;> (try subst_vars) <;> first | omega | ring

/-- **Two joins anticommute.** -/
theorem orderSign_anticomm {P : Finset ℕ} {a a' b b' : ℕ} (ha : a ∈ P) (ha' : a' ∈ P)
    (hb : b ∈ P) (hb' : b' ∈ P) (hne : a ≠ a') (hne' : b ≠ b')
    (h : image a a' b ≠ image a a' b') :
    orderSign P a a' * orderSign (P.erase (max a a')) (image a a' b) (image a a' b') =
      -(orderSign P b b' * orderSign (P.erase (max b b')) (image b b' a) (image b b' a')) := by
  have hsymm : image b b' a ≠ image b b' a' := by
    unfold image at *
    rcases lt_or_gt_of_ne hne with h1 | h1 <;> rcases lt_or_gt_of_ne hne' with h2 | h2 <;>
      simp only [max_def, min_def] at * <;> split_ifs at * <;> omega
  rcases lt_or_gt_of_ne hne with h1 | h1 <;> rcases lt_or_gt_of_ne hne' with h2 | h2
  · exact orderSign_anticomm_aux ha' hb' h1 h2 h
  · have key := orderSign_anticomm_aux (a := a) (b := b') ha' hb h1 h2 h.symm
    rw [orderSign_swap P hne', max_comm b' b, image_comm b' b a, image_comm b' b a',
      orderSign_swap _ h] at key
    linear_combination -key
  · have key := orderSign_anticomm_aux (a := a') (b := b) ha hb' h1 h2
      (by rwa [image_comm a' a, image_comm a' a])
    rw [orderSign_swap P hne, max_comm a' a, image_comm a' a b, image_comm a' a b',
      orderSign_swap _ hsymm] at key
    linear_combination -key
  · have key := orderSign_anticomm_aux (a := a') (b := b') ha hb h1 h2
      (by rw [image_comm a' a, image_comm a' a]; exact h.symm)
    rw [orderSign_swap P hne, orderSign_swap P hne', max_comm a' a, max_comm b' b,
      image_comm a' a b, image_comm a' a b', image_comm b' b a, image_comm b' b a',
      orderSign_swap _ h, orderSign_swap _ hsymm] at key
    linear_combination key

section Classes

variable {V : Type*} (rank : V → ℕ)

/-- The least value of `rank` on the class of `x`. -/
noncomputable def classRep (S : Setoid V) (x : V) : ℕ := sInf (rank '' {z | S x z})

/-- The least rank is attained in the class. -/
theorem exists_rel_rank_eq_classRep (S : Setoid V) (x : V) :
    ∃ z, S x z ∧ rank z = classRep rank S x :=
  Nat.sInf_mem (s := rank '' {z | S x z}) ⟨rank x, x, S.refl' x, rfl⟩

/-- The least rank is at most the rank of each member. -/
theorem classRep_le {S : Setoid V} {x z : V} (h : S x z) : classRep rank S x ≤ rank z :=
  Nat.sInf_le ⟨z, h, rfl⟩

/-- Related elements have the same least rank. -/
theorem classRep_eq_of_rel {S : Setoid V} {x y : V} (h : S x y) :
    classRep rank S x = classRep rank S y := by
  unfold classRep
  congr 2
  ext z
  exact ⟨fun h' => S.trans' (S.symm' h) h', fun h' => S.trans' h h'⟩

variable {rank}

/-- For injective ranks equal least ranks mean related elements. -/
theorem classRep_eq_iff (hrank : Function.Injective rank) {S : Setoid V} {x y : V} :
    classRep rank S x = classRep rank S y ↔ S x y := by
  refine ⟨fun h => ?_, classRep_eq_of_rel rank⟩
  obtain ⟨z, hz, e⟩ := exists_rel_rank_eq_classRep rank S x
  obtain ⟨z', hz', e'⟩ := exists_rel_rank_eq_classRep rank S y
  obtain rfl := hrank (e.trans (h.trans e'.symm))
  exact S.trans' hz (S.symm' hz')

variable [Fintype V]

variable (rank) in
/-- The least values of `rank` on all classes. -/
noncomputable def classReps (S : Setoid V) : Finset ℕ := Finset.univ.image (classRep rank S)

/-- The least rank of a class is among the least ranks. -/
theorem classRep_mem (S : Setoid V) (x : V) : classRep rank S x ∈ classReps rank S :=
  Finset.mem_image_of_mem _ (Finset.mem_univ x)

variable (rank) in
/-- The sign of joining the class of `x` to the class of `y`. -/
noncomputable def joinSign (S : Setoid V) (x y : V) : ℤ :=
  orderSign (classReps rank S) (classRep rank S x) (classRep rank S y)

/-- A join sign squares to `1`. -/
theorem joinSign_mul_self (S : Setoid V) (x y : V) :
    joinSign rank S x y * joinSign rank S x y = 1 :=
  orderSign_mul_self _ _ _

/-- The sign depends on the classes alone. -/
theorem joinSign_congr {S : Setoid V} {x x' y y' : V} (hx : S x x') (hy : S y y') :
    joinSign rank S x y = joinSign rank S x' y' := by
  rw [joinSign, joinSign, classRep_eq_of_rel rank hx, classRep_eq_of_rel rank hy]

/-- Exchanging the two classes changes the sign. -/
theorem joinSign_swap (hrank : Function.Injective rank) {S : Setoid V} {x y : V} (h : ¬ S x y) :
    joinSign rank S y x = -joinSign rank S x y :=
  orderSign_swap _ fun e => h ((classRep_eq_iff hrank).1 e)

omit [Fintype V] in
/-- The representatives after two classes are joined. -/
theorem classRep_sup_ofPair (hrank : Function.Injective rank) (S : Setoid V) (x y z : V) :
    classRep rank (S ⊔ Setoid.ofPair x y) z =
      image (classRep rank S x) (classRep rank S y) (classRep rank S z) := by
  have hS : S ≤ S ⊔ Setoid.ofPair x y := le_sup_left
  have hxy : (S ⊔ Setoid.ofPair x y) x y :=
    (le_sup_right : Setoid.ofPair x y ≤ _) (Setoid.ofPair_rel x y)
  have hle : ∀ u w, (S ⊔ Setoid.ofPair x y) u w →
      classRep rank (S ⊔ Setoid.ofPair x y) u ≤ classRep rank S w := by
    intro u w h
    obtain ⟨v, hv, e⟩ := exists_rel_rank_eq_classRep rank S w
    exact (classRep_le rank (Setoid.trans' _ h (hS hv))).trans e.le
  have hle' : classRep rank (S ⊔ Setoid.ofPair x y) z ≤ classRep rank S z :=
    hle z z (Setoid.refl' _ z)
  obtain ⟨w, hw, e⟩ := exists_rel_rank_eq_classRep rank (S ⊔ Setoid.ofPair x y) z
  have hw' : classRep rank S w ≤ rank w := classRep_le rank (S.refl' w)
  rw [Setoid.sup_ofPair_rel] at hw
  unfold image
  by_cases hzx : S z x
  · have ex := classRep_eq_of_rel rank hzx
    have h2 := hle z y (Setoid.trans' _ (hS hzx) hxy)
    rcases hw with h | ⟨-, h⟩ | ⟨-, h⟩
    · rw [← classRep_eq_of_rel rank h] at hw'
      simp only [max_def, min_def]
      split_ifs <;> omega
    · rw [← classRep_eq_of_rel rank h] at hw'
      simp only [max_def, min_def]
      split_ifs <;> omega
    · rw [← classRep_eq_of_rel rank h] at hw'
      simp only [max_def, min_def]
      split_ifs <;> omega
  · by_cases hzy : S z y
    · have ey := classRep_eq_of_rel rank hzy
      have h2 := hle z x (Setoid.trans' _ (hS hzy) (Setoid.symm' _ hxy))
      rcases hw with h | ⟨-, h⟩ | ⟨-, h⟩
      · rw [← classRep_eq_of_rel rank h] at hw'
        simp only [max_def, min_def]
        split_ifs <;> omega
      · rw [← classRep_eq_of_rel rank h] at hw'
        simp only [max_def, min_def]
        split_ifs <;> omega
      · rw [← classRep_eq_of_rel rank h] at hw'
        simp only [max_def, min_def]
        split_ifs <;> omega
    · have n1 : classRep rank S z ≠ classRep rank S x := fun h => hzx ((classRep_eq_iff hrank).1 h)
      have n2 : classRep rank S z ≠ classRep rank S y := fun h => hzy ((classRep_eq_iff hrank).1 h)
      rcases hw with h | ⟨h, -⟩ | ⟨h, -⟩
      · rw [← classRep_eq_of_rel rank h] at hw'
        simp only [max_def, min_def]
        split_ifs <;> omega
      · exact absurd h hzx
      · exact absurd h hzy

/-- The set of representatives after two classes are joined. -/
theorem classReps_sup_ofPair (hrank : Function.Injective rank) {S : Setoid V} {x y : V}
    (h : ¬ S x y) :
    classReps rank (S ⊔ Setoid.ofPair x y) =
      (classReps rank S).erase (max (classRep rank S x) (classRep rank S y)) := by
  have hne : classRep rank S x ≠ classRep rank S y := fun e => h ((classRep_eq_iff hrank).1 e)
  ext n
  simp only [classReps, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase,
    classRep_sup_ofPair hrank, image]
  constructor
  · rintro ⟨z, rfl⟩
    split_ifs with hz
    · refine ⟨by simp only [max_def, min_def]; split_ifs <;> omega, ?_⟩
      rcases min_choice (classRep rank S x) (classRep rank S y) with e | e <;> rw [e]
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
    · exact ⟨hz, z, rfl⟩
  · rintro ⟨hn, z, rfl⟩
    exact ⟨z, if_neg hn⟩

/-- **Two joins of classes anticommute.** -/
theorem joinSign_anticomm (hrank : Function.Injective rank) {S : Setoid V} {x y u w : V}
    (hxy : ¬ S x y) (huw : ¬ S u w) (h : ¬ (S ⊔ Setoid.ofPair x y) u w) :
    joinSign rank S x y * joinSign rank (S ⊔ Setoid.ofPair x y) u w =
      -(joinSign rank S u w * joinSign rank (S ⊔ Setoid.ofPair u w) x y) := by
  unfold joinSign
  rw [classReps_sup_ofPair hrank hxy, classReps_sup_ofPair hrank huw,
    classRep_sup_ofPair hrank, classRep_sup_ofPair hrank, classRep_sup_ofPair hrank,
    classRep_sup_ofPair hrank]
  refine orderSign_anticomm (classRep_mem S x) (classRep_mem S y) (classRep_mem S u)
    (classRep_mem S w) (fun e => hxy ((classRep_eq_iff hrank).1 e))
    (fun e => huw ((classRep_eq_iff hrank).1 e)) fun e => h ((classRep_eq_iff hrank).1 ?_)
  rw [classRep_sup_ofPair hrank, classRep_sup_ofPair hrank, e]

end Classes

end KhovanovOdd
