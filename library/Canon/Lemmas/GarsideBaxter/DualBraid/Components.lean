import Canon.Lemmas.Graph.Transfer.Basic
import Canon.Lemmas.Perm.CycleCount
import Mathlib.Data.Setoid.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Forests of transpositions

A list of pairs of points is a graph. Adding an edge between two components merges them and
leaves one component fewer; a product of transpositions along a forest has the components as
its orbits.

* `GarsideBaxter.DualBraid.numClasses`: the number of classes.
* `GarsideBaxter.DualBraid.components`, `GarsideBaxter.DualBraid.IsForest`: components and forests.
* `GarsideBaxter.DualBraid.sameCycle_iff_components`: the orbits along a forest.
-/

namespace GarsideBaxter.DualBraid

open Graph.Transfer (merge)

variable {α : Type*}

/-- Merging enlarges the relation. -/
theorem le_merge (a b : α) (r : Setoid α) : r ≤ merge r a b := fun _ _ h => Or.inl h

/-- The two points are related after merging. -/
theorem merge_rel (a b : α) (r : Setoid α) : merge r a b a b :=
  Or.inr (Or.inl ⟨r.refl a, r.refl b⟩)

/-- Merging gives the least relation above the given one that relates the two points. -/
theorem merge_le {a b : α} {r p : Setoid α} (h : r ≤ p) (hab : p a b) : merge r a b ≤ p := by
  rintro x y (h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
  exacts [h h', p.trans (h h₁) (p.trans hab (h h₂)),
    p.trans (h h₁) (p.trans (p.symm hab) (h h₂))]

/-- The number of classes of an equivalence relation. -/
noncomputable def numClasses (r : Setoid α) : ℕ := Nat.card (Quotient r)

variable [Finite α]

/-- A finer relation has at least as many classes. -/
theorem numClasses_anti {r p : Setoid α} (h : r ≤ p) : numClasses p ≤ numClasses r :=
  Nat.card_le_card_of_surjective (Quotient.map' id fun _ _ hxy => h hxy)
    fun q => Quotient.inductionOn' q fun x => ⟨Quotient.mk'' x, rfl⟩

/-- Merging two different classes leaves one class fewer. -/
theorem numClasses_merge {a b : α} {r : Setoid α} (h : ¬r a b) :
    numClasses (merge r a b) + 1 = numClasses r :=
  (Setoid.card_quotient_eq_add_one_of_merge r _ a b (le_merge a b r) (merge_rel a b r) h
    fun _ _ => Or.imp_right (Or.imp (And.imp_right r.symm) (And.imp_right r.symm))).symm

omit [Finite α] in
/-- The components of the graph whose edges are the pairs in the list. -/
def components : List (α × α) → Setoid α
  | [] => ⊥
  | d :: w => merge (components w) d.1 d.2

omit [Finite α] in
/-- The components are the least equivalence relation containing the edges. -/
theorem components_le_iff {w : List (α × α)} {p : Setoid α} :
    components w ≤ p ↔ ∀ d ∈ w, p d.1 d.2 := by
  induction w with
  | nil => simp [components]
  | cons d w ih =>
    rw [List.forall_mem_cons, ← ih]
    exact ⟨fun h => ⟨h (merge_rel _ _ _), (le_merge _ _ _).trans h⟩,
      fun h => merge_le h.2 h.1⟩

omit [Finite α] in
/-- The edges lie inside the components. -/
theorem components_rel {w : List (α × α)} {d : α × α} (h : d ∈ w) : components w d.1 d.2 :=
  components_le_iff.1 le_rfl d h

omit [Finite α] in
/-- More edges give larger components. -/
theorem components_mono {w w' : List (α × α)} (h : w ⊆ w') : components w ≤ components w' :=
  components_le_iff.2 fun _ hd => components_rel (h hd)

omit [Finite α] in
/-- A forest: each edge joins two components of the later edges. -/
def IsForest : List (α × α) → Prop
  | [] => True
  | d :: w => ¬components w d.1 d.2 ∧ IsForest w

/-- The classes and the edges together are at least as many as the points, and equally many
exactly for a forest. -/
theorem card_le_numClasses_add_length (w : List (α × α)) :
    Nat.card α ≤ numClasses (components w) + w.length ∧
      (numClasses (components w) + w.length ≤ Nat.card α ↔ IsForest w) := by
  induction w with
  | nil =>
    have : numClasses (components ([] : List (α × α))) = Nat.card α :=
      (Nat.card_eq_of_bijective (Quotient.mk (⊥ : Setoid α))
        ⟨fun x y h => Quotient.exact h, fun q => q.exists_rep⟩).symm
    simp [IsForest, this]
  | cons d w ih =>
    by_cases h : components w d.1 d.2
    · have hle : numClasses (components w) ≤ numClasses (components (d :: w)) :=
        numClasses_anti (merge_le le_rfl h)
      simp only [List.length_cons, IsForest, h, not_true, false_and, iff_false]
      omega
    · have he : numClasses (components (d :: w)) + 1 = numClasses (components w) :=
        numClasses_merge h
      simp only [List.length_cons, IsForest, h, not_false_iff, true_and, ← ih.2]
      omega

omit [Finite α] in
/-- An initial segment of a forest is a forest. -/
theorem IsForest.of_append_left {u v : List (α × α)} (h : IsForest (u ++ v)) : IsForest u := by
  induction u with
  | nil => trivial
  | cons d u ih =>
    exact ⟨fun hd => h.1 (components_mono (List.subset_append_left u v) hd), ih h.2⟩

variable [DecidableEq α]

omit [Finite α] in
/-- The product of the transpositions along a list of pairs. -/
def permProd (w : List (α × α)) : Equiv.Perm α := (w.map fun d => Equiv.swap d.1 d.2).prod

omit [Finite α] in
/-- The product of transpositions moves every point inside its component. -/
theorem components_permProd (w : List (α × α)) (x : α) : components w x (permProd w x) := by
  induction w generalizing x with
  | nil => exact Setoid.refl' _ x
  | cons d w ih =>
    refine Setoid.trans' _ (le_merge _ _ _ (ih x)) ?_
    change merge (components w) d.1 d.2 _ (Equiv.swap d.1 d.2 (permProd w x))
    rw [Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · exact h₁ ▸ merge_rel _ _ _
    · exact h₂ ▸ Setoid.symm' _ (merge_rel _ _ _)
    · exact Setoid.refl' _ _

/-- A transposition of points of two different orbits merges the two orbits. -/
theorem sameCycle_swap_mul {π : Equiv.Perm α} {a b : α} (h : ¬π.SameCycle a b) {x y : α}
    (hxy : merge (Equiv.Perm.SameCycle.setoid π) a b x y) :
    (Equiv.swap a b * π).SameCycle x y :=
  merge_le (Equiv.Perm.sameCycle_setoid_le_swap_mul π
    (Equiv.Perm.sameCycle_swap_mul_of_not_sameCycle π h))
    (Equiv.Perm.sameCycle_swap_mul_of_not_sameCycle π h) hxy

/-- An orbit of the product of transpositions lies in one component. -/
theorem components_of_sameCycle {w : List (α × α)} {x y : α}
    (h : (permProd w).SameCycle x y) : components w x y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => exact Setoid.refl' _ x
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Setoid.trans' _ ih (components_permProd w _)

/-- Along a forest the orbits are the components. -/
theorem sameCycle_iff_components {w : List (α × α)} (h : IsForest w) {x y : α} :
    (permProd w).SameCycle x y ↔ components w x y := by
  refine ⟨components_of_sameCycle, ?_⟩
  induction w generalizing x y with
  | nil => exact fun e => e ▸ .refl _ _
  | cons d w ih =>
    intro hxy
    have e : permProd (d :: w) = Equiv.swap d.1 d.2 * permProd w := by simp [permProd]
    rw [e]
    refine sameCycle_swap_mul (fun hd => h.1 (components_of_sameCycle hd)) ?_
    rcases hxy with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [Or.inl (ih h.2 h'), Or.inr (Or.inl ⟨ih h.2 h₁, ih h.2 h₂⟩),
      Or.inr (Or.inr ⟨ih h.2 h₁, ih h.2 h₂⟩)]

end GarsideBaxter.DualBraid
