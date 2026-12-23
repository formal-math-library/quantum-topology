/-
Cycles of the graph on the circles of a checkerboard state and the kinds of the edges of the cube.
-/
import Canon.Lemmas.Khovanov.Odd.CheckerGraph
import Canon.Lemmas.Khovanov.Odd.ExchangeCocycle
import Canon.Lemmas.Khovanov.Odd.RegionPotential

/-!
# Cycles of the graph of a checkerboard colouring

Let `χ` be a checkerboard colouring of a code.  The graph with the circles of the state of `χ` as
vertices and one edge for every crossing has a cycle space over `ZMod 2`.  In a state the two
strands at a crossing lie on one circle exactly when the crossing closes a cycle with the
crossings that differ from the state of `χ`, or the opposite if it differs itself.

* `KhovanovOdd.IsEvenSet`, `KhovanovOdd.exists_splitting`: cycles, and functions on the vertices
  split along a set that cuts every cycle in a cycle.
* `KhovanovOdd.IsCheckerCycle`, `KhovanovOdd.sideOn`: the cycles of a colouring, and the crossings
  of a set on one of its sides.
* `KhovanovOdd.dartCircle_iff_isSpanned`: merges and splits from the cycles.
* `KhovanovOdd.isExchange_of_change`: squares in which an edge changes its kind are exchanges.
-/

open scoped symmDiff

namespace KhovanovOdd

variable {E V : Type*}

/-- Every vertex meets the edges of `Z` an even number of times. -/
def IsEvenSet (p q : E → V) (Z : Finset E) : Prop :=
  ∀ g : V → ZMod 2, ∑ e ∈ Z, (g (p e) + g (q e)) = 0

variable {p q : E → V}

/-- The empty set is even. -/
theorem isEvenSet_empty : IsEvenSet p q ∅ := fun _ => Finset.sum_empty

variable [DecidableEq E]

omit p q in
/-- Sums in characteristic two over a symmetric difference. -/
theorem sum_symmDiff_zmod (X Y : Finset E) (f : E → ZMod 2) :
    ∑ e ∈ X ∆ Y, f e = ∑ e ∈ X, f e + ∑ e ∈ Y, f e := by
  rw [← Finset.sum_inter_add_sum_sdiff X Y f, ← Finset.sum_inter_add_sum_sdiff Y X f,
    Finset.inter_comm Y X, show X ∆ Y = X \ Y ∪ Y \ X from rfl,
    Finset.sum_union disjoint_sdiff_sdiff]
  linear_combination -(CharTwo.add_self_eq_zero (∑ e ∈ X ∩ Y, f e))

/-- Even sets are closed under symmetric differences. -/
theorem IsEvenSet.symmDiff {X Y : Finset E} (hX : IsEvenSet p q X) (hY : IsEvenSet p q Y) :
    IsEvenSet p q (X ∆ Y) := fun g => by rw [sum_symmDiff_zmod, hX g, hY g, add_zero]

/-- A function with equal values across the edges of `A` has them across a spanned edge. -/
theorem eq_of_isSpanned {α : Type*} {A : Finset E} {c : E}
    (hc : IsSpanned (IsEvenSet p q) A c) (h : V → α) (hA : ∀ e ∈ A, h (p e) = h (q e)) :
    h (p c) = h (q c) := by
  classical
  obtain ⟨Z, hZ, hcZ, hs⟩ := hc
  by_contra hne
  have key := hZ fun x => if h x = h (p c) then 1 else 0
  rw [Finset.sum_eq_single_of_mem c hcZ fun e he hec => ?_, if_pos rfl, if_neg (Ne.symm hne),
    add_zero] at key
  · exact one_ne_zero key
  · rw [hA e ((Finset.mem_insert.1 (hs he)).resolve_left hec)]
    exact CharTwo.add_self_eq_zero _

/-- An edge that is not spanned is separated by a function with equal values across all others. -/
theorem exists_separating {A : Finset E} {c : E} (hc : ¬ IsSpanned (IsEvenSet p q) A c)
    (hcA : c ∉ A) :
    ∃ g : V → ℤ, (∀ e ∈ A, g (p e) = g (q e)) ∧ g (p c) = 1 ∧ g (q c) = 0 := by
  classical
  let r : V → V → Prop := fun x y => ∃ e ∈ A, x = p e ∧ y = q e
  have hpath : ∀ x y, Relation.EqvGen r x y → ∃ P ⊆ A, ∀ g : V → ZMod 2,
      ∑ e ∈ P, (g (p e) + g (q e)) = g x + g y := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨e, he, rfl, rfl⟩ := h
      exact ⟨{e}, by simpa, fun g => Finset.sum_singleton _ _⟩
    | refl x => exact ⟨∅, by simp, fun g => by simp [CharTwo.add_self_eq_zero]⟩
    | symm x y _ ih =>
      obtain ⟨P, hP, hsum⟩ := ih
      exact ⟨P, hP, fun g => (hsum g).trans (add_comm _ _)⟩
    | trans x y z _ _ ih ih' =>
      obtain ⟨P, hP, hsum⟩ := ih
      obtain ⟨P', hP', hsum'⟩ := ih'
      refine ⟨P ∆ P', fun e he => ?_, fun g => ?_⟩
      · rcases Finset.mem_symmDiff.1 he with h | h
        · exact hP h.1
        · exact hP' h.1
      · rw [sum_symmDiff_zmod, hsum, hsum']
        linear_combination CharTwo.add_self_eq_zero (g y)
  refine ⟨fun x => if Relation.EqvGen r (p c) x then 1 else 0, fun e he => ?_,
    if_pos (Relation.EqvGen.refl _), if_neg fun h => ?_⟩
  · have hr : Relation.EqvGen r (p e) (q e) := Relation.EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩
    exact if_congr ⟨fun h => h.trans _ _ _ hr, fun h => h.trans _ _ _ (hr.symm _ _)⟩ rfl rfl
  · obtain ⟨P, hP, hsum⟩ := hpath _ _ h
    refine hc ⟨insert c P, fun g => ?_, Finset.mem_insert_self _ _,
      Finset.insert_subset_insert c hP⟩
    rw [Finset.sum_insert fun h => hcA (hP h), hsum]
    exact CharTwo.add_self_eq_zero _

/-- **Splitting along a set that cuts cycles in cycles**: a function on the vertices is the sum of
one that changes only across `T` and one that changes only off `T`. -/
theorem exists_splitting [Fintype E] (T : Finset E)
    (hT : ∀ Z, IsEvenSet p q Z → IsEvenSet p q (Z ∩ T)) (f : V → ℤ) :
    ∃ u : V → ℤ, (∀ e ∉ T, u (p e) = u (q e)) ∧
      ∀ e ∈ T, f (p e) - u (p e) = f (q e) - u (q e) := by
  classical
  suffices ∀ S ⊆ T, ∃ u : V → ℤ, (∀ e ∉ T, u (p e) = u (q e)) ∧
      ∀ e ∈ S, f (p e) - u (p e) = f (q e) - u (q e) from this T subset_rfl
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => 0, fun _ _ => rfl, fun _ h => absurd h (by simp)⟩
  | insert c S hcS ih =>
    intro hsub
    obtain ⟨hcT, hST⟩ := Finset.insert_subset_iff.1 hsub
    obtain ⟨u, hu, hw⟩ := ih hST
    by_cases hc : IsSpanned (IsEvenSet p q) (Tᶜ ∪ S) c
    · refine ⟨u, hu, fun e he => ?_⟩
      rcases Finset.mem_insert.1 he with rfl | he
      · obtain ⟨Z, hZ, hcZ, hs⟩ := hc
        refine eq_of_isSpanned ⟨Z ∩ T, hT Z hZ, Finset.mem_inter.2 ⟨hcZ, hcT⟩, fun x hx => ?_⟩
          (fun x => f x - u x) hw
        obtain ⟨hxZ, hxT⟩ := Finset.mem_inter.1 hx
        have := hs hxZ
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_compl, hxT, not_true,
          false_or] at this ⊢
        exact this
      · exact hw e he
    · obtain ⟨g, hg, hgp, hgq⟩ := exists_separating hc (by simp [hcT, hcS])
      set d : ℤ := (f (p c) - u (p c)) - (f (q c) - u (q c))
      refine ⟨fun x => u x + d * g x, fun e he => ?_, fun e he => ?_⟩
      · simp only [hu e he, hg e (by simp [he])]
      · rcases Finset.mem_insert.1 he with rfl | he
        · simp only [hgp, hgq, d]
          ring
        · simp only [hg e (by simp [he])]
          linear_combination hw e he

open Diagram Function

variable (D : PD) (χ : D.Dart → Bool)

/-- The cycles of the graph on the circles of the state of a colouring. -/
def IsCheckerCycle : Finset D.Crossing → Prop :=
  IsEvenSet (fun c => D.dartCircle (D.checkerState χ) (c, 0))
    fun c => D.dartCircle (D.checkerState χ) (c, 2)

/-- The crossings of `T` on one side of a colouring. -/
def sideOn (T : Finset D.Crossing) (c : D.Crossing) : Bool :=
  D.checkerState χ c && decide (c ∈ T)

variable {D χ}

/-- The empty set is a cycle. -/
theorem isCheckerCycle_empty : IsCheckerCycle D χ ∅ := isEvenSet_empty

/-- Cycles are closed under symmetric differences. -/
theorem isCheckerCycle_symmDiff (X Y : Finset D.Crossing) (hX : IsCheckerCycle D χ X)
    (hY : IsCheckerCycle D χ Y) : IsCheckerCycle D χ (X ∆ Y) :=
  hX.symmDiff hY

/-- Every state joins the darts of one circle of the state of the colouring. -/
theorem regionSetoid_of_checkerCircle (s : D.State) {x y : D.Dart}
    (h : D.dartCircle (D.checkerState χ) x = D.dartCircle (D.checkerState χ) y) :
    D.regionSetoid χ s x y :=
  Setoid.eqvGen_mono (fun _ _ hab => hab.imp id Or.inr)
    ((D.dartCircle_eq_iff_circleSetoid _ x y).1 h)

/-- A crossing that differs from the state of the colouring joins its two regions. -/
theorem regionSetoid_pair {s : D.State} {c : D.Crossing} (h : s c ≠ D.checkerState χ c) :
    D.regionSetoid χ s (c, 0) (c, 2) := by
  have e := PD.regionSetoid_update (χ := χ) (t := update s c (D.checkerState χ c)) (c := c)
    (update_self ..) 0
  rw [update_idem, update_eq_self_iff.2 (Bool.eq_not.2 h).symm, zero_add] at e
  rw [e]
  exact (le_sup_right : Setoid.ofPair _ _ ≤ _) (Setoid.ofPair_rel _ _)

/-- A function on the circles of the state of the colouring with equal values at the crossings
that differ from it is constant on joined regions. -/
theorem regionSetoid_le_ker {α : Type*} {s : D.State} {h : D.Dart → α}
    (hσ : ∀ x y, D.dartCircle (D.checkerState χ) x = D.dartCircle (D.checkerState χ) y →
      h x = h y)
    (hs : ∀ c, s c ≠ D.checkerState χ c → h (c, 0) = h (c, 2)) :
    D.regionSetoid χ s ≤ Setoid.ker h := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl | rfl)
  · exact (hσ _ _ (D.dartCircle_edge _ x)).symm
  · by_cases hx : s x.1 = D.checkerState χ x.1
    · rw [PD.smooth_congr x hx]
      exact (hσ _ _ (D.dartCircle_smooth _ x)).symm
    · have all : ∀ i, h (x.1, i) = h (x.1, 0) := fun i => by
        rcases D.dartCircle_pair_zero (D.checkerState χ) x.1 i with ⟨e, -⟩ | ⟨e, -⟩
        · exact hσ _ _ e
        · exact (hσ _ _ e).trans (hs _ hx).symm
      show h x = h (D.smooth s x)
      obtain ⟨c, i⟩ := x
      rw [show D.smooth s (c, i) = (c, (D.smooth s (c, i)).2) from Prod.ext (D.smooth_fst _ _) rfl]
      exact (all _).trans (all _).symm
  · exact (hσ _ _ (D.dartCircle_smooth _ x)).symm

variable (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
include h1 h2

/-- **Merges and splits from the cycles.**  The two strands at a crossing lie on one circle
exactly if it agrees with the state of the colouring and is spanned by the other crossings that
differ from it, or neither holds. -/
theorem dartCircle_iff_isSpanned (t : D.State) (c : D.Crossing) :
    D.dartCircle t (c, 0) = D.dartCircle t (c, 2) ↔ (t c = D.checkerState χ c ↔
      IsSpanned (IsCheckerCycle D χ) ((D.checkerEquiv χ t).erase c) c) := by
  have hmem : ∀ t e, e ∈ D.checkerEquiv χ t ↔ t e ≠ D.checkerState χ e := fun t e => by
    simp [PD.checkerEquiv]
  have agree : ∀ t : D.State, t c = D.checkerState χ c →
      (D.dartCircle t (c, 0) = D.dartCircle t (c, 2) ↔
        IsSpanned (IsCheckerCycle D χ) ((D.checkerEquiv χ t).erase c) c) := by
    intro t htc
    have e := PD.regionSetoid_iff_dartCircle h1 h2 htc 0
    rw [zero_add] at e
    rw [← e]
    constructor
    · intro hR
      by_contra hns
      obtain ⟨g, hg, hgp, hgq⟩ := exists_separating hns (by simp)
      have hle := regionSetoid_le_ker (χ := χ) (s := t)
        (h := fun x => g (D.dartCircle (D.checkerState χ) x))
        (fun x y hxy => by simp only [hxy]) (fun e he => hg e (by
          rw [Finset.mem_erase, hmem]
          exact ⟨fun h' => he (h' ▸ htc), he⟩)) hR
      simp only [Setoid.ker_def, hgp, hgq] at hle
      exact one_ne_zero hle
    · intro hs
      let g : D.Circle (D.checkerState χ) → Set D.Dart := fun C =>
        {x | ∃ z, D.dartCircle (D.checkerState χ) z = C ∧ D.regionSetoid χ t z x}
      have hg : ∀ x y, g (D.dartCircle _ x) = g (D.dartCircle _ y) ↔ D.regionSetoid χ t x y := by
        intro x y
        constructor
        · intro he
          have : x ∈ g (D.dartCircle _ x) := ⟨x, rfl, Setoid.refl' _ _⟩
          rw [he] at this
          obtain ⟨z, hz, hzx⟩ := this
          exact Setoid.trans' _ (Setoid.symm' _ hzx) (regionSetoid_of_checkerCircle t hz)
        · intro hxy
          ext v
          constructor
          · rintro ⟨z, hz, hzv⟩
            exact ⟨y, rfl, Setoid.trans' _ (Setoid.symm' _ hxy)
              (Setoid.trans' _ (Setoid.symm' _ (regionSetoid_of_checkerCircle t hz)) hzv)⟩
          · rintro ⟨z, hz, hzv⟩
            exact ⟨x, rfl, Setoid.trans' _ hxy
              (Setoid.trans' _ (Setoid.symm' _ (regionSetoid_of_checkerCircle t hz)) hzv)⟩
      exact (hg _ _).1 (eq_of_isSpanned hs g fun e he =>
        (hg _ _).2 (regionSetoid_pair ((hmem t e).1 (Finset.mem_of_mem_erase he))))
  by_cases htc : t c = D.checkerState χ c
  · simp only [agree t htc, htc, true_iff]
  simp only [htc, false_iff]
  have ht' : update t c (!t c) c = D.checkerState χ c := by
    rw [update_self, Bool.eq_not.2 htc, Bool.not_not]
  have he : (D.checkerEquiv χ (update t c (!t c))).erase c = (D.checkerEquiv χ t).erase c := by
    ext e
    simp only [Finset.mem_erase, hmem, and_congr_right_iff]
    exact fun hec => by rw [update_of_ne hec]
  rw [← he, ← agree _ ht']
  constructor
  · exact fun h => PD.dartCircle_flip_ne h
  · intro h
    by_contra hne
    exact h (PD.dartCircle_flip_pair hne)

/-- **A square in which an edge changes its kind is an exchange** over the crossings that differ
from the state of the colouring outside it. -/
theorem isExchange_of_change {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (hb : s b = false)
    (h : ¬ (D.dartCircle s (a, 0) = D.dartCircle s (a, 2) ↔
      D.dartCircle (update s b true) (a, 0) = D.dartCircle (update s b true) (a, 2))) :
    IsExchange (IsCheckerCycle D χ) (((D.checkerEquiv χ s).erase a).erase b) a b := by
  set K := IsCheckerCycle D χ
  set A := ((D.checkerEquiv χ s).erase a).erase b
  rw [dartCircle_iff_isSpanned h1 h2, dartCircle_iff_isSpanned h1 h2, update_of_ne hab] at h
  have sets : ((D.checkerEquiv χ s).erase a = A ∧
        (D.checkerEquiv χ (update s b true)).erase a = insert b A) ∨
      ((D.checkerEquiv χ s).erase a = insert b A ∧
        (D.checkerEquiv χ (update s b true)).erase a = A) := by
    have hu : ∀ e, e ≠ b → (e ∈ (D.checkerEquiv χ (update s b true)).erase a ↔
        e ∈ (D.checkerEquiv χ s).erase a) := fun e he => by
      simp [PD.checkerEquiv, update_of_ne he]
    cases hσ : D.checkerState χ b
    · refine Or.inl ⟨?_, ?_⟩ <;> ext e <;> by_cases he : e = b
      all_goals first
        | (subst he; simp [A, PD.checkerEquiv, hb, hσ, hab.symm])
        | simp [A, he, hu e he]
    · refine Or.inr ⟨?_, ?_⟩ <;> ext e <;> by_cases he : e = b
      all_goals first
        | (subst he; simp [A, PD.checkerEquiv, hb, hσ, hab.symm])
        | simp [A, he, hu e he]
  have hmono : IsSpanned K A a → IsSpanned K (insert b A) a :=
    fun h => h.mono (Finset.subset_insert b A)
  obtain ⟨hn, hs⟩ : ¬ IsSpanned K A a ∧ IsSpanned K (insert b A) a := by
    rcases sets with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at h <;> tauto
  refine IsExchange.symm ⟨by simp [A], by simp [A], hab.symm, fun hsb => hn ?_, hn, hs⟩
  obtain ⟨Z, hZ, haZ, hZA⟩ := hs
  obtain ⟨W, hW, hbW, hWA⟩ := hsb
  have haW : a ∉ W := fun h' => by
    rcases Finset.mem_insert.1 (hWA h') with e | e
    · exact hab e
    · simp [A] at e
  by_cases hbZ : b ∈ Z
  · refine ⟨Z ∆ W, isCheckerCycle_symmDiff _ _ hZ hW,
      Finset.mem_symmDiff.2 (Or.inl ⟨haZ, haW⟩), fun x hx => ?_⟩
    have h3 : x ≠ b := by
      rintro rfl
      simp [Finset.mem_symmDiff, hbZ, hbW] at hx
    have h4 := @hZA x
    have h5 := @hWA x
    simp only [Finset.mem_symmDiff, Finset.mem_insert, h3, false_or] at hx h4 h5 ⊢
    tauto
  · refine ⟨Z, hZ, haZ, fun x hx => ?_⟩
    have h3 : x ≠ b := fun e => hbZ (e ▸ hx)
    simpa [h3] using hZA hx

end KhovanovOdd
