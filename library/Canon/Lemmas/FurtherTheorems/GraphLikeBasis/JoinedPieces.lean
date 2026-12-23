/-
The components of a set which is made of pieces.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedPairs

/-!
# The components of a set made of pieces

A set is the union of finitely many closed pieces which meet in marked points only, and every
component of a piece contains a marked point.  Then the components of the set join the marked points
which are joined by the components of the pieces, one after the other.

## Main results

* `FurtherTheorems.GraphLikeBasis.rel_of_mem_connectedComponentIn`: an equivalence relation between the
  marked points joined by the pieces holds between those joined by the set.
* `FurtherTheorems.GraphLikeBasis.mem_connectedComponentIn_iUnion_iff`: the marked points joined by the
  set.
* `FurtherTheorems.GraphLikeBasis.map_mem_connectedComponentIn`: the marked points joined by the set
  are joined elsewhere, if those joined by the pieces are.
-/

open Set Function

namespace FurtherTheorems.GraphLikeBasis

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : ι → Set X} {M : Set X}

/-- The components of a closed set are closed. -/
theorem isClosed_connectedComponentIn_of_isClosed {Z : Set X} (hZ : IsClosed Z) (x : X) :
    IsClosed (connectedComponentIn Z x) := by
  by_cases hx : x ∈ Z
  · rw [← inter_closure_connectedComponentIn hx]
    exact hZ.inter isClosed_closure
  · rw [connectedComponentIn_eq_empty hx]
    exact isClosed_empty

variable [Finite ι] (hA : ∀ i, IsClosed (A i)) (hM : M.Finite)
  (hAM : ∀ i j, i ≠ j → A i ∩ A j ⊆ M)
  (hne : ∀ i, ∀ x ∈ A i, (connectedComponentIn (A i) x ∩ M).Nonempty)

include hA hM hAM hne

/-- **An equivalence relation between the marked points joined by the pieces** holds between those
joined by the whole set. -/
theorem rel_of_mem_connectedComponentIn {r : X → X → Prop} (hs : ∀ {p q}, r p q → r q p)
    (ht : ∀ {p q s}, r p q → r q s → r p s)
    (h : ∀ i, ∀ p ∈ A i ∩ M, ∀ q ∈ connectedComponentIn (A i) p ∩ M, r p q) {p q : X}
    (hp : p ∈ M) (hq : q ∈ M) (hpq : q ∈ connectedComponentIn (⋃ i, A i) p) : r p q := by
  have hpA : p ∈ ⋃ i, A i := by
    by_contra hcon
    rw [connectedComponentIn_eq_empty hcon] at hpq
    exact hpq
  -- the parts of the pieces with and without marked points related to the first
  let Z : Set X → Set X := fun S => ⋃ i, ⋃ m ∈ M ∩ S ∩ A i, connectedComponentIn (A i) m
  have hZ : ∀ S, IsClosed (Z S) := fun S => isClosed_iUnion_of_finite fun i =>
    ((hM.inter_of_left S).inter_of_left (A i)).isClosed_biUnion fun m _ =>
      isClosed_connectedComponentIn_of_isClosed (hA i) m
  have key : ∀ x ∈ Z {m | r p m}, ∀ m ∈ M, ∀ i, m ∈ A i → x ∈ connectedComponentIn (A i) m →
      r p m := by
    intro x hx m hm i hmi hxm
    obtain ⟨j, hx⟩ := mem_iUnion.1 hx
    obtain ⟨n, ⟨⟨hn, hpn⟩, hnj⟩, hxn⟩ := mem_iUnion₂.1 hx
    by_cases hij : i = j
    · subst hij
      refine ht hpn (h i n ⟨hnj, hn⟩ m ⟨?_, hm⟩)
      rw [connectedComponentIn_eq hxn, ← connectedComponentIn_eq hxm]
      exact mem_connectedComponentIn hmi
    · have hxi := connectedComponentIn_subset _ _ hxm
      have hxM : x ∈ M := hAM i j hij ⟨hxi, connectedComponentIn_subset _ _ hxn⟩
      exact ht (ht hpn (h j n ⟨hnj, hn⟩ x ⟨hxn, hxM⟩)) (hs (h i m ⟨hmi, hm⟩ x ⟨hxm, hxM⟩))
  have hpp : p ∈ Z {m | r p m} := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hpA
    exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨p, ⟨⟨hp, h i p ⟨hi, hp⟩ p
      ⟨mem_connectedComponentIn hi, hp⟩⟩, hi⟩, mem_connectedComponentIn hi⟩⟩
  have hqZ : q ∈ Z {m | r p m} := by
    by_contra hqZ
    obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
      (hZ {m | r p m}) (hZ {m | ¬ r p m}) (fun x hx => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hx)
        obtain ⟨m, hm, hmM⟩ := hne i x hi
        have hmi := connectedComponentIn_subset _ _ hm
        have hxm : x ∈ connectedComponentIn (A i) m := by
          rw [← connectedComponentIn_eq hm]
          exact mem_connectedComponentIn hi
        by_cases hpm : r p m
        · exact Or.inl (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨m, ⟨⟨hmM, hpm⟩, hmi⟩, hxm⟩⟩)
        · exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨m, ⟨⟨hmM, hpm⟩, hmi⟩, hxm⟩⟩))
      ⟨p, mem_connectedComponentIn hpA, hpp⟩ ⟨q, hpq, by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hpq)
        refine mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨q, ⟨⟨hq, fun hpq => hqZ ?_⟩, hi⟩,
          mem_connectedComponentIn hi⟩⟩
        exact mem_iUnion.2 ⟨i, mem_iUnion₂.2 ⟨q, ⟨⟨hq, hpq⟩, hi⟩, mem_connectedComponentIn hi⟩⟩⟩
    obtain ⟨i, hx'⟩ := mem_iUnion.1 hx'
    obtain ⟨m, ⟨⟨hm, hpm⟩, hmi⟩, hxm⟩ := mem_iUnion₂.1 hx'
    exact hpm (key x hx m hm i hmi hxm)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hpq)
  exact key q hqZ q hq i hi (mem_connectedComponentIn hi)

/-- **The marked points joined by a set made of pieces** are those joined by the pieces one after
the other. -/
theorem mem_connectedComponentIn_iUnion_iff {p q : X} (hp : p ∈ M) (hq : q ∈ M)
    (hpA : p ∈ ⋃ i, A i) : q ∈ connectedComponentIn (⋃ i, A i) p ↔
      Relation.EqvGen (fun m n => n ∈ M ∧ ∃ i, n ∈ connectedComponentIn (A i) m) p q := by
  refine ⟨rel_of_mem_connectedComponentIn hA hM hAM hne (.symm _ _) (.trans _ _ _)
    (fun i m _ n hn => .rel _ _ ⟨hn.2, i, hn.1⟩) hp hq, fun h => ?_⟩
  have key : ∀ m n, Relation.EqvGen (fun m n => n ∈ M ∧ ∃ i, n ∈ connectedComponentIn (A i) m) m n →
      connectedComponentIn (⋃ i, A i) m = connectedComponentIn (⋃ i, A i) n := by
    intro m n h
    induction h with
    | rel m n h =>
      obtain ⟨-, i, hn⟩ := h
      exact connectedComponentIn_eq (connectedComponentIn_mono _ (subset_iUnion A i) hn)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hqA : q ∈ ⋃ i, A i := by
    by_contra hcon
    have h1 := key p q h
    rw [connectedComponentIn_eq_empty hcon] at h1
    exact (h1.subset (mem_connectedComponentIn hpA)).elim
  rw [key p q h]
  exact mem_connectedComponentIn hqA

/-- **Marked points joined by a set are joined elsewhere** by a set `C`, if those joined by the
pieces are. -/
theorem map_mem_connectedComponentIn {C : Set Y} {Θ : X → Y}
    (h : ∀ i, ∀ p ∈ A i ∩ M, ∀ q ∈ connectedComponentIn (A i) p ∩ M,
      Θ q ∈ connectedComponentIn C (Θ p)) {p q : X} (hp : p ∈ M) (hq : q ∈ M)
    (hpq : q ∈ connectedComponentIn (⋃ i, A i) p) : Θ q ∈ connectedComponentIn C (Θ p) := by
  refine rel_of_mem_connectedComponentIn hA hM hAM hne
    (r := fun p q => Θ q ∈ connectedComponentIn C (Θ p)) (fun {p q} h => ?_)
    (fun {p q s} h h' => ?_) h hp hq hpq
  · have hC : Θ p ∈ C := by
      by_contra hcon
      rw [connectedComponentIn_eq_empty hcon] at h
      exact h
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn hC
  · rwa [connectedComponentIn_eq h]

end FurtherTheorems.GraphLikeBasis
