/-
The degree of an enhanced state, computed from the numbers of its state and its labels.
-/
import Canon.Bridge.Proofs.LinkHomology.Generators
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareModel.Generators

/-!
# The degree of an enhanced state in the computable model

Some proofs about Khovanov homology compute with numbers: the binary digits of one number are the
smoothings of an enhanced state, those of another one mark the slots on the circles with the label
`x`.  From two such numbers and a table of the edges they compute a degree, by walking along the
circles.  For a planar code without free circles it is the degree of the enhanced state.

## Main results

* `Published3.Links.CodeDegree.isClosed_walk`: the walks find the circles.
* `Published3.Links.CodeDegree.codeDegree_eq_qDegree`: the degrees agree.
-/

open Diagram Diagram.PD
open Canon.LinkHomology Canon.LinkHomology.SquareModel

namespace Published3.Links.CodeDegree

section Walk

variable {m : ℕ} {f g : Fin m × Fin 4 → Fin m × Fin 4} {f' g' : ℕ → ℕ}

/-- The slots whose numbers are bits of `w`. -/
def bits (w : ℕ) : Finset (Fin m × Fin 4) :=
  Finset.univ.filter fun z => w.testBit (slotIndex z) = true

/-- A slot belongs to `bits w` if its number is a bit of `w`. -/
theorem mem_bits {w : ℕ} {z : Fin m × Fin 4} : z ∈ bits w ↔ w.testBit (slotIndex z) = true := by
  simp [bits]

/-- A walk from `x` along two involutions in turn, neither of which has a fixed point, ends with a
set that contains `x` and is closed under both.  The walk has come to `y` and has met the slots in
`bits w`. -/
theorem closed_walk (hf : ∀ x, slotIndex (f x) = f' (slotIndex x))
    (hg : ∀ x, slotIndex (g x) = g' (slotIndex x)) (hff : f.Involutive) (hgg : g.Involutive)
    (hf1 : ∀ x, f x ≠ x) (hg1 : ∀ x, g x ≠ x) (x : Fin m × Fin 4) :
    ∀ (k : ℕ) (y : Fin m × Fin 4) (w : ℕ), (∀ z ∈ bits w, g z ∈ bits w) →
      (∀ z ∈ bits w, z ≠ x → f z ∈ bits w ∨ f z = y) →
      (bits (m := m) w = ∅ ∧ y = x ∨ x ∈ bits w ∧ f y ∈ bits w) → (y ∈ bits w → y = x) →
      4 * m ≤ k + (bits (m := m) w).card →
      x ∈ bits (walk f' g' k (slotIndex y) w) ∧ ∀ z ∈ bits (walk f' g' k (slotIndex y) w),
        f z ∈ bits (walk f' g' k (slotIndex y) w) ∧ g z ∈ bits (walk f' g' k (slotIndex y) w)
  | 0, y, w, _, _, _, _, h5 => by
    have h : bits w = Finset.univ := Finset.eq_univ_of_card _ <| le_antisymm (Finset.card_le_univ _)
      (by simpa [mul_comm] using h5)
    simp [walk, h]
  | k + 1, y, w, h1, h2, h3, h4, h5 => by
    by_cases hy : y ∈ bits w
    · rw [walk, hasBit_eq, mem_bits.1 hy, cond_true]
      obtain rfl := h4 hy
      have h6 := h3.resolve_left fun h => by simp [h.1] at hy
      refine ⟨hy, fun z hz => ⟨?_, h1 z hz⟩⟩
      by_cases hzy : z = y
      · exact hzy ▸ h6.2
      · exact (h2 z hz hzy).elim id fun h => h ▸ hy
    · have hgy : g y ∉ bits w := fun h => hy (hgg y ▸ h1 _ h)
      have hw : bits (w ||| 2 ^ slotIndex y ||| 2 ^ slotIndex (g y)) =
          insert y (insert (g y) (bits w)) := by
        ext z
        simp only [mem_bits, Nat.testBit_or, Bool.or_eq_true, testBit_two_pow_iff,
          Finset.mem_insert, slotIndex_injective.eq_iff, eq_comm (b := z)]
        rw [or_assoc, or_comm, or_assoc]
      rw [walk, hasBit_eq, Bool.eq_false_iff.2 (mem_bits.not.1 hy), cond_false, ← hg, ← hf]
      refine closed_walk hf hg hff hgg hf1 hg1 x k _ _ ?_ ?_ ?_ ?_ ?_ <;> rw [hw]
      · simp only [Finset.mem_insert]
        rintro z (rfl | rfl | hz)
        exacts [.inr (.inl rfl), .inl (hgg y), .inr (.inr (h1 z hz))]
      · simp only [Finset.mem_insert]
        rintro z (rfl | rfl | hz) hzx
        · exact .inl (.inr (.inr (h3.resolve_left fun h => hzx h.2).2))
        · exact .inr rfl
        · exact .inl ((h2 z hz hzx).elim (fun h => .inr (.inr h)) .inl)
      · simp only [Finset.mem_insert, hff (g y), true_or, or_true, and_true]
        exact .inr (h3.elim (fun h => .inl h.2.symm) fun h => .inr (.inr h.1))
      · simp only [Finset.mem_insert]
        rintro (h | h | h)
        · refine h3.elim (fun h' => h.trans h'.2) fun h' => absurd h'.2 ?_
          rwa [← h, hff]
        · exact absurd h (hf1 _)
        · by_contra hx
          rcases h2 _ h hx with h | h <;> rw [hff] at h
          exacts [hgy h, hg1 y h]
      · have := (Finset.card_lt_card (Finset.ssubset_insert hy)).trans_le (Finset.card_le_card
          (Finset.insert_subset_insert y (Finset.subset_insert (g y) (bits w))))
        omega

/-- The sets that the walks from the slots end with form a closed table: they are the classes of the
equivalence relation that the two involutions generate. -/
theorem isClosed_walk (hf : ∀ x, slotIndex (f x) = f' (slotIndex x))
    (hg : ∀ x, slotIndex (g x) = g' (slotIndex x)) (hff : f.Involutive) (hgg : g.Involutive)
    (hf1 : ∀ x, f x ≠ x) (hg1 : ∀ x, g x ≠ x) :
    isClosed f' g' (4 * m) (fun i => walk f' g' (4 * m) i 0) = true := by
  have h := fun x => closed_walk hf hg hff hgg hf1 hg1 x (4 * m) x 0 (by simp [bits])
    (by simp [bits]) (.inl ⟨by simp [bits], rfl⟩) (by simp [bits]) (Nat.le_add_right _ _)
  have hr := fun x => relatedBits_walk hf hg x (4 * m) x 0 (.refl _) fun j hj => by simp at hj
  have hbit : ∀ x y, y ∈ bits (walk f' g' (4 * m) (slotIndex x) 0) ↔
      Canon.generatedSetoid f g x y := fun x y => by
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨z, hz, hxz⟩ := hr x _ (mem_bits.1 hy)
      exact slotIndex_injective hz ▸ hxz
    · suffices ∀ a b, Canon.generatedSetoid f g a b →
          (a ∈ bits (walk f' g' (4 * m) (slotIndex x) 0) ↔
            b ∈ bits (walk f' g' (4 * m) (slotIndex x) 0)) from (this x y hy).1 (h x).1
      intro a b hab
      induction hab with
      | rel a b r =>
        rcases r with rfl | rfl
        · exact ⟨fun ha => ((h x).2 a ha).1, fun ha => hff a ▸ ((h x).2 _ ha).1⟩
        · exact ⟨fun ha => ((h x).2 a ha).2, fun ha => hgg a ▸ ((h x).2 _ ha).2⟩
      | refl a => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have heq : ∀ x y, Canon.generatedSetoid f g x y →
      walk f' g' (4 * m) (slotIndex y) 0 = walk f' g' (4 * m) (slotIndex x) 0 := fun x y hxy => by
    refine Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 ⟨fun hj => ?_, fun hj => ?_⟩
    · obtain ⟨z, rfl, hz⟩ := hr y j hj
      exact mem_bits.1 ((hbit x z).2 (.trans _ _ _ hxy hz))
    · obtain ⟨z, rfl, hz⟩ := hr x j hj
      exact mem_bits.1 ((hbit y z).2 (.trans _ _ _ (.symm _ _ hxy) hz))
  simp only [isClosed, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.beq_eq, hasBit_eq]
  intro i hi
  obtain ⟨x, rfl⟩ := exists_slot hi
  rw [← hf, ← hg]
  exact ⟨⟨mem_bits.1 (h x).1, heq _ _ (.rel _ _ (.inl rfl))⟩, heq _ _ (.rel _ _ (.inr rfl))⟩

end Walk

/-- **The degrees agree**: the degree that the proofs compute from the numbers of the state and of
the labels is the degree of the enhanced state. -/
theorem codeDegree_eq_qDegree {E : Canon.UnorientedDiagram} (h : E.IsPlanar)
    (h0 : E.numFreeCircles = 0) {f : ℕ → ℕ} (hf : ∀ x, slotIndex (E.edge x) = f (slotIndex x))
    (S : KhovanovB.EnhancedState (ofUnoriented E h)) :
    codeDegree f E.numCrossings (generatorCode (KhovanovB.generatorEquiv E h S)) = S.qDegree := by
  rw [← KhovanovB.bracketDegree_generatorEquiv, bracketDegree_eq_codeDegree hf h0]
  exact isClosed_walk hf (smoothed_slotIndex _) E.edge_edge (E.smoothPartner_involutive _) E.edge_ne
    (E.smoothPartner_ne _)

end Published3.Links.CodeDegree
