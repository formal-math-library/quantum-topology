/-
Planarity of a graph with a rotation, in terms of orbits.
-/
import Canon.Diagram.Linking.Graph
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.CombinatorialMap.PlanarityCriterion
import Canon.Lemmas.Diagram.Checkerboard

/-!
# Planarity of a graph with a rotation

`FurtherTheory.GraphPD.IsPlanar` is Euler's formula for a finite graph with a rotation of the darts
at each vertex, in which the connected pieces are counted by a search.  Here the pieces are
identified with the orbits of the darts, so that planarity is Euler's formula for numbers of orbits.

## Main results

* `FurtherTheory.GraphPD.isPlanar_iff_euler`: planarity as Euler's formula for numbers of orbits.
* `FurtherTheory.GraphPD.isPlanar_permCongr_iff`: planarity does not depend on the names of the
  darts.
-/

open Equiv CombinatorialMapB

namespace FurtherTheory.GraphPD

variable {D : Type*} [Fintype D] [DecidableEq D] (σ α : Perm D)

/-- The darts reached from a set of darts in at most one step. -/
private def step (S : Finset D) : Finset D := S ∪ (S.image σ ∪ S.image α)

omit [Fintype D] in
private theorem subset_step (S : Finset D) : S ⊆ step σ α S := Finset.subset_union_left

private theorem step_iterate_card_eq (S : Finset D) :
    step σ α ((step σ α)^[Fintype.card D] S) = (step σ α)^[Fintype.card D] S := by
  have key : ∀ n : ℕ, n ≤ ((step σ α)^[n] S).card ∨
      step σ α ((step σ α)^[n] S) = (step σ α)^[n] S := by
    intro n
    induction n with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · rcases (subset_step σ α ((step σ α)^[n] S)).eq_or_ssubset with he | hs
        · exact Or.inr (by rw [← he, ← he])
        · exact Or.inl (h.trans_lt (Finset.card_lt_card hs))
      · exact Or.inr (by rw [h, h])
  rcases key (Fintype.card D) with h | h
  · have hu : (step σ α)^[Fintype.card D] S = Finset.univ :=
      (Finset.card_eq_iff_eq_univ _).1 (le_antisymm (Finset.card_le_univ _) h)
    rw [hu]
    exact Finset.univ_subset_iff.1 (subset_step σ α _)
  · exact h

private theorem mem_piece_iff (d e : D) :
    e ∈ (step σ α)^[Fintype.card D] {d} ↔
      (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) d e := by
  constructor
  · suffices h : ∀ n, ∀ e ∈ (step σ α)^[n] {d},
        (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) d e from h _ e
    intro n
    induction n with
    | zero =>
      intro e he
      rw [Function.iterate_zero, id, Finset.mem_singleton] at he
      exact he ▸ Setoid.refl' _ _
    | succ n ih =>
      intro e he
      rw [Function.iterate_succ_apply'] at he
      simp only [step, Finset.mem_union, Finset.mem_image] at he
      rcases he with he | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ih e he
      · exact Setoid.trans' _ (ih x hx) ((le_sup_left : Perm.SameCycle.setoid σ ≤ _) ⟨1, rfl⟩)
      · exact Setoid.trans' _ (ih x hx) ((le_sup_right : Perm.SameCycle.setoid α ≤ _) ⟨1, rfl⟩)
  · intro h
    have hstep : ∀ g : Perm D, (g = σ ∨ g = α) → ∀ x ∈ (step σ α)^[Fintype.card D] {d},
        g x ∈ (step σ α)^[Fintype.card D] {d} := by
      intro g hg x hx
      rw [← step_iterate_card_eq]
      rcases hg with rfl | rfl
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    have hcycle : ∀ g : Perm D, (g = σ ∨ g = α) → ∀ x y, g.SameCycle x y →
        x ∈ (step σ α)^[Fintype.card D] {d} → y ∈ (step σ α)^[Fintype.card D] {d} := by
      intro g hg x y hxy hx
      obtain ⟨i, rfl⟩ := hxy.exists_nat_pow_eq
      induction i with
      | zero => exact hx
      | succ i ih =>
        rw [pow_succ', Perm.mul_apply]
        exact hstep g hg _ (ih ⟨i, rfl⟩)
    have hiff : ∀ x y, (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x y →
        (x ∈ (step σ α)^[Fintype.card D] {d} ↔ y ∈ (step σ α)^[Fintype.card D] {d}) := by
      intro x y hxy
      rw [Setoid.sup_eq_eqvGen] at hxy
      induction hxy with
      | rel x y hr =>
        rcases hr with hr | hr
        · exact ⟨hcycle σ (Or.inl rfl) x y hr, hcycle σ (Or.inl rfl) y x hr.symm⟩
        · exact ⟨hcycle α (Or.inr rfl) x y hr, hcycle α (Or.inr rfl) y x hr.symm⟩
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have hd : ∀ n, d ∈ (step σ α)^[n] {d} := by
      intro n
      induction n with
      | zero => exact Finset.mem_singleton_self d
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact subset_step σ α _ ih
    exact (hiff d e h).1 (hd _)

/-- The connected pieces found by the search are the orbits of the darts. -/
private theorem card_pieces_eq :
    (Finset.univ.image fun d => (step σ α)^[Fintype.card D] {d}).card =
      numOrbits ({σ, α} : Set (Perm D)) := by
  have hker : Setoid.ker (fun d => (step σ α)^[Fintype.card D] {d}) =
      Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α := by
    refine Setoid.ext fun d e => ⟨fun h => ?_, fun h => Finset.ext fun x => ?_⟩
    · have h' : (step σ α)^[Fintype.card D] {d} = (step σ α)^[Fintype.card D] {e} := h
      rw [← mem_piece_iff, h', mem_piece_iff]
    · rw [mem_piece_iff, mem_piece_iff]
      exact ⟨fun hx => Setoid.trans' _ (Setoid.symm' _ h) hx, fun hx => Setoid.trans' _ h hx⟩
  rw [numOrbits_pair, ← hker, Nat.card_congr (Setoid.quotientKerEquivRange _),
    Nat.card_coe_set_eq, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image,
    Set.ncard_coe_finset]

/-- **Planarity** of a finite graph with a rotation is Euler's formula `V + F = E + 2 C` for the
numbers of orbits of the rotation, of the rotation after the arcs, of the arcs, and of both. -/
theorem isPlanar_iff_euler :
    IsPlanar σ α ↔ numOrbits ({σ} : Set (Perm D)) + numOrbits ({σ * α} : Set (Perm D)) =
      numOrbits ({α} : Set (Perm D)) + 2 * numOrbits ({σ, α} : Set (Perm D)) := by
  rw [← card_pieces_eq, ← Diagram.numCycles_eq_numOrbits, ← Diagram.numCycles_eq_numOrbits,
    ← Diagram.numCycles_eq_numOrbits]
  rfl

variable {σ α}

/-- Planarity does not depend on the names of the darts. -/
theorem isPlanar_permCongr_iff {D' : Type*} [Fintype D'] [DecidableEq D'] (e : D ≃ D') :
    IsPlanar (e.permCongr σ) (e.permCongr α) ↔ IsPlanar σ α := by
  have h₁ : ∀ f : Perm D, ({e.permCongr f} : Set (Perm D')) = e.permCongr '' {f} := fun f =>
    (Set.image_singleton).symm
  have h₂ : ({e.permCongr σ, e.permCongr α} : Set (Perm D')) = e.permCongr '' {σ, α} :=
    (Set.image_pair _ _ _).symm
  have h₃ : e.permCongr σ * e.permCongr α = e.permCongr (σ * α) := by
    ext d
    simp
  rw [isPlanar_iff_euler, isPlanar_iff_euler, h₃, h₂, h₁, h₁, h₁, numOrbits_image_permCongr,
    numOrbits_image_permCongr, numOrbits_image_permCongr, numOrbits_image_permCongr]

end FurtherTheory.GraphPD
