/-
Spanning sets of edges on a surface of flags.
-/
import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.Gluing
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Edges that join all faces and edges that close up

On a surface tiled by faces some edges suffice to join all faces. If the surface has at least as
many edges as vertices and faces, then among the edges that are left one has its two ends joined by
others, so a closed path runs along edges that are not needed to join the faces.

## Main results

* `FurtherTheorems.WalkerWang.exists_spanning_edges`: edges that suffice to join classes.
* `FurtherTheorems.WalkerWang.exists_closing_edge`: an edge whose ends are joined by other edges, while
  the faces are joined by the rest.
-/

open Function LatticeConjectures.SimplexGluing

namespace FurtherTheorems.WalkerWang

variable {Ψ : Type*}

/-- Let the map `q` of flags lead from the class of one end of an edge to that of the other end. Of
any edges fewer than there are classes suffice to join the classes that all of them join. -/
theorem exists_spanning_edges [Finite Ψ] [Nonempty Ψ] {W : Type*} {edge : Ψ → W}
    (hedge : Surjective edge) {p q : Ψ → Ψ} (hq : Involutive q) (hpq : ∀ f, p (q f) = q (p f))
    (hW : ∀ r : Ψ → Prop, (∀ f, r (p f) ↔ r f) → (∀ f, r (q f) ↔ r f) →
      ∀ f g, edge f = edge g → r f → r g)
    (s : Setoid Ψ) (hs : ∀ f, s f (p f)) (Z : Finset W) :
    ∃ T ⊆ Z, T.card < Nat.card (Quotient s) ∧ ∀ r : Setoid Ψ, s ≤ r →
      (∀ w ∈ T, ∃ f, edge f = w ∧ r f (q f)) → ∀ f, edge f ∈ Z → r f (q f) := by
  classical
  suffices ∃ T ⊆ Z, ∃ r : Setoid Ψ, s ≤ r ∧ (∀ f, edge f ∈ Z → r f (q f)) ∧
      (∀ r' : Setoid Ψ, s ≤ r' → (∀ w ∈ T, ∃ f, edge f = w ∧ r' f (q f)) → r ≤ r') ∧
      T.card + Nat.card (Quotient r) ≤ Nat.card (Quotient s) by
    obtain ⟨T, hT, r, -, hZ, hr, hc⟩ := this
    have : Nonempty (Quotient r) := ‹Nonempty Ψ›.map (Quotient.mk r)
    have : 0 < Nat.card (Quotient r) := Nat.card_pos
    exact ⟨T, hT, by omega, fun r' hs' hT' f hf => hr r' hs' hT' (hZ f hf)⟩
  have hinv : ∀ r : Setoid Ψ, s ≤ r → ∀ f g, edge f = edge g → r f (q f) → r g (q g) :=
    fun r hr => hW _ (fun f => by
      rw [← hpq]
      exact ⟨fun h => r.trans (hr (hs f)) (r.trans h (r.symm (hr (hs (q f))))),
        fun h => r.trans (r.symm (hr (hs f))) (r.trans h (hr (hs (q f))))⟩)
      fun f => by
        rw [hq f]
        exact ⟨r.symm, r.symm⟩
  induction Z using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, s, le_rfl, by simp, fun r' hr' _ => hr', by simp⟩
  | insert w Z hw ih =>
    obtain ⟨T, hT, r, hsr, hZ, hr, hc⟩ := ih
    obtain ⟨f₀, rfl⟩ := hedge w
    by_cases h₀ : r f₀ (q f₀)
    · refine ⟨T, hT.trans (Finset.subset_insert _ _), r, hsr, fun f hf => ?_, hr, hc⟩
      rcases Finset.mem_insert.1 hf with hf | hf
      · exact hinv r hsr f₀ f hf.symm h₀
      · exact hZ f hf
    · let r₁ := r ⊔ Relation.EqvGen.setoid fun a b => a = f₀ ∧ b = q f₀
      have hle : r ≤ r₁ := le_sup_left
      have h₁ : r₁ f₀ (q f₀) := (le_sup_right : _ ≤ r₁) (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
      refine ⟨insert (edge f₀) T, Finset.insert_subset_insert _ hT, r₁, hsr.trans hle,
        fun f hf => ?_, fun r' hs' hT' => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hf with hf | hf
        · exact hinv r₁ (hsr.trans hle) f₀ f hf.symm h₁
        · exact hle (hZ f hf)
      · refine sup_le (hr r' hs' fun f hf => hT' f (Finset.mem_insert_of_mem hf)) ?_
        refine Setoid.eqvGen_le ?_
        rintro _ _ ⟨rfl, rfl⟩
        obtain ⟨f, hf, hf'⟩ := hT' _ (Finset.mem_insert_self _ _)
        exact hinv r' hs' f _ hf hf'
      · have hlt : Nat.card (Quotient r₁) < Nat.card (Quotient r) := by
          refine lt_of_le_of_ne (Nat.card_le_card_of_surjective (Quotient.map id fun a b h => hle h)
            fun y => by
              obtain ⟨f, rfl⟩ := Quotient.exists_rep y
              exact ⟨Quotient.mk _ f, rfl⟩) fun he => h₀ ?_
          have hb := (Nat.bijective_iff_surjective_and_card
            (Quotient.map id fun a b h => hle h : Quotient r → Quotient r₁)).2 ⟨fun y => by
              obtain ⟨f, rfl⟩ := Quotient.exists_rep y
              exact ⟨Quotient.mk _ f, rfl⟩, he.symm⟩
          exact Quotient.exact (hb.1 (a₁ := Quotient.mk _ f₀) (a₂ := Quotient.mk _ (q f₀))
            (Quotient.sound h₁))
        rw [Finset.card_insert_of_notMem fun h => hw (hT h)]
        omega

/-- **An edge that closes up.** On a connected surface of flags with at least as many edges as
vertices and faces, the two ends of some edge `w` are joined by the edges in a set `Y`, while the
faces are joined across the other edges. -/
theorem exists_closing_edge [Finite Ψ] [Nonempty Ψ] {d : Fin 3 → Ψ → Ψ}
    (hinv : ∀ i, Involutive (d i)) (h02 : ∀ f, d 0 (d 2 f) = d 2 (d 0 f))
    (hconn : ∀ f g, changeSetoid d Set.univ f g)
    (hcard : Nat.card (Quotient (changeSetoid d {j | j ≠ 0})) +
        Nat.card (Quotient (changeSetoid d {j | j ≠ 2})) ≤
      Nat.card (Quotient (changeSetoid d {j | j ≠ 1}))) :
    ∃ (Y : Set (Quotient (changeSetoid d {j | j ≠ 1})))
      (w : Quotient (changeSetoid d {j | j ≠ 1})), w ∉ Y ∧
      (∀ r : Setoid Ψ, (∀ f, r f (d 0 f)) → (∀ f, r f (d 1 f)) →
        (∀ f, Quotient.mk _ f ≠ w → Quotient.mk _ f ∉ Y → r f (d 2 f)) → ∀ f g, r f g) ∧
      ∀ r : Setoid Ψ, (∀ f, r f (d 1 f)) → (∀ f, r f (d 2 f)) →
        (∀ y ∈ Y, ∃ f, Quotient.mk _ f = y ∧ r f (d 0 f)) →
          ∀ f, Quotient.mk _ f = w → r f (d 0 f) := by
  classical
  have := Fintype.ofFinite (Quotient (changeSetoid d {j | j ≠ 1}))
  have hW : ∀ r : Ψ → Prop, (∀ f, r (d 0 f) ↔ r f) → (∀ f, r (d 2 f) ↔ r f) → ∀ f g,
      Quotient.mk (changeSetoid d {j | j ≠ 1}) f = Quotient.mk _ g → r f → r g := by
    intro r h0 h2 f g h
    refine (changeSetoid_induction d r (fun i hi a => propext ?_) (Quotient.exact h)).mp
    fin_cases i
    · exact h0 a
    · exact absurd rfl hi
    · exact h2 a
  have hle : ∀ (i : Fin 3) (r : Setoid Ψ), (∀ j ≠ i, ∀ f, r f (d j f)) →
      changeSetoid d {j | j ≠ i} ≤ r := fun i r h => Setoid.eqvGen_le <| by
    rintro f _ ⟨j, hj, rfl⟩
    exact h j hj f
  obtain ⟨T, -, hT, hTr⟩ := exists_spanning_edges (Quotient.mk_surjective (s := changeSetoid d
    {j | j ≠ 1})) (hinv 2) h02 hW (changeSetoid d {j | j ≠ 2})
    (fun f => changeSetoid_change d (by decide) f) Finset.univ
  obtain ⟨Y, hY, hYc, hYr⟩ := exists_spanning_edges (Quotient.mk_surjective (s := changeSetoid d
    {j | j ≠ 1})) (hinv 0) (fun f => (h02 f).symm) (fun r h h' => hW r h' h)
    (changeSetoid d {j | j ≠ 0}) (fun f => changeSetoid_change d (by decide) f) Tᶜ
  obtain ⟨w, hw, hwY⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := Y) (t := Tᶜ) (by
    have := Finset.card_compl_add_card T
    rw [← Nat.card_eq_fintype_card] at this
    omega)
  refine ⟨Y, w, by simpa using hwY, fun r h0 h1 h2 f g => ?_, fun r h1 h2 h0 f hf => ?_⟩
  · have hr := hTr r (hle 2 r fun j hj => by fin_cases j; exacts [h0, h1, absurd rfl hj])
      fun y hy => by
        obtain ⟨f, rfl⟩ := Quotient.exists_rep y
        exact ⟨f, rfl, h2 f (fun e => Finset.mem_compl.1 hw (e ▸ hy))
          fun e => Finset.mem_compl.1 (hY (Finset.mem_coe.1 e)) hy⟩
    refine (Setoid.eqvGen_le ?_ : changeSetoid d Set.univ ≤ r) (hconn f g)
    rintro a _ ⟨j, -, rfl⟩
    fin_cases j
    exacts [h0 a, h1 a, hr a (Finset.mem_univ _)]
  · exact hYr r (hle 0 r fun j hj => by fin_cases j; exacts [absurd rfl hj, h1, h2])
      (fun y hy => h0 y (Finset.mem_coe.2 hy)) f (hf ▸ hw)

end FurtherTheorems.WalkerWang
