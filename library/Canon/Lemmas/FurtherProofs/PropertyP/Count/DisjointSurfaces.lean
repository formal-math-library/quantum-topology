/-
Disjoint surfaces for insertions are moved off small compact sets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.MoveOff

/-!
# Disjoint surfaces and small sets

A small compact set meets at most one of finitely many disjoint surfaces.  This surface can be moved
off the set without meeting the other ones.

## Main results

* `FurtherProofs.PropertyP.exists_isMove_of_isSeparated`
-/

open scoped Manifold Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}

/-- **Disjoint surfaces are moved off every small compact set.** -/
theorem exists_isMove_of_isSeparated [Finite G] {l : List (Place X)} (hl : IsSeparated l) :
    ∃ U : X → Set X, (∀ x, U x ∈ 𝓝 x) ∧
      ∀ (x : X) (L : Set X), IsCompact L → (∀ (g : G), ∀ y ∈ L, g • y ∈ L) →
        (∀ y ∈ L, ∃ g : G, g • y ∈ U x) → (∀ p ∈ l, Disjoint p.zeros L) ∨
          ∃ (p p' : Place X) (m : List (Place X)), l.Perm (p :: m) ∧ p.IsMove p' ∧
            IsSeparated (p' :: m) ∧ ∀ r ∈ p' :: m, Disjoint r.zeros L := by
  suffices h : ∀ x, ∃ U ∈ 𝓝 x, ∀ L : Set X, IsCompact L → (∀ (g : G), ∀ y ∈ L, g • y ∈ L) →
      (∀ y ∈ L, ∃ g : G, g • y ∈ U) → (∀ p ∈ l, Disjoint p.zeros L) ∨
        ∃ (p p' : Place X) (m : List (Place X)), l.Perm (p :: m) ∧ p.IsMove p' ∧
          IsSeparated (p' :: m) ∧ ∀ r ∈ p' :: m, Disjoint r.zeros L by
    choose U hU h using h
    exact ⟨U, hU, h⟩
  intro x
  have hV : ∀ m : List (Place X), IsOpen {y | ∀ r ∈ m, y ∉ r.zeros} := fun m => by
    simp only [ofPred_forall]
    exact m.finite_toSet.isOpen_biInter fun r _ => r.isCompact.isClosed.isOpen_compl
  by_cases hx : ∃ p ∈ l, x ∈ p.zeros
  · obtain ⟨p, hp, hx⟩ := hx
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
    have h1 : IsSeparated (p :: (s ++ t)) := (List.perm_middle.pairwise_iff fun h => h.symm).1 hl
    obtain ⟨h2, h3⟩ := List.pairwise_cons.1 h1
    refine ⟨p.region ∩ {y | ∀ r ∈ s ++ t, y ∉ r.zeros}, inter_mem (p.isOpen_region.mem_nhds hx.1)
      ((hV _).mem_nhds fun r hr => disjoint_left.1 (h2 r hr) hx), fun L hL hLg hLU => .inr ?_⟩
    have h4 : ∀ y ∈ L, ∀ r ∈ s ++ t, y ∉ r.zeros := fun y hy r hr h => by
      obtain ⟨g, hg⟩ := hLU y hy
      exact hg.2 r hr ⟨r.smul_mem g h.1, (r.apply_smul g h.1).trans h.2⟩
    obtain ⟨p', h5, h6, h7⟩ := p.exists_isMove hL hLg (fun y hy => by
      obtain ⟨g, hg⟩ := hLU y hy
      simpa using p.smul_mem g⁻¹ hg.1) (hV (s ++ t)) h4
    refine ⟨p, p', s ++ t, List.perm_middle, h5, List.pairwise_cons.2 ⟨fun r hr =>
      disjoint_left.2 fun y hy hy' => ?_, h3⟩, List.forall_mem_cons.2 ⟨h6, fun r hr =>
        disjoint_right.2 fun y hy => h4 y hy r hr⟩⟩
    exact (h7 hy).elim (fun h => disjoint_left.1 (h2 r hr) h hy') fun h => h r hr hy'
  · push Not at hx
    refine ⟨_, (hV l).mem_nhds hx, fun L hL hLg hLU => .inl fun p hp => disjoint_left.2
      fun y hy hy' => ?_⟩
    obtain ⟨g, hg⟩ := hLU y hy'
    exact hg p hp ⟨p.smul_mem g hy.1, (p.apply_smul g hy.1).trans hy.2⟩

end FurtherProofs.PropertyP
