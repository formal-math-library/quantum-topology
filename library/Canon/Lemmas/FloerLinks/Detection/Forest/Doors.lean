/-
Lemmas only: the places of the doors on refined edges.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.Pairing

/-!
# The places of doors

Of the squares that share a door the first gets the place near the beginning of the door, read
the way the squares run along it, and the other the place near the end
(`FloerLinks.Detection.VertexPairing.doorOffset`).  So no two squares get one place
(`FloerLinks.Detection.VertexPairing.eq_of_doorOffset_eq`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {S : Finset Vertex}
  {next : Equiv.Perm Vertex} {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ}

namespace VertexPairing

variable (M : VertexPairing S sq τ) (P : TonguePlan S next sq τ) {k : ℕ} {t t' : ι}

open Classical in
/-- The first of the places for doors on the edge of the door of a square. -/
noncomputable def doorBase (t : ι) : ℕ :=
  if M.IsMated (P.doorStart t) (P.doorStop t) then 4 else 5

open Classical in
/-- The place of the door of a square, counted along the square's direction on its door. -/
noncomputable def doorOffset (k : ℕ) (t : ι) : ℕ :=
  if ∃ t', (P.doorStart t' = P.doorStart t ∧ P.doorStop t' = P.doorStop t) ∧
      Fintype.equivFin ι t' < Fintype.equivFin ι t then
    k - 1 - M.doorBase P t
  else M.doorBase P t

/-- The place of a door is kept for doors. -/
theorem isDoorPlace_doorOffset (hk : 13 ≤ k) (t : ι) :
    M.IsDoorPlace k (P.doorStart t) (P.doorStop t) (M.doorOffset P k t) := by
  unfold doorOffset doorBase IsDoorPlace
  by_cases hm : M.IsMated (P.doorStart t) (P.doorStop t) <;>
    simp only [hm, true_and, false_and, not_true_eq_false, not_false_eq_true, or_false,
      false_or, if_true, if_false] <;>
    split_ifs <;> omega

/-- The place of a door leaves room for the ring pattern. -/
theorem doorOffset_bounds (hk : 13 ≤ k) (t : ι) :
    4 ≤ M.doorOffset P k t ∧ M.doorOffset P k t + 5 ≤ k := by
  unfold doorOffset doorBase
  split_ifs <;> omega

/-- **No two squares get one place on one door.** -/
theorem eq_of_doorOffset_eq (hk : 13 ≤ k) (h : IsSampledChain lo hi S next sq τ lev)
    (hstart : P.doorStart t = P.doorStart t') (hstop : P.doorStop t = P.doorStop t')
    (hoff : M.doorOffset P k t = M.doorOffset P k t') : t = t' := by
  classical
  by_contra hne
  have hbase : M.doorBase P t = M.doorBase P t' := by simp [doorBase, hstart, hstop]
  have hcard := P.card_sharesDoor_le h t
  have hmem : ∀ s, P.doorStart s = P.doorStart t ∧ P.doorStop s = P.doorStop t →
      s = t ∨ s = t' := fun s hs => by
    by_contra hn
    push Not at hn
    have hsub : ({s, t, t'} : Finset ι) ⊆ Finset.univ.filter fun x =>
        P.doorStart x = P.doorStart t ∧ P.doorStop x = P.doorStop t := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl
      exacts [hs, ⟨rfl, rfl⟩, ⟨hstart.symm, hstop.symm⟩]
    have := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨s, t, t', hn.1, hn.2, hne, rfl⟩] at this
    omega
  have hlt : Fintype.equivFin ι t < Fintype.equivFin ι t' ∨
      Fintype.equivFin ι t' < Fintype.equivFin ι t :=
    lt_or_gt_of_ne fun e => hne ((Fintype.equivFin ι).injective e)
  have hb : M.doorBase P t' ≤ 5 := by unfold doorBase; split_ifs <;> omega
  simp only [doorOffset] at hoff
  split_ifs at hoff with h₁ h₂ h₂
  · obtain ⟨x, hx, hxt⟩ := h₁
    obtain ⟨y, hy, hyt⟩ := h₂
    rcases hmem x hx with rfl | rfl
    · exact lt_irrefl _ hxt
    · rcases hmem y ⟨hy.1.trans hstart.symm, hy.2.trans hstop.symm⟩ with rfl | rfl
      · exact lt_asymm hxt hyt
      · exact lt_irrefl _ hyt
  · omega
  · omega
  · rcases hlt with e | e
    · exact h₂ ⟨t, ⟨hstart, hstop⟩, e⟩
    · exact h₁ ⟨t', ⟨hstart.symm, hstop.symm⟩, e⟩

end VertexPairing

end FloerLinks.Detection
