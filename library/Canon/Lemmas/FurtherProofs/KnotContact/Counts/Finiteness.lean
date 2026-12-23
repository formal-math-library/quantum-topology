/-
Finiteness of rigid discs up to the symmetries.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds

/-!
# Finitely many rigid discs

When moved copies of the discs of each sequence of rigid discs with one chord at infinity have a
convergent subsequence, and the maps near its limit are moved copies of the limit, there are only
finitely many such discs up to the symmetries.

## Main results

* `KnotContact.DiscKind.exists_finset_of_seq`, `KnotContact.DiscKind.exists_finset_of_tendsto`
-/

open Filter Topology

noncomputable section

namespace KnotContact.DiscKind

variable {X Y : Type} (𝒟 : DiscKind X Y) {a : X}

/-- The rigid discs with the chord `a` at infinity are finitely many up to the symmetries when two
discs of every sequence of them are the same. -/
theorem exists_finset_of_seq
    (h : ∀ D : ℕ → 𝒟.Disc, (∀ n, 𝒟.IsRigid (D n) ∧ 𝒟.top (D n) = a) →
      ∃ m n, m < n ∧ 𝒟.IsSame (D m) (D n)) :
    ∃ s : Finset 𝒟.Disc, ∀ D, 𝒟.IsRigid D → 𝒟.top D = a → ∃ E ∈ s, 𝒟.IsSame E D := by
  by_contra! hs
  obtain ⟨D, hD, hne⟩ := exists_seq_of_forall_finset_exists
    (fun D => 𝒟.IsRigid D ∧ 𝒟.top D = a) (fun E D => ¬ 𝒟.IsSame E D) fun s _ => by
      obtain ⟨D, h1, h2, h3⟩ := hs s
      exact ⟨D, ⟨h1, h2⟩, h3⟩
  obtain ⟨m, n, hmn, hs⟩ := h D hD
  exact hne m n hmn hs

/-- The rigid discs with the chord `a` at infinity are finitely many up to the symmetries when moved
copies of a subsequence of each sequence of them converge to a map near which there are only moved
copies of it. -/
theorem exists_finset_of_tendsto
    (h : ∀ D : ℕ → 𝒟.Disc, (∀ n, 𝒟.IsRigid (D n) ∧ 𝒟.top (D n) = a) →
      ∃ (φ : ℕ → ℕ) (v : ℕ → HalfMap) (u : HalfMap) (B : Set HalfMap), StrictMono φ ∧
        (∀ n, HalfMap.IsMoved 𝒟.scalings (𝒟.map (D (φ n))) (v n) ∧ v n ∈ B) ∧
          Tendsto v atTop (𝓝 u) ∧ ∀ᶠ w in 𝓝[B] u, HalfMap.IsMoved 𝒟.scalings u w) :
    ∃ s : Finset 𝒟.Disc, ∀ D, 𝒟.IsRigid D → 𝒟.top D = a → ∃ E ∈ s, 𝒟.IsSame E D := by
  refine 𝒟.exists_finset_of_seq fun D hD => ?_
  obtain ⟨φ, v, u, B, hφ, hv, hlim, hu⟩ := h D hD
  have hs := HalfMap.isMoved_equivalence 𝒟.scalings
  have h1 : ∀ᶠ n in atTop, HalfMap.IsMoved 𝒟.scalings u (v n) :=
    (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n => (hv n).2⟩).eventually hu
  obtain ⟨n, hn⟩ := eventually_atTop.1 h1
  exact ⟨φ n, φ (n + 1), hφ n.lt_succ_self, hs.trans (hv n).1 (hs.trans (hs.symm (hn n le_rfl))
    (hs.trans (hn (n + 1) n.le_succ) (hs.symm (hv (n + 1)).1)))⟩

end KnotContact.DiscKind

end
