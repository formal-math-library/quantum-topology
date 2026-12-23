/-
Wajnryb's relations in the proof of his presentation and in its official version.
-/
import Canon.Lemmas.Links2.Proofs.Wajnryb.Closing
import Canon.Surface.Wajnryb.Proofs.Push.Complete

/-!
# Wajnryb's relations

The proof of Wajnryb's presentation of the mapping class group uses other words for some of the
twists than the official version. The elements `x 0, …, x (2 g)` of a group satisfy the relations of
the one exactly when they satisfy those of the other.

## Main result

* `Published2.Links.Wajnryb.relations_iff`: this equivalence in genus three and more. Genus two is
  in `GenusTwo.lean`.
-/

open FreeGroup (of lift)
open Surface.Wajnryb Published2.Wajnryb

namespace Published2.Links.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G} {g : ℕ}

/-- The braid relations of the official version. -/
theorem hasPattern_iff_official (hg : 2 ≤ g) : HasPattern (pattern (2 * g)) x ↔
    (∀ i ∈ Surface.humphriesIndices g, ∀ j ∈ Surface.humphriesIndices g,
      Surface.humphriesMeets i j → x i * x j * x i = x j * x i * x j) ∧
        ∀ i ∈ Surface.humphriesIndices g, ∀ j ∈ Surface.humphriesIndices g,
          ¬ Surface.humphriesMeets i j → Commute (x i) (x j) := by
  simp only [hasPattern_iff, Surface.humphriesIndices, if_pos hg, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => ⟨fun i hi j hj => (h i hi j hj).1, fun i hi j hj => (h i hi j hj).2⟩,
    fun h i hi j hj => ⟨h.1 i hi j hj, h.2 i hi j hj⟩⟩

/-- The official relations, one by one. -/
theorem relations_iff_official (hg : 2 ≤ g) : Published2.Wajnryb.Relations x g ↔
    HasPattern (pattern (2 * g)) x ∧ (x 1 * x 2 * x 3) ^ 4 = boundaryTwist x 1 * x 0 ∧
      (g ≠ 2 → x 1 * x 3 * x 5 * lanternTwist x 2 = lanternTwist x 1 * lanternTwist x 0 * x 0) ∧
        Commute (closingTwist x g) (palindrome x (2 * g)) := by
  rw [hasPattern_iff_official hg]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨h₁, h₂⟩, mul_inv_eq_one.1 (h₃ _ (.inl rfl)),
      fun h => mul_inv_eq_one.1 (h₃ _ (.inr (.inl ⟨h, rfl⟩))),
      commutatorElement_eq_one_iff_commute.1 (h₃ _ (.inr (.inr rfl)))⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩
    refine ⟨h₁, h₂, ?_⟩
    rintro r (rfl | ⟨h, rfl⟩ | rfl)
    exacts [mul_inv_eq_one.2 h₃, mul_inv_eq_one.2 (h₄ h), commutatorElement_eq_one_iff_commute.2 h₅]

/-- The product down the chain and up again. -/
theorem downWord_mul_upWord (g : ℕ) (x : ℕ → G) :
    downWord g x * upWord g x = palindrome x (2 * g) := by
  rw [downWord, upWord]
  induction 2 * g with
  | zero => simp [palindrome]
  | succ n ih => simp [List.range'_concat, palindrome, ← ih, mul_assoc, add_comm]

/-- The twist about the curve `0` commutes with the full twist of the first three curves, so the
relation of the two-holed torus can be written with its two factors in either order. -/
private theorem chain_iff (hx : HasPattern (pattern 4) x) :
    (x 1 * x 2 * x 3) ^ 4 = x 0 * otherWord x ↔
      (x 1 * x 2 * x 3) ^ 4 = boundaryTwist x 1 * x 0 := by
  obtain ⟨-, -, -, h⟩ := hasPattern_iff_chain.1 hx
  have hc : Commute (x 0) ((x 1 * x 2 * x 3) ^ 4) :=
    (((h 1 (by omega) (by omega) (by omega)).mul_right
      (h 2 (by omega) (by omega) (by omega))).mul_right
        (h 3 (by omega) (by omega) (by omega))).pow_right 4
  rw [← otherWord_eq, ← inv_mul_eq_iff_eq_mul, ← mul_inv_eq_iff_eq_mul, hc.inv_left.eq]

/-- **In genus three and more the relations of the two versions are equivalent.** -/
theorem relations_iff (hg : 3 ≤ g) :
    Surface.Wajnryb.Relations g x ↔ Published2.Wajnryb.Relations x g := by
  rw [relations_iff_official (by omega)]
  have hh : Commute (hyperWord g x) (holesWord x g) ↔
      Commute (holesWord x g) (palindrome x (2 * g)) := by
    simp only [← downWord_mul_upWord, hyperWord, Commute, SemiconjBy, mul_assoc, mul_right_inj]
    simp only [← mul_assoc, mul_left_inj]
    exact eq_comm
  constructor
  · intro R
    have hx : HasPattern (pattern (2 * g)) x :=
      hasPattern_iff_chain.2 ⟨R.braid, R.comm, fun _ => R.braid_zero, R.comm_zero⟩
    refine ⟨hx, (chain_iff (hx.mono (by omega))).1 R.chain, fun _ =>
      (lantern_iff (hx.mono (by omega)) R.chain).2 R.lantern, ?_⟩
    rw [closingTwist_eq hg hx R.lantern]
    exact hh.1 R.hyper
  · rintro ⟨hx, hc, hl, hk⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hasPattern_iff_chain.1 hx
    have hc' := (chain_iff (hx.mono (by omega))).2 hc
    have hl' := (lantern_iff (hx.mono (by omega)) hc').1 (hl (by omega))
    rw [closingTwist_eq hg hx hl'] at hk
    exact ⟨hg, h₁, h₂, h₃ (by omega), h₄, hc', hl', hh.2 hk⟩

end Published2.Links.Wajnryb
