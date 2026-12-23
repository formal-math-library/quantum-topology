/-
The hyperelliptic involution and the relators in the two versions of Wajnryb's presentation.
-/
import Canon.Lemmas.Links2.Proofs.Wajnryb.Relations
import Canon.Surface.Wajnryb.Proofs.Presentation

/-!
# The hyperelliptic involution and the relators

On elements with the relations of Wajnryb's presentation the two words for the hyperelliptic
involution agree. Modulo the braid relators the three further relators of the proof and those of the
official version generate the same normal subgroup of the free group: a homomorphism whose values
satisfy the braid relations kills the former exactly when it kills the latter.

## Main results

* `Published2.Links.Wajnryb.hyperWord_eq`
* `Published2.Links.Wajnryb.extraRelators_subset_ker_iff`
-/

open Surface.Wajnryb Published2.Wajnryb
open scoped commutatorElement

namespace Published2.Links.Wajnryb

variable {G : Type*} [Group G] {x : ℕ → G} {g : ℕ}

/-- **The two words for the hyperelliptic involution agree** on elements with the relations of genus
three or more. -/
theorem hyperWord_eq (R : Surface.Wajnryb.Relations g x) :
    hyperWord g x = hyperellipticWord x g := by
  have hx : HasPattern (pattern (2 * g)) x :=
    hasPattern_iff_chain.2 ⟨R.braid, R.comm, fun _ => R.braid_zero, R.comm_zero⟩
  rw [hyperWord, hyperellipticWord, closingTwist_eq R.three_le hx R.lantern, ← downWord_mul_upWord,
    mul_assoc (holesWord x g)]

/-- **The relators of the two versions that are not braid relators are killed together** by a
homomorphism whose values on the generators satisfy the braid relations. -/
theorem extraRelators_subset_ker_iff (hg : 3 ≤ g) (f : FreeGroup (Fin (2 * g + 1)) →* G)
    (hf : HasPattern (pattern (2 * g)) (f ∘ generator g)) :
    (Surface.Wajnryb.extraRelators g : Set _) ⊆ f.ker ↔
      (Published2.Wajnryb.extraRelators (generator g) g : Set _) ⊆ f.ker := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hasPattern_iff_chain.1 hf
  have e₁ : (Surface.Wajnryb.extraRelators g : Set _) ⊆ f.ker ↔
      Surface.Wajnryb.Relations g (f ∘ generator g) := by
    simp only [Surface.Wajnryb.extraRelators, Set.insert_subset_iff, Set.singleton_subset_iff,
      SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_otherWord, map_lanternWord,
      map_commutatorElement, map_hyperWord, map_holesWord, mul_inv_eq_one,
      commutatorElement_eq_one_iff_commute]
    exact ⟨fun ⟨a, b, c⟩ => ⟨hg, h₁, h₂, h₃ (by omega), h₄, a, b, c⟩,
      fun R => ⟨R.chain, R.lantern, R.hyper⟩⟩
  have e₂ : (Published2.Wajnryb.extraRelators (generator g) g : Set _) ⊆ f.ker ↔
      Published2.Wajnryb.Relations (f ∘ generator g) g := by
    have hr (r : FreeGroup (Fin (2 * g + 1))) :
        r ∈ Published2.Wajnryb.extraRelators (generator g) g ↔
        r = (generator g 1 * generator g 2 * generator g 3) ^ 4 *
          (boundaryTwist (generator g) 1 * generator g 0)⁻¹ ∨
        r = generator g 1 * generator g 3 * generator g 5 * lanternTwist (generator g) 2 *
          (lanternTwist (generator g) 1 * lanternTwist (generator g) 0 * generator g 0)⁻¹ ∨
        r = ⁅closingTwist (generator g) g, palindrome (generator g) (2 * g)⁆ := by
      simp [Published2.Wajnryb.extraRelators, show g ≠ 2 by omega]
    simp only [relations_iff_official (show 2 ≤ g by omega), Set.subset_def, hr, forall_eq_or_imp,
      forall_eq, SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_boundaryTwist,
      map_lanternTwist, map_commutatorElement, map_closingTwist, map_palindrome, mul_inv_eq_one,
      commutatorElement_eq_one_iff_commute]
    exact ⟨fun ⟨a, b, c⟩ => ⟨hf, a, fun _ => b, c⟩, fun ⟨_, a, b, c⟩ => ⟨a, b (by omega), c⟩⟩
  rw [e₁, e₂, relations_iff hg]

end Published2.Links.Wajnryb
