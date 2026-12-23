/-
Lemmas only: the data with which a chain map cancels a matching, and its isomorphisms.
-/
import Canon.Lemmas.FloerTheory.Invariance.Dual.Transpose
import Canon.Lemmas.FloerTheory.Invariance.ModTwo.MatchingReduction

/-!
# Matchings with their data

A chain map between the counts of two sets of generators cancels a matching of the second when the
partners and the pairs count units in multiplicity zero and the other steps make no cycle: with
finite supports in every multiplicity, on levels bounded below in multiplicity zero.  These data
survive a change of coefficients and give isomorphisms of homology for the counts and for their
transposes (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 9).

## Main definitions

* `FloerTheory.IsMatching e c c' f F`: the data.

## Main results

* `FloerTheory.IsMatching.mapped`: other coefficients.
* `FloerTheory.IsMatching.nonempty_linearEquiv`, `FloerTheory.IsMatching.nonempty_linearEquiv_swap`:
  the isomorphisms.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open Function (swap)
open scoped Polynomial

noncomputable section

namespace FloerTheory

variable {R : Type*} [CommRing R] {G G' Q : Type*} {e : G ⊕ (Q ⊕ Q) ≃ G'} {c : G → G → ℤ → R}
  {c' : G' → G' → ℤ → R} {f : G → G' → ℤ → R} {F : Flavour}

/-- `f` is a chain map from `c` to `c'` that cancels the matching `e` in the flavour `F`. -/
structure IsMatching (e : G ⊕ (Q ⊕ Q) ≃ G') (c : G → G → ℤ → R) (c' : G' → G' → ℤ → R)
    (f : G → G' → ℤ → R) (F : Flavour) : Prop where
  /-- The first counts have no negative multiplicity. -/
  neg_source : ∀ x y n, n < 0 → c x y n = 0
  /-- The second counts have no negative multiplicity. -/
  neg_target : ∀ x y n, n < 0 → c' x y n = 0
  /-- The map has no negative multiplicity. -/
  neg : ∀ x y n, n < 0 → f x y n = 0
  /-- The second counts square to zero. -/
  square : convolve c' c' = 0
  /-- The map commutes with the counts. -/
  comm : convolve f c' = convolve c f
  /-- The partners are units. -/
  partner : ∀ x, IsUnit (f x (e (.inl x)) 0)
  /-- The pairs are units. -/
  pair : ∀ q, IsUnit (c' (e (.inr (.inl q))) (e (.inr (.inr q))) 0)
  /-- The other steps make no cycle, in every multiplicity or in multiplicity zero. -/
  steps : (HasFiniteSupport c ∧ HasFiniteSupport c' ∧ HasFiniteSupport f ∧
      ∀ a, ¬ Relation.TransGen (fun a b : G ⊕ Q => ∃ n, (b ≠ a ∨ n ≠ 0) ∧
        blockCoeff f c' ((matchingSplit G Q).trans e) a b n ≠ 0) a a) ∨
    (BddBelow F.levels ∧ ∀ a, ¬ Relation.TransGen (fun a b : G ⊕ Q => b ≠ a ∧
      blockCoeff f c' ((matchingSplit G Q).trans e) a b 0 ≠ 0) a a)

namespace IsMatching

variable [Finite G] [Finite Q]

/-- **A matching keeps its data in other coefficients.** -/
theorem mapped (h : IsMatching e c c' f F) {R' : Type*} [CommRing R'] (φ : R →+* R') :
    IsMatching e (ModTwo.mapped φ c) (ModTwo.mapped φ c') (ModTwo.mapped φ f) F := by
  have : Finite G' := Finite.of_equiv _ e
  refine ⟨ModTwo.mapped_neg φ h.neg_source, ModTwo.mapped_neg φ h.neg_target,
    ModTwo.mapped_neg φ h.neg, ModTwo.convolve_mapped_self φ h.square,
    ModTwo.convolve_mapped_comm φ h.comm, fun x => (h.partner x).map φ,
    fun q => (h.pair q).map φ, ?_⟩
  refine h.steps.imp (fun ⟨hc, hc', hf, hcyc⟩ => ⟨ModTwo.hasFiniteSupport_mapped φ hc,
    ModTwo.hasFiniteSupport_mapped φ hc', ModTwo.hasFiniteSupport_mapped φ hf, fun a ha =>
      hcyc a (Relation.TransGen.mono (fun a b ⟨n, hn, hne⟩ => ⟨n, hn, fun h0 => hne ?_⟩) _ _ ha)⟩)
    fun ⟨hb, hcyc⟩ => ⟨hb, fun a ha =>
      hcyc a (Relation.TransGen.mono (fun a b ⟨hn, hne⟩ => ⟨hn, fun h0 => hne ?_⟩) _ _ ha)⟩ <;>
  rw [ModTwo.blockCoeff_mapped, h0, map_zero]

/-- **A matching gives isomorphic homology.** -/
theorem nonempty_linearEquiv (h : IsMatching e c c' f F) :
    Nonempty (levelHomology c F.levels ≃ₗ[R[X]] levelHomology c' F.levels) :=
  h.steps.elim
    (fun ⟨hc, hc', hf, hcyc⟩ => nonempty_linearEquiv_of_matching e hc hc' hf h.square h.comm
      h.partner h.pair hcyc F)
    fun ⟨hb, hcyc⟩ => nonempty_linearEquiv_of_matching_zero e h.neg_source h.neg_target h.neg
      h.square h.comm h.partner h.pair hcyc hb

/-- **A matching gives isomorphic homology of the transposes.** -/
theorem nonempty_linearEquiv_swap (h : IsMatching e c c' f F) :
    Nonempty (levelHomology (swap c') F.levels ≃ₗ[R[X]] levelHomology (swap c) F.levels) :=
  h.steps.elim
    (fun ⟨hc, hc', hf, hcyc⟩ => nonempty_linearEquiv_of_matching_swap e hc hc' hf h.square h.comm
      h.partner h.pair hcyc F)
    fun ⟨hb, hcyc⟩ => nonempty_linearEquiv_of_matching_swap_zero e h.neg_source h.neg_target h.neg
      h.square h.comm h.partner h.pair hcyc hb

end IsMatching

end FloerTheory

end
