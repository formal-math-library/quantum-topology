import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.BraidGroup.BandGenerator
import Canon.Lemmas.Links3.Proofs.Braid.ArtinGroup
import Canon.Lemmas.Links3.Proofs.Braid.ClosedLink
import Canon.Other.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.ClosureUnique
import Canon.Published3.Braid.Stabilisation
import Canon.Published3.Braid.Word

/-!
# Words, added strands, stabilisation and closure of braids

Some proofs about braids use a presentation `Canon.BraidGroup n` of the braid group of their own,
with their own words, added strands, stabilisation, positive braids and closures.
`Bridge.Braid.groupEquiv` is the isomorphism from the official braid group that matches the
generators. This file shows that it matches these notions too.

## Main results

* `Published3.Links.BraidStrands.braidRels_eq`: the relators are the same.
* `Published3.Links.BraidStrands.word_eq`, `ofWord_eq`: the words are the same and spell the same
  braids.
* `Published3.Links.BraidStrands.inclusion_eq`, `shift_eq`: adding straight strands is the same.
* `Published3.Links.BraidStrands.stabilization_eq`: stabilisation is the same.
* `Published3.Links.BraidStrands.exists_positiveMonoid_equiv`: the positive braid monoids and their
  maps to the braid groups are the same.
* `Published3.Links.BraidStrands.isClosure_iff`: the closures of a braid are the same.
-/

open scoped Manifold

namespace Published3.Links.BraidStrands

open Bridge.Braid

variable {m n : ℕ}

/-- **Artin's relators.** The braid group of the proofs is presented by the official relators. -/
theorem braidRels_eq (n : ℕ) : Canon.braidRels n = Published3.Braid.artinRelators n :=
  rfl

/-- **Braid words.** The words of the proofs are the official ones. -/
theorem word_eq (n : ℕ) : Canon.BraidWord n = Published3.Braid.Word n :=
  rfl

/-- A word spells the same braid in both braid groups. -/
theorem ofWord_eq (w : Published3.Braid.Word n) :
    Canon.BraidGroup.ofWord (w : Canon.BraidWord n) =
      groupEquiv n (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  induction w with
  | nil => exact (map_one ((groupEquiv n).toMonoidHom.comp (Braid.BraidGroup.mk n))).symm
  | cons a w ih =>
    have h : (FreeGroup.mk (a :: w) : FreeGroup (Fin (n - 1))) =
        FreeGroup.mk [a] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [Canon.BraidGroup.ofWord_cons, ih, h, map_mul, map_mul]
    congr 1
    obtain ⟨i, b⟩ := a
    cases b
    · have hi : (FreeGroup.mk [(i, false)] : FreeGroup (Fin (n - 1))) = (FreeGroup.of i)⁻¹ := rfl
      rw [hi, map_inv, map_inv, Braid.BraidGroup.mk_of, groupEquiv_σ]
      rfl
    · exact (groupEquiv_σ i).symm

/-- **Straight strands on both sides.** Performing a braid on the strands `k + 1, …, k + m` of `n`
strands is the same in both braid groups. -/
theorem shift_eq (k : ℕ) (h : k + m ≤ n) (β : Braid.BraidGroup m) :
    Canon.BraidGroup.shift k h (groupEquiv m β) =
      groupEquiv n (Published3.Braid.shift k h β) := by
  have key : (Canon.BraidGroup.shift k h).comp (groupEquiv m).toMonoidHom =
      (groupEquiv n).toMonoidHom.comp (Published3.Braid.shift k h) :=
    Braid.BraidGroup.hom_ext fun i => by
      simp [Published3.Braid.shift]
  exact DFunLike.congr_fun key β

/-- **Straight strands on the right.** The standard inclusion of the braid group on `m` strands in
that on `n ≥ m` strands is the same in both. -/
theorem inclusion_eq (h : m ≤ n) (β : Braid.BraidGroup m) :
    Canon.BraidGroup.inclusion h (groupEquiv m β) =
      groupEquiv n (Published3.Braid.inclusion h β) := by
  have key : (Canon.BraidGroup.inclusion h).comp (groupEquiv m).toMonoidHom =
      (groupEquiv n).toMonoidHom.comp (Published3.Braid.inclusion h) :=
    Braid.BraidGroup.hom_ext fun i => by
      simp [Published3.Braid.inclusion, Published3.Braid.shift]
  exact DFunLike.congr_fun key β

/-- **Stabilisation.** The stabilisation of a braid with the sign `1` or `-1` is the same in both
braid groups. -/
theorem stabilization_eq (hn : 0 < n) (β : Braid.BraidGroup n) (positive : Bool) :
    Canon.BraidGroup.stabilization hn (groupEquiv n β) positive =
      groupEquiv (n + 1) (Published3.Braid.stabilisation hn (cond positive 1 (-1)) β) := by
  rw [Canon.BraidGroup.stabilization, Published3.Braid.stabilisation, map_mul, inclusion_eq]
  congr 1
  cases positive <;> simp

/-- **Positive braids.** The positive braid monoids are isomorphic by an isomorphism that matches
the generators, and it respects the maps to the two braid groups. -/
theorem exists_positiveMonoid_equiv (n : ℕ) :
    ∃ (e : BraidGroup.ArtinPositiveMonoid n ≃* Canon.PositiveBraidMonoid n)
      (f : BraidGroup n ≃* Canon.BraidGroup n),
      (∀ i, e (PresentedMonoid.of _ i) = Canon.PositiveBraidMonoid.σ i) ∧
      (∀ i, f (BraidGroup.sigma i) = Canon.BraidGroup.σ i) ∧
      ∀ x, Canon.PositiveBraidMonoid.toBraidGroup (e x) =
        f (BraidGroup.ArtinPositiveMonoid.toBraidGroup x) := by
  let e : BraidGroup.ArtinPositiveMonoid n ≃* Canon.PositiveBraidMonoid n :=
    Con.congr (MulEquiv.refl _) (congrArg conGen (positiveBraidRel_eq n).symm)
  let f := (BraidGroup.artinEquiv n).trans (groupEquiv n)
  have hf : ∀ i, f (BraidGroup.sigma i) = Canon.BraidGroup.σ i := fun i => by simp [f]
  have key : Canon.PositiveBraidMonoid.toBraidGroup.comp e.toMonoidHom =
      f.toMonoidHom.comp BraidGroup.ArtinPositiveMonoid.toBraidGroup :=
    PresentedMonoid.ext _ fun i => by
      exact (Canon.PositiveBraidMonoid.toBraidGroup_σ i).trans (hf i).symm
  exact ⟨e, f, fun _ => rfl, hf, DFunLike.congr_fun key⟩

/-- **Closures.** A link is a closure of a braid in the sense of the proofs, its components
being parametrised with period one, if and only if it is a closure of this braid officially. -/
theorem isClosure_iff (β : Braid.BraidGroup n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    Canon.BraidGroup.IsClosure (groupEquiv n β) L.toPeriodOne ↔ Braid.IsClosure β L := by
  obtain ⟨w, rfl⟩ := Braid.BraidGroup.mk_surjective n β
  obtain ⟨w, rfl⟩ := Quot.exists_rep w
  change Canon.BraidGroup.IsClosure (groupEquiv n (Braid.BraidGroup.mk n (FreeGroup.mk w)))
    L.toPeriodOne ↔ Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) L
  rw [isClosure_iff_isIsotopic_closedLink, ← ofWord_eq]
  exact ⟨fun h => h.isIsotopic_closedLink, fun h =>
    ⟨w, rfl, _, h, Canon.BraidWord.isProjectionOf_closedLink w⟩⟩

end Published3.Links.BraidStrands
