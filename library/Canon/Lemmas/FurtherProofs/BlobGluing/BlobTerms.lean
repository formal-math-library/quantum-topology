/-
The terms of the chains of the blob complex over a field.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Chains

/-!
# The terms of a chain of the blob complex

Over a field a chain of the blob complex is a combination of pairs of a configuration of blobs and a
field.

## Main definitions

* `FurtherProofs.BlobGluing.terms`: the combination of a chain.

## Main results

* `FurtherProofs.BlobGluing.terms_injective`
* `FurtherProofs.BlobGluing.mem_range_terms`
-/

open PLBlob SystemOfFields CategoryTheory Opposite SignedTuples

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [Field K]

/-- The blobs of `X`, in a linear order. -/
def OrderedBlob (X : Manifold (n + 1)) : Type := Blob X

open scoped Classical in
instance : LinearOrder (OrderedBlob X) := IsWellOrder.linearOrder WellOrderingRel

variable (X) in
/-- The ordered blobs as names of the blobs. -/
def orderedBlob : OrderedBlob X ≃ Blob X := Equiv.refl _

variable (U : LocalRelations S K) (C : Set (S.Field X.boundary))

variable (S X K) in
/-- Chains on finite sets of blobs as combinations of pairs. -/
def setsToPairs : (Finset (OrderedBlob X) →₀ S.Field X →₀ K) ≃ₗ[K]
    (Finset (Blob X) × S.Field X →₀ K) :=
  (Finsupp.domLCongr (orderedBlob X).finsetCongr).trans (Finsupp.curryLinearEquiv K).symm

theorem setsToPairs_apply (z : Finset (OrderedBlob X) →₀ S.Field X →₀ K)
    (d : Finset (Blob X) × S.Field X) :
    setsToPairs S X K z d = z (d.1.map (orderedBlob X).symm.toEmbedding) d.2 := rfl

/-- The **terms** of a chain of the blob complex: pairs of a configuration and a field. -/
def terms (q : ℕ) : (U.blobComplex C).X q →ₗ[K] (Finset (Blob X) × S.Field X →₀ K) :=
  (setsToPairs S X K).toLinearMap ∘ₗ chainsToSets U C (orderedBlob X) q

theorem terms_injective (q : ℕ) : Function.Injective (terms U C q) :=
  (setsToPairs S X K).injective.comp (chainsToSets_injective U C (orderedBlob X) q)

open scoped Classical in
theorem mem_range_terms {q : ℕ} {u : Finset (Blob X) × S.Field X →₀ K} :
    u ∈ LinearMap.range (terms U C q) ↔ ∀ B, u.curry B ≠ 0 →
      B.card = q ∧ u.curry B ∈ (ownCuts U X).labels {x | S.bd x ∈ C} B := by
  obtain ⟨z, rfl⟩ := (setsToPairs S X K).surjective u
  have h : setsToPairs S X K z ∈ LinearMap.range (terms U C q) ↔
      z ∈ LinearMap.range (chainsToSets U C (orderedBlob X) q) := by
    rw [terms, LinearMap.range_comp]
    exact (setsToPairs S X K).injective.mem_set_image
  have hB : ∀ B : Finset (OrderedBlob X),
      (setsToPairs S X K z).curry (B.map (orderedBlob X).toEmbedding) = z B := fun B =>
    Finsupp.ext fun f => by
      rw [Finsupp.curry_apply, setsToPairs_apply, Finset.map_map]
      congr 2
      exact Finset.map_refl
  rw [h, range_chainsToSets, mem_chainsOn,
    ((orderedBlob X).finsetCongr.surjective.forall (p := fun B =>
      (setsToPairs S X K z).curry B ≠ 0 → B.card = q ∧
        (setsToPairs S X K z).curry B ∈ (ownCuts U X).labels {x | S.bd x ∈ C} B))]
  refine forall_congr' fun B => ?_
  rw [Equiv.finsetCongr_apply, hB, Finset.card_map, labels_map_names]
  exact Iff.rfl

end FurtherProofs.BlobGluing

end
