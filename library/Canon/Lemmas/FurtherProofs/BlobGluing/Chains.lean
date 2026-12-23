/-
The blob complex over a field as a complex of chains on finite sets of blobs.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.FieldChains

/-!
# The blob complex as chains on finite sets of blobs

Over a field the blob complex of a manifold embeds in the chains on finite sets of blobs with
coefficients in the combinations of fields.  The image consists of the chains whose coefficient of
a set of blobs splits along these blobs and is null at each of them.

## Main definitions

* `FurtherProofs.BlobGluing.chainsToSets`: the embedding.

## Main results

* `FurtherProofs.BlobGluing.chainsToSets_injective`
* `FurtherProofs.BlobGluing.range_chainsToSets`
* `FurtherProofs.BlobGluing.setDiff_chainsToSets`
-/

open PLBlob SystemOfFields CategoryTheory

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [Field K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)} {γ : Type*} [LinearOrder γ]
  (ν : γ ≃ Blob X)

variable (U) in
open scoped Classical in
/-- Blobs under other names. -/
theorem labels_map_names (Λ : Set (S.Field X)) (B : Finset γ) :
    (ownCuts U X).labels Λ (B.map ν.toEmbedding) = (blobCuts U ν).labels Λ B := by
  have hnull : ∀ T, (ownCuts U X).null (ν T) = (blobCuts U ν).null T := fun T =>
    SetLike.ext fun u => forall_congr' fun x => imp_congr (isCut_own.trans (by
      rw [← Equiv.coe_toEmbedding, ← Finset.map_singleton]
      exact Iff.rfl)) Iff.rfl
  ext u
  rw [Cuts.mem_labels, Cuts.mem_labels, Finset.forall_mem_map]
  exact and_congr (forall₂_congr fun x _ => and_congr_right fun _ => isCut_own)
    (forall₂_congr fun T _ => by rw [← hnull T]; rfl)

variable (U C)

/-- The chains of the blob complex as chains on finite sets of blobs. -/
def chainsToSets (q : ℕ) : (U.blobComplex C).X q →ₗ[K] (Finset γ →₀ (S.Field X →₀ K)) :=
  toSets ν.symm (V := U.labels C) (ι := toFields U C) toFields_res q

/-- The differentials agree. -/
theorem setDiff_chainsToSets (q : ℕ) (z : (U.blobComplex C).X (q + 1)) :
    setDiff K _ (chainsToSets U C ν (q + 1) z) =
      chainsToSets U C ν q ((U.blobComplex C).d (q + 1) q z) := by
  have h : (U.blobComplex C).d (q + 1) q = ModuleCat.ofHom (SignedTuples.boundary (U.labels C) q) :=
    SignedTuples.complex_d (U.labels C) q
  rw [h]
  exact setDiff_toSets ν.symm (V := U.labels C) toFields_res z

theorem chainsToSets_injective (q : ℕ) : Function.Injective (chainsToSets U C ν q) :=
  toSets_injective ν.symm (V := U.labels C) toFields_res toFields_injective q

theorem range_chainsToSets (q : ℕ) : LinearMap.range (chainsToSets U C ν q) =
    chainsOn {B | B.card = q} ((blobCuts U ν).labels {x | S.bd x ∈ C}) := by
  refine (range_toSets ν.symm (V := U.labels C) toFields_res q).trans
    (congrArg _ (funext fun B => ?_))
  exact (range_toFields _).trans (labels_map_names U ν _ B)

end FurtherProofs.BlobGluing

end
