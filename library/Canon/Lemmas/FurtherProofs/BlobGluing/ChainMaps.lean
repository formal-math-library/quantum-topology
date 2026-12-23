/-
Maps of blob complexes from maps of chains on sets of blobs.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.Chains

/-!
# Maps of blob complexes from maps of chains on sets of blobs

A linear map of the chains on finite sets of blobs that commutes with the differentials and respects
labels gives a map of blob complexes.

## Main definitions

* `FurtherProofs.BlobGluing.blobHom`: the map of blob complexes.

## Main results

* `FurtherProofs.BlobGluing.hom_ext`: maps to a blob complex agree if they agree as chains on
  finite sets of blobs.
-/

open PLBlob CategoryTheory

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X X' : Manifold (n + 1)} {K : Type w} [Field K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)} {C' : Set (S.Field X'.boundary)}
  {γ γ' : Type*} [LinearOrder γ] [LinearOrder γ'] (ν : γ ≃ Blob X) (ν' : γ' ≃ Blob X')

/-- Maps to a blob complex agree if they agree as chains on finite sets of blobs. -/
theorem hom_ext {A : ChainComplex (ModuleCat.{w} K) ℕ} {f g : A ⟶ U.blobComplex C}
    (h : ∀ q z, chainsToSets U C ν q (f.f q z) = chainsToSets U C ν q (g.f q z)) : f = g :=
  HomologicalComplex.hom_ext _ _ fun q => ModuleCat.hom_ext <| LinearMap.ext fun z =>
    chainsToSets_injective U C ν q (h q z)

variable {T : (Finset γ →₀ (S.Field X →₀ K)) →ₗ[K] (Finset γ' →₀ (S.Field X' →₀ K))}
  (hT : ∀ z, setDiff K _ (T z) = T (setDiff K _ z))
  (hC : ∀ q, ∀ z ∈ chainsOn {B | B.card = q} ((blobCuts U ν).labels {x | S.bd x ∈ C}),
    T z ∈ chainsOn {B | B.card = q} ((blobCuts U ν').labels {x | S.bd x ∈ C'}))

/-- The component of degree `q` of `blobHom`. -/
def blobHomComponent (q : ℕ) : (U.blobComplex C).X q →ₗ[K] (U.blobComplex C').X q :=
  (LinearEquiv.ofInjective _ (chainsToSets_injective U C' ν' q)).symm.toLinearMap ∘ₗ
    (T ∘ₗ chainsToSets U C ν q).codRestrict _ fun z => by
      rw [range_chainsToSets]
      exact hC q _ (by
        rw [← range_chainsToSets]
        exact LinearMap.mem_range_self _ z)

theorem chainsToSets_blobHomComponent (q : ℕ) (z : (U.blobComplex C).X q) :
    chainsToSets U C' ν' q (blobHomComponent ν ν' hC q z) = T (chainsToSets U C ν q z) :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective _ (chainsToSets_injective U C' ν' q)).apply_symm_apply _)

/-- A linear map `T` of the chains on finite sets of blobs that commutes with the differentials and
respects labels gives a **map of blob complexes**. -/
def blobHom : U.blobComplex C ⟶ U.blobComplex C' where
  f q := ModuleCat.ofHom (blobHomComponent ν ν' hC q)
  comm' := by
    rintro _ q rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun z => chainsToSets_injective U C' ν' q ?_)
    change chainsToSets U C' ν' q ((U.blobComplex C').d (q + 1) q (blobHomComponent ν ν' hC _ z)) =
      chainsToSets U C' ν' q (blobHomComponent ν ν' hC _ ((U.blobComplex C).d (q + 1) q z))
    rw [← setDiff_chainsToSets, chainsToSets_blobHomComponent, chainsToSets_blobHomComponent, hT,
      setDiff_chainsToSets]

theorem chainsToSets_blobHom (q : ℕ) (z : (U.blobComplex C).X q) :
    chainsToSets U C' ν' q ((blobHom ν ν' hT hC).f q z) = T (chainsToSets U C ν q z) :=
  chainsToSets_blobHomComponent ν ν' hC q z

end FurtherProofs.BlobGluing

end
