/-
The maps of the blob complexes of the largest regions.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.Augmentation
import Canon.Lemmas.FurtherProofs.BlobAction.PushedChains
import Canon.Lemmas.FurtherProofs.BlobAction.RegionTop

/-!
# Gluing the chains of the largest region

## Main results

* `FurtherProofs.BlobAction.complexMap_glueChains`: gluing the chains of the largest region is
  gluing blob diagrams.
-/

open CategoryTheory Opposite PLBlob PLBlob.SystemOfFields PLBlob.LocalRelations

universe w

noncomputable section

namespace FurtherProofs.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X W : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (h : GluingSequence X W) {C : Set (S.Field X.boundary)}
  {C' : Set (S.Field W.boundary)} (hC : ∀ x, S.bd x ∈ C → ∃ w, S.Splits h w x ∧ S.bd w ∈ C')

/-- Gluing the chains of the largest region is gluing blob diagrams. -/
theorem complexMap_glueChains : (glueChains U h hC).complexMap le_top ≫ (regionTopIso U C').hom =
    (regionTopIso U C).hom ≫ U.push h hC := by
  ext m x
  rfl

end FurtherProofs.BlobAction

end
