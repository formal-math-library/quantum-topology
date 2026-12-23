/-
The blob complex as the chains of the largest region.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.RegionChains

/-!
# The chains of the largest region

The diagrams of the largest region are all diagrams, so its chains are the blob complex.

## Main definitions

* `FurtherProofs.BlobAction.regionTopIso U C`: the chains of the largest region are the blob
  complex.
-/

open CategoryTheory Opposite PLBlob PLBlob.LocalRelations

universe u v w

noncomputable section

namespace FurtherProofs.BlobAction

/-- Every chain is a combination of tuples. -/
theorem chainsIn_top {k : Type w} [CommRing k] {β : Type v} {V : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k}
    (m : ℕ) : chainsIn (V := V) (fun _ => ⊤) m = ⊤ := by
  have h : (chainsIn (V := V) (fun _ => ⊤) m).mkQ = 0 := SignedTuples.hom_ext fun B x =>
    (Submodule.Quotient.mk_eq_zero _).2 (gen_mem_chainsIn _ Submodule.mem_top)
  exact top_unique fun y _ => (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h y)

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) (C : Set (S.Field X.boundary))

/-- The chains of the largest region are the **blob complex**. -/
def regionTopIso : (regionChains U C).complex ⊤ ≅ U.blobComplex C :=
  HomologicalComplex.Hom.isoOfComponents
    (fun m => (LinearEquiv.ofTop _ (chainsIn_top m)).toModuleIso) fun i j h => by
      obtain rfl : j + 1 = i := h
      have h1 : (U.blobComplex C).d (j + 1) j = ModuleCat.ofHom
          (SignedTuples.boundary (U.labels C) j) := SignedTuples.complex_d (U.labels C) j
      have h2 : ((regionChains U C).complex ⊤).d (j + 1) j = ModuleCat.ofHom
          ((regionChains U C).d j ⊤) := complexMk_d j
      rw [h1, h2]
      rfl

theorem regionTopIso_hom_f (m : ℕ) (x : (regionChains U C).X m ⊤) :
    ((regionTopIso U C).hom.f m).hom x = x.1 := rfl

end FurtherProofs.BlobAction

end
