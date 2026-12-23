/-
Maps of signed tuples with labels.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.AddedEntries

/-!
# Maps of signed tuples

An embedding `φ : β ↪ β'` and maps `V S → V' (φ S)` of the labels give maps of the signed tuples.

## Main definitions

* `FurtherProofs.BlobAction.mapTuples`: this map in each degree.

## Main results

* `FurtherProofs.BlobAction.boundary_mapTuples`: it respects the boundary of a tuple if the maps
  of the labels respect forgetting its elements.
-/

open CategoryTheory Opposite PLBlob.SignedTuples

universe u u' v v' w

noncomputable section

namespace FurtherProofs.BlobAction

variable {k : Type w} [CommRing k] {β : Type v} {β' : Type v'} {V : (Finset β)ᵒᵖ ⥤ ModuleCat.{u} k}
  {V' : (Finset β')ᵒᵖ ⥤ ModuleCat.{u'} k} (φ : β ↪ β')

theorem entries_trans {m : ℕ} (B : Fin m ↪ β) : entries (B.trans φ) = (entries B).map φ :=
  (Finset.map_map ..).symm

theorem mapLabel_congr (s : ∀ S : Finset β, V.obj (op S) →ₗ[k] V'.obj (op (S.map φ)))
    {S T : Finset β} (e : T = S) (x : V.obj (op S)) :
    s T (res V e.le x) = res V' (Finset.map_subset_map.2 e.le) (s S x) := by
  subst e
  rw [res_refl, res_refl]

variable (s : ∀ S : Finset β, V.obj (op S) →ₗ[k] V'.obj (op (S.map φ)))

/-- The map of signed tuples given by an embedding and maps of the labels. -/
def mapTuples (m : ℕ) : Chains V m →ₗ[k] Chains V' m :=
  lift (fun B => gen V' (B.trans φ) (entries_trans φ B).le ∘ₗ s (entries B)) fun B σ x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mapLabel_congr φ s (entries_reorder B σ),
      gen_res]
    exact gen_reorder V' (B.trans φ) σ (entries_trans φ B).le _

variable {φ s}

theorem mapTuples_gen {m : ℕ} (B : Fin m ↪ β) {S : Finset β} (h : entries B ⊆ S)
    (x : V.obj (op S)) : mapTuples φ s m (gen V B h x) =
      gen V' (B.trans φ) (entries_trans φ B).le (s (entries B) (res V h x)) :=
  lift_gen _ _ B h x

theorem boundary_mapTuples {m : ℕ} (B : Fin (m + 1) ↪ β) (x : V.obj (op (entries B)))
    (h : ∀ i, s (entries (forget B i)) (res V (entries_subset _ B) x) =
      res V' (Finset.map_subset_map.2 (entries_subset _ B)) (s (entries B) x)) :
    boundary V' m (mapTuples φ s (m + 1) (gen V B le_rfl x)) =
      mapTuples φ s m (boundary V m (gen V B le_rfl x)) := by
  rw [mapTuples_gen, res_refl, boundary_gen, boundary_gen, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, mapTuples_gen, h, gen_res]
  rfl

end FurtherProofs.BlobAction
