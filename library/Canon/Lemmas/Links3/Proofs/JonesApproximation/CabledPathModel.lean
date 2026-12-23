import Canon.Lemmas.Braid.BandEmbedding
import Canon.Lemmas.FoamCategories.KRSS.CableBraid
import Canon.Lemmas.JonesRep.Cable.Basic
import Canon.Published3.JonesApproximation.CabledPathModel

/-!
# Crossings of cables in the path model

The proofs about cables in the path model count `m * n` strands and give one matrix for the crossing
of each pair of neighbouring cables of `m` strands. It is the matrix of the cabling `(m, …, m)` of
an Artin generator, which has `m + ⋯ + m` strands.

## Main results

* `walkEquiv`: walks with equal numbers of steps.
* `cableUnitary_eq`: the two matrices agree.
-/

open Braid Braid.BraidGroup ArtinFamily JonesRep
open Published.JonesRep (sector)

namespace Published3.Links.CabledPathModel

variable {r m n ℓ : ℕ}

/-- The walks of `N` steps are the walks of `N'` steps if `N = N'`. -/
def walkEquiv {N N' : ℕ} (h : N = N') : Path r N ℓ ≃ Path r N' ℓ :=
  Equiv.cast (congrArg (Path r · ℓ) h)

/-- The walks that correspond to each other have the same vertices. -/
theorem vertex_walkEquiv {N N' : ℕ} (h : N = N') (P : Path r N ℓ) (j : ℕ) :
    (walkEquiv h P).vertex j = P.vertex j := by
  subst h
  rfl

/-- The cabling `(m, …, m)` of an Artin generator is its cable of width `m`. -/
theorem cableUnitary_generator (k : Fin (n - 1)) :
    PathModel.cableUnitary r ℓ (fun _ : Fin n => m) [(k, true)] =
      sector r _ ℓ (BraidGroup.mk _ (FreeGroup.mk
        ((KnotsQuivers.cableWord m [(k, true)]).map fun x => (Fin.cast (by simp) x.1, x.2)))) := by
  have h : Function.Injective fun x : Fin ((∑ _k : Fin n, m) - 1) × Bool => (x.1.val, x.2) :=
    Fin.val_injective.prodMap Function.injective_id
  refine congrArg (fun u => sector r _ ℓ (BraidGroup.mk _ (FreeGroup.mk u)))
    (h.list_map ?_)
  simp [KnotsQuivers.labelledCableWord, KnotsQuivers.labelledLetter, KnotsQuivers.cableWord,
    KnotsQuivers.cableLetter, List.map_flatMap, Function.comp_def]

/-- The matrix of the **crossing of two neighbouring cables** is the matrix of the cabling
`(m, …, m)` of the Artin generator. -/
theorem cableUnitary_eq (k : Fin (n - 1)) (P P' : Path r (m * n) ℓ) :
    (Cable.cableUnitary r m n ℓ k).1 P P' =
      (PathModel.cableUnitary r ℓ (fun _ : Fin n => m) [(k, true)]).1
        (walkEquiv (by simp [mul_comm]) P) (walkEquiv (by simp [mul_comm]) P') := by
  have h1 : ∀ {N : ℕ} (h : n * m = N), sector r N ℓ (BraidGroup.mk _ (FreeGroup.mk
      ((KnotsQuivers.cableWord m [(k, true)]).map fun x =>
        (Fin.cast (congrArg (· - 1) h) x.1, x.2)))) = cableGen (Cable.fineGen r N ℓ) m k := by
    rintro _ rfl
    rw [show (fun x : Fin (n * m - 1) × Bool => (Fin.cast rfl x.1, x.2)) = id from rfl,
      List.map_id, KnotsQuivers.cableWord, List.flatMap_singleton, if_pos rfl,
      FoamCat.mk_cableLetter, cableGen, cableGen, blockProd, blockProd, map_list_prod, List.map_map]
    simp only [Function.comp_def, map_descProd]
    rfl
  have h2 : ∀ {N N' : ℕ} (h : N = N') (Q Q' : Path r N ℓ),
      (cableGen (Cable.fineGen r N ℓ) m k).1 Q Q' =
        (cableGen (Cable.fineGen r N' ℓ) m k).1 (walkEquiv h Q) (walkEquiv h Q') := by
    rintro N _ rfl Q Q'
    rfl
  rw [cableUnitary_generator, h1 (by simp)]
  exact h2 _ P P'

end Published3.Links.CabledPathModel
