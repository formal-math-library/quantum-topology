/-
The quantum coordinate ring of SL(2) and the stated skein algebra of the bigon.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SignedEntry
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.InjectiveValues
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Iso.LeftEnds
import Canon.Published2.BigonSkein.CoordinateRing

/-!
# The entries of the quantum matrix as arcs in the bigon

The proofs send the entries of the quantum matrix to the four arcs with states in the stated skein
algebra of the bigon, by the homomorphism `Canon.Skein.BigonSkeinAlgebra.fromEntries`.  Officially
`Published2.BigonSkein.coordinateIso` sends the arcs to the entries.  There is exactly one
isomorphism of the two stated skein algebras of the bigon that sends each arc to the arc with the
same states, and along it the first homomorphism is the inverse of the second.

## Main definitions and results

* `Published2.Links.Skein.bigonEquiv`: the isomorphism of the stated skein algebras of the bigon.
* `Published2.Links.Skein.eq_bigonEquiv`: it is determined by its values at the arcs.
* `Published2.Links.Skein.bigonEquiv_fromEntries`: the homomorphism from the entries is the inverse
  of the official isomorphism.
-/

open Canon.Skein.BigonSkeinAlgebra (arc fromEntries standardEntry)
open Canon.Skein (BigonSkeinAlgebra)
open Skein (StatedSkein)
open Skein.Bigon (arcs orientation)
open Published2.BigonSkein (coordinateIso)

noncomputable section

namespace Published2.Links.Skein

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- The official isomorphism sends the arc with the states `ν`, `μ` to the entry of the quantum
matrix in the row `ν` and the column `μ`. -/
theorem coordinateIso_arcs (ν μ : ℤˣ) : coordinateIso R u (arcs R u ![ν] ![μ]) =
    CoordinateSL2.equivOqSL2 (u ^ 4) (standardEntry (u ^ 4) ν μ) := by
  obtain ⟨ha, hb, hc, hd⟩ := (BigonSkein.existsUnique_coordinateIso R u).choose_spec.1
  rcases Int.units_eq_one_or ν with rfl | rfl <;> rcases Int.units_eq_one_or μ with rfl | rfl
  · exact ha.trans (by simp [standardEntry])
  · exact hb.trans (by simp [standardEntry])
  · exact hc.trans (by simp [standardEntry])
  · exact hd.trans (by simp [standardEntry])

/-- The isomorphism of the stated skein algebra of the bigon of the proofs with the official one
that sends each arc to the arc with the same states. -/
def bigonEquiv : BigonSkeinAlgebra u ≃ₐ[R] StatedSkein orientation R u :=
  (AlgEquiv.ofBijective (fromEntries u)
    ⟨Canon.Skein.BigonSkeinAlgebra.injective_fromEntries u,
      Canon.Skein.BigonSkeinAlgebra.surjective_fromEntries⟩).symm.trans
    ((CoordinateSL2.equivOqSL2 (u ^ 4)).trans (coordinateIso R u).symm)

/-- **The homomorphism from the entries** of the quantum matrix to the arcs is the inverse of the
official isomorphism, when the two stated skein algebras of the bigon are identified. -/
theorem bigonEquiv_fromEntries (x : Canon.CoordinateSL2 (u ^ 4)) :
    bigonEquiv u (fromEntries u x) =
      (coordinateIso R u).symm (CoordinateSL2.equivOqSL2 (u ^ 4) x) := by
  refine congrArg (fun y => (coordinateIso R u).symm (CoordinateSL2.equivOqSL2 (u ^ 4) y)) ?_
  exact AlgEquiv.symm_apply_apply (AlgEquiv.ofBijective (fromEntries u) _) x

/-- An arc goes to the arc with the same states. -/
@[simp]
theorem bigonEquiv_arc (ν μ : ℤˣ) : bigonEquiv u (arc u ν μ) = arcs R u ![ν] ![μ] := by
  rw [← Canon.Skein.BigonSkeinAlgebra.fromEntries_standardEntry, bigonEquiv_fromEntries,
    ← coordinateIso_arcs, AlgEquiv.symm_apply_apply]

/-- Every homomorphism of the stated skein algebras of the bigon that sends each arc to the arc with
the same states is this isomorphism. -/
theorem eq_bigonEquiv {φ : BigonSkeinAlgebra u →ₐ[R] StatedSkein orientation R u}
    (h : ∀ ν μ, φ (arc u ν μ) = arcs R u ![ν] ![μ]) : φ = (bigonEquiv u).toAlgHom := by
  have hgen : ∀ x, ∃ ν μ, (Canon.CoordinateSL2.gen x : Canon.CoordinateSL2 (u ^ 4)) =
      standardEntry (u ^ 4) ν μ := fun x => by
    rcases x.eq_or with rfl | rfl | rfl | rfl
    exacts [⟨1, 1, by simp [standardEntry]⟩, ⟨1, -1, by simp [standardEntry]⟩,
      ⟨-1, 1, by simp [standardEntry]⟩, ⟨-1, -1, by simp [standardEntry]⟩]
  have key : φ.comp (fromEntries u) = (bigonEquiv u).toAlgHom.comp (fromEntries u) :=
    Canon.CoordinateSL2.algHom_ext fun x => by
      obtain ⟨ν, μ, e⟩ := hgen x
      simp [e, Canon.Skein.BigonSkeinAlgebra.fromEntries_standardEntry, h]
  refine DFunLike.ext _ _ fun y => ?_
  obtain ⟨x, rfl⟩ := Canon.Skein.BigonSkeinAlgebra.surjective_fromEntries y
  exact DFunLike.congr_fun key x

end Published2.Links.Skein
