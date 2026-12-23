import Canon.Lemmas.Links2.Proofs.Skein.BigonEntries
import Canon.Other.Proofs.Lemmas.Skein.Bigon.EntryHom

/-!
# The values of the bigon over two elements

Over the field with two elements and at the parameter one, the proofs send the stated skein algebra
of the bigon to the quantum coordinate ring of SL(2) by a character. It is the official isomorphism
of the two algebras.

## Main results

* `Published2.Links.Skein.equivOqSL2_entryHom`
-/

open Canon.Skein.BigonSkeinAlgebra (entryHom fromEntries standardEntry)

noncomputable section

namespace Published2.Links.Skein

/-- The character undoes the homomorphism from the entries to the arcs. -/
private theorem entryHom_fromEntries (x : Canon.CoordinateSL2 ((1 : (ZMod 2)ˣ) ^ 4)) :
    entryHom (fromEntries 1 x) = x := by
  refine DFunLike.congr_fun (f := entryHom.comp (fromEntries 1)) (g := AlgHom.id _ _)
    (Canon.CoordinateSL2.algHom_ext fun y => ?_) x
  obtain ⟨ν, μ, e⟩ : ∃ ν μ, (Canon.CoordinateSL2.gen y : Canon.CoordinateSL2 _) =
      standardEntry ((1 : (ZMod 2)ˣ) ^ 4) ν μ := by
    rcases y.eq_or with rfl | rfl | rfl | rfl
    exacts [⟨1, 1, by simp [standardEntry]⟩, ⟨1, -1, by simp [standardEntry]⟩,
      ⟨-1, 1, by simp [standardEntry]⟩, ⟨-1, -1, by simp [standardEntry]⟩]
  rw [e, AlgHom.comp_apply, Canon.Skein.BigonSkeinAlgebra.fromEntries_standardEntry,
    Canon.Skein.BigonSkeinAlgebra.entryHom_arc, AlgHom.id_apply]

/-- **The character of the bigon is the official isomorphism.** Let the ground ring be the field
with two elements and the parameter one. For every element `x` of the stated skein algebra of the
bigon of the proofs, `Canon.Skein.BigonSkeinAlgebra.entryHom x` is the value of
`Published2.BigonSkein.coordinateIso` at the corresponding element of the official algebra, when the
two quantum coordinate rings are identified. -/
theorem equivOqSL2_entryHom (x : Canon.Skein.BigonSkeinAlgebra (1 : (ZMod 2)ˣ)) :
    CoordinateSL2.equivOqSL2 (1 ^ 4) (entryHom x) =
      BigonSkein.coordinateIso (ZMod 2) 1 (bigonEquiv 1 x) := by
  obtain ⟨y, rfl⟩ := Canon.Skein.BigonSkeinAlgebra.surjective_fromEntries x
  rw [entryHom_fromEntries, bigonEquiv_fromEntries, AlgEquiv.apply_symm_apply]

end Published2.Links.Skein
