/-
The Hopfian property of finitely generated residually finite groups.
-/
import Canon.Lemmas.Covering.FiniteGeneration
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Finitely generated residually finite groups are Hopfian

A finitely generated group has only finitely many homomorphisms to a given finite group.
Composition with a surjective endomorphism permutes them, so that each of them kills the kernel of
the endomorphism, which is therefore trivial in a residually finite group.

## Main results

* `FurtherNotions.injective_of_surjective_endomorphism`: the Hopfian property.
-/

open Function

namespace FurtherNotions

/-- **Malcev.** A surjective endomorphism of a finitely generated residually finite group is
injective. -/
theorem injective_of_surjective_endomorphism {G : Type*} [Group G] [hG : Group.FG G]
    [Group.ResiduallyFinite G] {f : G →* G} (hf : Surjective f) : Injective f := by
  refine (injective_iff_map_eq_one f).2 fun w hw =>
    Group.eq_one_iff_forall_finiteIndexNormalSubroup w fun H => ?_
  have : Finite (G ⧸ H.toSubgroup) := inferInstance
  have := hG.finite_monoidHom (G ⧸ H.toSubgroup)
  obtain ⟨q, hq⟩ := Finite.surjective_of_injective
    (f := fun q : G →* G ⧸ H.toSubgroup => q.comp f)
    (fun q q' h => (MonoidHom.cancel_right hf).1 h) (QuotientGroup.mk' H.toSubgroup)
  have h := DFunLike.congr_fun hq w
  simp only [MonoidHom.comp_apply, hw, map_one] at h
  exact (QuotientGroup.eq_one_iff w).1 h.symm

end FurtherNotions
