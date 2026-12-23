/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.ComponentClassification
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Components

/-!
# Surfaces of one type are diffeomorphic

## Main results

* `KTheory.ConjugationTwisting.SurfaceType.IsTypeOf.iff_equiv`: the surfaces of the type of a
  surface are those that are equivalent to it.
-/

open BordismB Set

namespace KTheory.ConjugationTwisting.SurfaceType.IsTypeOf

variable {p q : ℕ} {T : SurfaceType p q}
  {W W' : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)}

/-- A surface that is equivalent to one of a type is of this type. -/
theorem of_equiv (h : T.IsTypeOf W) (hW : W.Equiv W') : T.IsTypeOf W' := by
  obtain ⟨c, hc, hin, hout⟩ := h
  obtain ⟨ψ, h1, h2⟩ := hW.exists_homeomorph
  have h0 : (0 : EuclideanHalfSpace 1) = Manifold.halfLineMk 0 :=
    (Manifold.val_zero_eq_zero_iff 0).1 rfl
  rw [h0] at hin hout
  refine ⟨c.comp ψ.symm, fun i => ?_, fun x => ?_, fun y => ?_⟩
  · exact (hc i).of_homeomorph (ψ.image (c ⁻¹' {i}) |>.trans (Homeomorph.setCongr
      (ψ.image_eq_preimage_symm _)))
  · rw [h0]
    exact (congrArg c (ψ.symm_apply_eq.2 (h1 x).symm)).trans (hin x)
  · rw [h0]
    exact (congrArg c (ψ.symm_apply_eq.2 (h2 y).symm)).trans (hout y)

/-- **Surfaces are given by their types up to diffeomorphism**: the surfaces of the type of `W` are
those that are equivalent to `W`. -/
theorem iff_equiv (h : T.IsTypeOf W) : T.IsTypeOf W' ↔ W.Equiv W' := by
  refine ⟨fun h' => ?_, h.of_equiv⟩
  obtain ⟨β, hg, hin, hout⟩ := h.exists_equiv
  obtain ⟨β', hg', hin', hout'⟩ := h'.exists_equiv
  refine equiv_iff_components.2 ⟨β.trans β'.symm, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · rw [← hg', Equiv.trans_apply, Equiv.apply_symm_apply, hg]
  · obtain ⟨j, rfl⟩ := (circlesEquiv p).symm.surjective a
    exact (β'.eq_symm_apply.2 (hin' j)).trans (congrArg β'.symm (hin j).symm)
  · obtain ⟨j, rfl⟩ := (circlesEquiv q).symm.surjective a
    exact (β'.eq_symm_apply.2 (hout' j)).trans (congrArg β'.symm (hout j).symm)

end KTheory.ConjugationTwisting.SurfaceType.IsTypeOf
