/-
Conjugate hyperbolic structures and orientation-preserving isometries.
-/
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.IsometryLift
import Canon.Lemmas.Hyperbolic.Orientation.Isometry

/-!
# Conjugate structures

The groups of two oriented hyperbolic 3-manifolds are conjugate by the isometry of a Möbius
transformation exactly when an orientation-preserving isometry leads from the one manifold to the
other.

## Main results

* `Hyperbolic.CompleteStructure.isConjugate_iff_exists_isometry`
-/

noncomputable section

open Set

namespace Hyperbolic.CompleteStructure

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Conjugate structures are those that an orientation-preserving isometry relates**: for an
oriented manifold `X` the structures `S` and `T` are conjugate exactly when there is a bijection
from `X` to `Y` that preserves distances and orientation. -/
theorem isConjugate_iff_exists_isometry {S : CompleteStructure X} {T : CompleteStructure Y}
    (hS : S.IsOriented) : S.IsConjugate T ↔ ∃ e : X ≃ Y, S.PreservesOrientation T e ∧
      ∀ x y, T.manifoldDist (e x) (e y) = S.manifoldDist x y := by
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨e, he, hd⟩ := S.exists_equiv_of_Γ_eq_map_conj T (moebius A) hA
    have hT : T.IsOriented := fun γ hγ => by
      rw [hA] at hγ
      obtain ⟨δ, hδ, rfl⟩ := hγ
      obtain ⟨B, rfl⟩ := hS hδ
      exact ⟨A * B * A⁻¹, by simp⟩
    exact ⟨e, ⟨⟨moebius A, (moebius A).continuous⟩, fun p => (he p).symm,
      fun p => locally_preservesStandardOrientation
        ((preservesStandardOrientation_isometry_iff (moebius A)).2 ⟨A, rfl⟩) p, hS, hT⟩, hd⟩
  · rintro ⟨e, ⟨f, hf, hpos, -, hT⟩, hd⟩
    obtain ⟨g, hg⟩ := S.exists_isometryEquiv_proj_comp_eq T hd e.surjective
    let p := UpperHalfSpace.mk 0 1 one_pos
    obtain ⟨γ, hγ, hp⟩ := T.proj_eq_iff_exists_mem.1 ((hg p).trans (hf p).symm)
    have hfg : (f : UpperHalfSpace → UpperHalfSpace) = γ * g :=
      T.proj_isCoveringMap.eq_of_comp_eq f.continuous (γ * g).continuous
        (funext fun q => (hf q).trans ((hg q).symm.trans (T.proj_apply_of_mem hγ (g q)).symm))
        p hp.symm
    obtain ⟨A, hA⟩ := (preservesStandardOrientation_isometry_iff (γ * g)).1
      (preservesStandardOrientation_coordMap (γ * g).continuous (γ * g).injective
        fun q => hfg ▸ hpos q)
    obtain ⟨B, hB⟩ := hT hγ
    refine ⟨B⁻¹ * A, ?_⟩
    rw [map_mul, map_inv, hA, hB, inv_mul_cancel_left]
    exact S.Γ_eq_map_conj_of_proj_comp_eq T e.injective hg

end Hyperbolic.CompleteStructure

end
