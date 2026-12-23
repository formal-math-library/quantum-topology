import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Lemmas.Port.Notions.Knot.Link.Basic
import Canon.Published2.AmbientIsotopy.Operations
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Ambient isotopies of space

The ported proofs on links of `ℝ³` use smooth families of diffeomorphisms of `ℝ³`, with smooth
inverses, that start at the identity.  These are the official ambient isotopies
`Published2.AmbientIsotopy` of `ℝ³`, and the operations on them are the same.

## Main results

* `Published2.Links.PortAmbientIsotopy.isotopyEquiv`: the isotopies of the two kinds correspond,
  with the same maps at every time.
* `Published2.Links.PortAmbientIsotopy.isotopyEquiv_refl`,
  `Published2.Links.PortAmbientIsotopy.isotopyEquiv_symm`,
  `Published2.Links.PortAmbientIsotopy.isotopyEquiv_trans`: constant isotopies, inverses and
  composites correspond.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published2.Links.PortAmbientIsotopy

/-- An ambient isotopy of `ℝ³` in the sense of the ported proofs is the same as an official ambient
isotopy of `ℝ³`: the official one has the track `(t, x) ↦ (t, ψ t x)`. -/
def isotopyEquiv : Port.AmbientIsotopy ≃ AmbientIsotopy (𝓡 3) (EuclideanSpace ℝ (Fin 3)) where
  toFun ψ :=
    { track :=
        { toFun := fun p => (p.1, ψ.toFun p.1 p.2)
          invFun := fun p => (p.1, ψ.invFun p.1 p.2)
          left_inv := fun p => by simp [ψ.left_inv]
          right_inv := fun p => by simp [ψ.right_inv]
          contMDiff_toFun := contMDiff_fst.prodMk (by
            rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
            exact ψ.smooth.contMDiff)
          contMDiff_invFun := contMDiff_fst.prodMk (by
            rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
            exact ψ.smooth_inv.contMDiff) }
      fst_track := fun _ => rfl
      track_zero := fun x => Prod.ext rfl (ψ.map_zero x) }
  invFun F :=
    { toFun := fun t => F.stage t
      invFun := fun t => (F.stage t).symm
      smooth := by
        have h := F.contMDiff_stage
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
        exact h.contDiff
      smooth_inv := by
        have h := F.contMDiff_stage_symm
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
        exact h.contDiff
      left_inv := fun t x => (F.stage t).symm_apply_apply x
      right_inv := fun t x => (F.stage t).apply_symm_apply x
      map_zero := fun x => by rw [F.stage_zero]; rfl }
  left_inv _ := rfl
  right_inv _ := AmbientIsotopy.ext_stage fun _ _ => rfl

/-- Corresponding isotopies have the same maps at every time. -/
theorem stage_isotopyEquiv (ψ : Port.AmbientIsotopy) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (isotopyEquiv ψ).stage t x = ψ.toFun t x := rfl

/-- The constant isotopies correspond. -/
theorem isotopyEquiv_refl : isotopyEquiv .refl = AmbientIsotopy.refl _ _ :=
  AmbientIsotopy.ext_stage fun _ _ => rfl

/-- The inverses of corresponding isotopies correspond. -/
theorem isotopyEquiv_symm (ψ : Port.AmbientIsotopy) :
    isotopyEquiv ψ.symm = (isotopyEquiv ψ).symm :=
  AmbientIsotopy.ext_stage fun _ _ => rfl

/-- The composites of corresponding isotopies correspond, for all pairs of isotopies. -/
theorem isotopyEquiv_trans (φ ψ : Port.AmbientIsotopy) :
    isotopyEquiv (φ.trans ψ) = (isotopyEquiv φ).trans (isotopyEquiv ψ) :=
  AmbientIsotopy.ext_stage fun _ _ => rfl

end Published2.Links.PortAmbientIsotopy
