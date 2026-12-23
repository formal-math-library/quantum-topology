import Canon.Lemmas.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.Skein.WRT.AMU

/-!
# `PGL(V)` by units of the endomorphism ring

The quotient of the units of `End V` by the scalar units, which `LinearMap.ProjGenLinGroup` is, is
the quotient of the automorphisms of `V` by their centre.

## Main results

* `LinearEquiv.map_scalarUnits`: the scalar units become the centre;
* `LinearEquiv.nonempty_mulEquiv_unitsProjGenLinGroup`: the two groups are isomorphic.
-/

namespace LinearEquiv

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V]

/-- The scalar units of `End V` are the centre of the automorphism group. -/
theorem map_scalarUnits :
    (LinearMap.scalarUnits k V).map
        (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).toMonoidHom =
      Subgroup.center (V ≃ₗ[k] V) := by
  ext f
  rw [mem_center_iff_exists_smul]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, fun v => rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨_, ⟨c, rfl⟩, ?_⟩
    ext v
    exact (hc v).symm

/-- The two quotients are isomorphic groups. -/
theorem nonempty_mulEquiv_unitsProjGenLinGroup :
    Nonempty (LinearMap.ProjGenLinGroup k V ≃* ProjGenLinGroup k V) :=
  ⟨QuotientGroup.congr _ _ (LinearMap.GeneralLinearGroup.generalLinearEquiv k V)
    (map_scalarUnits k V)⟩

end LinearEquiv
