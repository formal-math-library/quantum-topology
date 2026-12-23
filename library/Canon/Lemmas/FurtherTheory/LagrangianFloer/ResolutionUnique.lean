import Canon.FurtherTheory.LagrangianFloer.VanishingCycles
import Canon.Lemmas.Algebra.Homology.GrothendieckComplex.HomotopyPresentable

/-!
# The choice of a resolution

The functor of vanishing cycles takes a functorial resolution of complexes of sheaves.  Every other
resolution is homotopy equivalent to it.

## Main results

* `FurtherTheory.LagrangianFloer.exists_homotopyEquiv_resolution`
-/

open CategoryTheory DerivedCategory

namespace FurtherTheory.LagrangianFloer

variable {k : Type} [CommRing k] {U : TopCat.{0}}

attribute [local instance] HasDerivedCategory.standard in
/-- **Resolutions are unique up to homotopy**: for every quasi-isomorphism `q` from a complex `C` of
sheaves to a K-injective complex `I` there is a homotopy equivalence from the resolution of `C` to
`I` that is compatible with `q`. -/
theorem exists_homotopyEquiv_resolution {C I : SheafComplex k U} (q : C ⟶ I) [QuasiIso q]
    [I.IsKInjective] : ∃ e : HomotopyEquiv ((resolution k U).obj C) I,
      Nonempty (Homotopy ((toResolution k U).app C ≫ e.hom) q) := by
  let a : C ⟶ (resolution k U).obj C := (toResolution k U).app C
  obtain ⟨-, _, _, -⟩ : Mono a ∧ QuasiIso a ∧ _ := resolution_spec k C
  obtain ⟨f, hf⟩ := CochainComplex.exists_Q_map_eq (inv (Q.map a) ≫ Q.map q)
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).1
    ((isIso_Q_map_iff_quasiIso _ f).1 (hf ▸ inferInstance))
  obtain ⟨H⟩ := CochainComplex.nonempty_homotopy_zero_of_Q_map_eq_zero (f := a ≫ e.hom - q) (by
    rw [Functor.map_sub, Functor.map_comp, hf, IsIso.hom_inv_id_assoc, sub_self])
  exact ⟨e, ⟨Homotopy.equivSubZero.symm H⟩⟩

end FurtherTheory.LagrangianFloer
