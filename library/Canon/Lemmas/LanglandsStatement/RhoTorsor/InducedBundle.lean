import Canon.Lemmas.LanglandsStatement.Whittaker.RhoIdentification

/-!
# The torus bundle `ρ(ω)` as an induced bundle

The source takes for `ρ(ω)` the bundle that is induced from the square root `θ` of the canonical
bundle along the cocharacter `2ρ` of the torus. The torus bundles all of whose lines are the powers
of `θ` with the exponents given by `2ρ` are exactly the bundles isomorphic to it.

## Main results

* `LanglandsStatement.isRhoTorsor_iff_nonempty_iso_rhoBundle`: the comparison.
-/

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsSpectral SatakeTheory

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

/-- **The torus bundles `ρ(ω)` are the bundles induced from the square root** of the canonical
bundle along the sum `2ρ` of the positive coroots. -/
theorem isRhoTorsor_iff_nonempty_iso_rhoBundle {θ : CanonicalSquareRoot C.hom}
    {F : SchemeTorsor P.torusGroup C} :
    IsRhoTorsor P θ.lineBundle.obj F ↔ Nonempty (F ≅ rhoBundle P θ) := by
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  refine ⟨fun h => h.nonempty_iso (isRhoTorsor_rhoBundle θ), fun ⟨e⟩ χ => ?_⟩
  let w : TorsorMapAlong (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.id X)) F
      (rhoBundle P θ) :=
    ⟨e.hom.hom, e.hom.hom_proj, by
      rw [AddMonoidAlgebra.mapDomainBialgHom_id]
      refine e.hom.act_hom.trans (congrArg (lift _ · ≫ _) ?_)
      exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) algHomEquivSpec_id.symm)⟩
  exact ⟨(exists_iso_lineFunction_pullback w (α := χ) rfl).choose.symm ≪≫
    (isRhoTorsor_rhoBundle θ χ).some⟩

end LanglandsStatement
