import Canon.Lemmas.ClassicalLanglands.TorsorPullIso
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoIdentification

/-!
# Restrictions of the torus bundle `ρ(ω)`

An identification of a torus bundle over `U` with the restriction of `ρ(ω)` restricts along every
map to `U`.  A torus bundle over `U` has an identification exactly if it is isomorphic to the inverse
image of a push-out of the square root along `2ρ`.

## Main results

* `LanglandsStatement.RhoIdentification.nonempty_pullback`: identifications restrict.
* `LanglandsStatement.IsRhoTorsor.nonempty_rhoIdentification_iff`: the restrictions of `ρ(ω)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra SatakeTheory
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C U U' : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom]
  {θ : CanonicalSquareRoot C.hom} {F : SchemeTorsor P.torusGroup U} {j : U ⟶ C}

/-- **An identification restricts** along every map of the bases. -/
theorem RhoIdentification.nonempty_pullback (i : RhoIdentification P θ F j) (f : U' ⟶ U) :
    Nonempty (RhoIdentification P θ (F.pullback f) (f ≫ j)) :=
  ⟨⟨(SchemeTorsor.pullbackFunctor f).mapIso i.iso ≪≫
    ((MapOver.ofPullback _ f).comp (MapOver.ofPullback (rhoBundle P θ) j)).isoPullback⟩⟩

/-- **A torus bundle has an identification exactly if it is a restriction of `ρ(ω)`.** -/
theorem IsRhoTorsor.nonempty_rhoIdentification_iff [Algebra.FiniteType k H]
    {E : SchemeTorsor P.torusGroup C} (hE : IsRhoTorsor P θ.lineBundle.obj E) :
    Nonempty (RhoIdentification P θ F j) ↔ Nonempty (F ≅ E.pullback j) := by
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  obtain ⟨e⟩ := hE.nonempty_iso (isRhoTorsor_rhoBundle θ)
  let e' := (SchemeTorsor.pullbackFunctor j).mapIso e
  exact ⟨fun ⟨i⟩ ↦ ⟨i.iso ≪≫ e'.symm⟩, fun ⟨i⟩ ↦ ⟨⟨i ≪≫ e'⟩⟩⟩

end LanglandsStatement
