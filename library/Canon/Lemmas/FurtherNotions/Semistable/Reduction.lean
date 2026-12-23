/-
The adjoint bundle of a reduction of a torsor to a subgroup.
-/
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorExact
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CoadjointRestriction

/-!
# The adjoint bundle of a reduction

Let `R` be a reduction of a torsor `P` of a group to a closed subgroup. The adjoint bundle of `R` is
a subbundle of that of `P`: the quotient is the vector bundle associated with `R` and the quotient
of the Lie algebras.

## Main results

* `FurtherNotions.Semistable.isIso_bundleRestrict`
* `FurtherNotions.Semistable.exists_shortExact_adjointBundle`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra LanglandsSpectral
open ClassicalLanglands hiding associatedBundle
open scoped TensorProduct

namespace FurtherNotions.Semistable

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} {Y : Over (Spec (CommRingCat.of k))}
  {R : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  (w : TorsorMapAlong π R P)

/-- A torsor and a reduction of it have the same associated bundles. -/
theorem isIso_bundleRestrict (V : FDComod.{u, u} k H) : IsIso (w.bundleRestrict V) :=
  isIso_inducedHom (V := V) (V' := restrictRep π V) Y.hom P.proj.left R.proj.left P.schemeAct
    P.schemeAct_proj R.schemeAct R.schemeAct_proj w.hom.left w.left_proj (AlgHom.id k H')
    (π : H →ₐ[k] H') w.changeFactor_comp (LinearEquiv.refl k V) _ Function.injective_id
    P.isTorsorAction R.isTorsorAction

variable [Algebra.FiniteType k H] [Algebra.FiniteType k H']

/-- **The adjoint bundle of a reduction is a subbundle of the adjoint bundle**: on sections the
inclusion is the differential of the map of groups. -/
theorem exists_shortExact_adjointBundle (hπ : Function.Surjective π) :
    ∃ (N : Y.left.Modules) (i : R.adjointBundle ⟶ P.adjointBundle) (p : P.adjointBundle ⟶ N)
      (h : i ≫ p = 0), (ShortComplex.mk i p h).ShortExact ∧
      (∃ r, Scheme.Modules.IsLocallyFreeOfRank r N) ∧
      ∀ U (s : Γ(R.adjointBundle, U)),
        Subtype.val (p := fun x => x ∈ equivariantSections Y.hom R.proj.left R.schemeAct
            R.schemeAct_proj (restrictRep π (adjointComodule k H)) U)
          ((w.bundleRestrict (adjointComodule k H)).app U (i.app U s)) =
        (PointDerivation.map π).toLinearMap.lTensor _
          (Subtype.val (p := fun x => x ∈ equivariantSections Y.hom R.proj.left R.schemeAct
            R.schemeAct_proj (adjointComodule k H') U) s) := by
  let φ : adjointComodule k H' ⟶ restrictRep π (adjointComodule k H) :=
    FDComod.ofHom (M := adjointComodule k H') (N := restrictRep π (adjointComodule k H))
      (PointDerivation.map π).toLinearMap
      (LinearMap.ext fun η => (rTensor_map_adjointCoact π η).symm)
  have hφ : Function.Injective (FDComod.Hom.toLinearMap φ) := fun ξ η h =>
    PointDerivation.ext fun a => by
      obtain ⟨a, rfl⟩ := hπ a
      exact congrArg (fun ζ : PointDerivation k H => PointDerivation.toForm k H ζ a) h
  let S := (ShortComplex.mk φ _ (FDComod.comp_cokernelπ φ)).map
    (associatedBundleFunctor Y.hom R.proj.left R.schemeAct R.schemeAct_proj)
  let e : P.adjointBundle ≅ S.X₂ :=
    @asIso _ _ _ _ _ (isIso_bundleRestrict w (adjointComodule k H))
  have hS : S.ShortExact :=
    R.isTorsorAction.shortExact_associatedBundle _ (FDComod.shortExact_cokernelπ φ hφ)
  have h : (S.f ≫ e.inv) ≫ e.hom ≫ S.g = 0 := by
    rw [Category.assoc, e.inv_hom_id_assoc, S.zero]
  refine ⟨S.X₃, S.f ≫ e.inv, e.hom ≫ S.g, h,
    ShortComplex.shortExact_of_iso (S₁ := S) (ShortComplex.isoMk (Iso.refl _) e.symm (Iso.refl _)
      (Category.id_comp _) ((e.inv_hom_id_assoc _).trans (Category.comp_id _).symm)) hS,
    ⟨_, R.isTorsorAction.isLocallyFreeOfRank_associatedBundle _⟩, fun U s => ?_⟩
  have h' : (S.f ≫ e.inv) ≫ e.hom = S.f := by rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  exact congrArg (fun f : R.adjointBundle ⟶ R.associatedBundle (restrictRep π
    (adjointComodule k H)) => Subtype.val (p := fun x => x ∈ equivariantSections Y.hom R.proj.left
      R.schemeAct R.schemeAct_proj (restrictRep π (adjointComodule k H)) U) (f.app U s)) h'

end FurtherNotions.Semistable

end
