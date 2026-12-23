import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega
import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.ResidueNatural

/-!
# Residues of base changes under extension of the field

Let `Y` and `Y'` be the base changes of `X` to `K` and to an extension `K'`, and `g : Y' ⟶ Y` the
projection.  Residues on the forms over the preimages of an affine open that have the same values
on the products `a db` of functions of `X` commute with `g`.

## Main results

* `ClassicalLanglands.isScalarTower_baseChange`.
* `ClassicalLanglands.residue_map_eq_of_baseChange`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
open ClassicalLanglands.CurveBridge (constants)
open KaehlerDifferential

namespace ClassicalLanglands

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] {X : Over (Spec (CommRingCat.of k))}
  {Y : Over (Spec (CommRingCat.of K))} {Y' : Over (Spec (CommRingCat.of K'))}
  {π : Y.left ⟶ X.left} {π' : Y'.left ⟶ X.left} {g : Y'.left ⟶ Y.left}

/-- The projection between two base changes is a base change. -/
theorem isPullback_baseChange
    (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hπ' : IsPullback π' Y'.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K'))))
    (hg : g ≫ π = π')
    (hgY : g ≫ Y.hom = Y'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K K'))) :
    IsPullback g Y'.hom Y.hom (Spec.map (CommRingCat.ofHom (algebraMap K K'))) := by
  refine IsPullback.of_right ?_ hgY hπ
  rw [hg, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  exact hπ'

/-- The inverse image of functions between two base changes is linear over the smaller field. -/
theorem isScalarTower_baseChange
    (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hπ' : IsPullback π' Y'.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K'))))
    (hg : g ≫ π = π')
    (hgY : g ≫ Y.hom = Y'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')))
    {U : Y.left.Opens} {U' : Y'.left.Opens} (h : U' ≤ g ⁻¹ᵁ U) :
    letI := (constants Y.hom U).toAlgebra
    letI : Algebra Γ(Y.left, U) Γ(Y'.left, U') := (g.appLE _ _ h).hom.toAlgebra
    letI : Algebra K Γ(Y'.left, U') :=
      ((constants Y'.hom U').comp (algebraMap K K')).toAlgebra
    IsScalarTower K Γ(Y.left, U) Γ(Y'.left, U') := by
  let _ := (constants Y.hom U).toAlgebra
  let _ : Algebra Γ(Y.left, U) Γ(Y'.left, U') := (g.appLE _ _ h).hom.toAlgebra
  let _ : Algebra K Γ(Y'.left, U') := ((constants Y'.hom U').comp (algebraMap K K')).toAlgebra
  refine .of_algebraMap_eq fun c => ?_
  have e := app_algebraMap g (isPullback_baseChange hπ hπ' hg hgY) U c
  refine (CurveBridge.map_constants Y'.hom h (algebraMap K K' c)).symm.trans ?_
  exact (congrArg (Y'.left.presheaf.map (homOfLE h).op) e.symm)

/-- **Residues with the same values on the functions of `X` commute with field extensions.** -/
theorem residue_map_eq_of_baseChange
    (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
    (hg : g ≫ π = π')
    {D₀ : X.left.Opens} (hD₀ : IsAffineOpen D₀) (F : Γ(X.left, D₀) → Γ(X.left, D₀) → k)
    (h : π' ⁻¹ᵁ D₀ ≤ g ⁻¹ᵁ π ⁻¹ᵁ D₀) :
    letI := (constants Y.hom (π ⁻¹ᵁ D₀)).toAlgebra
    letI := (constants Y'.hom (π' ⁻¹ᵁ D₀)).toAlgebra
    ∀ (ρ : Ω[Γ(Y.left, π ⁻¹ᵁ D₀)⁄K] →ₗ[K] K) (ρ' : Ω[Γ(Y'.left, π' ⁻¹ᵁ D₀)⁄K'] →ₗ[K'] K'),
      (∀ a b, ρ (π.app D₀ a • D K Γ(Y.left, π ⁻¹ᵁ D₀) (π.app D₀ b)) = algebraMap k K (F a b)) →
      (∀ a b, ρ' (π'.app D₀ a • D K' Γ(Y'.left, π' ⁻¹ᵁ D₀) (π'.app D₀ b)) =
        algebraMap k K' (F a b)) →
      letI : Algebra Γ(Y.left, π ⁻¹ᵁ D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀) :=
        (g.appLE _ _ h).hom.toAlgebra
      letI : Algebra K Γ(Y'.left, π' ⁻¹ᵁ D₀) :=
        ((constants Y'.hom (π' ⁻¹ᵁ D₀)).comp (algebraMap K K')).toAlgebra
      haveI : IsScalarTower K K' Γ(Y'.left, π' ⁻¹ᵁ D₀) := .of_algebraMap_eq fun _ => rfl
      ∀ [IsScalarTower K Γ(Y.left, π ⁻¹ᵁ D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀)] (ω),
        ρ' (KaehlerDifferential.map K K' Γ(Y.left, π ⁻¹ᵁ D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀) ω) =
          algebraMap K K' (ρ ω) := by
  let _ := (constants Y.hom (π ⁻¹ᵁ D₀)).toAlgebra
  let _ := (constants Y'.hom (π' ⁻¹ᵁ D₀)).toAlgebra
  intro ρ ρ' hρ hρ'
  let _ : Algebra Γ(Y.left, π ⁻¹ᵁ D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀) := (g.appLE _ _ h).hom.toAlgebra
  let _ : Algebra K Γ(Y'.left, π' ⁻¹ᵁ D₀) :=
    ((constants Y'.hom (π' ⁻¹ᵁ D₀)).comp (algebraMap K K')).toAlgebra
  have : IsScalarTower K K' Γ(Y'.left, π' ⁻¹ᵁ D₀) := .of_algebraMap_eq fun _ => rfl
  intro _ ω
  let _ := sectionsAlgebra X D₀
  let _ : Algebra Γ(X.left, D₀) Γ(Y.left, π ⁻¹ᵁ D₀) := preimageAlgebra π D₀
  let _ : Algebra k Γ(Y.left, π ⁻¹ᵁ D₀) := groundAlgebra k Y (π ⁻¹ᵁ D₀)
  have : IsScalarTower k K Γ(Y.left, π ⁻¹ᵁ D₀) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k Γ(X.left, D₀) Γ(Y.left, π ⁻¹ᵁ D₀) := isScalarTower_preimage π hπ D₀
  have : Algebra.IsPushout k K Γ(X.left, D₀) Γ(Y.left, π ⁻¹ᵁ D₀) :=
    isPushout_sections π hπ hD₀
  let _ : Algebra Γ(X.left, D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀) := (π'.app D₀).hom.toAlgebra
  have : IsScalarTower Γ(X.left, D₀) Γ(Y.left, π ⁻¹ᵁ D₀) Γ(Y'.left, π' ⁻¹ᵁ D₀) :=
    .of_algebraMap_eq fun a => by
      show π'.app D₀ a = g.appLE _ _ h (π.app D₀ a)
      subst hg
      rw [Scheme.Hom.app_eq_appLE π, ← CategoryTheory.comp_apply, Scheme.Hom.appLE_comp_appLE,
        Scheme.Hom.app_eq_appLE]
  refine DeRhamPairing.residue_map_eq (k := k) (A := Γ(X.left, D₀)) (fun a b => ?_) ω
  refine (hρ' a b).trans (Eq.trans ?_ (congrArg (algebraMap K K') (hρ a b)).symm)
  exact IsScalarTower.algebraMap_apply k K K' _

end ClassicalLanglands

end
