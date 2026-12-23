import Canon.LanglandsStatement.RhoTorsor
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.AssociatedBundle
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterMultiple
import Canon.Lemmas.LanglandsStatement.Whittaker.CharacterNatural
import Canon.Lemmas.LanglandsStatement.Whittaker.SimpleRootCoordinate

/-!
# First cohomology of the lines of simple roots

For `F = ρ(ω)` and a simple root `α` the line `L_α` is `θ ⊗ θ ≅ ω`, so `H¹(C, L_α)` is a line. It is
read on two affine charts. Values at the points of `Bun_{N,F}` that are natural in the point, one
for every simple root, are added by a character.

## Main results

* `LanglandsStatement.exists_cechFunctional`: the functional on the Čech cochains.
* `LanglandsStatement.IsRhoTorsor.nonempty_iso_canonicalBundle`: the lines of the simple roots.
* `LanglandsStatement.exists_lineValue_eq_finsum`: sums of natural values.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry ClassicalLanglands HopfAlgebra PositiveGradedBialgebra
open AlgebraicGeometry.Scheme.Modules (sectionRes tensorObj structureModule)

namespace LanglandsStatement

/-- The tensor square of a line is its second integral power. -/
theorem nonempty_integralPower_two_iso {Y : Scheme.{u}} (M : Y.Modules) :
    Nonempty (integralPower M 2 ≅ tensorObj M M) := by
  let e := Scheme.Modules.tensorUnitIso M
  exact ⟨{
    hom := Scheme.Modules.tensorMap e.hom (𝟙 M)
    inv := Scheme.Modules.tensorMap e.inv (𝟙 M)
    hom_inv_id := Scheme.Modules.tensorObj_hom_ext fun U m n => by
      change (Scheme.Modules.tensorMap e.inv (𝟙 M)).app U
        ((Scheme.Modules.tensorMap e.hom (𝟙 M)).app U (Scheme.Modules.tmul m n)) = _
      refine (congrArg _ (CurveBridge.tensorMap_app_tmul e.hom (𝟙 M) m n)).trans ?_
      refine (CurveBridge.tensorMap_app_tmul e.inv (𝟙 M) _ _).trans ?_
      exact congrArg₂ Scheme.Modules.tmul
        (ConcreteCategory.congr_hom (congrArg (fun φ => φ.app U) e.hom_inv_id) m) rfl
    inv_hom_id := Scheme.Modules.tensorObj_hom_ext fun U m n => by
      change (Scheme.Modules.tensorMap e.hom (𝟙 M)).app U
        ((Scheme.Modules.tensorMap e.inv (𝟙 M)).app U (Scheme.Modules.tmul m n)) = _
      refine (congrArg _ (CurveBridge.tensorMap_app_tmul e.inv (𝟙 M) m n)).trans ?_
      refine (CurveBridge.tensorMap_app_tmul e.hom (𝟙 M) _ _).trans ?_
      exact congrArg₂ Scheme.Modules.tmul
        (ConcreteCategory.congr_hom (congrArg (fun φ => φ.app U) e.inv_hom_id) m) rfl }⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

/-- For a module isomorphic to the canonical bundle, a functional on the sections over the overlap
of two affine opens whose kernel is the Čech differences. -/
theorem exists_cechFunctional (L : C.left.Modules) [L.IsQuasicoherent]
    (hL : Nonempty (L ≅ Scheme.canonicalBundle C.hom)) {U₀ U₁ : C.left.Opens}
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤) :
    ∃ ℓ : Γ(L, U₀ ⊓ U₁) → k,
      (∀ x y, ℓ (x + y) = ℓ x + ℓ y) ∧
      (∀ (a : k) x, ℓ ((show Γ(C.left, U₀ ⊓ U₁) from
        algebraMap k (overSections C.hom (U₀ ⊓ U₁)) a) • x) = a * ℓ x) ∧
      Function.Surjective ℓ ∧
      ∀ x, ℓ x = 0 ↔
        ∃ p q, sectionRes L inf_le_left p - sectionRes L inf_le_right q = x := by
  have : IsIntegral C.left := CurveBridge.isIntegral C.hom
  have : C.left.IsSeparated := ⟨by rw [← terminal.comp_from C.hom]; infer_instance⟩
  have : IsLocallyNoetherian C.left :=
    LocallyOfFiniteType.isLocallyNoetherian C.hom
  let _ := HasDerivedCategory.standard C.left.Modules
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommRingCat.of k))
  obtain ⟨t, -⟩ := CurveBridge.exists_trace_isPerfPair_cup C.hom
  obtain ⟨e⟩ := hL
  let : ∀ W : C.left.Opens, Module k Γ(L, W) := fun W =>
    Scheme.Modules.sectionsModuleOver C.hom L W
  let Φ : Γ(L, U₀ ⊓ U₁) →ₗ[k] k :=
    (((Scheme.Modules.cohomologyOneEquivTwoCech C.hom L h₀ h₁ hcov).trans
      ((Scheme.Modules.cohomologyFunctor C.hom 1).mapIso e).toLinearEquiv).trans t).toLinearMap ∘ₗ
        Submodule.mkQ _
  refine ⟨Φ, map_add Φ, fun a x => ?_, fun y => ?_, fun x => ?_⟩
  · exact Φ.map_smul a x
  · obtain ⟨q, hq⟩ := (((Scheme.Modules.cohomologyOneEquivTwoCech C.hom L h₀ h₁ hcov).trans
      ((Scheme.Modules.cohomologyFunctor C.hom 1).mapIso e).toLinearEquiv).trans t).surjective y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨x, hq⟩
  · simp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, Prod.exists]
    rfl

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X]

/-- The line of a simple root of `ρ(ω)` is the canonical bundle. -/
theorem IsRhoTorsor.nonempty_iso_canonicalBundle (hG : IsReductive k H) {P : Pinning k H X}
    {θ : C.left.Modules} (hθω : Nonempty (tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))
    {F : SchemeTorsor P.toBorelTorus.torusGroup C} (hF : IsRhoTorsor P.toBorelTorus θ F) {α : X}
    (hα : α ∈ P.simpleRoots) :
    Nonempty (F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom) := by
  obtain ⟨e⟩ := hF α
  obtain ⟨i⟩ := nonempty_integralPower_two_iso θ
  exact hθω.map fun j => e ≪≫
    eqToIso (congrArg (integralPower θ) (finsum_positiveCoroots_eq_two P hG hα)) ≪≫ i ≪≫ j

omit [IsSmoothProjectiveCurve C.hom] in
/-- Natural values for the simple roots are added by a morphism to the affine line. -/
theorem exists_lineValue_eq_finsum (hG : IsReductive k H) (P : Pinning k H X)
    {F : SchemeTorsor P.toBorelTorus.torusGroup C}
    (s : P.simpleRoots → ∀ A : BunUnipotentPoint P.toBorelTorus C F, A.borel.algebra)
    (hs : ∀ α ⦃A A' : BunUnipotentPoint P.toBorelTorus C F⦄ (m : A ⟶ A'),
      m.borel.map.hom (s α A) = s α A') :
    ∃ χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory,
      ∀ A, lineValue χ A = ∑ᶠ α : P.simpleRoots, s α A := by
  have : Finite P.simpleRoots := by
    obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun _ hξ =>
      IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
        hG hξ
    obtain ⟨b, hb⟩ := D.exists_base_borel_eq
    exact ((D.simpleRoots_eq hb).symm ▸ Set.toFinite _ : (P.simpleRoots).Finite).to_subtype
  let := Fintype.ofFinite P.simpleRoots
  let χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
      (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory :=
    { obj := fun A : BunUnipotentPoint P.toBorelTorus C F =>
        DerivedGeometry.ClassicalPrestack.affineLine.point k A.borel.algebra
          (∑ᶠ α : P.simpleRoots, s α A)
      map := fun {A A'} m => CategoryOfElements.homMk _ _ m.borel.map (by
        change m.borel.map.hom (∑ᶠ α : P.simpleRoots, s α A) = ∑ᶠ α : P.simpleRoots, s α A'
        rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
        exact Finset.sum_congr rfl fun α _ => hs α m)
      map_id := fun _ => CategoryOfElements.ext _ _ _ rfl
      map_comp := fun _ _ => CategoryOfElements.ext _ _ _ rfl
      w := rfl }
  exact ⟨χ, fun A => rfl⟩

end LanglandsStatement
